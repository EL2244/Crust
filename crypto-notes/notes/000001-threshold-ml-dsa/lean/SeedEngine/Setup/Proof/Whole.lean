import SeedEngine.Setup.Proof.Calls
import SeedEngine.Setup.Statement.Engine
import SeedEngine.Proof.Game.MendFew
/-! The counts above and beneath the gate, and the claim from the KEM to the functionality of the engine. -/
noncomputable section
namespace SeedEngine.Setup.Proof
open Finset Classical Common
open _root_.SeedEngine.Setup.Setting
open SeedEngine.Setting (Few KCall Has hiddenKeys asks)
open Common.Prog (Calls)
namespace Gated

section Few
variable {Q Q' α β γ σ : Type} {R : Q → Type} {R' : Q' → Type} {f : (c : Q) → R c → Option β} {f' : (c : Q') → R' c → Option β} {m : ℕ}

/-- On each path the values in `B` and those that calls give are the value of the result. -/
def Takes (f' : (c : Q') → R' c → Option β) (g : γ → Option β) : Prog Q' R' γ → Finset β → Prop
  | .ret a, B => B ⊆ (g a).toFinset
  | .draw _ k, B => ∀ b, Takes f' g (k b) B
  | .ask c k, B => ∀ r, Takes f' g (k r) (B ∪ (f' c r).toFinset)
theorem Takes.bind {g : γ → Option β} {p : Prog Q' R' γ} {k : γ → Prog Q' R' α} {S B : Finset β} (h : Takes f' g p B)
    (hk : ∀ a, Few f' m (k a) (S ∪ (g a).toFinset)) : Few f' m (p >>= k) (S ∪ B) := by
  induction p generalizing B with
  | ret a => exact (hk a).mono (union_subset_union_right h) le_rfl
  | draw l n ih => exact fun b => ih b (h b)
  | ask c n ih => exact fun r => union_assoc S B _ ▸ ih r (h r)
/-- A program whose calls give no value. -/
theorem Takes.quiet {g : α → Option β} {o : Q' → Bool} (ho : ∀ c r, o c = false → f' c r = none) {p : Prog Q' R' γ}
    (hp : p.Calls o 0) {k : γ → Prog Q' R' α} {B} (hk : ∀ a, Takes f' g (k a) B) : Takes f' g (p >>= k) B := by
  induction p with
  | ret a => exact hk a
  | draw l n ih => exact fun b => ih b (hp b)
  | ask c n ih =>
    have e : o c = false := by simpa using hp.1
    intro r
    rw [ho c r e, Option.toFinset_none, union_empty]
    exact ih r (by simpa [e] using hp.2 r)
theorem few_serve {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (hh : ∀ c s, Takes f' (fun r => f c r.1) (h c s) ∅) {A : Prog Q R α}
    {S : Finset β} (hA : Few f m A S) (s : σ) : Few f' m (A.serve h s) S := by
  induction A generalizing S s with
  | ret a => exact hA
  | draw l k ih => exact fun b => ih b (hA b) s
  | ask c k ih => exact union_empty S ▸ (hh c s).bind (k := fun r => (k r.1).serve h r.2) fun r => ih r.1 (hA r.1) r.2
theorem few_map {A : Prog Q R α} {S : Finset β} (g : α → γ) (hA : Few f m A S) : Few f m (g <$> A) S := by
  induction A generalizing S with
  | ret a => exact hA
  | draw l k ih => exact fun b => ih b (hA b)
  | ask c k ih => exact fun r => ih r (hA r)
end Few

variable {E : SeedEngine.Setting} [E.Chosen] {K : E.Keying} {P : Setting} (T : Serves E K P) {B α : Type} {RB : B → Type}

/-- The gate over open calls. -/
abbrev open' : (c : (B ⊕ P.Look) ⊕ Top K P) → Gate E P →
    Prog ((B ⊕ P.Look) ⊕ Down K P) (Two (Two RB Look.Ans) Down.Ans) (Two (Two RB Look.Ans) Top.Ans c × Gate E P) :=
  gate T (R := Two (Two RB Look.Ans) Down.Ans) (fun c => .ask (.inl c) .ret) fun c => .ask (.inr c) .ret

theorem le {a b : Bool} (h : a → b) : a.toNat ≤ 1 * b.toNat := by cases a <;> cases b <;> simp_all

theorem gate_run (c : E.Call) (t : Gate E P) : open' (RB := RB) T (.inr (.run c)) t = .ask (.inr (.run c t.runs)) (fun a => .ret (a, t)) ∨
    ∃ i, c = .draw i ∧ open' (RB := RB) T (.inr (.run (.draw i))) t = pure (none, t) := by
  cases c
  case draw i =>
    by_cases h : (t.runs i).isSome
    · exact .inl (if_pos h)
    · exact .inr ⟨i, rfl, if_neg h⟩
  all_goals exact .inl rfl

/-- The gate hands each call on once, beside looks at results and the call that names the set-up. -/
theorem calls_gate (o : (B ⊕ P.Look) ⊕ Down K P → Bool) (o' : (B ⊕ P.Look) ⊕ Top K P → Bool)
    (res : ∀ m, o (.inl (.inr (.result m))) = false) (fix : ∀ n, o (.inr (.fix n)) = false) (low : ∀ c, o (.inl c) → o' (.inl c))
    (run : ∀ c r, o (.inr (.run c r)) → o' (.inr (.run c))) (stream : ∀ i m a x, o (.inr (.stream i m a x)) → o' (.inr (.stream i a x)))
    (c t) : (open' (RB := RB) T c t).Calls o (1 * (o' c).toNat) := by
  rcases c with (c | m | ⟨m, l, y⟩) | c | ⟨i, m⟩ | ⟨i, a, x⟩
  · exact calls_ask _ (le (low _))
  · exact calls_ask _ (le (low _))
  · simp only [open', gate]
    refine .ite ⟨by simp [res], fun a => ?_⟩ (calls_ask _ (le (low _)))
    rw [res]
    cases a
    exacts [trivial, Calls.ite trivial (calls_ask _ (le (low _)))]
  · rcases gate_run (RB := RB) T c t with e | ⟨i, rfl, e⟩ <;> rw [e]
    exacts [calls_ask _ (le (run _ _)), trivial]
  · refine ⟨by simp [res], fun a => ?_⟩
    cases a
    exacts [trivial, Calls.ite (calls_ask _ (by simp [fix])) trivial]
  · simp only [open', gate]
    split
    exacts [.ite (calls_ask _ (le (stream _ _ _ _))) trivial, trivial]

/-- The input of a start among the calls below the gate. -/
def taken : (c : (B ⊕ P.Look) ⊕ Down K P) → Two (Two RB Look.Ans) Down.Ans c → Option E.Name
  | .inr (.run c _), a => SeedEngine.Setting.Call.taken c a
  | _, _ => none
/-- The calls of the engine among them. -/
def mark (o : E.Call → Bool) : (B ⊕ P.Look) ⊕ Down K P → Bool
  | .inr (.run c _) => o c
  | _ => false

theorem gate_mark (o : E.Call → Bool) (c t) : (open' (RB := RB) T c t).Calls (mark o) (1 * (Top.mark o c).toNat) :=
  calls_gate T _ _ (fun _ => rfl) (fun _ => rfl) (fun _ h => by cases h) (fun _ _ => id) (fun _ _ _ _ h => by cases h) c t

theorem gate_takes (c t) : Takes taken (fun r => Top.taken c r.1) (open' (RB := RB) T c t) ∅ := by
  have q (c : (B ⊕ P.Look) ⊕ Top K P) (h : Top.mark (fun _ => true) c = false) :
      Takes taken (fun r => Top.taken c r.1) (open' (RB := RB) T c t) ∅ := by
    rw [← bind_pure (open' T c t)]
    refine Takes.quiet (o := mark fun _ => true) ?_ (by simpa [h] using gate_mark T (fun _ => true) c t) fun _ => empty_subset _
    rintro (_ | _ | _ | _) _ e <;> first | rfl | cases e
  rcases c with c | c | _ | _
  case inr.run =>
    rcases gate_run (RB := RB) T c t with e | ⟨i, rfl, e⟩ <;> rw [e]
    exacts [fun r => (empty_union _).subset, empty_subset _]
  all_goals exact q _ rfl

variable (F : P.Dg → K.Fn) (opens : B → Option (P.Id × P.H × P.Terms)) (S : P.Simulator B RB) (C : Finset E.Sets)

theorem names_mark (o : E.Call → Bool) (c s) :
    (onNames T F opens S C c s).Calls (Sum.elim (KCall.mark o) fun _ => false) (1 * (mark o c).toNat) := by
  rcases c with c | n | ⟨c, r⟩ | ⟨i, m, a, x⟩
  · exact (Calls.via (k := 0) (m := 0) (o := fun _ => false) (fun z => calls_ask (k := id) _ le_rfl) (Calls.none ..)).map
  · exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  · exact calls_ask _ (le id)
  · exact .ite (calls_ask _ le_rfl) trivial

/-- The input of a start among the calls of the engine and the draws. -/
def takenLeft : (c : KCall K ⊕ P.Draw) → Two (KCall.Ans K) (Draw.Ans P) c → Option E.Name
  | .inl c, a => KCall.taken c a
  | _, _ => none

theorem names_takes (c s) : Takes takenLeft (fun r => taken c r.1) (onNames T F opens S C c s) ∅ := by
  have q (c : (B ⊕ P.Look) ⊕ Down K P) (h : mark (fun _ => true) c = false) :
      Takes takenLeft (fun r => taken c r.1) (onNames T F opens S C c s) ∅ := by
    rw [← bind_pure (onNames T F opens S C c s)]
    refine Takes.quiet (o := Sum.elim (KCall.mark fun _ => true) fun _ => false) ?_
      (by simpa [h] using names_mark T F opens S C (fun _ => true) c s) fun _ => empty_subset _
    rintro ((_ | _ | _) | _) _ e <;> first | rfl | cases e
  rcases c with c | _ | _ | _
  case inr.run => exact fun r => (empty_union _).subset
  all_goals exact q _ rfl

theorem keeps_takes (c t) : Takes KCall.taken (fun r => takenLeft c r.1) (keeps (V := KCall.Ans K) (Draw.law P) c t) ∅ := by
  rcases c with c | z
  · exact fun r => (empty_union _).subset
  · simp only [keeps]; split
    exacts [empty_subset _, fun _ => empty_subset _]

variable {A : Joint K P B RB α}
theorem beneath_mark {o : E.Call → Bool} {n : ℕ} (h : A.Calls (Top.mark o) n) : (beneath T F opens S C A).Calls (KCall.mark o) n := by
  refine Calls.sample_bind fun s => calls_aside (Calls.map ?_)
  simpa using Calls.serve (names_mark T F opens S C o) (Calls.serve (gate_mark T o) h _) _
theorem beneath_few {n : ℕ} (h : Few Top.taken n A ∅) : Few KCall.taken n (beneath T F opens S C A) ∅ := fun _ =>
  few_map _ (few_serve keeps_takes (few_map _ (few_serve (names_takes T F opens S C) (few_serve (gate_takes T) h _) _)) _)

/-! ## Above the gate -/
variable (X : E.Profile)

theorem calls_fromRun {Q : Type} {R : Q → Type} {o : Q → Bool} {look : (c : P.Look) → Prog Q R c.Ans} {k : ℕ}
    (res : ∀ m, (look (.result m)).Calls o 0) (rd : ∀ m l y, (look (.read m l y)).Calls o k) (i m l) :
    (fromRun T F look i m l).Calls o (k * (decide (∃ a, K.keyOf l = .inr (.inl a))).toNat) := by
  unfold fromRun
  split <;> rename_i e
  · exact ((res _).mono (by simp)).map
  · dsimp only; split_ifs; exacts [((res _).mono (by simp)).map, trivial]
  · exact ((rd ..).mono (by simp [e])).map

theorem calls_sum {Q ι : Type} {R : Q → Type} (I : Finset ι) (o : ι → Q → Bool) (k : ι → ℕ) {p : Prog Q R α}
    (h : ∀ i ∈ I, p.Calls (o i) (k i)) : p.Calls (fun x => decide (∃ i ∈ I, o i x)) (∑ i ∈ I, k i) := by
  induction I using Finset.induction with
  | empty => simpa using Calls.none p 0
  | insert i I hi ih =>
    rw [sum_insert hi]
    exact ((h i (mem_insert_self ..)).or (ih fun j hj => h j (mem_insert_of_mem hj))).of_le fun x => by simp

/-- A read of a pair key in the engine. -/
def pairRead : E.Ask → Bool := Sum.elim (fun _ => false) fun y => decide (∃ a, y.2.2.key = .inr (.inl a))

theorem asks_pairs (reads : Keyed.StepReads) (c : E.Call) (s) :
    (asks X c s).Calls pairRead (Fintype.card (Sym2 E.H) * (Fintype.card E.H + 1) * c.reads.toNat) := by
  refine ((calls_sum univ _ _ fun a _ => reads E X c s (.inr (.inl a))).of_le ?_).mono ?_
  · rintro (_ | y) <;> simp [pairRead]
  · cases c.reads <;> simp [SeedEngine.Setting.perKey]

theorem calls_runs (o : (B ⊕ P.Look) → Bool) {k n : ℕ} (res : ∀ m, o (.inr (.result m)) = false)
    (rd : ∀ m l y, (o (.inr (.read m l y))).toNat ≤ k) (c : E.Call) (r s) {o' : E.Ask → Bool} (ho : k = 0 ∨ o' = pairRead)
    (h : (asks X c s).Calls o' n) :
    (onRuns (RB := RB) T X F (.inr (.run c r)) s).Calls (Sum.elim o fun _ => false) (k * n) := by
  have e : (∃ t, c = .fix t) ∨ onRuns (RB := RB) T X F (.inr (.run c r)) s = (asks X c s).via fun
    | .inl z => .ask (.inr z) .ret
    | .inr (j, p, u) => K.read p u <$> (r j).elim (pure (Classical.arbitrary _)) fun m =>
        fromRun T F (fun c => .ask (.inl (.inr c)) .ret) j m (.inl u) := by
    cases c <;> first | exact .inr rfl | exact .inl ⟨_, rfl⟩
  rcases e with ⟨t, rfl⟩ | e
  · trivial
  rw [e]
  refine Calls.via ?_ h
  rintro (z | ⟨j, p, u⟩)
  · exact calls_ask (k := id) _ (by simp)
  · refine Calls.map ?_
    cases r j
    · trivial
    · refine (calls_fromRun T F (R := Two (Two RB Look.Ans) (SeedEngine.Setting.Hash.Ans E)) (o := Sum.elim o fun _ => false)
        (look := fun c => .ask (.inl (.inr c)) .ret) (k := k)
        (fun _ => ⟨by simp [res], fun _ => trivial⟩) (fun _ _ _ => ⟨rd .., fun _ => trivial⟩) j _ (.inl u)).mono ?_
      rcases ho with rfl | rfl
      exacts [by simp, le_rfl]

theorem above_low (o : B → Bool) {n : ℕ} (h : A.Calls (fun | .inl (.inl c) => o c | _ => false) n) :
    (above T X F A).Calls (Sum.elim o fun _ => false) n := by
  refine calls_aside (Calls.map ?_)
  have a := Calls.serve (calls_gate (RB := RB) T (fun | .inl (.inl c) => o c | _ => false) _ (fun _ => rfl) (fun _ => rfl)
    (fun c => by rcases c with c | c <;> exact id) (fun _ _ h => by cases h) fun _ _ _ _ h => by cases h) h ⟨none, fun _ => none, fun _ => False⟩
  have b := Calls.serve (o' := Sum.elim (Sum.elim o fun _ => false) fun _ => false) (h := onRuns T X F) (k := 1) (fun c s => ?_) a
    (.first (Classical.arbitrary _))
  · simpa using b
  · rcases c with c | n | ⟨c, r⟩ | ⟨i, m, a, x⟩
    · exact calls_ask _ (by rcases c with c | c <;> simp)
    · trivial
    · exact (calls_runs T F X _ (k := 0) (fun _ => rfl) (fun _ _ _ => le_rfl) c r s (.inl rfl) (Calls.none _ 0)).mono (by simp)
    · exact ((calls_fromRun T F (k := 0) (fun _ => calls_ask (k := id) _ le_rfl) (fun _ _ _ => calls_ask (k := id) _ le_rfl) ..).mono
        (by simp)).map

theorem above_reads (reads : Keyed.StepReads) {m q : ℕ} (hm : A.Calls (Top.mark SeedEngine.Setting.Call.reads) m)
    (hq : A.Calls (fun | .inl (.inr (.read ..)) | .inr (.stream ..) => true | _ => false) q) :
    (above T X F A).Calls (fun | .inr (.read ..) => true | _ => false)
      (m * (Fintype.card (Sym2 E.H) * (Fintype.card E.H + 1)) + q) := by
  refine calls_aside (Calls.map ?_)
  have a := Calls.serve (gate_mark (RB := RB) T _) hm ⟨none, fun _ => none, fun _ => False⟩
  have b := Calls.serve (calls_gate (RB := RB) T (fun | .inl (.inr (.read ..)) | .inr (.stream ..) => true | _ => false) _
    (fun _ => rfl) (fun _ => rfl) (fun c => by rcases c with c | _ | _ <;> exact id) (fun _ _ h => by cases h) fun _ _ _ _ => id) hq
    ⟨none, fun _ => none, fun _ => False⟩
  have e := Calls.serve_sum (o' := Sum.elim (fun | .inr (.read ..) => true | _ => false) fun _ => false) (univ : Finset Bool)
    (fun i => if i then mark SeedEngine.Setting.Call.reads
      else fun | .inl (.inr (.read ..)) | .inr (.stream ..) => true | _ => false)
    (fun i => if i then Fintype.card (Sym2 E.H) * (Fintype.card E.H + 1) else 1) (h := onRuns (RB := RB) T X F) (fun c s => ?_)
    (m := fun i => if i then 1 * m else 1 * q) (fun i _ => by cases i; exacts [b, a]) (.first (Classical.arbitrary _))
  · exact e.mono (by simp [mul_comm])
  · rcases c with c | n | ⟨c, r⟩ | ⟨i, m, a, x⟩
    · exact calls_ask _ (by rcases c with c | _ | _ <;> simp [mark])
    · trivial
    · exact (calls_runs T F X _ (k := 1) (fun _ => rfl) (fun _ _ _ => le_rfl) c r s (.inr rfl) (asks_pairs X reads c s)).mono
        (by simp [mark])
    · exact ((calls_fromRun T F (k := 1) (fun _ => calls_ask (k := id) _ le_rfl) (fun _ _ _ => calls_ask (k := id) _ le_rfl) ..).mono
        (by simpa [mark] using one_le)).map
end Gated
open Gated

theorem aboveCalls (reads : Keyed.StepReads) : AboveCalls := fun _ _ _ _ T X F _ _ _ _ o _ _ _ hn hm hq =>
  ⟨above_low T F X o hn, above_reads T F X reads hm hq⟩

theorem keeps_beneath {E : SeedEngine.Setting} [E.Chosen] {K : E.Keying} {P : Setting} (T : Serves E K P) (F : P.Dg → K.Fn) {B α : Type} {RB : B → Type}
    (opens) (S : P.Simulator B RB) (C) {A : Joint K P B RB α} {N : SeedEngine.Setting.Counts} (hN : N.Under Top.mark Top.taken A) :
    N.Keeps (beneath T F opens S C A) :=
  ⟨beneath_mark _ _ _ _ _ hN.1, beneath_mark _ _ _ _ _ hN.2.1, beneath_mark _ _ _ _ _ hN.2.2.1, beneath_mark _ _ _ _ _ hN.2.2.2.1,
    beneath_few _ _ _ _ _ hN.2.2.2.2⟩

theorem beneathCalls : BeneathCalls := fun E _ K P T F B α RB opens S C A => by
  refine ⟨fun N => keeps_beneath T F opens S C, fun m q hm hq => ?_⟩
  have s : (beneath T F opens S C A).Calls (fun | .read .. => true | _ => false) q := by
    refine Calls.sample_bind fun s => calls_aside (Calls.map ?_)
    have b := Calls.serve (calls_gate (RB := RB) T (fun | .inr (.stream ..) => true | _ => false) _
      (fun _ => rfl) (fun _ => rfl) (fun c => by rcases c with c | _ | _ <;> exact id) (fun _ _ h => by cases h) fun _ _ _ _ => id) hq
      ⟨none, fun _ => none, fun _ => False⟩
    have e := Calls.serve (o' := Sum.elim (fun | .read .. => true | _ => false) fun _ => false) (h := onNames T F opens S C) (k := 1)
      (fun c s => ?_) b ((s, ⟨fun _ => none, fun _ => none, fun _ => False, fun _ => none⟩), Classical.arbitrary _)
    · simpa using e
    · rcases c with c | n | ⟨c, r⟩ | ⟨i, m, a, x⟩
      · exact ((Calls.via (k := 0) (m := 0) (o := fun _ => false) (fun _ => calls_ask (k := id) _ le_rfl) (Calls.none ..)).mono
          (by simp)).map
      · exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
      · exact calls_ask _ le_rfl
      · exact .ite (calls_ask _ le_rfl) trivial
  exact ((beneath_mark T F opens S C hm).or s).of_le fun c => by cases c <;> simp [KCall.reads, KCall.mark]

theorem above_hash {E : SeedEngine.Setting} [E.Chosen] {K : E.Keying} {P : Setting} (T : Serves E K P) (X : E.Profile)
    (F : P.Dg → K.Fn) {W : P.Wiring} {α : Type} {A : Joint K P (Wire W) Wire.Ans α} {q : ℕ}
    (hq : A.Calls (Sum.elim Wire.isHash fun _ => false) q) : (above T X F A).Calls Wire.isHash q :=
  (above_low T F X (fun c => Wire.isHash (.inl c)) (hq.of_le (by rintro ((_ | _) | _) h <;> exact h))).of_le
    (by rintro (_ | _) h <;> exact h)

theorem whole_of (step : OnStep) (kem : FromKem) : Whole := by
  intro E _ K P okP T X F C M k link apart δ pre W A N m q hc hq
  have a := kem P okP W _ q (above_hash T X F hq)
  have := (abs_le.1 (step E K P T X F C M k link apart δ pre _ _ Wire.opens (wiredSimulator W) A N m hc)).2
  rw [wiredIdeal] at a
  linarith

end SeedEngine.Setup.Proof

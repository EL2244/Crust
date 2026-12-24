import SeedEngine.Specified.Proof.JoinCode
/-! The counts above and beneath the code between the levels. -/
noncomputable section
namespace SeedEngine.Specified.Proof
open Finset Function Classical Common Streaming
open SeedEngine.Setting (Has asks Few Counts)
open Setup.Setting (Serves Gate Look Draw fromRun front)
open Setup.Proof (calls_ask calls_aside)
open Setup.Proof.Gated (Takes Takes.quiet few_serve few_map le calls_fromRun calls_sum)
open Keyed.Proof (calls_via_one)
open Common.Prog (Calls)
namespace Join

variable {E : Setting} [E.Chosen] {Y : Hashing E} {S : Streaming Y} {P : Setup.Setting} (T : Serves E S.short P) {B α : Type} {RB : B → Type}

/-- The code hands each call on once, beside looks at results and the call that names the set-up. -/
theorem calls_gate (o : (B ⊕ P.Look) ⊕ Down S P → Bool) (o' : (B ⊕ P.Look) ⊕ Top S P → Bool)
    (res : ∀ m, o (.inl (.inr (.result m))) = false) (fix : ∀ n, o (.inr (.fix n)) = false) (low : ∀ c, o (.inl c) → o' (.inl c))
    (top : ∀ t c d f, Passes t c d f → o (.inr d) → o' (.inr c)) (c t) : (gate (RB := RB) T c t).Calls o (1 * (o' c).toNat) := by
  have other {c : Top S P} (hc : ∀ i m, c ≠ .admit i m) : (gate (RB := RB) T (.inr c) t).Calls o (1 * (o' (.inr c)).toNat) := by
    rcases gate_top (RB := RB) T hc t with ⟨a, e⟩ | ⟨d, f, p, e⟩ <;> rw [e]
    exacts [trivial, calls_ask _ (le (top t c d f p))]
  rcases c with (c | m | ⟨m, l, y⟩) | c | ⟨i, z⟩ | ⟨i, m⟩ | ⟨i, a, x⟩ | z | ⟨i, n, u⟩
  · exact calls_ask _ (le (low _))
  · exact calls_ask _ (le (low _))
  · simp only [gate, Setup.Setting.gate]
    refine .ite ⟨by simp [res], fun a => ?_⟩ (calls_ask _ (le (low _)))
    rw [res]
    cases a
    exacts [trivial, Calls.ite trivial (calls_ask _ (le (low _)))]
  · exact other nofun
  · exact other nofun
  · refine ⟨by simp [res], fun a => ?_⟩
    cases a
    exacts [trivial, Calls.ite (calls_ask _ (by simp [fix])) trivial]
  all_goals exact other nofun

/-- A class of calls of the engine, among the calls below the code. -/
def mark (o : S.Act → Bool) : (B ⊕ P.Look) ⊕ Down S P → Bool
  | .inr (.run c _) => o (.run c)
  | .inr (.draw i z) => o (.draw i z)
  | .inr (.stream _ _ a x) => o (.read a x)
  | .inr (.hash z) => o (.hash z)
  | .inr (.clock i n u _) => o (.clock i n u)
  | _ => false
/-- The input of a start among them. -/
def taken : (c : (B ⊕ P.Look) ⊕ Down S P) → Two (Two RB Look.Ans) Down.Ans c → Option E.Name
  | .inr (.run c _), a => Setting.Call.taken c a
  | _, _ => none

theorem gate_mark (o : S.Act → Bool) (ho : ∀ i z z', o (.draw i z) = o (.draw i z')) (c t) :
    (gate (RB := RB) T c t).Calls (mark o) (1 * (Top.mark o c).toNat) :=
  calls_gate T _ _ (fun _ => rfl) (fun _ => rfl) (fun _ h => by cases h) (fun _ _ _ _ p h => by
    cases p
    exacts [h, (ho ..).trans h, h, h, h]) c t

theorem gated_mark {o : S.Act → Bool} (ho : ∀ i z z', o (.draw i z) = o (.draw i z')) {A : Joint S P B RB α} {n : ℕ}
    (h : A.Calls (Top.mark o) n) : (gated T A).Calls (mark o) n :=
  (Nat.one_mul n ▸ Calls.serve (gate_mark T o ho) h _).map

/-- The calls of the engine that the environment makes itself. -/
def isRun : S.Act → Bool
  | .run _ => true
  | _ => false

theorem gate_takes (c t) : Takes taken (fun r => Top.taken c r.1) (gate (RB := RB) T c t) ∅ := by
  have q (c : (B ⊕ P.Look) ⊕ Top S P) (h : Top.mark isRun c = false) :
      Takes taken (fun r => Top.taken c r.1) (gate (RB := RB) T c t) ∅ := by
    rw [← bind_pure (gate T c t)]
    refine Takes.quiet (o := mark isRun) ?_ (by simpa [h] using gate_mark T isRun (fun _ _ _ => rfl) c t) fun _ => empty_subset _
    rintro (_ | _ | _ | _ | _ | _ | _) _ e <;> first | rfl | cases e
  rcases c with c | c | _ | _ | _ | _ | _
  case inr.run => exact fun r => (empty_union _).subset
  all_goals exact q _ rfl

variable (F : P.Dg → S.short.Fn) (opens : B → Option (P.Id × P.H × P.Terms)) (Z : P.Simulator B RB) {A : Joint S P B RB α}

theorem beneath_mark {o : S.Act → Bool} (ho : ∀ i z z', o (.draw i z) = o (.draw i z')) (fix : ∀ k, o (.fix k) = false) {n : ℕ}
    (h : A.Calls (Top.mark o) n) : (beneath T F opens Z A).Calls o n := by
  refine Calls.sample_bind fun s => calls_aside (Calls.map ?_)
  refine Nat.one_mul n ▸ Calls.serve (k := 1) (fun c s => ?_) (gated_mark T ho h) _
  rcases c with c | n | ⟨c, r⟩ | ⟨i, z⟩ | ⟨i, m, a, x⟩ | z | ⟨i, k, u, r⟩
  · exact (Setup.Proof.Sets.calls_draws _ _ _).map
  · exact ⟨Nat.zero_le _, fun _ => ⟨by simp [fix], fun _ => trivial⟩⟩
  all_goals exact calls_ask _ (le id)

/-- The input of a start among the calls of the engine and the draws. -/
def takenLeft : (c : S.Act ⊕ P.Draw) → Two Act.Ans (Draw.Ans P) c → Option E.Name
  | .inl c, a => Act.taken c a
  | _, _ => none

omit [E.Chosen] in
theorem keeps_takes (c t) : Takes Act.taken (fun r => takenLeft c r.1) (keeps (V := Act.Ans (S := S)) (Draw.law P) c t) ∅ := by
  rcases c with c | z
  · exact fun r => (empty_union _).subset
  · simp only [keeps]; split
    exacts [empty_subset _, fun _ => empty_subset _]

theorem beneath_few {n : ℕ} (h : Few Top.taken n A ∅) : Few Act.taken n (beneath T F opens Z A) ∅ := fun _ => by
  refine few_map _ (few_serve keeps_takes (few_map _ (few_serve (f := taken) (fun c s => ?_) (few_map _ (few_serve (gate_takes T) h _)) _)) _)
  rcases c with c | n | ⟨c, r⟩ | ⟨i, z⟩ | ⟨i, m, a, x⟩ | z | ⟨i, k, u, r⟩
  · exact Takes.quiet (o := Sum.elim (fun _ => true) fun _ => false) (by rintro (_ | _) _ e <;> first | rfl | cases e)
      (Setup.Proof.Sets.calls_draws _ _ _) fun _ => empty_subset _
  · exact fun _ _ => by simp [Takes, takenLeft, Act.taken]
  all_goals exact fun r => (empty_union _).subset

theorem keeps_beneath {N : Counts} {p m : ℕ} (h : Counted A N p m) : Keeps (beneath T F opens Z A) N p m :=
  have b (o : E.Call → Bool) {n} (h : A.Calls (Top.mark (Act.mark o)) n) := beneath_mark T F opens Z (fun _ _ _ => rfl) (fun _ => rfl) h
  ⟨⟨b _ h.1.1, b _ h.1.2.1, b _ h.1.2.2.1, b _ h.1.2.2.2.1, beneath_few T F opens Z h.1.2.2.2.2⟩,
    beneath_mark T F opens Z (fun _ _ _ => rfl) (fun _ => rfl) h.2.1, beneath_mark T F opens Z (fun _ _ _ => rfl) (fun _ => rfl) h.2.2⟩

/-! ## Above the code -/
variable (X : E.Profile) (I : Intake E)

/-- A call of the honest parties costs what its calls of the hash and its requests cost. -/
theorem calls_parties {Q : Type} {R : Q → Type} {o : Q → Bool} {hash : (z : Y.Raw) → Prog Q R (Y.Ans z)}
    {stored : E.H → P.Id → (l : S.short.Label) → Prog Q R (S.short.Ans l)} {o' : Query S → Bool} {k n : ℕ}
    (hh : ∀ z, (hash z).Calls o (k * (o' (.inl z)).toNat)) (hs : ∀ j m l, (stored j m l).Calls o (k * (o' (.inr (j, l))).toNat))
    {c : Down S P} {s} (h : (code X I c s).Calls o' n) : (parties X I hash stored c s).Calls o (k * n) := by
  rw [parties_eq]
  refine Calls.via ?_ h
  rintro (z | ⟨j, l⟩)
  · exact hh z
  · show ((whose c j).elim _ _ : Prog Q R _).Calls _ _
    cases whose c j
    exacts [trivial, hs ..]

theorem above_low (o : B → Bool) {n : ℕ} (h : A.Calls (fun | .inl (.inl c) => o c | _ => false) n) :
    (above T X I F A).Calls (Sum.elim o fun _ => false) n := by
  refine calls_aside (Calls.map ?_)
  have a := (Calls.serve (calls_gate (RB := RB) T (fun | .inl (.inl c) => o c | _ => false) _ (fun _ => rfl) (fun _ => rfl)
    (fun c => by rcases c with c | c <;> exact id) fun _ _ _ _ _ h => by cases h) h ⟨none, fun _ => none, fun _ => False⟩).map (f := Prod.fst)
  rw [Nat.one_mul] at a
  refine Nat.one_mul n ▸ Calls.serve (k := 1) (fun c s => ?_) a _
  rcases c with c | c
  · exact calls_ask _ (by rcases c with c | c <;> simp)
  · refine Calls.mono (calls_parties X I (k := 0) (o' := fun _ => false) (fun z => ?_) (fun j m l => ?_) (Calls.none _ 0)) (Nat.zero_le _)
    · exact calls_ask (k := id) _ le_rfl
    exact (calls_fromRun T F (k := 0) (fun _ => calls_ask (k := id) _ le_rfl) (fun _ _ _ => calls_ask (k := id) _ le_rfl) ..).mono (by simp)

/-- A step that takes a string asks under one key as a step in query form does. -/
theorem taking_reads (c : E.Call) (s) (a : E.KeyName) : (taking X I c s).Calls (Sum.elim (fun _ => false) fun y => y.2.2.key = a)
    (if c.reads then Setting.perKey a else 0) :=
  taking_ind X I (J := fun _ => True) (M := fun c p => p.Calls _ (if c.reads then Setting.perKey a else 0))
    (fun _ _ _ _ _ _ => Keyed.Proof.Ends.triv _) trivial (Keyed.Proof.stepReads E X c s a)
    fun _ _ _ _ _ s' _ _ => Keyed.Proof.stepReads E X _ s' a

/-- The requests of a call under one key. -/
theorem code_key (c : Down S P) (s) (a : E.KeyName) : (code X I c s).Calls (Sum.elim (fun _ => false) fun y => S.short.keyOf y.2 = a)
    (Setting.perKey a * (mark (B := B) Act.reads (.inr c)).toNat) := by
  refine code_asks X I (o' := fun y => y.2.2.key = a) (fun _ _ _ => id) (fun c' r e _ => (taking_reads X I c' s a).mono ?_)
    (fun i m b x e => ?_) fun i k u r t e _ _ => ?_
  · subst e
    simp only [mark, Act.reads]
    cases c'.reads <;> simp
  all_goals
    subst e
    exact Setup.Proof.one_le.trans (by rcases a with _ | _ | _ <;> simp [mark, Act.reads, Setting.perKey])

theorem above_reads {m q : ℕ} (hm : A.Calls (Top.mark Act.reads) m) (hq : A.Calls (fun | .inl (.inr (.read ..)) => true | _ => false) q) :
    (above T X I F A).Calls (fun | .inr (.read ..) => true | _ => false)
      (m * (Fintype.card (Sym2 E.H) * (Fintype.card E.H + 1)) + q) := by
  refine calls_aside (Calls.map ?_)
  have a := gated_mark T (fun _ _ _ => rfl) hm
  have b := (Calls.serve (calls_gate (RB := RB) T (fun | .inl (.inr (.read ..)) => true | _ => false) _ (fun _ => rfl) (fun _ => rfl)
    (fun c => by rcases c with c | _ | _ <;> exact id) fun _ _ _ _ _ h => by cases h) hq ⟨none, fun _ => none, fun _ => False⟩).map
    (f := Prod.fst)
  rw [Nat.one_mul] at b
  refine (Keyed.Proof.calls_serve_two (I := fun _ => True) (k := Fintype.card (Sym2 E.H) * (Fintype.card E.H + 1)) (fun c s _ => ?_)
    (fun _ _ _ => Keyed.Proof.Ends.triv _) b a trivial).mono (by simp [mul_comm, add_comm])
  rcases c with c | c
  · exact calls_ask _ (by rcases c with c | _ | _ <;> simp [mark])
  · have e := (calls_sum univ _ _ fun a _ => code_key (B := B) X I c s (.inr (.inl a))).of_le
      (o₁ := Sum.elim (fun _ => false) fun y => decide (∃ a, S.short.keyOf y.2 = .inr (.inl a))) (by rintro (_ | y) <;> simp)
    refine Calls.mono (calls_parties X I (k := 1) (fun z => ?_) (fun j m l => ?_) e) ?_
    · exact calls_ask (k := id) _ le_rfl
    swap
    · simp [Setting.perKey, mul_assoc]
    exact calls_fromRun T F (k := 1) (fun _ => calls_ask (k := id) _ le_rfl) (fun _ _ _ => calls_ask (k := id) _ le_rfl) ..
end Join

theorem aboveCalls : AboveCalls := fun _ _ _ _ _ T X I F _ _ _ _ o _ _ _ hn hm hq =>
  ⟨Join.above_low T F X I o hn, Join.above_reads T F X I hm hq⟩

end SeedEngine.Specified.Proof

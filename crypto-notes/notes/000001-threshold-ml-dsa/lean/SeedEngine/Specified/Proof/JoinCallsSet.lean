import SeedEngine.Specified.Proof.JoinCalls
import SeedEngine.Keyed.Proof.Counter
/-! The calls of the solvers for hidden seeds and hidden keys for covers. -/
noncomputable section
namespace SeedEngine.Specified.Proof
open Finset Function Classical Common Streaming
open SeedEngine.Setting (Has asks Counts hiddenKeys perKey)
open Setup.Setting (Serves Gate Look Draw fromRun front hiddenSets)
open Setup.Proof (calls_ask calls_aside)
open Setup.Proof.Gated (le calls_fromRun calls_sum)
open Setup.Proof.Sets (calls_draws)
open Keyed.Proof (Inv calls_via_one Ends.map Ends.map')
open Common.Prog (Calls)
open Join
namespace JoinSets

section Tools
variable {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} {o : Q → Bool} {o' : Q' → Bool}

theorem calls_via_two {o₁ o₂ : Q → Bool} {k₁ k₂ m₁ m₂ : ℕ} {g : (x : Q) → Prog Q' R' (R x)}
    (hg : ∀ x, (g x).Calls o' (k₁ * (o₁ x).toNat + k₂ * (o₂ x).toNat)) {p : Prog Q R α} (h₁ : p.Calls o₁ m₁) (h₂ : p.Calls o₂ m₂) :
    (p.via g).Calls o' (k₁ * m₁ + k₂ * m₂) := by
  have := Calls.serve_sum (o' := o') (univ : Finset Bool) (fun b => if b then o₁ else o₂) (fun b => if b then k₁ else k₂)
    (h := fun x (s : Unit) => (·, s) <$> g x) (fun x _ => by simpa using (hg x).map) (p := p) (m := fun b => if b then m₁ else m₂)
    (fun b _ => by cases b <;> simpa) ()
  rw [serve_still] at this
  simpa using this.of_map

theorem calls_every_sum (n : ℕ) {β : Fin n → Type} {f : (i : Fin n) → Prog Q R (β i)} {a : Fin n → ℕ} (hf : ∀ i, (f i).Calls o (a i)) :
    (Keyed.every n f).Calls o (∑ i, a i) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    exact (hf 0).bind fun _ => Calls.bind (b := 0) (ih fun i => hf i.succ) fun _ => trivial
end Tools

variable {E : Setting} [E.Chosen] {Y : Hashing E} {S : Streaming Y} {P : Setup.Setting} {B α : Type} {RB : B → Type}

/-! ## Calls of the hash in one call of the honest parties -/

omit [E.Chosen] in
theorem pages_calls (r : Reach Y.No) (κ) : (Y.pages r κ).Calls (fun _ => true) (∑ k, r.count k) :=
  calls_every_sum _ fun k => Calls.mono (Calls.each (a := 1) fun _ => by exact Calls.call_one _) (Nat.mul_one (r.count k)).le
omit [E.Chosen] in
theorem expand_calls {b : ℕ} (hb : ∑ k, Y.first.count k ≤ b) (z : E.Hash) : (Y.expand z).Calls (fun _ => true) (1 + b) := by
  have one {β γ : Type} {p : Y.Code β} (h : p.Calls (fun _ => true) 1) (f : β → γ) : (f <$> p).Calls (fun _ => true) (1 + b) :=
    (h.mono le_self_add).map
  rcases z with _ | _ | ⟨_, _ | _, _⟩ | _
  · exact (Calls.call_one _).mono le_self_add
  · exact one (Calls.call_one _) _
  · exact (Calls.call_one _).bind fun _ => ((pages_calls ..).mono hb).map
  · exact one (Calls.call_one _) _
  · exact (Calls.call_one _).mono le_self_add
omit [E.Chosen] in
theorem hashing_left {β : Type} {p : Y.Code β} {n : ℕ} (h : p.Calls (fun _ => true) n) : (p.via (hashing S)).Calls Sum.isLeft n :=
  calls_via_one (fun _ => Calls.call _) h
omit [E.Chosen] in
theorem stream_use (j : E.H) (u) : (stream S (hashing S) (asking S) j (.inl u)).Calls Sum.isLeft (∑ k, (S.reach (.inl u)).count k) :=
  Calls.bind_le (a := 0) (.call_zero rfl _) (fun _ => hashing_left (pages_calls ..).map) (zero_add _).le
omit [E.Chosen] in
theorem stream_other (j : E.H) (a x) :
    (stream S (hashing S) (asking S) j (.inr (a, x))).Calls Sum.isLeft (∑ k, (S.reach (.inr x)).count k) :=
  Calls.bind_le (a := 0) (.call_zero rfl _) (fun _ => hashing_left (pages_calls ..).map) (zero_add _).le

variable (X : E.Profile) (I : Intake E)

/-- The calls of the hash by the environment, and the steps that may call it. -/
def isHash : E.Call → Bool
  | .hash _ => true
  | _ => false
@[inherit_doc isHash] def isStep : E.Call → Bool
  | .start .. | .join .. | .reply .. => true
  | _ => false

theorem step_hashes (hX : X.Shaped) {b : ℕ} (hb : ∑ k, Y.first.count k ≤ b) (hl : ∀ l, ∑ k, (S.reach l).count k ≤ b) {s} (hs : Inv X s)
    (c : E.Call) : (step X I S (hashing S) (asking S) c s).Calls Sum.isLeft
      ((1 + b) * ((isHash c).toNat + (2 + (Fintype.card E.H + 1) * parts E.deep) * (isStep c).toNat) +
        b * (Fintype.card E.Sets * c.reads.toNat)) := by
  have one (c : E.Call) {s} (hs : Inv X s) : (asks X c s).Calls Sum.isLeft
      ((isHash c).toNat + (2 + (Fintype.card E.H + 1) * parts E.deep) * (isStep c).toNat) := by
    have := Keyed.Proof.asks_hashes hX hs c
    cases c <;> exact this
  have h₁ := taking_ind X I (J := Inv X) (M := fun c p => p.Calls Sum.isLeft
      ((isHash c).toNat + (2 + (Fintype.card E.H + 1) * parts E.deep) * (isStep c).toNat))
    (fun _ _ _ _ _ h => Keyed.Proof.inv_asks h _) hs (one c hs) fun i n _ e y _ _ h => one (.reply i n e y) h
  have h₂ := ((calls_sum univ _ _ fun U _ => taking_reads X I c s (.inl U)).of_le
    (o₁ := Sum.elim (fun _ => false) fun y => decide (∃ U, y.2.2.key = .inl U)) (by rintro (_ | y) <;> simp)).mono
    (b := Fintype.card E.Sets * c.reads.toNat) (by cases c.reads <;> simp [perKey])
  refine calls_via_two ?_ h₁ h₂
  rintro (z | ⟨j, p, u⟩)
  · exact (hashing_left (expand_calls hb z)).mono (by simp)
  · refine ((stream_use j u).mono ?_).map
    by_cases k : (S.reach (.inl u)).keys = 0
    · exact (sum_eq_zero fun i _ => absurd i.2 (by omega)).trans_le (Nat.zero_le _)
    · obtain ⟨n, U, rfl⟩ := S.seeds u k
      rw [Sum.elim_inr, decide_eq_true ⟨U, rfl⟩]
      simpa using hl _

theorem inv_code {c : Down S P} {s} (hs : Inv X s) : Common.Leaves (fun r => Inv X r.2) (code X I c s) :=
  code_keeps X I hs (hs.dressed s.hid fun _ => rfl) (fun c _ _ h => Keyed.Proof.inv_asks h c) fun i z a _ hi k =>
    ⟨fun j e => by
      by_cases d : j = i
      · exact ⟨d ▸ hi, k⟩
      · exact hs.salt j (by simpa [withSalt, d] using e), hs.runs, hs.joined⟩

/-- The classes of calls that cost calls of the hash. -/
def classes : Fin 5 → S.Act → Bool :=
  ![Act.mark isHash, Act.mark isStep, Act.reads, Act.mark fun | .draw _ => true | _ => false, Act.hashes]
variable (E) in
/-- What a call of each class costs. -/
def weights (b : ℕ) : Fin 5 → ℕ := ![1 + b, (1 + b) * (2 + (Fintype.card E.H + 1) * parts E.deep), b * Fintype.card E.Sets, 1, 1]

theorem code_hashes (hX : X.Shaped) {b : ℕ} (hb : ∑ k, Y.first.count k ≤ b) (hl : ∀ l, ∑ k, (S.reach l).count k ≤ b) {s} (hs : Inv X s)
    (c : Down S P) : (code X I c s).Calls Sum.isLeft (∑ i, weights E b i * (mark (B := B) (classes i) (.inr c)).toNat) := by
  rcases c with _ | ⟨c, r⟩ | ⟨i, z⟩ | ⟨i, m, a, x⟩ | z | ⟨i, k, u, r⟩
  · trivial
  · by_cases hc : Void c
    · obtain ⟨a, e⟩ := code_void X I (S := S) hc r s
      rw [e]; trivial
    · rw [code_run X I hc]
      refine (step_hashes X I hX hb hl hs c).mono ?_
      simp only [Fin.sum_univ_five, weights, classes, mark, Act.mark, Act.reads, Matrix.cons_val]
      exact le_self_add.trans' (le_self_add.trans' (le_of_eq (by ring)))
  · simp only [code, salted]
    split_ifs
    · exact fun _ => ⟨by simp [Fin.sum_univ_five, weights, classes, mark, Act.mark, Act.hashes], fun _ => trivial⟩
    · trivial
  · have : Nonempty E.Sets := ⟨E.plus⟩
    refine ((stream_other i a x).mono ((hl _).trans ?_)).map
    simpa [Fin.sum_univ_five, weights, classes, mark, Act.mark, Act.reads, Act.hashes] using
      Nat.le_mul_of_pos_right b (Fintype.card_pos (α := E.Sets))
  · exact ⟨by simp [Fin.sum_univ_five, weights, classes, mark, Act.hashes], fun _ => trivial⟩
  · have : Nonempty E.Sets := ⟨E.plus⟩
    refine (clocked_calls ((stream_use i u).mono ((hl _).trans ?_))).map
    simpa [Fin.sum_univ_five, weights, classes, mark, Act.mark, Act.reads, Act.hashes] using
      Nat.le_mul_of_pos_right b (Fintype.card_pos (α := E.Sets))

/-! ## The whole run -/
variable (T : Serves E S.short P) (F : P.Dg → S.short.Fn) (opens : B → Option (P.Id × P.H × P.Terms)) (Z : P.Simulator B RB)
  (C : Finset E.Sets)

variable (S P) in
/-- Programs that call the hash, ask for answers by name and label, and draw values of the ideal step. -/
abbrev Open := Prog ((Y.Raw ⊕ P.Dg × S.short.Label) ⊕ P.Draw) (Two (Two Y.Ans fun z : P.Dg × S.short.Label => S.short.Ans z.2) (Draw.Ans P))

/-- A request under a hidden key of a set is a call. Other requests go to the ideal step. -/
def request (s : P.Func) (j : E.H) (m : P.Id) (l : S.short.Label) : Open S P (S.short.Ans l) :=
  if S.short.keyOf l ∈ hiddenSets C then .ask (.inl (.inr ((s.name m).getD (Classical.arbitrary _), l))) .ret
  else fromRun T F (fun c => (Prod.fst <$> Setup.Setting.step (.inl (.look c)) s).via fun w => .ask (.inr w) .ret) j m l

/-- The ideal world of the set-up and the honest parties. -/
def both : (c : (B ⊕ P.Look) ⊕ Down S P) → (Z.σ × P.Func) × E.Real →
    Open S P (Two (Two RB Look.Ans) Down.Ans c × (Z.σ × P.Func) × E.Real)
  | .inl c, s => (fun r => (r.1.1, (r.1.2, r.2), s.2)) <$>
      ((front opens Z c s.1.1).serve Setup.Setting.step s.1.2).via fun w => .ask (.inr w) .ret
  | .inr c, s => (fun r => (r.1, s.1, r.2)) <$> parties X I (fun z => .ask (.inl (.inl z)) .ret) (request T F C s.1.2) c s.2

theorem revealed_eq (A : Joint S P B RB α) : revealed T X I F opens Z C A = sample Z.first >>= fun z =>
    aside (Draw.law P) (Prod.fst <$> (gated T A).serve (both X I T F opens Z C) ((z, blank P), .first (Classical.arbitrary _))) := rfl

/-- A request is at most one call, for its own label. -/
theorem calls_request (o : Y.Raw ⊕ P.Dg × S.short.Label → Bool) (s i m l) {b : Bool}
    (h : o (.inr ((s.name m).getD (Classical.arbitrary _), l)) → b) :
    (request T F C s i m l).Calls (Sum.elim o fun _ => false) (1 * b.toNat) :=
  .ite (calls_ask (k := id) _ (le h))
    ((calls_fromRun T F (k := 0) (fun _ => calls_draws o _ 0) (fun _ _ _ => calls_draws o _ 0) ..).mono (by simp))

theorem calls_both {o : Y.Raw ⊕ P.Dg × S.short.Label → Bool} {o' : Query S → Bool} (h₁ : ∀ z, o (.inl z) → o' (.inl z))
    (h₂ : ∀ j n l, o (.inr (n, l)) → o' (.inr (j, l))) (c : Down S P) (s) {n : ℕ} (h : (code X I c s.2).Calls o' n) :
    (both X I T F opens Z C (.inr c) s).Calls (Sum.elim o fun _ => false) n := by
  refine Calls.map (Nat.one_mul n ▸ calls_parties X I (k := 1) (fun z => ?_) (fun j m l => ?_) h)
  exacts [calls_ask (k := id) _ (le (h₁ z)), calls_request T F C o _ _ _ _ (h₂ j _ l)]

variable {A : Joint S P B RB α}
theorem revealed_reads {a : E.KeyName} (ha : a ∈ hiddenSets C) {m : ℕ} (hm : A.Calls (Top.mark Act.reads) m) :
    (revealed T X I F opens Z C A).Calls (Sum.elim (fun _ => false) fun z => S.short.keyOf z.2 = a) m := by
  have one : perKey a = 1 := by
    rcases a with U | b | U
    · rfl
    · obtain ⟨x, y⟩ := mem_sdiff.1 ha
      exact (y (mem_filter.2 ⟨by simpa [hiddenKeys] using x, b, rfl⟩)).elim
    · rfl
  rw [revealed_eq]
  refine Calls.sample_bind fun s => calls_aside (Calls.map ?_)
  refine Nat.one_mul m ▸ Calls.serve (k := 1) (fun c s => ?_) (gated_mark T (fun _ _ _ => rfl) hm) _
  rcases c with c | c
  · exact (calls_draws _ _ _).map
  · exact one ▸ calls_both X I T F opens Z C (fun _ => id) (fun _ _ _ => id) c s (code_key X I c s.2 a)

theorem revealed_hashes (hX : X.Shaped) {b : ℕ} (hb : ∑ k, Y.first.count k ≤ b) (hl : ∀ l, ∑ k, (S.reach l).count k ≤ b) {N : Counts}
    {p m : ℕ} (h : Counted A N p m) :
    (revealed T X I F opens Z C A).Calls Sum.isLeft ((1 + b) * N.calls E + b * Fintype.card E.Sets * m + N.salts + p) := by
  rw [revealed_eq]
  refine Calls.sample_bind fun s => calls_aside (Calls.map ?_)
  refine (Keyed.Proof.calls_serve_inv univ (fun i => mark (classes i)) (weights E b) (I := fun s => Inv X s.2) (fun c s hs => ?_)
    (fun c s hs => ?_) (m := ![N.hashes, N.steps, m, N.salts, p]) (fun i _ => ?_) (Inv.first _)).mono (le_of_eq ?_)
  · rcases c with c | c
    · exact (calls_draws _ _ _).map
    · exact calls_both X I T F opens Z C (fun _ => id) (fun _ _ _ => id) c s (code_hashes X I hX hb hl hs c)
  · rcases c with c | c
    · exact Ends.map _ fun _ => hs
    · refine Ends.map' (P := fun r => Inv X r.2) ?_ fun _ => id
      rw [parties_eq]
      exact Keyed.Proof.Ends.via (inv_code X I hs) _
  · have k (o : E.Call → Bool) {o' n} (e : ∀ c, o c = o' c) (h : A.Calls (Top.mark (Act.mark o')) n) :
        (gated T A).Calls (mark (Act.mark o)) n := gated_mark T (fun _ _ _ => rfl) (funext e ▸ h)
    fin_cases i
    · exact k _ (fun c => by cases c <;> rfl) h.1.1
    · exact k _ (fun c => by cases c <;> rfl) h.1.2.1
    · exact gated_mark T (fun _ _ _ => rfl) h.2.2
    · exact k _ (fun c => by cases c <;> rfl) h.1.2.2.1
    · exact gated_mark T (fun _ _ _ => rfl) h.2.1
  · simp only [Fin.sum_univ_five, weights, Matrix.cons_val, Counts.calls]
    ring
end JoinSets
open JoinSets

theorem setCalls : SetCalls := fun E _ Y S P T X I F B RB opens Z C a ha A N p m h => by
  have kc := Keyed.Proof.keyCalls _ _ _ _ _ _ (fun k (z : P.Dg × S.short.Label) => F z.1 k z.2) (fun z => S.short.keyOf z.2) ∅
    (hiddenSets C) a (revealed T X I F opens Z C A)
  exact ⟨(kc 0).1.of_le fun x => by cases x <;> simp,
    (kc _).2.1 ((revealed_reads X I T F opens Z C ha h.2.2).of_le fun x => by cases x <;> simp),
    fun hX b hb hl => (kc _).2.2 (revealed_hashes X I T F opens Z C hX hb hl h)⟩

theorem formCalls : FormCalls := by
  intro E _ Y S P T X I L B RB opens Z C a A h m D hh hm
  have p₁ := (Keyed.Proof.partCalls _ _ _ _ L.π D L.parts h).2.1 hh
  have p₂ := (Keyed.Proof.partCalls _ _ _ _ L.π D L.parts m).1 L.count hm
  have k (n c) := Keyed.Proof.longCalls _ _ _ _ L.Y₀ L.gen L.long (D.via L.π.asking) n c
  have c (n) := Keyed.Proof.inCounterMode _ _ _ _ _ _ Y.oracle L.enc L.long L.counter L.Y₀ L.gen L.blocks L.len L.cipher _ (k n 0).2.1
    (k n 0).2.2.1
  exact ⟨⟨(k 0 _).1 _ p₁, (k 0 _).1 _ p₂⟩, fun n => ⟨(c n).2.2 h ((k n h).2.2.2.1 p₁), (c n).2.1⟩⟩

end SeedEngine.Specified.Proof

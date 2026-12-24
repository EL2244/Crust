import MoulinCores.Proof.Wire.Plan
import MoulinCores.Proof.Many
import Common.Tools.OracleTable
import Common.Tools.Coupled

/-! # Both games under a fixed function in place of the hash, as runs of the adversary beside one host -/
noncomputable section
namespace MoulinCores.Wire.Relay
open Common Common.KeyOnly Function Classical
open scoped ENNReal

theorem spent_zero {Q α : Type} {A : Q → Type} (c : Prog Q A α) : c.Spent (fun _ => 0) 0 := by
  induction c with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact ⟨le_rfl, ih⟩

section Both
variable {Q Z σ α : Type} {A : Q → Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (G : (x : Q) → σ → PMF (A x × σ))
/-- A host for one family of calls, beside random oracles. -/
def both : (x : Q ⊕ Z) → Tab V × σ → PMF (Two A V x × Tab V × σ)
  | .inl x, u => (G x u.2).map fun r => (r.1, u.1, r.2)
  | .inr z, u => (ro ν z u.1).map fun r => (r.1, r.2, u.2)
theorem under_keeps : under G (keeps ν) = both ν G := by
  funext x u
  rcases x with x | z
  · simp only [under, keeps, both, lawWith_map, lawWith_call, PMF.map_comp]; rfl
  · simp only [under, keeps, both]
    cases e : u.1 z with
    | some v => rw [ro_some ν e]; simp only [lawWith_pure, PMF.pure_map]
    | none => rw [ro_none ν e]; simp only [lawWith_map, lawWith_sample, PMF.map_comp]; rfl
theorem mean_aside (c : Prog (Q ⊕ Z) (Two A V) α) (s : σ) (φ : α × σ → ℝ≥0∞) :
    mean (lawWith G (aside ν c) s) φ = mean (lawWith (both ν G) c (fun _ => none, s)) fun r => φ (r.1, r.2.2) := by
  rw [aside, mean_lawWith_map, mean_lawWith_serve, under_keeps]
/-- Code that calls the oracles alone. -/
theorem lawWith_table (c : Prog Z V α) (u : Tab V × σ) :
    lawWith (both ν G) (c.via fun z => call (R := Two A V) (.inr z)) u = (lawWith (ro ν) c u.1).map fun r => (r.1, r.2, u.2) := by
  induction c using Prog.induction_do generalizing u with
  | hp a => simp only [via_pure, lawWith_pure, PMF.pure_map]
  | hs β l k ih => simp only [via_bind, via_sample, lawWith_sample_seq, PMF.map_bind, ih]
  | hc z k ih =>
    rw [via_bind, via_call, lawWith_call_seq, lawWith_call_seq, both, PMF.bind_map, PMF.map_bind]
    exact congrArg _ (funext fun r => ih r.1 _)
end Both

variable {p : Profile} {R : Rings p} (g : Bytes → Out) (C C' : Finset p.Party) (N : Counts)
/-- The function `g` as a host. -/
def byG (x : Bytes) (u : Unit) : PMF (Out × Unit) := .pure (g x, u)
/-- The board beside the hash. -/
def boardHost (h : Host R) : (x : Bytes ⊕ Post R) → Board R → With (R := R) Bytes (fun _ => Out) (Two (fun _ => Out) Post.Reply x × Board R)
  | .inl z, B => (·, B) <$> call (R := Two (fun _ => Out) Table.Val) (.inl z)
  | .inr x, B => h x B
def outerHost (key : Key) : (x : Bytes ⊕ Move R) → State (R := R) → Caller R (Two (fun _ => Out) Move.Reply x × State (R := R))
  | .inl z, s => (·, s) <$> post (.inl z)
  | .inr x, s => outerMove C N key x s
def relayHost : (x : Bytes ⊕ Move R) → Desk R × Notes R → Relay R (Two (fun _ => Out) Move.Reply x × Desk R × Notes R)
  | .inl z, s => (·, s) <$> pass (.inl z)
  | .inr x, s => relay C C' N x s
/-- What answers the calls of `outer`. -/
def below : (x : Bytes ⊕ Post R) → Board R × Tab (Table.Val (R := R)) × Unit →
    PMF (Two (fun _ => Out) Post.Reply x × Board R × Tab (Table.Val (R := R)) × Unit) := under (both Table.law (byG g)) (boardHost (lockBoard (R := R) C C'))
/-- What answers the calls of the translator. -/
def above (key : Key) := both (Table.law (R := R)) fun x s => fixed (V := fun _ => Out) g (oneHost C N key x s)
abbrev Left (R : Rings p) := State (R := R) × Board R × Tab (Table.Val (R := R)) × Unit
abbrev Right (R : Rings p) := (Desk R × Notes R) × Tab (Table.Val (R := R)) × Book p × Vault p
def hostL (key : Key) : (x : Bytes ⊕ Move R) → Left R → PMF (Two (fun _ => Out) Move.Reply x × Left R) := under (below (R := R) g C C') (outerHost C N key)
def hostR (key : Key) : (x : Bytes ⊕ Move R) → Right R → PMF (Two (fun _ => Out) Move.Reply x × Right R) := under (above (R := R) g C N key) (relayHost C C' N)
/-- The last test. -/
def last (key : Key) (a : Bytes × Sig) (B : Book p) : ℝ≥0∞ := fixed (V := fun _ => Out) g (won key a (B, {})) True

theorem fixed_true (c : P Prop) : fixed (V := fun _ => Out) g c True = mean (lawWith (byG g) c ()) fun r => ind r.1 := by
  rw [fixed_eq_lawWith, ← mean_ind_true, mean_map]; rfl
theorem below_hash (z : Bytes) (t) : below (R := R) g C C' (.inl z) t = .pure (g z, t) := by
  simp only [below, under, boardHost, lawWith_map, lawWith_call, both, byG, PMF.pure_map]
theorem lawWith_onHash {α : Type} (c : P α) (t) :
    lawWith (below (R := R) g C C') (c.via fun z => post (.inl z)) t = (fixed (V := fun _ => Out) g c).map (·, t) := by
  induction c using Prog.induction_do with
  | hp a => simp only [via_pure, lawWith_pure, fixed_pure, PMF.pure_map]
  | hs β l k ih => simp only [via_bind, via_sample, lawWith_sample_seq, fixed_bind, fixed_sample, PMF.map_bind, ih]
  | hc z k ih => simp only [via_bind, via_call, post, lawWith_call_seq, below_hash, PMF.pure_bind, fixed_bind, fixed_call]; exact ih _

theorem left (A : Player R (Bytes × Sig)) : fixed (V := fun _ => Out) g (run (lockBoard C C') (outer C N A)) True =
    mean (ideal Stock.key) fun key => mean (lawWith (hostL g C C' N key) A (({}, {}, 0), {}, fun _ => none, ())) fun r =>
      last g key r.1 r.2.1.1.book := by
  have e : run (lockBoard C C') (outer C N A) =
      Prod.fst <$> aside Table.law ((outer C N A).serve (boardHost (lockBoard C C')) {}) := by
    unfold run; congr 3
  have o : outer C N A = (do
      let key ← sample (ideal Stock.key); let r ← A.serve (outerHost C N key) ({}, {}, 0)
      (won key r.1 (r.2.1.book, {})).via fun z => post (.inl z)) := by
    unfold outer
    refine congrArg _ (funext fun key => ?_)
    refine congrArg₂ _ (by congr 1) (funext fun r => ?_)
    simp only [won, via_bind, via_pure, via_accepts', via_call]
  rw [fixed_true, e, mean_lawWith_map, mean_aside, mean_lawWith_serve, o, mean_lawWith_sample_seq]
  refine mean_congr _ fun key _ => ?_
  rw [mean_lawWith_seq]
  refine (mean_lawWith_serve (below g C C') (outerHost C N key) A _ _ _).trans (mean_congr _ fun r _ => ?_)
  refine (congrArg (mean · _) (lawWith_onHash g C C' _ _)).trans ?_
  rw [mean_map, last, ← mean_ind_true]

theorem right (A : Player R (Bytes × Sig)) : fixed (V := fun _ => Out) g (MoulinCores.game C N (translate C C' N A)) True =
    mean (ideal Stock.key) fun key => mean (lawWith (hostR g C C' N key) A (({}, {}), fun _ => none, {}, {})) fun r =>
      last g key r.1 r.2.2.2.1 := by
  have e : translate C C' N A = Prod.fst <$> aside Table.law (A.serve (relayHost C C' N) ({}, {})) := by
    unfold translate; congr 3
  rw [game_whole]
  simp only [fixed_bind, fixed_sample, bind_true]
  refine mean_congr _ fun key _ => ?_
  rw [fixed_lawWith, e, mean_lawWith_map, mean_aside, mean_lawWith_serve]
  rfl

/-- A relation between the states of the two hosts that each move keeps gives the step. -/
theorem of_coupled (A : Player R (Bytes × Sig)) (Rel : Key → Left R → Right R → Prop)
    (first : ∀ key, Rel key (({}, {}, 0), {}, fun _ => none, ()) (({}, {}), fun _ => none, {}, {}))
    (step : ∀ g key x s t, Rel key s t →
      Coupled (fun r r' => r.1 = r'.1 ∧ Rel key r.2 r'.2) 1 0 (hostL (R := R) g C C' N key x s) (hostR g C C' N key x t))
    (ends : ∀ key s t, Rel key s t → s.1.1.book.key = t.2.2.1.key ∧ s.1.1.book.signed = t.2.2.1.signed) :
    Pr (run (lockBoard C C') (outer C N A)) ≤ Pr (MoulinCores.game C N (translate C C' N A)) := by
  have h := Whole.lift (fun _ : Bytes => unif Out) (run (lockBoard C C') (outer C N A)) (MoulinCores.game C N (translate C C' N A))
    (pure False) (pure False) 1 0 fun g => by
    simp only [fixed_false, add_zero, one_mul, left, right]
    refine mean_mono _ fun key _ => ?_
    have c := Coupled.run (Inv := fun _ => Rel key) (c := fun _ => 0) (κ := 1) (δ := 0) le_rfl
      (fun x s t n _ r => (step g key x s t r).mono (fun _ _ e => e) (by simp) (by simp)) (p := A) (n := 0) (spent_zero A) (first key)
    have := c (fun r => last g key r.1 r.2.1.1.book) (fun r => last g key r.1 r.2.2.2.1) (fun _ => PMF.coe_le_one _ _)
      fun r r' ⟨e, _, i⟩ => by simp only [last, won, e, (ends key _ _ i).1, (ends key _ _ i).2, le_refl]
    rwa [pow_zero, one_mul, mul_zero, add_zero] at this
  rw [show lazy _ (pure False) _ True = 0 from (pure_true False).trans (ind_neg not_false), add_zero, add_zero, add_zero, one_mul] at h
  simp only [← Ladder.law_eq_lazy] at h
  exact ENNReal.toReal_mono (law_top _) h

end MoulinCores.Wire.Relay

import Sylvanite.Proof.Math.Quantum.Hybrid
import Sylvanite.Proof.Math.Quantum.Dephase
import Sylvanite.Proof.Math.Quantum.Den
/-! The extractor of one-way to hiding: run until a random query and measure its input. -/
open ENNReal Matrix
namespace Sylvanite.Quantum
set_option linter.unusedSectionVars false

section Generic
variable {B : Type} [Fintype B] {Z σ α γ : Type} {RZ : Z → Type}

/-- Runs the program until its counted call number `i`, and runs `probe` in place of that call. -/
def cutAt (cnt : Z → Bool) (probe : Z → Comp Z RZ γ) : Comp Z RZ α → ℕ → Comp Z RZ (Option γ)
  | .pure _, _ => .pure none
  | .sample p k, i => .sample p fun b => cutAt cnt probe (k b) i
  | .query z k, i =>
    if cnt z ∧ i = 0 then some <$> probe z
    else .query z fun r => cutAt cnt probe (k r) (if cnt z then i - 1 else i)

/-- The same at a uniform call among the first `T`. -/
noncomputable def cut (cnt : Z → Bool) (probe : Z → Comp Z RZ γ) (T : ℕ) (c : Comp Z RZ α) :
    Comp Z RZ (Option γ) :=
  if h : T = 0 then .pure none else
    haveI : NeZero T := ⟨h⟩
    .sample (PMF.uniformOfFintype (Fin T)) fun i => cutAt cnt probe c i

/-- The value `F` of what the probe returns; nothing if the run ends first. -/
noncomputable def found (F : γ × σ → Vec B → ℝ≥0∞) (o : Option γ × σ) (ψ : Vec B) : ℝ≥0∞ :=
  o.1.elim 0 fun g => F (g, o.2) ψ

theorem wp_sum' {ι : Type} (s : Finset ι) (m : KProg B α) (f : ι → α → Vec B → ℝ≥0∞) (ψ) :
    wp m (fun a φ => ∑ i ∈ s, f i a φ) ψ = ∑ i ∈ s, wp m (f i) ψ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp only [Finset.sum_insert ha, wp_add, ih]

variable {cnt : Z → Bool} {probe : Z → Comp Z RZ γ} {h : ∀ z, σ → KProg B (RZ z × σ)}
  {e : Z → σ → Vec B → ℝ≥0∞} {F : γ × σ → Vec B → ℝ≥0∞}

/-- The sum of the weights is at most the sum of the values found at each counted call. -/
theorem tot_le_sum_cutAt
    (he : ∀ z s ψ, e z s ψ ≤ if cnt z then wp ((probe z).sim h s) F ψ else 0)
    {c : Comp Z RZ α} {T : ℕ} (hc : c.Cost (fun z => if cnt z then 1 else 0) T) (s ψ) :
    tot h e c s ψ ≤ ∑ i ∈ Finset.range T, wp ((cutAt cnt probe c i).sim h s) (found F) ψ := by
  induction hc generalizing s ψ with
  | pure a n => simp [tot]
  | sample p k n _ ih =>
    simp only [tot, cutAt, Comp.sim_sample, wp]
    rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
    refine ENNReal.tsum_le_tsum fun b => ?_
    rw [← Finset.mul_sum]; gcongr; exact ih b s ψ
  | query z k n _ ih =>
    have key : wp (h z s) (fun o φ => tot h e (k o.1) o.2 φ) ψ ≤ ∑ i ∈ Finset.range n,
        wp ((Comp.query z fun r => cutAt cnt probe (k r) i).sim h s) (found F) ψ := by
      simp only [Comp.sim_query, wp_bind]
      rw [← wp_sum']
      exact wp_mono _ (fun (o : RZ z × σ) φ => ih o.1 o.2 φ) ψ
    have hz := he z s ψ
    cases hc : cnt z with
    | false =>
      simp only [hc, Bool.false_eq_true, if_false, nonpos_iff_eq_zero] at hz
      simpa [tot, hz, cutAt, hc] using key
    | true =>
      simp only [hc, if_true] at hz
      simp only [tot, if_true]
      rw [add_comm 1 n, Finset.sum_range_succ', add_comm]
      refine add_le_add (by simpa [cutAt, hc] using key) (hz.trans_eq ?_)
      simp only [cutAt, hc, and_self, if_true, Comp.sim_map, wp_map]
      rfl

theorem sum_cutAt_eq (T : ℕ) (c : Comp Z RZ α) (s ψ) :
    ∑ i ∈ Finset.range T, wp ((cutAt cnt probe c i).sim h s) (found F) ψ =
      T * wp ((cut cnt probe T c).sim h s) (found F) ψ := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp
  rw [cut, dif_neg hT.ne']
  simp only [Comp.sim_sample, wp, tsum_fintype, PMF.uniformOfFintype_apply, Fintype.card_fin,
    ← Finset.mul_sum, ← mul_assoc]
  rw [ENNReal.mul_inv_cancel (by simpa using hT.ne') (by simp), one_mul, Finset.sum_range]

/-- The sum of the weights is at most `T` times the value that the extractor finds. -/
theorem tot_le_cut
    (he : ∀ z s ψ, e z s ψ ≤ if cnt z then wp ((probe z).sim h s) F ψ else 0)
    {c : Comp Z RZ α} {T : ℕ} (hc : c.Cost (fun z => if cnt z then 1 else 0) T) (s ψ) :
    tot h e c s ψ ≤ T * wp ((cut cnt probe T c).sim h s) (found F) ψ :=
  (tot_le_sum_cutAt he hc s ψ).trans_eq (sum_cutAt_eq ..)

end Generic

variable {Q : Type} {R : Q → Type} {M : Reg Q}

/-- The projective measurement of a function of the basis state. -/
noncomputable def Instr.ofFun {W ι : Type} [Fintype W] [DecidableEq W] [Fintype ι] [DecidableEq ι]
    (g : W → ι) : Instr W where
  n := Fintype.card ι
  K j := diagonal fun w => if g w = (Fintype.equivFin ι).symm j then 1 else 0
  sum := by
    simp only [diagonal_conjTranspose, diagonal_mul_diagonal]
    ext w w'
    rw [Matrix.sum_apply]
    by_cases e : w = w'
    · subst e
      simp only [diagonal_apply_eq, Pi.star_apply, one_apply_eq]
      rw [Finset.sum_eq_single (Fintype.equivFin ι (g w))] <;> simp +contextual [Equiv.eq_symm_apply]
      intro b hb hb'; exact hb hb'.symm
    · simp [e]

/-- The input that basis state `w` reads, as an element of `M.D`. -/
def Query.atD (q : Query R M) (w : M.W) : Option M.D :=
  (q.at' w).attach.map fun c => ⟨c.1, q.dom w _ c.2⟩

theorem Query.atD_val (q : Query R M) (w : M.W) : (q.atD w).map Subtype.val = q.at' w := by
  simp [Query.atD, Option.map_map, Function.comp_def]

variable [DecidableEq Q] {Y : Type} {RY : Y → Type}

/-- Measures the input register of a query. -/
noncomputable def measureAt (q : Query R M) : Prog R M Y RY (Option Q) :=
  .query (.inl (.act (.ofFun q.atD))) fun j =>
    .pure (((Fintype.equivFin (Option M.D)).symm j).map Subtype.val)

/-- Superposition queries, and the classical calls that `hq` reads as hash queries. -/
def isQuery (hq : Y → Option Q) : Op R M ⊕ Y → Bool
  | .inl (.act _) => false
  | .inl (.query _) => true
  | .inr y => (hq y).isSome

/-- The input of a query. -/
noncomputable def probeAt (hq : Y → Option Q) : Op R M ⊕ Y → Prog R M Y RY (Option Q)
  | .inl (.act _) => .pure none
  | .inl (.query q) => measureAt q
  | .inr y => .pure (hq y)

/-- The extractor: the input of a uniform query among the first `T`. -/
noncomputable def extractor {α : Type} (hq : Y → Option Q) (T : ℕ) (c : Prog R M Y RY α) :
    Prog R M Y RY (Option Q) := Option.join <$> cut (isQuery hq) (probeAt hq) T c

open Classical in
/-- Measuring the input register finds `S` with the weight of the basis states that read `S`. -/
theorem sum_ofFun_at {B : Type} [Fintype B] (π : B → M.W) (q : Query R M) (S : Set Q) (ψ : Vec B) :
    ∑ j : Fin (Fintype.card (Option M.D)),
      (if ∃ c ∈ S, ((Fintype.equivFin (Option M.D)).symm j).map Subtype.val = some c then 1 else 0) *
        nsq (proj (fun b => q.atD (π b) = (Fintype.equivFin (Option M.D)).symm j) ψ) =
      nsq (proj (fun b => ∃ c ∈ S, q.at' (π b) = some c) ψ) := by
  rw [(Fintype.equivFin (Option M.D)).symm.sum_comp fun o : Option M.D =>
    (if ∃ c ∈ S, o.map Subtype.val = some c then (1 : ℝ≥0∞) else 0) *
      nsq (proj (fun b => q.atD (π b) = o) ψ)]
  simp only [nsq, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single (q.atD (π b))]
  · rw [q.atD_val]; by_cases h : ∃ c ∈ S, q.at' (π b) = some c <;> simp [proj, h]
  · intro o _ ho; simp [proj, ho.symm]
  · simp

end Sylvanite.Quantum

import Moulin.Proof.Chain.TopNum
import MoulinMajority.Proof.ByteGa
import MoulinMajority.Proof.Findings.AuditChance
import MoulinMajority.Proof.Findings.Law
import MoulinMajority.Proof.Findings.TailNum
import MoulinMajority.Proof.LinkFindPlan
open Moulin
noncomputable section
namespace MoulinMajority.Linking.Soft
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority.ByteBlame.Finding
open Moulin.Engine (nth)
open Common.Hop.Key (avg_bind' avg_comm avg_const avg_mono avg_map)
open scoped ENNReal

theorem each_pmap {α β : Type} (p : PMF α) (f : α → β) (n : ℕ) : (each n fun _ => p.map f) = (each n fun _ => p).map (f ∘ ·) := by
  induction n with
  | zero => show PMF.pure _ = (PMF.pure _).map _; rw [PMF.pure_map]; congr 1; funext i; exact i.elim0
  | succ n ih =>
    show ((p.map f).bind fun a => (each n fun _ => p.map f).bind fun w => PMF.pure (Fin.cons a w : Fin (n + 1) → β)) =
      (p.bind fun a => (each n fun _ => p).bind fun w => PMF.pure (Fin.cons a w : Fin (n + 1) → α)).map _
    rw [ih, PMF.bind_map, PMF.map_bind]
    refine congrArg _ (funext fun a => ?_)
    simp only [Function.comp_def, PMF.bind_map, PMF.map_bind, PMF.pure_map]
    refine congrArg _ (funext fun w => congrArg _ (funext fun i => ?_))
    cases i using Fin.cases <;> rfl
theorem avg_at {ι κ β : Type} [Fintype ι] [Fintype κ] [Fintype β] [Nonempty β] [Fintype (κ → β)] [Fintype (ι → β)] (e : ι → κ)
    (he : Injective e) (F : (ι → β) → ℝ≥0∞) : avg (unif (κ → β)) (fun s => F fun i => s (e i)) = avg (unif (ι → β)) F := by
  have := congrArg (avg · F) (Byte.marginal (β := β) e he)
  simp only [avg_map] at this; exact this
theorem avg_sum_type {ι κ β : Type} [Fintype β] [Nonempty β] [Fintype (ι → β)] [Fintype (κ → β)] [Fintype (ι ⊕ κ → β)]
    (F : (ι → β) → (κ → β) → ℝ≥0∞) : avg (unif (ι ⊕ κ → β)) (fun W => F (fun i => W (.inl i)) fun j => W (.inr j)) =
      avg (unif (ι → β)) fun S => avg (unif (κ → β)) (F S) := by
  have := Place.unif_equiv (Equiv.sumArrowEquivProdArrow ι κ β)
  rw [Place.unif_pair] at this
  have h := congrArg (avg · fun x => F x.1 x.2) this
  simp only [avg_map, avg_bind'] at h; exact h
theorem avg_curry {ι κ β : Type} [Fintype β] [Nonempty β] [Fintype (ι × κ → β)] [Fintype (ι → κ → β)] (F : (ι → κ → β) → ℝ≥0∞) :
    avg (unif (ι × κ → β)) (fun W => F fun i j => W (i, j)) = avg (unif (ι → κ → β)) F := by
  rw [← Place.unif_equiv (Equiv.curry ι κ β), avg_map]; rfl
theorem small {D : ℝ} (d0 : 0 ≤ D) (d1 : D ≤ 1.00001) :
    ENNReal.ofReal D * 40 * .ofReal (2 * Real.exp (-(2 * 8027 / 500))) ≤ .ofReal (1 / 2 ^ 39) := by
  rw [show (40 : ℝ≥0∞) = .ofReal 40 by simp, ← ENNReal.ofReal_mul d0, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have x0 := Real.exp_pos (-(2 * 8027 / 500)); have x1 := Find.exp_low
  calc _ ≤ 1.00001 * 40 * (2 * (1 / 2.7 ^ 32 : ℝ)) := by gcongr
    _ ≤ _ := by norm_num
abbrev Slot := Fin 129 × Fin 64
def Over (ρ : Row) (M : ℕ) (x : Slot → Both Fp) (sel : Fin 40 → Finset (Slot × Fin 2816)) (d : Slot → Pair) : Prop :=
  ∃ g, 8027 * M * (Moulin.P : ℤ) ^ 2 < 500 * (∑ p ∈ sel g, flat (residue ρ (x p.1) (d p.1)) p.2) ^ 2
theorem over_rare {ρ} (thin : Thin ρ) (M x sel) (h : ∀ g, #(sel g) ≤ M) : avg (unif (Slot × Fin 8 → Stream))
    (fun W => flag (Over ρ M x sel fun s => ditherOf ρ (nth fun j => W (s, j)))) ≤ .ofReal (1 / 2 ^ 39) := by
  let e : Slot ≃ Fin (129 * 64) := finProdFinEquiv
  have a := Find.auditChance Find.residueLaw ρ thin (129 * 64) M (fun n => x (e.symm n)) (fun g => (sel g).map (e.prodCongr (.refl _)).toEmbedding)
    fun g => by rw [card_map]; exact h g
  rw [← Byte.dither_law ρ ⟨thin.1.2.1, thin.2.2.1⟩, each_pmap, Find.each_unif] at a
  have b := avg_at (β := Stream) (fun p : Fin (129 * 64) × Fin 8 => (e.symm p.1, p.2)) (e.symm.prodCongr (.refl _)).injective
    fun W => flag (Over ρ M x sel fun s => ditherOf ρ (nth fun j => W (e s, j)))
  simp only [Equiv.symm_apply_apply] at b
  rw [b, avg_curry fun V => flag (Over ρ M x sel fun s => ditherOf ρ (nth (V (e s))))]
  refine le_trans (le_of_eq ?_) (a.trans ?_)
  · show _ = avg _ _
    rw [avg_map]; simp only [sum_map, Equiv.coe_toEmbedding, Equiv.prodCongr_apply, Prod.map, Equiv.symm_apply_apply, Equiv.refl_apply]
    exact congrArg₂ avg (by congr) (funext fun V => if_congr Iff.rfl rfl rfl)
  · have d0 : 0 ≤ Chain.dithered := by unfold Chain.dithered; positivity
    have d1 : Chain.dithered ^ (4 * 2064) ≤ 1.00001 := Chain.dithered_le (by norm_num)
    rw [← ENNReal.ofReal_pow d0]
    exact small (pow_nonneg d0 _) d1
abbrev Choice (N : ℕ) := (Fin 33 × Fin 65) × Fin 64 × Finset (Fin 129) × Finset (Fin 129) × Dig × (Slot → Dig ⊕ Fin N) × (Slot → Both Fp)
abbrev Spot' (N : ℕ) := (Dig ⊕ Fin N) × Dig × Slot × Fin 8
def rowOf (f : Fin 64) : Row := if f = 0 then Class.c32.row else narrowRow f
theorem rowOf_thin (f : Fin 64) : Thin (rowOf f) := by
  unfold rowOf; split_ifs with c
  exacts [thin_row _, thin_narrowRow _ f.2 (Nat.pos_of_ne_zero fun u => c (Fin.ext u))]
def cand (K : ℕ × ℕ) (a : Stream) (n : ℕ) : ℕ := ((audited a K.1 (List.range K.2) 0).1.sort (· ≤ ·)).getD (n / 2816) 0
def bits (K : ℕ × ℕ) (a : Stream) (g : ℕ) : Finset ℕ := (range (2816 * K.1)).filter fun n =>
  (nth a ((audited a K.1 (List.range K.2) 0).2 + (2816 * K.1 * g + n) / 8)).val.testBit (n % 8)
def place (K : ℕ × ℕ) (a : Stream) (p : ℕ × Fin 129) : Slot × Fin 2816 := ((p.2, .ofNat 64 (cand K a p.1)), .ofNat 2816 p.1)
variable {N : ℕ} (κ : Choice N)
def counts : ℕ × ℕ := (κ.1.1, κ.1.2)
def Ev (a : Stream) (S : Spot' N → Stream) (H : Slot × Fin 8 → Stream) : Prop :=
  Over (rowOf κ.2.1) (2816 * (counts κ).1 * #κ.2.2.1) κ.2.2.2.2.2.2 (fun g => (bits (counts κ) a g ×ˢ κ.2.2.1).image (place (counts κ) a)) fun s =>
    ditherOf (rowOf κ.2.1) (nth fun j => if s.1 ∈ κ.2.2.2.1 then S (κ.2.2.2.2.2.1 s, κ.2.2.2.2.1, s, j) else H (s, j))
def mark (A : Dig × Dig → Stream) (S : Spot' N → Stream) : ℝ≥0∞ :=
  avg (unif (Slot × Fin 8 → Stream)) fun H => avg (unif Dig) fun dr => flag (Ev κ (A (κ.2.2.2.2.1, dr)) S H)
theorem flag_le (p : Prop) : flag p ≤ 1 := by unfold flag; split_ifs <;> simp
theorem mark_le (A S) : mark κ A S ≤ 1 :=
  (avg_mono _ fun _ => (avg_mono _ fun _ => flag_le _).trans_eq (avg_const ..)).trans_eq (avg_const ..)
theorem mark_mean (A) : avg (unif (Spot' N → Stream)) (mark κ A) ≤ .ofReal (1 / 2 ^ 39) := by
  have one (a : Stream) : (avg (unif (Spot' N → Stream)) fun S => avg (unif (Slot × Fin 8 → Stream)) fun H => flag (Ev κ a S H)) ≤
      .ofReal (1 / 2 ^ 39) := by
    rw [← avg_sum_type fun S H => flag (Ev κ a S H)]
    let e (p : Slot × Fin 8) : Spot' N ⊕ Slot × Fin 8 := if p.1.1 ∈ κ.2.2.2.1 then .inl (κ.2.2.2.2.2.1 p.1, κ.2.2.2.2.1, p) else .inr p
    have inj : Injective e := fun p p' h => by
      simp only [e] at h; split_ifs at h
      exacts [congrArg (·.2.2) (Sum.inl.inj h), Sum.inr.inj h]
    refine le_trans (le_of_eq ?_) ((avg_at e inj _).trans_le (over_rare (rowOf_thin κ.2.1) (2816 * (counts κ).1 * #κ.2.2.1) κ.2.2.2.2.2.2
      (fun g => (bits (counts κ) a g ×ˢ κ.2.2.1).image (place (counts κ) a)) fun g => card_image_le.trans ?_))
    · simp only [Ev, e, apply_ite]
    · rw [card_product]; exact Nat.mul_le_mul_right _ ((card_filter_le ..).trans_eq (card_range _))
  unfold mark
  rw [show (fun S => avg (unif (Slot × Fin 8 → Stream)) fun H => avg (unif Dig) fun dr => flag (Ev κ (A (κ.2.2.2.2.1, dr)) S H)) =
    fun S => avg (unif Dig) fun dr => avg (unif (Slot × Fin 8 → Stream)) fun H => flag (Ev κ (A (κ.2.2.2.2.1, dr)) S H) from
    funext fun _ => avg_comm .., avg_comm]
  exact (avg_mono _ fun dr => one _).trans_eq (avg_const ..)
end MoulinMajority.Linking.Soft

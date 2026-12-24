import NunatakCores.Statement.Attempt
import Common.Tools.Product
import Common.Tools.Given
import Common.Tools.RoundingCount
import Common.Tools.Challenge
import Common.Ladder.Proof.Convolve
/-! # Inverses, lifts, and blocks with given residues -/
noncomputable section
namespace NunatakCores.Local
open Classical Finset Function Common Common.KeyOnly Common.Subgaussian
open scoped ENNReal
variable {p : Profile} {n : ℕ}

theorem inv8 : (8 : Fq) * 8⁻¹ = 1 := by exact_mod_cast ZMod.coe_mul_inv_eq_one (n := q) 8 (by norm_num)
theorem inv16 : (16 : Fq) * 16⁻¹ = 1 := by exact_mod_cast ZMod.coe_mul_inv_eq_one (n := q) 16 (by norm_num)
theorem smul_inv8 (v : Vec n Fq) : (8⁻¹ : Fq) • ((8 : Fq) • v) = v := by rw [smul_smul, mul_comm (8⁻¹ : Fq), inv8, one_smul]
theorem smul_inv16 (v : Vec n Fq) : (16⁻¹ : Fq) • ((16 : Fq) • v) = v := by rw [smul_smul, mul_comm (16⁻¹ : Fq), inv16, one_smul]
theorem smul_inv16' (v : Vec n Fq) : (16 : Fq) • ((16⁻¹ : Fq) • v) = v := by rw [smul_smul, inv16, one_smul]

/-- A number in `[κ⁺, q - κ⁻)` is its own lift. -/
theorem own_lift {a b lo hi : ℤ} (e : (a : Fq) = b) (h0 : -lo ≤ a) (h1 : a < q + hi) (h2 : hi ≤ b) (h3 : b + lo < q) : a = b := by
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub a b q).1 e
  simp only [q] at *
  push_cast at *
  omega
theorem abs_shift (o : Out) {s : Vec n ℤ} (hs : size s ≤ 4) (i) : |scale (sampleInBall o) s i| ≤ 196 :=
  size_le_iff_abs.1 (size_scale_challenge_int o hs) i
theorem scale_modq (c : Chal) (s : Vec n ℤ) (i) : scale c (modq s) i = ((scale c s i : ℤ) : Fq) := by
  rw [← modq_scale]; rfl
theorem val_cast (x : Fq) : ((x.val : ℤ) : Fq) = x := by simp

/-- The map `v ↦ 16 (a - v + b) + c` is one to one. -/
def turn16 (a b c : Vec n Fq) : Vec n Fq ≃ Vec n Fq where
  toFun v := (16 : Fq) • (a - v + b) + c
  invFun w := a + b - (16⁻¹ : Fq) • (w - c)
  left_inv v := by simp only [add_sub_cancel_right, smul_inv16]; abel
  right_inv w := by
    have : a - (a + b - (16⁻¹ : Fq) • (w - c)) + b = (16⁻¹ : Fq) • (w - c) := by abel
    simp only [this, smul_inv16', sub_add_cancel]

theorem mem_each {β : Type} {f : Fin n → PMF β} {v : Fin n → β} (h : v ∈ (each n f).support) (i) : v i ∈ (f i).support := by
  rw [← pi_eq_each, PMF.mem_support_iff, pi_apply] at h
  exact prod_ne_zero_iff.1 h i (mem_univ i)
/-- Planted blocks hold the given residues on their places. -/
theorem planted_xi {named : p.Slot → p.Named} {ξ' : Vec 6 Fq} {cores : p.Slot → Core p} (h : cores ∈ (planted named ξ').support) (i) :
    (cores (p.slot i)).xi i = ξ' i := by
  have := mem_each h (p.slot i)
  simp only [bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at this
  obtain ⟨ζ, -, ω, -, e⟩ := this
  rw [e]; exact if_pos rfl
/-- New blocks are blocks planted on uniform residues. -/
theorem mean_cores (named : p.Slot → p.Named) (φ : (p.Slot → Core p) → ℝ≥0∞) :
    mean (each _ fun b => newCore (named b)) φ = mean (unif (Vec 6 Fq)) fun ξ' => mean (planted named ξ') φ := by
  let K (b : p.Slot) (ξ : Vec 6 Fq) : PMF (Core p) := (p.coins' (named b) ξ).bind fun ω => .pure ⟨ξ, ω⟩
  let mix (b : p.Slot) (ξ' ζ : Vec 6 Fq) : Vec 6 Fq := fun i => if p.slot i = b then ξ' i else ζ i
  have e1 : (each _ fun b => newCore (named b)) = (unif (p.Slot → Vec 6 Fq)).bind fun Z => pi fun b => K b (Z b) := by
    rw [← Ladder.each_unif, ← pi_eq_each, ← pi_eq_each, ← pi_bind]; rfl
  have e2 (ξ' : Vec 6 Fq) : planted named ξ' = (unif (p.Slot → Vec 6 Fq)).bind fun Z => pi fun b => K b (mix b ξ' (Z b)) := by
    rw [← Ladder.each_unif p.slots, ← pi_eq_each, ← pi_bind (f := fun b ζ => K b (mix b ξ' ζ)), pi_eq_each]; rfl
  let f (y : Vec 6 Fq × (p.Slot → Vec 6 Fq)) : Vec 6 Fq × (p.Slot → Vec 6 Fq) :=
    (fun i => y.2 (p.slot i) i, fun b => mix b y.1 (y.2 b))
  have inv : Involutive f := fun y => Prod.ext (funext fun i => by simp [f, mix])
    (funext₂ fun b i => by by_cases h : p.slot i = b <;> simp [f, mix, h])
  have := mean_unif_equiv inv.toPerm fun y => mean (pi fun b => K b (y.2 b)) φ
  simp only [mean_unif_prod, mean_const] at this
  simp only [e1, e2, mean_bind]
  exact this.symm

/-- Two distributions that are flat on one set are equal. -/
theorem eq_of_flat {β : Type} {l l' : PMF β} {S : β → Prop} {c c' : ℝ≥0∞} (h : ∀ x, l x = if S x then c else 0)
    (h' : ∀ x, l' x = if S x then c' else 0) : l = l' := by
  have one {l : PMF β} {c : ℝ≥0∞} (h : ∀ x, l x = if S x then c else 0) : c = (∑' x, if S x then (1 : ℝ≥0∞) else 0)⁻¹ := by
    refine ENNReal.eq_inv_of_mul_eq_one_left ?_
    rw [← ENNReal.tsum_mul_left, ← l.tsum_coe]
    exact tsum_congr fun x => by rw [h]; split_ifs <;> simp
  ext x; rw [h, h', one h, one h']
/-- A value beside a function of it, with the function drawn first. -/
theorem map_given {β γ : Type} (l : PMF β) (f : β → γ) :
    l.map (fun x => (f x, x)) = (l.map f).bind fun v => (given l (f · = v)).map (v, ·) := by
  refine ext_mean fun φ => ?_
  have e (v : γ) : l.map f v = l.toOuterMeasure {x | f x = v} := by
    rw [← mean_ind_eq, mean_map, mean_ind]
  have e' (v : γ) : l.map f v * mean ((given l (f · = v)).map (v, ·)) φ = ∑' x, l x * if f x = v then φ (v, x) else 0 := by
    rw [e, mean_map, mul_mean_given]; rfl
  rw [mean_map, mean_bind]
  refine Eq.trans ?_ (tsum_congr e').symm
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun x => ?_
  rw [ENNReal.tsum_mul_left, tsum_eq_single (f x) fun v hv => if_neg (Ne.symm hv), if_pos rfl]
end NunatakCores.Local

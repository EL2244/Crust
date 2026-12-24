import NunatakCores.Statement.Attempt
import NunatakCores.Proof.Fresh.Count
import Common.Tools.Ring
/-! # Lemma 4: no value of `w₁` is likely -/
noncomputable section
namespace NunatakCores.Fresh
open Classical Function Finset Common Common.KeyOnly Common.Regularity
open scoped ENNReal
set_option linter.constructorNameAsVariable false
variable {p : Profile}

theorem mem_each {β : Type} {n : ℕ} {l : Fin n → PMF β} {x : Fin n → β} (h : x ∈ (each n l).support) (i : Fin n) :
    x i ∈ (l i).support := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    simp only [each, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at h
    obtain ⟨a, ha, v, hv, rfl⟩ := h
    refine Fin.cases ha (fun i => ?_) i
    exact ih hv i
theorem planted_xi {named : p.Slot → p.Named} {ξ' : Vec 6 Fq} {X : p.Slot → Core p} (h : X ∈ (planted named ξ').support) (i) :
    (X (p.slot i)).xi i = ξ' i := by
  have := mem_each h (p.slot i)
  simp only [bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at this
  obtain ⟨ζ, -, ω, -, e⟩ := this
  rw [e]; exact if_pos rfl
theorem eight : (8 : Fq) * 8⁻¹ = 1 := by simpa using ZMod.coe_mul_inv_eq_one (n := q) 8 (by norm_num [q])
theorem sixteen : (16 : Fq) * 16⁻¹ = 1 := by simpa using ZMod.coe_mul_inv_eq_one (n := q) 16 (by norm_num [q])

/-- If `k x = n - r` modulo `q` up to a known term, where `n` is `r` modulo `k` and lies in a range, then `x` lies in a known interval. -/
theorem mem_span_of {k : ℕ} [NeZero k] (hk : (k : Fq) * (k : Fq)⁻¹ = 1) {n : ℤ} {r : ZMod k} {m : ℤ} (h : ((n - m : ℤ) : ZMod k) = r)
    {x c : Fq} (e : (k : Fq) * x = (n - m : ℤ) + c) {lo : ℤ} {w : ℕ}
    (range : ∀ j : ℤ, n - m - r.val = k * j → lo ≤ j ∧ j < lo + w) : x ∈ span (lo + (((k : Fq)⁻¹ * (r.val + c)).val : ℤ)) w := by
  obtain ⟨j, hj⟩ : (k : ℤ) ∣ n - m - r.val := (ZMod.intCast_zmod_eq_zero_iff_dvd _ k).1 (by
    rw [Int.cast_sub, h, Int.cast_natCast, ZMod.natCast_zmod_val, sub_self])
  refine mem_span.2 ⟨j + (((k : Fq)⁻¹ * (r.val + c)).val : ℤ), by have := range j hj; omega, by have := range j hj; omega, ?_⟩
  have : ((n - m : ℤ) : Fq) = k * j + r.val := by
    rw [show n - m = k * j + r.val by omega]; push_cast; rfl
  rw [Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val]
  linear_combination (k : Fq)⁻¹ * e + (k : Fq)⁻¹ * this - (x - j) * hk

theorem mem_hits {A : Mat} {lo : Vec 5 ℤ} {lo' : Vec 6 ℤ} {y : Vec 5 Fq} (h : ∀ i, y i ∈ span (lo i) 1048576)
    (h' : ∀ k, A.app y k ∈ span (lo' k) 1047552) : y ∈ hits A lo lo' := by
  rw [hits, mem_filter, Fintype.mem_piFinset]; exact ⟨h, h'⟩
/-- The residues are eight times a value of the box plus three bits. -/
def Hit (A : Mat) (lo : Vec 5 ℤ) (lo' : Vec 6 ℤ) (ξ : Vec 5 Fq) : Prop :=
  ∃ y ∈ hits A lo lo', ∃ u : Vec 5 (ZMod 8), (8 : Fq) • y + up u = ξ
attribute [local irreducible] hits
theorem hit_of {A : Mat} {lo : Vec 5 ℤ} {lo' : Vec 6 ℤ} {ξ : Vec 5 Fq} (y : Vec 5 Fq) (u : Vec 5 (ZMod 8))
    (h : ∀ i, y i ∈ span (lo i) 1048576) (h' : ∀ k, A.app y k ∈ span (lo' k) 1047552) (e : (8 : Fq) • y + up u = ξ) :
    Hit A lo lo' ξ := by
  have := mem_hits h h'
  exact ⟨y, this, u, e⟩
theorem mean_hit (A : Mat) (lo : Vec 5 ℤ) (lo' : Vec 6 ℤ) :
    mean (unif (Vec 5 Fq)) (fun ξ => ind (Hit A lo lo' ξ)) ≤ .ofReal ((1 + fine A) / 2 ^ 4605) :=
  mean_hits A lo lo' fun z => (8 : Fq) • z.1 + up z.2

theorem freshPoints : FreshPoints := by
  intro p σ A own ρ w ok grid
  rw [← mean_ind_eq, mean_map]
  simp only [Setting.real, Setting.behind, Setting.solved, Birth.again, mean_bind', mean_pure']
  refine mean_le _ fun d _ => mean_le _ fun m _ => ?_
  let β : Vec 6 Fq := σ.R - image A (m.1, -m.2) - d + p.moved ρ.J
  let lo : Vec 5 ℤ := fun i => -((p.below i + 14) / 8 : ℤ) +
    ((((8 : ℕ) : Fq)⁻¹ * ((σ.birth.rest i - σ.birth.g i).val + 0)).val : ℤ)
  let lo' (u' : High) : Vec 6 ℤ := fun k => -((p.below' k + 15) / 16 : ℤ) +
    ((((16 : ℕ) : Fq)⁻¹ * ((u' k + ρ.turn k - w k).val + (-(u' k).val - 16 * β k))).val : ℤ)
  refine le_trans (mean_mono _ (g' := fun ξ => mean (unif High) fun u' => ind (Hit A lo (lo' u') ξ)) fun ξ _ => ?_) ?_
  swap
  · rw [mean_comm]; exact mean_le _ fun u' _ => mean_hit A lo (lo' u')
  refine mean_le _ fun ω _ => mean_mono _ fun u' _ => mean_le _ fun X hX => ind_mono fun e => ?_
  set u : Vec 5 (ZMod 8) := fun i => σ.birth.g i - σ.birth.rest i + p.lift σ.birth.named ξ ω i with hu
  apply hit_of ((8⁻¹ : Fq) • (ξ - up u)) u
  · intro i
    obtain ⟨h0, h1, h2⟩ := ok.range σ.birth.named ξ ω i
    have h3 := ok.width i
    have h4 := (u i).val_lt; have h5 := (σ.birth.rest i - σ.birth.g i).val_lt
    refine mem_span_of (k := 8) (by exact_mod_cast eight) (n := p.lift σ.birth.named ξ ω i) (m := (u i).val) ?_ ?_ fun j hj => ?_
    · rw [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val]; simp only [u]; ring
    · simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, up, Int.cast_sub, Int.cast_natCast, h0, Nat.cast_ofNat]
      linear_combination (ξ i - (u i).val) * eight
    · simp only [q] at h2; push_cast at *; omega
  · intro k
    obtain ⟨h0, h1, h2⟩ := ok.range' (σ.named (p.slot k)) ρ.late ρ.J (X (p.slot k)).xi (X (p.slot k)).coins k grid
    have h3 := ok.width' k
    have h5 := (u' k + ρ.turn k - w k).val_lt
    have e' := congrFun e k
    simp only [Draw.top] at e'
    rw [planted_xi hX] at h0
    refine mem_span_of (k := 16) (by exact_mod_cast sixteen) (m := 0)
      (n := p.lift' (σ.named (p.slot k)) ρ.late ρ.J (X (p.slot k)).xi (X (p.slot k)).coins k) ?_ ?_ fun j hj => ?_
    · rw [sub_zero, ← e']; ring
    · simp only [sub_zero, h0, β, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul, up, Nat.cast_ofNat]
      ring
    · simp only [q] at h2 h3; push_cast at *; omega
  · funext i
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
    linear_combination (ξ i - up u i) * eight
end NunatakCores.Fresh

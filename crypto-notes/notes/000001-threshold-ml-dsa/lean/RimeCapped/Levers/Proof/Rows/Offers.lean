import RimeCapped.Levers.Proof.Rows.Plan
/-! # J p_ok ≤ 4 on the 1,280 scored places -/
namespace RimeCapped.Levers.Rows
open Classical Polynomial Finset Function Common RimeCapped.Rows.Packed
open Common.Smoothing (force force_eq)

/-- The test that at most the share 2^-14 of the vectors of 1,280 values below L has scores that sum to at most S. -/
def check (L : ℕ) (score : ℕ → ℕ) (S ρ z J : ℕ) : Bool :=
  decide (0 < ρ ∧ 0 < z ∧ S < 2 ^ J ∧ S < 2 ^ 18 ∧ ∑ b ∈ Finset.range L, weight ρ z (score b) < 2 ^ 53) &&
  force (ones (S + 1)) fun o => force (∑ b ∈ Finset.range L, weight ρ z (score b) * (2 ^ 128) ^ score b) fun f =>
    mul o f f fun g => mul o g g fun g => mul o g f fun g => squares o 8 g fun g => spread o ρ J g fun g =>
      force (g / (2 ^ 128) ^ S % 2 ^ 128) fun d => decide (d * z ^ 1280 * 2 ^ 14 * (2 ^ 24) ^ S ≤ 2 ^ 52 * (L * 2 ^ 32) ^ 1280 * ρ ^ S)
theorem check_sound {L : ℕ} [NeZero L] {sc : ℕ → ℕ} {S ρ z J : ℕ} (h : check L sc S ρ z J = true) :
    (#{b : Fin (5 * 256) → ZMod L | ∑ p, sc (b p).val ≤ S} : ℝ) * 2 ^ 14 ≤ (L : ℝ) ^ 1280 := by
  simp only [check, force_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hρ, hz, hJ, hS, hw⟩, h⟩ := h
  have hρ' : (0 : ℝ) < ρ := by exact_mod_cast hρ
  have hz' : (0 : ℝ) < z := by exact_mod_cast hz
  have hn : S + 1 ≤ 2 ^ 18 := hS
  have hf := above_sum (n := S + 1) (range L) sc (fun b => weight ρ z (sc b)) (fun b => (ρ / 2 ^ 24 : ℝ) ^ sc b * (2 ^ 32 / z))
    (fun b => by positivity) (fun b => by
      refine le_trans (le_of_eq ?_) (div_le_succ (ρ ^ sc b * 2 ^ 84) (b := 2 ^ (24 * sc b) * z) (by positivity))
      rw [div_pow, ← pow_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
      field_simp) hw
  obtain ⟨g2, h2, h⟩ := mul_sound hn hf hf h
  obtain ⟨g3, h3, h⟩ := mul_sound hn h2 h2 h
  obtain ⟨g4, h4, h⟩ := mul_sound hn h3 hf h
  obtain ⟨g5, h5, h⟩ := squares_sound hn 8 h4 h
  obtain ⟨g6, h6, h⟩ := spread_sound hn ρ J h5 h
  have d := h6.digit (Nat.lt_succ_self S)
  have e : ∀ F : ℝ[X], (F * F * (F * F) * F) ^ 2 ^ 8 = F ^ (5 * 256) := fun F => by
    rw [show F * F * (F * F) * F = F ^ 5 by ring, ← pow_mul]; exact congrArg _ (by norm_num)
  rw [e, ← sum_val L fun b => monomial (sc b) ((ρ / 2 ^ 24 : ℝ) ^ sc b * (2 ^ 32 / z))] at d
  have c (N : ℕ) := count_le_coeff (fun b : ZMod L => sc b.val) (r := ρ / 2 ^ 24) (y := 2 ^ 32 / z) (by positivity) (by positivity) N hJ
  have h' := (Nat.cast_le (α := ℝ)).2 (of_decide_eq_true h)
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h'
  exact finish (N := 1280) hz' hρ' ((mul_le_mul_of_nonneg_right (c (5 * 256)) (by positivity)).trans d) h'

theorem check_24 : check 24 (fun b => min ((min b (24 - b) - 4) ^ 3) 300) 80714 16759442 95858322312 17 = true := by decide +kernel
theorem check_31 : check 31 (fun b => min ((min b (31 - b) - 6) ^ 3) 500) 123712 16766399 124375914036 17 = true := by decide +kernel

/-- The scored places, by their number after row 0. -/
def later (i : Fin (5 * 256)) : Place := ⟨256 + i, by omega⟩
theorem later_scored (i : Fin (5 * 256)) : Scored true (later i).divNat := fun h => by
  have := congrArg Fin.val h.2; simp only [later, Fin.coe_divNat] at this; omega
theorem sum_later (f : Place → ℕ) : ∑ p : Place with Scored true p.divNat, f p = ∑ i, f (later i) := by
  refine (sum_bij (fun i _ => later i) (fun i _ => mem_filter.2 ⟨mem_univ _, later_scored i⟩)
    (fun i _ j _ e => Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))) (fun p hp => ?_) fun _ _ => rfl).symm
  have : 256 ≤ p.val := by
    by_contra c
    exact (mem_filter.1 hp).2 ⟨rfl, Fin.ext (by simp only [Fin.coe_divNat, Fin.val_zero]; omega)⟩
  exact ⟨⟨p.val - 256, by omega⟩, mem_univ _, Fin.ext (by simp only [later]; omega)⟩
/-- A map of groups that is onto carries the uniform law to the uniform law. -/
theorem unif_onto {α β : Type} [Fintype α] [Fintype β] [AddCommGroup α] [AddCommGroup β] (f : α →+ β) (hf : Surjective f) : (unif α).map f = unif β := by
  refine ext_mean fun g => ?_
  choose s hs using hf
  have (b : β) : mean (unif α) (fun a => g (f a)) = mean (unif α) fun a => g (b + f a) := by
    rw [← unif_map_add (s b), mean_map, unif_map_add]; simp only [map_add, hs]
  rw [mean_map, ← mean_const (unif β) (mean (unif α) fun a => g (f a)), mean_congr _ fun b _ => this b, mean_comm]
  refine (mean_congr _ fun a _ => ?_).trans (mean_const _ _)
  conv_rhs => rw [← unif_map_add (f a), mean_map]
  simp only [add_comm]
/-- The values at the scored places of a uniform vector are uniform. -/
theorem later_unif {ρ : Row} (hc : ρ.centred = true) :
    (unif ρ.Low).map (fun b i => ((b (later i)).val : ZMod ρ.L)) = unif (Fin (5 * 256) → ZMod ρ.L) := by
  have eL (i) : ρ.Ls (later i) = ρ.L := Row.byRow_scored (hc ▸ later_scored i)
  have add {M N : ℕ+} (e : M = N) (x y : ZMod M) : (((x + y).val : ℕ) : ZMod N) = (x.val : ℕ) + (y.val : ℕ) := by subst e; simp
  refine unif_onto (AddMonoidHom.mk' (fun (b : ρ.Low) i => ((b (later i)).val : ZMod ρ.L)) fun b b' => funext fun i => add (eL i) _ _) fun v => ?_
  refine ⟨fun p => if h : 256 ≤ p.val then ((v ⟨p.val - 256, by omega⟩).val : ℕ) else 0, funext fun i => ?_⟩
  have h : 256 ≤ (later i).val := Nat.le_add_right _ _
  have e : (⟨(later i).val - 256, by have := (later i).2; omega⟩ : Fin (5 * 256)) = i := Fin.ext (Nat.add_sub_cancel_left ..)
  simp only [AddMonoidHom.mk'_apply, dif_pos h, e]
  rw [ZMod.val_cast_of_lt (by rw [eL]; exact ZMod.val_lt _), ZMod.natCast_zmod_val]

/-- J p_ok on a centred row, as a chance over 1,280 values. -/
theorem offers_eq {ρ : Row} (hc : ρ.centred = true) :
    offers ρ = ρ.J * ((unif (Fin (5 * 256) → ZMod ρ.L)).toOuterMeasure {b | ∑ i, ρ.score (b i).val ≤ ρ.S0}).toReal := by
  have e (b : ρ.Low) : ∑ p : Place with Scored ρ.centred p.divNat, ρ.score (b p).val = ∑ i, ρ.score (((b (later i)).val : ZMod ρ.L)).val := by
    refine Eq.trans ?_ ((sum_later fun p => ρ.score (b p).val).trans (sum_congr rfl fun i _ => ?_))
    · exact sum_congr (filter_congr fun p _ => by rw [hc]) fun _ _ => rfl
    · have eL : ρ.Ls (later i) = ρ.L := Row.byRow_scored (hc ▸ later_scored i)
      exact congrArg _ (ZMod.val_cast_of_lt (by rw [← eL]; exact ZMod.val_lt _)).symm
  rw [← later_unif hc, PMF.toOuterMeasure_map_apply, offers]
  exact congrArg (fun E => (ρ.J : ℝ) * ((unif ρ.Low).toOuterMeasure E).toReal) (Set.ext fun b => Iff.of_eq (congrArg (· ≤ ρ.S0) (e b)))
theorem offers_le : Offers := fun r hr t => by
  have L0 := (counts_pos r hr).2.2.1
  have e : (r.L.toPNat' : ℕ) = r.L := PNat.toPNat'_coe L0
  have h : ∃ ρ z J, check r.L (fun b => min ((r.edge b - r.d0) ^ 3) r.cap) r.S0 ρ z J = true := by
    simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    exacts [⟨_, _, _, check_24⟩, ⟨_, _, _, check_24⟩, ⟨_, _, _, check_31⟩, ⟨_, _, _, check_31⟩]
  obtain ⟨ρ, z, J, h⟩ := h
  rw [offers_eq (ρ := r.row t) rfl]
  exact RimeCapped.Rows.share_le (L := r.L.toPNat') (fun b => ∑ p, min ((r.edge (b p).val - r.d0) ^ 3) r.cap ≤ r.S0)
    (check_sound (sc := fun b => min ((r.edge b - r.d0) ^ 3) r.cap) (e ▸ h))
end RimeCapped.Levers.Rows

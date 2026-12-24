import MoulinMajority.Proof.AlgVals
import MoulinMajority.Proof.Packed.AlgFit
import MoulinHelped.Proof.Packed.AlgSeats
open Common Moulin MoulinMajority
noncomputable section
namespace MoulinHelped.Packed
open Classical Finset Moulin.Proof
variable {G : Setup} {t : Task G}

theorem slotAt_le {s : ℕ} (hs : s ≤ 127) : slotAt s ≤ 255 := by
  unfold slotAt; split_ifs <;> omega
theorem slotAt_injective : Function.Injective slotAt := fun a b h => by
  unfold slotAt at h; split_ifs at h <;> omega
theorem slot_ne_point (hG : G.Ok) (s : ℕ) (j : Party G) : slotAt s ≠ G.point j := by
  have := point_le hG j
  unfold slotAt; split_ifs <;> omega
theorem zAt_unit (hG : G.Ok) (ρ : ℕ) {e : ℕ} (he : e ≤ 255) (hne : ∀ j : Party G, G.point j ≠ e) :
    zAt G ρ e * (zAt G ρ e)⁻¹ = 1 := by
  have hP : (zAt G ρ e).1 ≠ 0 := by
    rw [zAt, Prod.fst_prod]
    refine prod_ne_zero_iff.2 fun c _ => ?_
    have h1 := point_le hG c
    have hc : (G.point c : Fp) ≠ 0 := by simpa using natCast_ne_P255 (b := 0) (by omega) (by omega) (by omega)
    have hce : (e : Fp) ≠ G.point c := natCast_ne_P255 (hne c).symm he (by omega)
    simp only [Prod.fst_sub, Prod.fst_one, Prod.fst_mul, Prod.fst_natCast, Prod.fst_inv]
    intro h; exact hce ((mul_inv_eq_one₀ hc).1 (sub_eq_zero.1 h).symm)
  have hq : (zAt G ρ e).2 ≠ 0 := by
    rw [zAt, Prod.snd_prod]
    refine prod_ne_zero_iff.2 fun c _ => ?_
    have h1 := point_le hG c
    have hc : (G.point c : Fq) ≠ 0 := by simpa using natCast_ne_q255 (b := 0) (by omega) (by omega) (by omega)
    have hce : (e : Fq) ≠ G.point c := natCast_ne_q255 (hne c).symm he (by omega)
    simp only [Prod.snd_sub, Prod.snd_one, Prod.snd_mul, Prod.snd_natCast, Prod.snd_inv]
    intro h; exact hce ((mul_inv_eq_one₀ hc).1 (sub_eq_zero.1 h).symm)
  ext
  · simp [mul_inv_cancel₀ hP]
  · simp [mul_inv_cancel₀ hq]

theorem Zs_deg (hG : G.Ok) (ht : Ok t) {s : ℕ} (hs : s < t.slots) : Deg (deg t) (Zs t s) := by
  have hw := deg_weight (x := slotAt) (s := range t.slots) (mem_range.2 hs)
  rw [card_range] at hw
  have h2 := (seat_counts ht).2.1
  refine (((hw.mul (zAt_deg hG t.committee)).smul (zAt G t.committee (slotAt s))⁻¹).mono
    (by unfold deg Task.f; omega)).of_eq fun e => ?_
  simp only [Zs, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]; ring
theorem Zs_slot (hG : G.Ok) (ht : Ok t) {s s' : ℕ} (hs : s < t.slots) (hs' : s' < t.slots) :
    Zs t s (slotAt s') = if s' = s then 1 else 0 := by
  have hk := (seat_counts ht).2.2.1
  unfold Zs
  split_ifs with h
  · subst h
    rw [weight_self255 slotAt_injective.injOn (fun a ha => slotAt_le (by simp at ha; omega)) (mem_range.2 hs'), one_mul,
      zAt_unit hG _ (slotAt_le (by omega)) fun j => (slot_ne_point hG s' j).symm]
  · rw [weight_other (Ne.symm h) (mem_range.2 hs'), zero_mul, zero_mul]
theorem Zs_corrupt (hG : G.Ok) (s : ℕ) {c : Party G} (hc : c ∈ G.members t.committee ∩ G.corrupt) : Zs t s (G.point c) = 0 := by
  unfold Zs; rw [← Z_eq, Z_corrupt hG hc, mul_zero, zero_mul]

def raw (t : Task G) (δ : Bool → Vals) (b : Bool) (e : ℕ) : Vals :=
  if b then zAt G t.committee e • δ true else fun n => ∑ s ∈ range t.slots, Zs t s e * δ false (t.slots * n + s)
theorem moveAt_raw (δ : Bool → Vals) (b : Bool) (e : ℕ) : moveAt t δ b e = cut (count t b) (raw t δ b e) := rfl
def rawL (t : Task G) (b : Bool) (e : ℕ) : (Bool → Vals) →ₗ[Twin] Vals where
  toFun δ := raw t δ b e
  map_add' δ δ' := by
    unfold raw; cases b
    · funext n; simp [mul_add, sum_add_distrib]
    · simp [smul_add]
  map_smul' a δ := by
    unfold raw; cases b
    · funext n; simp [mul_sum, mul_left_comm]
    · simp [smul_comm a]
theorem rawL_apply (b : Bool) (e : ℕ) (δ : Bool → Vals) : rawL t b e δ = raw t δ b e := rfl
theorem raw_deg (hG : G.Ok) (ht : Ok t) (δ : Bool → Vals) (b : Bool) : Deg (degree t b) (raw t δ b) := by
  cases b
  · simp only [degree, Bool.false_eq_true, ↓reduceIte]
    exact (Deg.sum (range t.slots) (g := fun s e => Zs t s e • fun n => δ false (t.slots * n + s)) fun s hs =>
      (Zs_deg hG ht (mem_range.1 hs)).map (LinearMap.toSpanSingleton Twin Vals fun n => δ false (t.slots * n + s))).of_eq
      fun e => by funext n; simp [raw, Finset.sum_apply]
  · simp only [degree, ↓reduceIte]
    exact ((zAt_deg hG t.committee).map (LinearMap.toSpanSingleton Twin Vals (δ true))).of_eq fun e => by simp [raw]
theorem raw_corrupt (hG : G.Ok) (δ : Bool → Vals) (b : Bool) {c : Party G} (hc : c ∈ G.members t.committee ∩ G.corrupt) :
    raw t δ b (G.point c) = 0 := by
  have h0 : ∀ s, Zs t s (G.point c) = 0 := fun s => Zs_corrupt hG s hc
  have hz : zAt G t.committee (G.point c) = 0 := by rw [← Z_eq]; exact Z_corrupt hG hc
  unfold raw
  cases b
  · funext n; simp [h0]
  · simp [hz]
theorem raw_slot (hG : G.Ok) (ht : Ok t) (δ : Bool → Vals) {s : ℕ} (hs : s < t.slots) :
    raw t δ false (slotAt s) = fun n => δ false (t.slots * n + s) := by
  unfold raw
  funext n
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [sum_eq_single s (fun s' hs' hne => by rw [Zs_slot hG ht (mem_range.1 hs') hs, if_neg fun h => hne h.symm, zero_mul])
    (fun h => absurd (mem_range.2 hs) h), Zs_slot hG ht hs hs, if_pos rfl, one_mul]
theorem raw_zero (δ : Bool → Vals) : raw t δ true 0 = δ true := by
  unfold raw; simp only [↓reduceIte, zAt_zero, one_smul]
theorem moveAt_deg (hG : G.Ok) (ht : Ok t) (δ : Bool → Vals) (b : Bool) : Deg (degree t b) (moveAt t δ b) :=
  ((raw_deg hG ht δ b).map (cutL (count t b))).of_eq fun _ => rfl
theorem moveAt_corrupt (hG : G.Ok) (δ : Bool → Vals) (b : Bool) {c : Party G} (hc : c ∈ G.members t.committee ∩ G.corrupt) :
    moveAt t δ b (G.point c) = 0 := by
  rw [moveAt_raw, raw_corrupt hG δ b hc]; funext n; simp [cut]
theorem moveAt_slot (hG : G.Ok) (ht : Ok t) (δ : Bool → Vals) {s : ℕ} (hs : s < t.slots) :
    moveAt t δ false (slotAt s) = cut (count t false) fun n => δ false (t.slots * n + s) := by
  rw [moveAt_raw, raw_slot hG ht δ hs]
theorem moveAt_zero (δ : Bool → Vals) : moveAt t δ true 0 = cut (count t true) (δ true) := by
  rw [moveAt_raw, raw_zero]
end MoulinHelped.Packed

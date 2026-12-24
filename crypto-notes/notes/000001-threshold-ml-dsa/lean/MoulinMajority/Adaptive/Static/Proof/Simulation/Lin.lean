-- Counterpart under static corruption: `MoulinMajority.Proof.Simulation.Lin`.
import Moulin.Proof.Signer.Whole.AlgGate
import MoulinMajority.Adaptive.Static.Proof.AlgZero
import MoulinMajority.Adaptive.Static.Proof.Simulation.ShapeLin
open Common Moulin Moulin.Proof
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Function Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open Shared.Gauss (Chal conj)
variable {G : Setup} {S : Type} [CommRing S]

theorem Lin.less {f : OutputShares → Vals} (h : Lin f) {γ : OutputShares} (hγ : f γ = 0) (o : OutputShares) : f (o - γ) = f o := by
  rw [h.map_sub, hγ, sub_zero]
theorem Lin.less_smul {f : OutputShares → Vals} (h : Lin f) {σ : OutputShares} (hσ : f σ = 0) (z : Twin) (o : OutputShares) : f (o - z • σ) = f o :=
  h.less (by rw [h.map_smul, hσ, smul_zero]) o
theorem Half.sub {π : Twin → S} {φ : OutputShares → S} (h : Half π φ) (x y : OutputShares) : φ (x - y) = φ x - φ y :=
  eq_sub_of_add_eq (by rw [← h.1, sub_add_cancel])
theorem byTry_zero {V : Type} [Zero V] {l : List ℕ} (m : ℕ) {x : ℕ → ℕ → V} (h : ∀ τ ∈ l, ∀ i, x τ i = 0) : byAttempt l m x = 0 := by
  funext k; unfold byAttempt
  cases e : l[k / m]? with
  | none => rfl
  | some τ => exact h τ (List.mem_of_getElem? e) _
theorem byTry_at {V : Type} [Zero V] {l : List ℕ} {m τ i k : ℕ} (x : ℕ → ℕ → V) (h : l[i]? = some τ) (hk : k < m) :
    byAttempt l m x (m * i + k) = x τ k := by
  unfold byAttempt
  rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hk, add_zero, h, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]; rfl
theorem idxOf?_get {l : List ℕ} {τ : ℕ} (h : τ ∈ l) : l.idxOf? τ = some (l.idxOf τ) ∧ l[l.idxOf τ]? = some τ := by
  refine ⟨?_, List.getElem?_idxOf h⟩
  induction l with
  | nil => cases h
  | cons a l ih =>
    by_cases e : a = τ
    · simp [List.idxOf?_cons, e]
    · simp [List.idxOf?_cons, e, List.idxOf_cons_ne _ e, ih ((List.mem_cons.1 h).resolve_left (Ne.symm e))]
theorem lin_signZs (c : ℕ → Option Chal) (l : List ℕ) : Lin fun o => ofQ (byAttempt l 1280 fun τ => nth (signZ c o τ)) :=
  .ofQ fun k => .byTry l 1280 (f := fun o τ => nth (signZ c o τ)) (fun τ k => .nth (half_signZ c τ) k) k

theorem both_flat {V : Type} [Zero V] (v : Both V) : both (flat v) = v := by
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
  · show flat v k = _; rw [flat, if_pos k.2, nth_fin]
  · show flat v (1280 + k) = _; rw [flat, if_neg (by omega), Nat.add_sub_cancel_left, nth_fin]
theorem slot_congr {x y : ℕ → Fp} (h : ∀ k < 2816, x k = y k) {b : ℕ} (hb : b < 11) (k : ℕ) : slot x b k = slot y b k :=
  congrArg (ntt · _) (funext fun i => h _ (by have := i.2; omega))
theorem slot_add (x y : ℕ → Fp) (b k : ℕ) : slot (x + y) b k = slot x b k + slot y b k := by
  simp only [slot, ntt, Pi.add_apply, smul_add, sum_add_distrib]
theorem slot_one (v : Both Fp) (j : Fin 5) (k : ℕ) : slot (flat v) j k = ntt (poly v.1 j) (.ofNat 256 k) :=
  congrArg (ntt · _) (funext fun i => by
    have := i.2; have := j.2
    rw [flat, if_pos (by omega), nth_eq, dif_pos (by omega)]; exact congrArg v.1 (Fin.ext (add_comm _ _)))
theorem slot_two (v : Both Fp) (j : Fin 6) (k : ℕ) : slot (flat v) (5 + j) k = ntt (poly v.2 j) (.ofNat 256 k) :=
  congrArg (ntt · _) (funext fun i => by
    have := i.2; have := j.2
    rw [flat, if_neg (by omega), nth_eq, dif_pos (by omega)]
    exact congrArg v.2 (Fin.ext (show 256 * (5 + j.val) + i.val - 1280 = i.val + 256 * j.val by omega)))
theorem sum_slots (r : Row) (x y : Both Fp) (k : Fin 256) :
    ∑ b ∈ range 11, scaleOf r b * slot (flat x) b k * slot (flat y) b (255 - k) = Up.slots r.sc1 r.sc2 x y k := by
  have e : Fin.ofNat 256 (255 - k.val) = k.rev := Fin.ext (by have := k.2; simp only [Fin.val_ofNat, Fin.val_rev]; omega)
  have e' : Fin.ofNat 256 k.val = k := Fin.ext (Nat.mod_eq_of_lt k.2)
  rw [Up.Alg.slots_apply, show (11 : ℕ) = 5 + 6 from rfl, sum_range_add, sum_range, sum_range, mul_sum, mul_sum]
  refine congrArg₂ (· + ·) (sum_congr rfl fun j _ => ?_) (sum_congr rfl fun j _ => ?_)
  · rw [slot_one, slot_one, e, e', scaleOf, if_pos j.2, mul_assoc]
  · rw [slot_two, slot_two, e, e', scaleOf, if_neg (by omega), mul_assoc]
theorem gv_true (t : Task G) (x s : Pair) {m d : ℕ → Fp} (h : ∀ k < 2816, m k + d k = flat (modP s) k) {o : OutputShares} {τ : ℕ}
    (hx : ∀ k < 2816, (o (.nonce τ) k).1 = flat (modP x) k)
    (hu : ∀ k < 256, (o (.cross τ) k).1 = ∑ b ∈ range 11, scaleOf t.row b * slot (flat (modP x)) b k * slot m b (255 - k))
    (hg : ∀ k < 128, (o .key (2816 + k)).1 = (nth (Proof.gram t.row s) k : ℤ)) (c : Chal) :
    testShare t d c τ o = (logRatio t.row x s c : ℤ) + (o (.noise τ) 0).1 := by
  have h1 : ∑ k ∈ range 256, -12 * (256 : Fp)⁻¹ * slot (nth fun j => (c j : Fp)) 0 (255 - k) * ((o (.cross τ) k).1 +
      ∑ b ∈ range 11, scaleOf t.row b * slot d b (255 - k) * slot (fun g => (o (.nonce τ) g).1) b k) =
      -12 * ((∑ i, c i * cross t.row x s i : ℤ) : Fp) := by
    rw [← Up.Alg.sum_cross t.row c x s (add_zero (modP s)), sum_range, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    have a : (256 : Fp)⁻¹ * slot (nth fun j => (c j : Fp)) 0 (255 - k) = Up.along c k := by
      rw [Up.along, slot]; congr 2
      · funext i; rw [mul_zero, zero_add, nth_fin]
      · exact Fin.ext (by have := k.2; simp only [Fin.val_ofNat, Fin.val_rev]; omega)
    have z : Up.slots t.row.sc1 t.row.sc2 (modP x) 0 k = 0 := by
      have := congrFun (Up.Alg.slots_add t.row.sc1 t.row.sc2 (modP x) 0 0) k
      rw [add_zero, Pi.add_apply] at this; exact left_eq_add.1 this
    rw [z, ← sum_slots, hu k k.2, ← sum_add_distrib, mul_assoc (-12 : Fp), a, mul_zero, add_zero, mul_assoc]
    refine congrArg _ (congrArg _ (sum_congr rfl fun b hb => ?_))
    rw [slot_congr hx (mem_range.1 hb), ← slot_congr (x := m + d) h (mem_range.1 hb), slot_add]; ring
  have h2 : ∑ k ∈ range 128, (-12 * (if k = 0 then 1 else 2) * nth (Shared.Gauss.times c (conj c)) k : ℤ) * (o .key (2816 + k)).1 =
      ∑ i, Up.onGram c i * (Proof.gram t.row s (i.castLE (by decide)) : ℤ) := by
    rw [sum_range]
    refine sum_congr rfl fun i _ => ?_
    have hi : i.val < 256 := by have := i.2; omega
    rw [hg i i.2, Up.onGram, nth_eq, nth_eq, dif_pos hi, dif_pos hi]
    push_cast; rfl
  rw [testShare, h1, h2, Up.Alg.sum_onGram, logRatio, add_assoc (∑ i, c i * cross t.row x s i), Int.cast_mul,
    Int.cast_add (∑ i, c i * cross t.row x s i), Int.cast_neg, Int.cast_ofNat]
  ring
theorem cell_lt (gr : Fp) : gr.val / 2 ^ 37 < 120 := by have := gr.val_lt; unfold Moulin.P at this; omega
theorem sum_hot (r : Row) (y gr : Fp) : ∑ j ∈ range 120 with Admitted r y j, hotOf gr j = if Accepts r y gr then 1 else 0 := by
  rw [sum_congr rfl (g := fun j => if gr.val / 2 ^ 37 = j then 1 else 0) fun j hj => show hotOf gr j = _ from
    if_congr (and_iff_right (mem_range.1 (mem_filter.1 hj).1)) rfl rfl, sum_ite_eq]
  exact if_congr (by rw [mem_filter, mem_range, and_iff_right (cell_lt gr)]; rfl) rfl rfl

def leastOf (s : Finset (Party G)) (f : ℕ) : Finset (Party G) := (((s \ G.corrupt).sort (· ≤ ·)).take (f + 1)).toFinset
theorem leastOf_subset (s : Finset (Party G)) (f : ℕ) : leastOf s f ⊆ s \ G.corrupt := fun _ h =>
  (mem_sort _).1 (List.mem_of_mem_take (List.mem_toFinset.1 h))
theorem leastOf_card {s : Finset (Party G)} {f : ℕ} (h : f + 1 ≤ #(s \ G.corrupt)) : #(leastOf s f) = f + 1 := by
  rw [leastOf, List.toFinset_card_of_nodup ((sort_nodup _ _).sublist (List.take_sublist _ _)), List.length_take, length_sort]; omega
theorem total_congr {s : Finset (Party G)} {f : ℕ} {v v' : Party G → OutputShares} {x x' : Output} (h : ∀ j ∈ s \ G.corrupt, v j x = v' j x') :
    secretOf s f v x = secretOf s f v' x' := by
  simp only [secretOf, through, Finset.sum_apply, Pi.smul_apply]
  exact sum_congr rfl fun j hj => by rw [h j (leastOf_subset s f hj)]
theorem total_add (s : Finset (Party G)) (f : ℕ) (v v' : Party G → OutputShares) : secretOf s f (v + v') = secretOf s f v + secretOf s f v' := by
  simp only [secretOf, through, Pi.add_apply, smul_add, sum_add_distrib]
theorem sum_weight_Z (hG : G.Ok) {ρ : ℕ} {s : Finset (Party G)} (hs : s ⊆ G.members ρ) (hf : G.f ρ + 1 ≤ #s) :
    ∑ j ∈ s, weight G.point s j 0 * vanishing ρ j = 1 :=
  (through_deg ((point_injOn hG ρ).mono hs) (fun j _ => (point_le hG j).2) hf (zAt_deg hG ρ) 0).trans (zAt_zero ρ)
theorem total_Z (hG : G.Ok) {ρ : ℕ} {s : Finset (Party G)} (hs : s ⊆ G.members ρ) (hf : G.f ρ + 1 ≤ #(s \ G.corrupt)) (σ : OutputShares) :
    secretOf s (G.f ρ) (fun j => vanishing ρ j • σ) = σ := by
  have := sum_weight_Z hG (((leastOf_subset s (G.f ρ)).trans sdiff_subset).trans hs) (leastOf_card hf).ge
  show ∑ j ∈ leastOf s (G.f ρ), weight G.point (leastOf s (G.f ρ)) j 0 • vanishing ρ j • σ = σ
  simp only [smul_smul]; rw [← sum_smul, this, one_smul]
theorem honest_count (hG : G.Ok) {ρ : ℕ} {s : Finset (Party G)} (hs : s ⊆ G.members ρ) (hf : 2 * G.f ρ + 1 ≤ #s) :
    G.f ρ + 1 ≤ #(s \ G.corrupt) := by
  have h1 := card_sdiff_add_card_inter s G.corrupt
  have h2 : #(s ∩ G.corrupt) ≤ #(G.members ρ ∩ G.corrupt) := card_le_card (inter_subset_inter_right hs)
  have h3 := (hG.2 ρ).2.1
  omega
theorem Z_unit (hG : G.Ok) {ρ : ℕ} {j : Party G} (hj : j ∈ G.members ρ \ G.corrupt) : (vanishing ρ j).1 ≠ 0 ∧ (vanishing ρ j).2 ≠ 0 := by
  have hj' := mem_sdiff.1 hj
  have ne {c : Party G} (hc : c ∈ G.members ρ ∩ G.corrupt) : c ≠ j := fun e => hj'.2 (e ▸ (mem_inter.1 hc).2)
  have le (a : Party G) (_ : a ∈ G.members ρ) := (point_le hG a).2
  constructor
  · rw [vanishing, Prod.fst_prod]
    refine prod_ne_zero_iff.2 fun c hc e => ne hc (injOn_P (point_injOn hG ρ) le (mem_inter.1 hc).1 hj'.1 ?_)
    have u := congrArg Prod.fst (natCast_mul_inv (point_le hG c).1 (point_le hG c).2)
    change (G.point c : Fp) * (G.point c : Fp)⁻¹ = 1 at u
    change 1 - (G.point j : Fp) * (G.point c : Fp)⁻¹ = 0 at e
    show (G.point c : Fp) = G.point j
    linear_combination (G.point c : Fp) * e + (G.point j : Fp) * u
  · rw [vanishing, Prod.snd_prod]
    refine prod_ne_zero_iff.2 fun c hc e => ne hc (injOn_q (point_injOn hG ρ) le (mem_inter.1 hc).1 hj'.1 ?_)
    have u := congrArg Prod.snd (natCast_mul_inv (point_le hG c).1 (point_le hG c).2)
    change (G.point c : Fq) * (G.point c : Fq)⁻¹ = 1 at u
    change 1 - (G.point j : Fq) * (G.point c : Fq)⁻¹ = 0 at e
    show (G.point c : Fq) = G.point j
    linear_combination (G.point c : Fq) * e + (G.point j : Fq) * u
end MoulinMajority.Adaptive

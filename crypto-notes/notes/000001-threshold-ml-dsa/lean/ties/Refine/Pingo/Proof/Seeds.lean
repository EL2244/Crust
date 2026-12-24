import Refine.Pingo.Proof.Seeds.Points
import Refine.Pingo.Proof.Seeds.Model
import Refine.Pingo.Proof.Seeds.Make
import Pingo.Masks.Main
/-! # Values from seeds -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Finset Sd
variable {T f : ℕ} {π : Places T F} {s : seeds.Seeds} {j : Fin T} {g : Sets T f → ℕ} {σ : Sets T f → Bytes}

/-- The points of the masks under a label and an input, over the sets that q does not name. -/
def PointsOf (π : Places T F) (j : Fin T) (g : Sets T f → ℕ) (σ : Sets T f → Bytes) (q : Sets T f → Prop) (l : String) (x : Bytes)
    (m : List ℕ) (n : ℕ) (p : seeds.Points) : Prop :=
  Holds p.ints.val ((List.range m.length).map fun e => π.point (fun U => if q U then 0 else (piece (seeded l (σ U) (g U) x) m e : F)) j) ∧
  Holds p.fields.val ((List.range n).map fun e => π.point (fun U => if q U then 0 else element (seeded l (σ U) (g U) x) m e) j)

theorem points_summed {ls} (h : Listed π s j g σ ls) {p q} (hp : ∀ i (hi : i < ls.length), p i ↔ ¬ q ls[i]) (z : seeds.Sums) {l x} (m : Slice U8)
    (n : Usize) (hl : m.length < 2 ^ 16) (hz : Summed z.weighed.val s p (weightOf s) (fun i => bitsOf (flowOf s l x i)) (nats m.val) n.val) :
    seeds.Seeds.points_of s z m n ⦃ PointsOf π j g σ q l x (nats m.val) n.val ⦄ := by
  refine spec_mono (points_of_spec s z m n hl hz.1.ge) fun r hr => ⟨?_, ?_⟩
  · rw [nats_length, ← List.map_congr_left fun e he => (congrArg (fun y : ℤ => (y : F) * fe s.unscale)
      (hz.2.1 e (by simpa using he))).trans (h.point hp l x fun u => piece u (nats m.val) e)]
    exact hr.1
  · have : ∀ e ∈ List.range n.val, (elAt (sumAt z.weighed.val) (nats m.val) e : F) * fe s.unscale =
        π.point (fun U => if q U then 0 else element (seeded l (σ U) (g U) x) (nats m.val) e) j := fun e he => by
      rw [hz.2.2 e (by simpa using he), h.point hp l x fun u => Masks.number (bitsOf u) (64 * span (nats m.val) e) 255]
      simp only [number_element]
    rw [← List.map_congr_left this]
    exact hr.2

theorem plain_bound (wf : Wf s) {v p st n} (m : Slice U8) (hm : ∀ k ∈ m.val, k.val ≤ 63) (hz : Summed v s p (fun _ => 1) st (nats m.val) n) :
    ∀ e < m.length, |intAt (sumAt v) (nats m.val) e| < 2 ^ 127 := fun e he => by
  have he' : e < m.val.length := he
  have k : (nats m.val)[e]! + 43 ≤ 106 := by rw [nats_bang _ _ he']; have := hm _ (List.getElem_mem he'); omega
  rw [hz.2.1 e (by simpa using he)]
  refine (abs_sum_le_sum_abs _ _).trans_lt (lt_of_le_of_lt (sum_le_card_nsmul _ _ (17 * 2 ^ 106) fun i _ => ?_) ?_)
  · rw [one_mul]
    exact (Masks.range _ _ _).le.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) k) (by norm_num))
  · have := (card_filter_le (range s.sets.length) p).trans (by simpa using wf.count : #(range s.sets.length) ≤ 2 ^ 16)
    rw [nsmul_eq_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Int.ofNat_le.2 this) (by norm_num)) (by norm_num)
theorem plain_values {ls} (h : Listed π s j g σ ls) {p} (hp : ∀ i < ls.length, p i ↔ ¬ False) {v l x m n}
    (hz : Summed v s p (fun _ => 1) (fun i => bitsOf (flowOf s l x i)) m n) :
    (∀ e < m.length, intAt (sumAt v) m e = value (without j fun U => piece (seeded l (σ U) (g U) x) m e)) ∧
    ∀ e < n, (elAt (sumAt v) m e : F) = value (without j fun U => element (seeded l (σ U) (g U) x) m e) := by
  refine ⟨fun e he => ?_, fun e he => ?_⟩
  · rw [hz.2.1 e he, value_without]
    exact (h.plain (q := fun _ => False) hp l x fun u => piece u m e).trans (by simp only [if_false])
  · rw [hz.2.2 e he, h.plain (q := fun _ => False) hp l x fun u => Masks.number (bitsOf u) (64 * span m e) 255, value_without, Int.cast_sum]
    simp only [if_false, number_element]

variable (hx : Laws) (hw : Words64) (h : IsSeeds π s j g σ) {t : Str} {l : String} (ht : Named t l) (x m : Slice U8) (n : Usize)
  (hi : x.length ≤ 95) (hm : ∀ k ∈ m.val, k.val ≤ 63) (hl : m.length < 2 ^ 16) (hn : n.val < 2 ^ 16)
include hx hw h ht hi

theorem common_spec : seeds.Seeds.common s t x ⦃ r => Is r (π.point (fun U => element (seeded l (σ U) (g U) (bytes x.val)) [] 0) j) ⦄ := by
  obtain ⟨wf, ls, hs⟩ := h.listed
  unfold seeds.Seeds.common
  simp only [lift, bind_tc_ok]
  have e : (Std.Array.empty U8).to_slice.val = [] := List.eq_nil_of_length_eq_zero (by simp)
  step with sums_spec hx hw s wf false 0#u32 ht x (Std.Array.empty U8).to_slice 1#usize hi (by simp only [e]; simp) (by simp) (by simp) as ⟨z, hz, _⟩
  step with points_summed hs (q := fun _ => False) (by simp) z _ 1#usize (by simp) hz as ⟨p, hp⟩
  have len : 0 < p.fields.val.length := by rw [hp.2.length]; simp
  step as ⟨r, hr⟩
  have := hp.2.get 0 len
  rw [e] at this
  simpa [hr, nats] using this

include hm hl hn
theorem points_spec (i : Fin T) (o : Usize) (ho : o.val = i) :
    seeds.Seeds.points s o t x m n ⦃ PointsOf π j g σ (i ∈ ·.1) l (bytes x.val) (nats m.val) n.val ⦄ := by
  obtain ⟨wf, ls, hs⟩ := h.listed
  have hT : T ≤ 17 := h.2.2.2.2.1
  have := i.2
  unfold seeds.Seeds.points
  step as ⟨b, hb, _⟩
  have vb : b.val = 2 ^ i.val := by
    rw [hb, ho, Nat.one_shiftLeft]
    exact Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.pow_lt_pow_right (by norm_num) (show i.val < 32 by omega)) (by simp [U32.size, U32.numBits]))
  step with sums_spec hx hw s wf false b ht x m n hi hm hl hn as ⟨z, hz, _⟩
  exact points_summed hs (fun k hk => by rw [hs.set k hk, vb, and_word]) z m n hl hz

theorem known_spec : seeds.Seeds.known s t x m n ⦃ r =>
    ints r.ints.val = (List.range m.length).map (fun e => value (without j fun U => piece (seeded l (σ U) (g U) (bytes x.val)) (nats m.val) e)) ∧
    Holds r.fields.val ((List.range n.val).map fun e => value (without j fun U => element (seeded l (σ U) (g U) (bytes x.val)) (nats m.val) e)) ∧
    PointsOf π j g σ (fun _ => False) l (bytes x.val) (nats m.val) n.val r.points ⦄ := by
  obtain ⟨wf, ls, hs⟩ := h.listed
  unfold seeds.Seeds.known
  step with sums_spec hx hw s wf true 0#u32 ht x m n hi hm hl hn as ⟨z, hz, hz'⟩
  have z1 := hz'.1
  step with points_summed hs (q := fun _ => False) (by simp) z m n hl hz as ⟨p, hp⟩
  rw [extentOf, nats_length] at z1
  have bound := plain_bound wf m hm hz'
  obtain ⟨v1, v2⟩ := plain_values hs (by simp) hz'
  step with known_ints z m hl (le_trans (Nat.le_add_right _ _) z1.ge) bound _ (with_capacity_val _) as ⟨z', v, a, k1, k2, k3⟩
  subst k1
  step with known_fields z' n a (k2 ▸ z1.ge) _ (with_capacity_val _) as ⟨v3, k4⟩
  refine ⟨k3.trans (List.map_congr_left fun e he => v1 e (by simpa using he)), ?_, hp⟩
  rw [← List.map_congr_left fun e he => v2 e (List.mem_range.1 he)]
  simpa only [elAt, nats_length, k2] using k4

omit hx hw h ht hi hm hl hn in
theorem masked : Laws → Masked := by
  intro hx hw T f π s j g σ _ h t l x m n ht hi hm hl hn
  refine ⟨spec_mono (known_spec hx hw h ht x m n hi hm hl hn) fun r hr => ⟨hr.1, hr.2.1, ?_⟩, fun i o ho => ?_, common_spec hx hw h ht x hi⟩
  · simpa only [PointsOf, point_without, if_false, nats_length] using hr.2.2
  · refine spec_mono (points_spec hx hw h ht x m n hi hm hl hn i o ho) fun r hr => ?_
    have e : ∀ P : Sets T f → F, without i P = fun U => @ite _ (i ∈ U.1) (propDecidable _) 0 (P U) := fun P => by
      funext U; rw [without]; congr
    simpa only [PointsOf, nats_length, e] using hr

end Refine.Pingo

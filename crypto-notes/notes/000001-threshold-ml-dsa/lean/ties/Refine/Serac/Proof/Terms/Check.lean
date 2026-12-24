import Refine.Serac.Proof.Terms.Rings
import Refine.Serac.Statement.Terms.First
/-! # Check is the model's test -/
noncomputable section
namespace Refine.Serac.Terms.Proof
open Aeneas.Std Rust serac Refine.SeedEngine Classical Finset
open serac.profile (Profile)
open Refine.NunatakCores (block inSlot slotF byPlace)
open Refine.SeedEngine.Proof Refine.SeedEngine.Proof.Rings Refine.Serac.Proof
open Fips204 (Rq ntt)
open _root_.MoulinCores (Place)
variable {p : Profile}

theorem range_blocks (n m : ℕ) : (List.range m).flatMap (fun b => (List.range n).map (b * n + ·)) = List.range (m * n) := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.range_succ, List.flatMap_append, ih, Nat.succ_mul, List.range_add]; simp
theorem lanes_one (hp : Row p) (h : slots p = 1) : lanes p 0 = List.range 6144 := by
  have all : inSlot p.cores (block p.cores) 0 = List.range (block p.cores) := List.filter_eq_self.2 fun l _ => by
    have := hp.cores.slotOf_lt (n := block p.cores) (.inr rfl) l
    simp only [slots] at h
    simp only [decide_eq_true_eq]
    omega
  rw [lanes, all, range_blocks, Nat.mul_assoc, hp.cores.block_eq.1]
theorem top_tag (hp : Row p) (h : slots p = 1) (χ : Fin (slots p - 1 + 1) × Fin 24 → K) (top : ℕ) :
    ∑ e : Place × Fin 4, (∑ g, χ g * alongBits p g.1.val g.2.val e) * ((top.testBit (1536 * e.2.val + e.1.val)).toNat : K) =
      dot ((List.range 24).map (entry₂ χ 0)) ((List.range 24).map fun i => digits gen (top / 2 ^ (256 * i) % 2 ^ 256)) := by
  have one (e : Place × Fin 4) : ∑ g, χ g * alongBits p g.1.val g.2.val e = ∑ g : Fin 24, entry₂ χ 0 g.val * alongBits p 0 g.val e := by
    rw [Fintype.sum_prod_type, sum_eq_single 0 (fun s _ ne => absurd (Fin.ext (by have := s.2; simp only [Fin.val_zero]; omega)) ne) (by simp)]
    exact sum_congr rfl fun g _ => by rw [entry₂_of_lt _ (Nat.succ_pos _) g.2]; rfl
  simp only [one, sum_mul]
  rw [sum_lanes hp fun n => ((top.testBit n).toNat : K), lanes_one hp h, List.length_range, dot_range, show 6144 = 256 * 24 by norm_num, sum_blocks]
  refine sum_congr rfl fun g hg => ?_
  rw [digits_eq _ (Nat.mod_lt _ (Nat.two_pow_pos 256)), mul_sum]
  refine sum_congr rfl fun a ha => ?_
  have := mem_range.1 hg
  have := mem_range.1 ha
  rw [show (256 * g + a) / 256 = g by omega, show (256 * g + a) % 256 = a by omega, getElem!_pos _ _ (by rw [List.length_range]; omega),
    List.getElem_range, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, decide_eq_true this, Bool.true_and, add_comm a]
  ring
theorem slot_low (δ : ℕ → Fq) (g : Fin 256) : slotF (byPlace 5 0) ((byPlace 6 δ).map ntt) g.val =
    ∑ r ∈ range 6, inF (ntt (Vector.ofFn fun k : Fin 256 => δ (256 * r + k.val)))[g] * genF ^ (5 + r) := by
  have c (x : Fq) : ((x.val : ℕ) : F) = inF x := by rw [inF, ← map_natCast (AdjoinRoot.of _), ZMod.natCast_zmod_val]
  rw [slotF, fOf_eq, List.length_map, List.length_append, Vector.length_toList, Vector.length_toList, sum_range_add, sum_eq_zero, zero_add]
  · refine sum_congr rfl fun r hr => ?_
    have := mem_range.1 hr
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_append_right (by simp), c]
    simp [byPlace]
  · intro r hr
    have := mem_range.1 hr
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_append_left (by simpa), c]
    simp [byPlace, inF]
theorem low_tag (χ : Fin 256 → F) (δ : ℕ → Fq) : ∑ i : Place, (∑ g, χ g * atRoots g i) * inF (δ i.val) =
    dot (List.ofFn χ) ((List.range 256).map (slotF (byPlace 5 0) ((byPlace 6 δ).map ntt))) := by
  rw [regroup, show List.ofFn χ = (List.range 256).map (entry χ) from List.ext_getElem (by rw [List.length_ofFn, List.length_map, List.length_range]) fun i h _ => by
    rw [List.getElem_ofFn, List.getElem_map, List.getElem_range, entry_of_lt], dot_range, sum_range]
  exact sum_congr rfl fun g _ => by rw [sum_roots, slot_low, entry_val]

theorem checks_holds : First.Checks := fun π sh M χ k lead μ v mine sums hs first views top low => by
  have hp := hs.group.row
  have bit (b : Bool) : (((b.toNat : ZMod 2).val : ℕ) : K) = b.toNat := by cases b <;> simp [ZMod.val_one]
  have a := low_tag χ.2 fun l => (k.low[l]! : ℕ)
  have b := top_tag hp (hp.first first).2.2.1 χ.1 k.top
  have a' : ∑ i, (First.R sh M).weighLow χ i * (First.R sh M).upLow (v.low i - μ i) =
      ∑ i : Place, (∑ g, χ.2 g * atRoots g i) * inF (k.low[i.val]! : ℕ) :=
    sum_congr rfl fun i _ => by rw [views.2.1 i, add_sub_cancel_right]; rfl
  have b' : ∑ e, (First.R sh M).weighTop χ e * (First.R sh M).upTop ((First.R sh M).digitsOf lead v.top e) = ∑ e : Place × Fin 4,
      (∑ g, χ.1 g * alongBits sh.group.profile g.1.val g.2.val e) * ((k.top.testBit (1536 * e.2.val + e.1.val)).toNat : K) :=
    sum_congr rfl fun e _ => by rw [← bit, ← views.2.2.2 e.1 e.2]; rfl
  rw [Check, ← top, ← low, ← a, ← b, ← a', ← b', add_comm sums, MoulinCores.Wire.First.tagOf, Prod.ext_iff, Prod.fst_add, Prod.snd_add]

end Refine.Serac.Terms.Proof

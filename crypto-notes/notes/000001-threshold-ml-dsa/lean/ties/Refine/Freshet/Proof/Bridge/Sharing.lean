import Refine.Freshet.Proof.Bridge.Passes
import Freshet.Witness.HonestRun
/-! # Sharing, hiding, honest dealings and rows -/
noncomputable section
namespace Refine.Freshet.Prepare.Sharing
open Common Rust Classical Spec Polynomial _root_.Freshet Finset
open Refine.RangeKeys (list_ext! range_map_get cut_get append_get! take_get! drop_get! lagrange_length cut_length pack_length unpack_pack)
open Refine.RangeKeys.Bridge (blend_get blend_length points_get ofFn_get flatMap_range flatten_get flatten_length cut_flatten bind_ok)
open Refine.RangeKeys.Spec (Vals cut zeros inner lagrange points blend seedBytes pack packedLen addVals subVals)
open _root_.Freshet.Witness.HonestRun (shareOf_eq_eval sharePoly bpt bval bpt_injective)

/-- What a slot holds of a lot is the model's value at that slot. -/
theorem atSlot_eq {St : Views.Setting} (t : Lot) (s : Setting) (hν : St.ν = s.slots) (hG : St.Gp = s.groups) (u : Fin St.ν)
    (k : Fin (St.Gp * 256)) : (t.atSlot s u)[k.val]! = Views.slotVal (modq t.x.1) k.divNat u k.modNat := by
  have hk := k.isLt
  rw [Lot.atSlot, range_map_get _ (by rw [Setting.width, ← hG]; omega), Views.slotVal, ← hν, Fin.coe_divNat]
  generalize modq t.x.1 = v
  generalize k.val / 256 * St.ν + u.val = m
  split
  · rename_i c
    rw [← ofFn_get v]
    exact congrArg (fun j : ℕ => (List.ofFn v)[j]!) (Nat.add_comm ..)
  · rw [getElem!_neg _ _ (by rw [List.length_ofFn]; omega)]; rfl

/-- The values of polynomials of degree e with the lot at the slots are the model's shares. -/
theorem shareOf_poly {St : Views.Setting} (q : St.N + St.ν < Common.q) (v : Vec 5 Fq) (L : ℕ → Fq[X])
    (hd : ∀ k, (L k).natDegree < St.ν + St.C.card)
    (hs : ∀ u (k : Fin (St.Gp * 256)), (L k).eval (Views.slotq (St := St) u) = Views.slotVal v k.divNat u k.modNat) (l : Fin St.N) :
    (fun k : Fin (St.Gp * 256) => (L k).eval (Views.ptq l)) = Views.shareOf v (fun c k => (L k).eval (Views.ptq c.1)) l := by
  funext k
  rw [shareOf_eq_eval q, sharePoly, ← Lagrange.eq_interpolate_of_eval_eq (f := L k) _ (bpt_injective q).injOn]
  · rw [card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
    exact degree_le_natDegree.trans_lt (Nat.cast_lt.2 (hd k))
  · rintro (u | c) -
    · exact hs u k
    · rfl

theorem shares_all (O : Oracles) : Shares O := fun Y m a y => by
  intro g hC hd s d
  have h : Shared O g s y.keys.secrets d := (drew_facts hd).1
  have hs : g.s.Ok := hd.1
  obtain ⟨-, -, -, -, -, s1, s2, -, dg, -⟩ := hs.sizes
  refine ⟨fun k hk => ?_, fun b hb => ?_⟩
  · obtain ⟨L, h1, h2, h3⟩ := blend_poly (lowBase_facts hs s.me).1 (lowBase_facts hs s.me).2 d.low k
    exact ⟨L, h1, h2 0 (by omega), fun l => h3 _ _ _ _ (hk.trans_eq (h.lowRow 0 (by omega)).symm) (Nat.zero_add _)⟩
  · choose L h1 h2 h3 using fun k : ℕ => blend_poly (highBase_facts hs s.me).1 (highBase_facts hs s.me).2 d.high (g.s.width * b + k)
    have q : Y.St.N + Y.St.ν < Common.q := by
      have : Y.s.n ≤ 128 := hs.2
      have : Y.s.slots ≤ 5 := s2
      show Y.s.n + Y.s.slots < 8380417
      omega
    have hk : ∀ k : Fin (g.s.groups * 256), k.val < g.s.width := fun k => k.isLt.trans_eq (mul_comm ..)
    have := Nat.mul_le_mul_left g.s.width (Nat.succ_le_of_lt hb)
    rw [Nat.mul_succ] at this
    refine ⟨_, fun l => Eq.trans (funext fun k => ?_) (shareOf_poly q _ L (fun k => (h1 k).trans_lt ?_) (fun u k => ?_) l)⟩
    · have := hk k
      exact h3 _ _ _ _ _ (by rw [h.highRow 0 (by omega), Shape.high]; exact Nat.lt_add_right _ (by omega)) (Nat.zero_add _)
    · show Y.s.degree < Y.s.slots + Y.C.card
      have : Y.s.degree + 1 = Y.s.f + Y.s.slots := dg
      omega
    · have hu : u.val < g.s.slots := u.isLt
      have := h2 k u (by omega)
      rw [Group.highBase, append_get!, slotPoints_length, if_pos hu, slotPoints, range_map_get _ hu, h.slots _ hu b hb k (hk k)] at this
      exact this.trans (atSlot_eq (St := Y.St) _ _ rfl rfl u k)

variable [Lock]
/-- Values mod q read in the lock's field, as a map of rings. -/
def toF : Fq →+* F where
  toFun := inF
  map_one' := by simpa using inF_cast 1
  map_zero' := by simpa using inF_cast 0
  map_mul' := inF_mul
  map_add' := inF_add
theorem ofVals_eq (v : Vals) (a : ℕ) : ofVals v a = ∑ k ∈ range 9, toF v[a + k]! * U ^ k := rfl
/-- Weighted sums of words give weighted sums of elements. -/
theorem ofVals_sum {v : Vals} {a n : ℕ} {w : ℕ → Fq} {u : ℕ → Vals} {b : ℕ}
    (h : ∀ k < 9, v[a + k]! = ∑ j ∈ range n, w j * (u j)[b + k]!) : ofVals v a = ∑ j ∈ range n, toF (w j) * ofVals (u j) b := by
  simp only [ofVals_eq, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  rw [h k (mem_range.1 hk), map_sum, sum_mul]
  exact sum_congr rfl fun j _ => by rw [map_mul, mul_assoc]
/-- The Lagrange weights mod q are those of the lock's field. -/
theorem toF_lagrange {B : List ℕ} (hB : B.Nodup) (z : ℕ) {j : ℕ} (hj : j < B.length) :
    toF (lagrange (points B) z)[j]! = Locks.lag (fun i : ℕ => (i : F)) B.toFinset B[j]! z := by
  rw [lagrange, points_length, range_map_get _ hj, map_mul, map_inv₀, map_prod, map_prod, ← div_eq_mul_inv, ← prod_div_distrib, Locks.lag]
  refine prod_bij (fun k _ => B[k]!) (fun k hk => ?_) (fun k hk k' hk' e => ?_) (fun x hx => ?_) fun k _ => ?_
  · obtain ⟨a, b⟩ := mem_erase.1 hk
    have b := mem_range.1 b
    rw [getElem!_pos B k b, getElem!_pos B j hj]
    exact mem_erase.2 ⟨fun e => a (hB.getElem_inj_iff.1 e), List.mem_toFinset.2 (List.getElem_mem _)⟩
  · have b := mem_range.1 (mem_erase.1 hk).2; have b' := mem_range.1 (mem_erase.1 hk').2
    rw [getElem!_pos B k b, getElem!_pos B k' b'] at e
    exact hB.getElem_inj_iff.1 e
  · obtain ⟨a, b⟩ := mem_erase.1 hx
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.1 b)
    exact ⟨k, mem_erase.2 ⟨fun e => a (by subst e; rw [getElem!_pos B k hk]), mem_range.2 hk⟩, getElem!_pos B k hk⟩
  · simp only [points_get, map_sub, map_natCast]
theorem sum_places {B : List ℕ} (hB : B.Nodup) (f : ℕ → F) : ∑ b ∈ B.toFinset, f b = ∑ m ∈ range B.length, f B[m]! := by
  rw [List.sum_toFinset _ hB, sum_range, ← Fin.sum_univ_getElem, ← Fin.sum_congr' _ (List.length_map f).symm]
  exact sum_congr rfl fun m _ => by simp

theorem rows_all (O : Oracles) : Rows O := by
  refine ⟨fun g y x out hd e => ?_, fun g x base r a j hs hb ha h => ?_⟩
  · intro s a ha l
    have h : Shared O g s y.keys.secrets y.dealing := (drew_facts hd).1
    obtain ⟨nd, len⟩ := lowBase_facts hd.1 s.me
    obtain ⟨-, -, -, -, -, -, -, -, e⟩ := seal_ok e
    have e : x.held.rows = coefficients y.dealing.low (g.lowBase s.me) (s.shape.locksAt g) (36 * s.shape.views) := e
    rw [ofVals_sum (n := g.s.f + 1) (w := fun e => (l : Fq) ^ e) (u := (x.held.rows[·]!)) (b := a) fun k hk => ?_, Locks.evalRow, sum_range]
    · exact sum_congr rfl fun e _ => by rw [map_pow, map_natCast, mul_comm]
    · obtain ⟨L, h1, h2, h3⟩ := blend_poly nd len y.dealing.low (s.shape.locksAt g + (a + k))
      rw [Dealing.lowAt, h3 _ _ _ _ (by rw [h.lowRow 0 (by omega), Shape.low]; exact Nat.lt_add_right _ (by omega)) (by omega),
        eval_eq_sum_range' (Nat.lt_succ_of_le h1)]
      refine sum_congr rfl fun i hi => ?_
      have hi : i < (g.lowBase s.me).length := len ▸ mem_range.1 hi
      have l1 : (toCoefficients (g.lowBase s.me)).length = (g.lowBase s.me).length := by simp [toCoefficients]
      rw [e, coefficients, getElem!_pos _ i (by rw [List.length_map, l1]; exact hi), List.getElem_map, blend_get _ _ _ (by omega),
        ← getElem!_pos _ i (l1 ▸ hi), ← coeff_eq nd (by omega) hi, mul_comm,
        show (toCoefficients (g.lowBase s.me))[i]!.length = (g.lowBase s.me).length by
          rw [toCoefficients, range_map_get _ hi, List.length_map, List.length_range]]
      exact congrArg _ (sum_congr rfl fun j hj => by rw [h2 j (len ▸ mem_range.1 hj)])
  · have nd : base.Nodup := hb.1.imp Nat.ne_of_lt
    rw [ofVals_sum (n := base.length) (w := ((lagrange (points base) j)[·]!)) (u := fun m => x.held.low[base[m]! - 1]!)
      (b := x.session.shape.locksAt g + a) fun k hk => ?_, Locks.dealt, sum_places nd]
    · refine sum_congr rfl fun m hm => ?_
      have hm := mem_range.1 hm
      rw [toF_lagrange nd j hm, h _ (by rw [getElem!_pos base m hm]; exact List.getElem_mem _)]
    · rw [DealEchoed.column, blend_get _ _ _ (by omega), lagrange_length, points_length]
      refine sum_congr rfl fun m hm => ?_
      have hm := mem_range.1 hm
      rw [rowsAt, getElem!_pos (base.map _) m (by simpa using hm), List.getElem_map, getElem!_pos base m hm, add_assoc]

end Refine.Freshet.Prepare.Sharing

namespace Refine.Freshet.Prepare
open Spec

theorem shares (O : Oracles) : Shares O := Sharing.shares_all O
theorem hides : Hides := Sharing.hides_all
theorem passes (O : Oracles) : Passes O := Sharing.passes_all O
theorem rows [Lock] (O : Oracles) : Rows O := Sharing.rows_all O

end Refine.Freshet.Prepare

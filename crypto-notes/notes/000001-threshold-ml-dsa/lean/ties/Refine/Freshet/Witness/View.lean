import Refine.Freshet.Statement.Live
import Refine.Freshet.Witness.View.Votes
import Freshet.Witness.HonestRun
/-! # An honest view -/
noncomputable section
namespace Refine.Freshet.Code
open Common Rust Spec Classical Polynomial _root_.Freshet View Witness.HonestRun
variable [Lock] {Y : Setting}

/-- The shares of a lot lie on polynomials of degree e with the lot at the slots. -/
theorem shared (ok : Y.Ok) (v : Vec 5 Fq) (coins : Y.St.C → Share Y) : ∃ r : ℕ → Fq[X], (∀ k, (r k).natDegree ≤ Y.s.degree) ∧
    (∀ i : Fin (5 * 256), (r (256 * (i.divNat / Y.s.slots) + i.modNat)).eval (slot (i.divNat % Y.s.slots)) = v i) ∧
    ∀ (i : Party Y) k, Views.shareOf v coins i k = (r k).eval ((i.val + 1 : ℕ) : Fq) := by
  have sz := ok.1.sizes
  have small : Y.St.N + Y.St.ν < q := by
    have := ok.1.2
    show Y.s.n + Y.s.slots < 8380417
    omega
  refine ⟨fun k => if h : k < Y.St.Gp * 256 then sharePoly v coins ⟨k, h⟩ else 0, fun k => ?_, fun i => ?_, fun i k => ?_⟩ <;>
    beta_reduce
  · split_ifs with h
    · have d := Lagrange.degree_interpolate_le (s := Finset.univ) (r := bval v coins ⟨k, h⟩) (bpt_injective small).injOn
      rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_coe, show Y.St.C.card = Y.s.f from ok.2.1,
        Nat.add_comm] at d
      exact natDegree_le_of_degree_le d
    · exact natDegree_zero.trans_le (Nat.zero_le _)
  · have lt : 256 * (i.divNat / Y.s.slots) + i.modNat < Y.St.Gp * 256 := (Found.place_lt i).trans_eq (Nat.mul_comm ..)
    have m := i.modNat.isLt
    have u : i.divNat % Y.s.slots < Y.St.ν := Nat.mod_lt _ (by omega)
    have e : (256 * (i.divNat / Y.s.slots) + i.modNat) / 256 * Y.s.slots + i.divNat % Y.s.slots = i.divNat := by
      rw [show (256 * (i.divNat / Y.s.slots) + i.modNat) / 256 = i.divNat / Y.s.slots by omega, Nat.div_add_mod']
    rw [dif_pos lt, sharePoly, show slot (i.divNat % Y.s.slots) = bpt (St := Y.St) (.inl ⟨_, u⟩) from rfl,
      Lagrange.eval_interpolate_at_node _ (bpt_injective small).injOn (Finset.mem_univ _), bval, Sum.elim_inl, Views.slotVal,
      dif_pos (by exact e.trans_lt i.divNat.isLt)]
    conv_rhs => rw [← fpf_eta i]
    exact congrArg (fun j => v (finProdFinEquiv j)) (Prod.ext (Fin.ext e) (Fin.ext (show (_ + i.modNat.val) % 256 = i.modNat by omega)))
  · rw [dif_pos k.isLt]
    exact shareOf_eq_eval small v coins i k
/-- The parts of the holding that is dealt to party i. -/
def dealtParts (m : Views.State Y.St) (i : Party Y) (o : Offsets Y) (base : List ℕ) (x : Bytes) : Parts Y.s where
  seed := .ofFn (Y.seed i)
  key := keyShare m i o
  nonce := nonceShare m i o x
  row p k := coeffs Y ((m.locks p).getD 0 k (Y.St.x i) + Locks.evalRow (o.row p k))
  column p k := base.map fun b : ℕ => (m.locks p).getD 0 k b (Y.St.x i)

theorem honestView : HonestView := by
  intro Y O a m x M coins T who p k n w y ok hT hτ hp ⟨ψ, hψ⟩ hk hn hy nd hl order
  obtain ⟨t1, t2, t3, -, t4, -⟩ := read_entries ok hT hτ
  have tab : T.tab.length = 64 := t4 ▸ List.length_ofFn
  obtain ⟨s, tb, τ, base, b, en⟩ := T
  obtain rfl : s = Y.s := t2
  obtain rfl : b = x := t3
  generalize keyBytes Y a _ = keys at hτ
  obtain rfl : τ = Y.terms keys := hτ
  have count := Except.ok.inj (t1.1.2.2.1.symm.trans ok.2.2.2.2)
  have e (i : Party Y) : dealt m i ⟨0, 0, 0⟩ ⟨Y.s, tb, Y.terms keys, base, b, en⟩ =
      Parts.bytes (T := ⟨Y.s, tb, Y.terms keys, base, b, en⟩) (dealtParts m i ⟨0, 0, 0⟩ base b) (i + 1) := by
    rw [Parts.bytes, Parts.keys, count]; rfl
  simp only [e]
  refine both_votes ok.1 t1 hp (fun i => dealtParts m i ⟨0, 0, 0⟩ base b)
    (fun i => ⟨ok.1, tab, List.length_ofFn, fun _ _ => List.length_ofFn, fun _ _ => (List.length_map _).trans t1.2.2.1⟩) ψ
    (fun i j => ?_) (fun i j => ?_) (fun c => modq (rot y.g y.y.1 + scale c (rot k.r k.s.1))) (fun c => ?_) nd hl coins
  · have zero : Locks.evalRow (0 : Fin (Y.s.f + 1) → F) = 0 := funext fun _ => by simp [Locks.evalRow]
    simp only [dealtParts, hψ, Option.getD_some, Pi.zero_apply, zero, add_zero, Dealt.poly2_row]
    exact Dealt.coeffs_row ok.1 _
  · simp only [dealtParts, hψ, Option.getD_some]
    rfl
  · obtain ⟨r, r1, r2, r3⟩ := shared ok (modq (rot y.g y.y.1 + scale c (rot k.r k.s.1)))
      fun j => rot y.g (y.coins j) + scale c (rot k.r (k.coins j))
    refine ⟨r, r1, r2, fun i j => (congrFun ?_ j).trans (r3 i j)⟩
    rw [← response_shares]
    simp only [dealtParts, nonceShare, keyShare, Setting.terms, hn, hk, Option.bind_some, hy, Option.map_some, Option.getD_some,
      Pi.zero_apply, add_zero]
    rfl

end Refine.Freshet.Code

import OnProgram.Code
import OnProgram.FastBall
import OnProgram.FastForth
/-! Contracts of the two forms of SampleInBall. -/
namespace MlDsa.PCode
open MlDsa.Pf hiding sib
open MlDsa.Lang MlDsa.Code MlDsa.PPf
open MlDsa.Signer.Spec (Short Pass pattern secret packed unpacked rows flat cent high failZ failR hint hintOk)
open Problems (Mat tab polysQ)
open Sig.Polys (Rq coef toq ofInts matVec)
open Sig.Encode (sigEncode weight hintBitPack hintBitUnpack)
open Rounding (power2Round highBits lowBits useHint)
open Classical
variable (O : Oracle)

attribute [local irreducible] stream
theorem loop_pos (sign : Nat → Bool) (bs l : List Nat) (c : Nat → Int) (h : l.length ≤ 39) :
    (Sig.sibLoop sign bs (217 + l.length) c).2 = 217 + (bs.foldl take1 l).length := by
  induction bs generalizing l c with
  | nil => rfl
  | cons j bs ih =>
    rw [Sig.sibLoop]
    split
    · rw [foldl_full _ _ (by omega)]
    · rw [List.foldl_cons, take1]
      split
      · rw [if_neg (by omega)]; exact ih l c h
      · rw [if_pos (by omega), ← ih (l ++ [j]) _ (by simp; omega), show (l ++ [j]).length = l.length + 1 by simp, Nat.add_assoc]
theorem ball_pos {s : Vec} {ct : Bytes} (hs : s.size = 256) (h : s.toList = stream O .shake256 ct 256) :
    (ballO O ct).2 = 217 + (taken s 248).length := by
  have e : s.toList.drop 8 = (List.range 248).map fun k => rd s (8 + k) := by
    rw [← toList_slice_map (by omega), toList_slice, List.take_of_length_le (by simp; omega)]
  simp only [ballO]
  rw [← h, e, taken, accepted_eq]
  exact loop_pos _ _ [] _ (Nat.zero_le _)
theorem ball_coeff {s : Vec} {ct : Bytes} (hs : s.size = 256) (h : s.toList = stream O .shake256 ct 256) {k : Nat} (hk : k < 256) :
    (sib O ct).coeff k = swaps (fun t => (s.toList.getD (t / 8) 0).testBit (t % 8)) (taken s 248) 39 k := by
  have e : s.toList.drop 8 = (List.range 248).map fun k => rd s (8 + k) := by
    rw [← toList_slice_map (by omega), toList_slice, List.take_of_length_le (by simp; omega)]
  simp only [sib, ballO]
  rw [Sig.NP.coeff_ofCoeffs _ hk, ← h, e, loop_accepted]; rfl

theorem hidden_ball.spec (c ct : Vec) (hc : c.size = 256) (ht : ct.size = 32) :
    hidden_ball.Does O [] [c, ct] fun r out => IsC (out 0) (sib O ct.toList) ∧ r = bit (256 ≤ (ballO O ct.toList).2) := by
  vc_start
  vc
  vc_for Fill r r₀ (fun k => k) k
  · exact Fill.start
  · vc
    exact inv.wr (by omega) rfl
  have hr : Is r 256 fun k => k := inv.is sz_r
  clear inv
  vc
  have hl := (accepted_inv (fun k => rd s (8 + k)) 248).2
  have hn := (accepted_inv (fun k => rd s (8 + k)) 248).1
  have hp := ball_pos O sz_s xof_s
  have h48 : (rd pos 38 < 256 ∧ 256 ≤ (ballO O ct.toList).2) ∨ (rd pos 38 = 256 ∧ ¬ 256 ≤ (ballO O ct.toList).2) := by
    rw [h_fplaces.2 38 (by omega), posOf, hp]
    split
    · next e => have := hl 38 e; unfold taken at *; omega
    · next e => omega
  vc_for Bnd d 3 ∧ ∀ k, k < 256 →
    rd d k = tri (swaps (fun t => (s.toList.getD (t / 8) 0).testBit (t % 8)) (taken s 248) i k)
  · exact ⟨Bnd.zeros (by decide), fun k _ => rd_zeros⟩
  · vc_step 1
    have hj' : j = posOf (taken s 248) i := hj.trans (h_fplaces.2 i (by omega))
    have bj : j ≤ 256 := by
      rw [hj', posOf]; split
      · next e => have := hl i e; unfold taken; omega
      · omega
    have hv' : 1 + signs / 2 ^ i % 2 = 1 + if (s.toList.getD (i / 8) 0).testBit (i % 8) then 1 else 0 := by
      rw [h_load64.1, le_slice_zero (Nat.le_refl _), ← sign_bit _ (fun k => by rw [getD_toList]; exact bnd_s k) i (by omega)]
    have step := fun m hm => swap_step (m := m) hl inv.2 hi_i hj' hv' hm
    have bd := inv.1
    vc_step 2
    have bd2 := bd.wr (i := 217 + i) (Nat.lt_succ_of_le h_pick16.2)
    vc
    refine ⟨h_put16.bnd (by decide) fun m _ => by have := bd2 m; split <;> omega, fun m hm => ?_⟩
    refine (h_put16.2 m hm).trans (Eq.trans ?_ (step m hm))
    show (if m = j then _ else _) = _
    by_cases y : m = j
    · rw [if_pos y, if_pos ⟨hm, y⟩]
      all_goals omega
    · rw [if_neg y, if_neg fun c => y c.2, ← h_pick16.1]
      by_cases x : m = 217 + i
      · rw [if_pos x, x, rd_wr_same (by omega)]
      · rw [if_neg x, rd_wr_ne x]
  have bd := inv.1
  have hd := inv.2
  vc_for ∀ m, m < k → rd c m = rd d m % 2 + 8380416 * (rd d m / 2)
  · intro m hm; omega
  · vc
    intro m hm; rw [rd_wr]; split
    · next e => rw [e.1]
    · apply inv; omega
  · have hr : Res c 256 (sib O ct.toList).coeff := ⟨sz_c, fun m hm => by
      rw [inv m hm, hd m hm]
      show _ = ((sib O ct.toList).coeff m % 8380417).toNat
      rw [ball_coeff O sz_s xof_s hm]
      rcases swaps_tern (fun t => (s.toList.getD (t / 8) 0).testBit (t % 8)) (taken s 248) 39 m with h | h | h <;> rw [h] <;> rfl⟩
    have hq := coefs_toq hr
    clear hd inv hl hn hp
    vc
    refine ⟨h_fntt, ?_⟩
    rcases h48 with h | h
    · rw [bit_pos h.2]; omega
    · rw [bit_neg h.2]; omega

theorem swap_open {sg : Nat → Bool} {l : List Nat} {c : Vec} {i j v : Nat} (hs : c.size = 256) (hi : i = 217 + l.length) (h1 : i < 256)
    (h2 : j ≤ i) (h0 : ∀ k, k < 256 → rd c k = (swaps sg l l.length k % 8380417).toNat)
    (hv : v = 1 + 8380415 * if sg l.length then 1 else 0) (k : Nat) (hk : k < 256) :
    rd (wr (wr c i (rd c j)) j v) k = (swaps sg (l ++ [j]) (l ++ [j]).length k % 8380417).toNat := by
  have e : (l ++ [j]).length = l.length + 1 := by simp
  have g : (l ++ [j]).getD l.length 0 = j := by simp [List.getD_eq_getElem?_getD]
  rw [e, swaps, if_pos (by omega), swaps_append _ _ _ _ (Nat.le_refl _), g, ← hi, Sig.sibStep, rd_wr, rd_wr, size_wr]
  by_cases a : k = j
  · rw [if_pos (by omega), if_pos a, hv]; cases sg l.length <;> rfl
  · rw [if_neg (by omega), if_neg a]
    by_cases b : k = i
    · rw [if_pos (by omega), if_pos b, h0 j (by omega)]
    · rw [if_neg (by omega), if_neg b, h0 k hk]

theorem open_ball.spec (c ct : Vec) (hc : c.size = 256) (ht : ct.size = 32) :
    open_ball.Does O [] [c, ct] fun r out => IsC (out 0) (sib O ct.toList) ∧ r = bit (256 ≤ (ballO O ct.toList).2) := by
  vc_start
  vc
  have hp := ball_pos O sz_s xof_s
  have hc' := hc
  vc_for i = 217 + (taken s (t - 8)).length ∧ 217 ≤ i ∧ i ≤ 256 ∧ Bnd c 8380417 ∧ ∀ k, k < 256 → rd c k =
    (swaps (fun t => (s.toList.getD (t / 8) 0).testBit (t % 8)) (taken s (t - 8)) (taken s (t - 8)).length k % 8380417).toNat
  · refine ⟨by simp [*, taken, accepted], by omega, by omega, ?_, fun k _ => ?_⟩
    · first | exact Bnd.zeros (by decide) | (rw [h_vzero]; exact Bnd.zeros (by decide))
    · first | exact rd_zeros | (rw [h_vzero]; exact rd_zeros)
  · obtain ⟨i1, i2, i3, i4, i5⟩ := inv
    vc
    · rw [taken_succ s lo_t, ← hj, take1, if_pos (by omega)]
      refine ⟨by simp; omega, by omega, by omega, (i4.wr (i4 _)).wr (by omega), swap_open (sz_c.trans hc') i1 hc.1 hc.2 i5 ?_⟩
      rw [h_load64.1, le_slice_zero (Nat.le_refl _), ← sign_bit _ (fun k => by rw [getD_toList]; exact bnd_s k) _ (by omega),
        show (taken s (t - 8)).length = i_0 - 217 by omega]
    · rw [taken_succ s lo_t, ← hj, take1, if_neg (by omega)]
      exact ⟨i1, i2, i3, i4, i5⟩
  · obtain ⟨i1, i2, i3, i4, i5⟩ := inv
    have hr : Res c 256 (sib O ct.toList).coeff := ⟨sz_c.trans hc', fun m hm => by
      show _ = ((sib O ct.toList).coeff m % 8380417).toNat
      rw [i5 m hm, ball_coeff O sz_s xof_s hm, swaps_end _ (taken s 248) 39 (accepted_inv _ 248).1]⟩
    have hq := coefs_toq hr
    have hi : i = (ballO O ct.toList).2 := i1.trans hp.symm
    clear i5 i1 hp
    vc
    refine ⟨h_fntt, eq_bit (fun h => by omega) fun h => by omega⟩
end MlDsa.PCode

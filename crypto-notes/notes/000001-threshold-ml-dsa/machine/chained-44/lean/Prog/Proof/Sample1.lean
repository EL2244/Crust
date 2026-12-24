import Prog.Proof.Arith
import Prog.Code.Sample
import Prog.Proof.SampleMath
/-! The two phases of SampleInBall. -/
namespace Threshold.Code
open Threshold.Lang Threshold.Pf Threshold.Spec
open E2E (Y bytesOf Rho Mat Wv ofFin tab rhoBytes polysQ polyQ wOfA upd)
open Vecs (T48 cut48)
open Sig.Assemble (Rq coef toq ofInts matVec)
variable (O : Oracle)

/-- The accepted bytes of the stream s, and their places in the array. -/
def taken (s : Vec) (t : Nat) : List Nat := accepted (fun k => rd s (8 + k)) t
def posOf (l : List Nat) (k : Nat) : Nat := if k < l.length then l.getD k 0 else 256
theorem taken_succ (s : Vec) {t : Nat} (h : 8 ≤ t) : taken s (t + 1 - 8) = take1 (taken s (t - 8)) (rd s t) := by
  rw [show t + 1 - 8 = t - 8 + 1 by omega, taken, accepted, show 8 + (t - 8) = t by omega]; rfl
theorem posOf_append (l : List Nat) (j k : Nat) : posOf (l ++ [j]) k = if k = l.length then j else posOf l k := by
  unfold posOf
  by_cases a : k < l.length
  · rw [if_pos (by simp; omega), if_neg (by omega), if_pos a, List.getD_eq_getElem?_getD, List.getElem?_append_left a,
      ← List.getD_eq_getElem?_getD]
  · by_cases b : k = l.length
    · subst b; simp [List.getD_eq_getElem?_getD]
    · rw [if_neg (by simp; omega), if_neg b, if_neg a]

theorem places.spec (pos s : Vec) (hp : pos.size = 64) (hs : s.size = 256) (hb : Bnd s 256) :
    places.Does O [] [pos, s] fun _ out => Is (out 0) 64 (posOf (taken s 248)) := by
  vc_start
  vc_for ∀ j, j < k → rd pos j = 256
  · intro j hj; omega
  · vc
    intro j hj; rw [rd_wr]; split
    · rfl
    · apply inv; omega
  vc
  vc_for n = (taken s (t - 8)).length ∧ n ≤ 39 ∧ ∀ j, j < 64 → rd pos j = posOf (taken s (t - 8)) j
  · exact ⟨rfl, by omega, fun j hj => inv j hj⟩
  · vc
    have h49 := inv.2.1
    have key : (bit (n < 39 ∧ j ≤ n + 217) = 1 ∧ n < 39 ∧ j ≤ n + 217) ∨
        (bit (n < 39 ∧ j ≤ n + 217) = 0 ∧ ¬(n < 39 ∧ j ≤ n + 217)) := by
      rw [bit_def]; split <;> omega
    have bd : d < 2 ^ (16 - 7) := by omega
    have h256 : ix < 64 → rd pos ix = 256 := fun h => by
      rw [inv.2.2 _ h, posOf, if_neg (by rw [← inv.1]; omega)]
    vc_for ∀ i, i < 64 → rd pos i = if i < k ∧ i = ix then j else rd pos₀ i
    · intro i _; rw [if_neg (by omega)]
    · have hk := inv k hi_k
      rw [if_neg (by omega)] at hk
      vc
      · intro i hi
        rw [rd_wr]
        by_cases c : i = k
        · subst c
          rw [if_pos ⟨rfl, by omega⟩, h_ones.2 d bd, hk]
          by_cases e : i = ix
          · rw [if_pos e, if_pos ⟨by omega, e⟩, e, h256 (by omega)]; omega
          · rw [if_neg e, if_neg (by omega)]; rfl
        · rw [if_neg (by omega), inv i hi]
          by_cases e : i < k ∧ i = ix
          · rw [if_pos e, if_pos (by omega)]
          · rw [if_neg e, if_neg (by omega)]
      · rw [h_ones.2 d bd, hk]
        split
        · next e => rw [e, h256 (by omega)]; omega
        · omega
    · vc
      have hl := inv_1.1
      rw [taken_succ s lo_t, ← hj, take1, ← hl]
      rcases key with key | key
      · rw [if_pos key.2]
        refine ⟨by simp; omega, by omega, fun i hi => ?_⟩
        rw [inv i hi, posOf_append, ← hl, inv_1.2.2 i hi]
        by_cases e : i = ix
        · rw [if_pos ⟨hi, e⟩, if_pos (by omega)]
        · rw [if_neg (by omega), if_neg (by omega)]
      · rw [if_neg key.2]
        refine ⟨by omega, by omega, fun i hi => ?_⟩
        rw [inv i hi, if_neg (by omega), inv_1.2.2 i hi]
  · vc
    exact ⟨sz_pos, inv.2.2⟩

/-- The code of a coefficient: 1 for 1, 2 for -1. -/
def tri (x : Int) : Nat := (x % 3).toNat
theorem swap_step {sg : Nat → Bool} {l : List Nat} (hl : ∀ n, n < l.length → l.getD n 0 ≤ 217 + n) {d : Nat → Nat} {i j v m : Nat}
    (h0 : ∀ k, k < 256 → d k = tri (swaps sg l i k)) (hi : i < 39) (hj : j = posOf l i) (hv : v = 1 + if sg i then 1 else 0)
    (hm : m < 256) : (if m < 256 ∧ m = j then v else if m = 217 + i then (if j < 256 then d j else 0) else d m) =
      tri (swaps sg l (i + 1) m) := by
  rw [swaps]
  unfold posOf at hj
  by_cases c : i < l.length
  · rw [if_pos c] at hj ⊢
    have := hl i c
    rw [← hj] at this ⊢
    unfold Sig.sibStep
    by_cases e : m = j
    · rw [if_pos ⟨hm, e⟩, if_pos e, hv]; cases sg i <;> rfl
    · rw [if_neg (by omega), if_neg e]
      split
      · rw [if_pos (by omega), h0 j (by omega)]
      · exact h0 m hm
  · rw [if_neg c] at hj ⊢
    rw [if_neg (by omega)]
    split
    · next e => rw [if_neg (by omega), swaps_zero sg l hl i m (by omega)]; rfl
    · exact h0 m hm
theorem sib_coeff {s : Vec} {ct : Bytes} (hs : s.size = 256) (h : s.toList = stream O .shake256 (ct.take 32) 256) {k : Nat} (hk : k < 256) :
    (sib O ct).coeff k = swaps (fun t => (s.toList.getD (t / 8) 0).testBit (t % 8)) (taken s 248) 39 k := by
  have e : s.toList.drop 8 = (List.range 248).map fun k => rd s (8 + k) := by
    rw [← toList_slice_map (by omega), toList_slice, List.take_of_length_le (by simp; omega)]
  simp only [sib]
  rw [Sig.NP.coeff_ofCoeffs _ hk, ← h, e, loop_accepted]; rfl

theorem ball.spec (c ct : Vec) (hc : c.size = 256) (ht : ct.size = 48) :
    ball.Does O [] [c, ct] fun _ out => Res (out 0) 256 (sib O ct.toList).coeff := by
  vc_start
  vc
  have hl := (accepted_inv (fun k => rd s (8 + k)) 248).2
  vc_for Bnd d 3 ∧ ∀ k, k < 256 →
    rd d k = tri (swaps (fun t => (s.toList.getD (t / 8) 0).testBit (t % 8)) (taken s 248) i k)
  · exact ⟨Bnd.zeros (by decide), fun k _ => rd_zeros⟩
  · vc
    have hj' : j = posOf (taken s 248) i := hj.trans (h_places.2 i (by omega))
    have bj : j ≤ 256 := by
      rw [hj', posOf]; split
      · next e => have := hl i e; unfold taken; omega
      · omega
    have hv' : v = 1 + if (s.toList.getD (i / 8) 0).testBit (i % 8) then 1 else 0 := by
      rw [hv, h_load64.1, le_slice_zero (Nat.le_refl _), ← sign_bit _ (fun k => by rw [getD_toList]; exact bnd_s k) i (by omega)]
    have step := fun m hm => swap_step (m := m) hl inv.2 hi_i hj' hv' hm
    have bd := inv.1
    vc_for old ≤ 2 ∧ old = if j < k then rd d j else 0
    · exact ⟨by omega, by rw [if_neg (by omega)]⟩
    · vc
      have := bd k
      rw [hold, h_ones.2 _ (by omega), inv.2]
      by_cases e : k = j
      · subst e; rw [if_neg (by omega), if_pos rfl, if_pos (by omega)]; omega
      · rw [if_neg e]
        have := bd j
        split
        · rw [if_pos (by omega)]; omega
        · rw [if_neg (by omega)]; omega
    vc
    have ho := inv.2
    have bo := inv.1
    vc_for Bnd d 3 ∧ ∀ m, m < 256 → rd d m = if m < k ∧ m = j then v else rd d₀ m
    · exact ⟨bd.wr (by omega), fun m _ => by rw [if_neg (by omega)]⟩
    · have bd' := inv.1
      vc
      have hk := inv.2 k hi_k
      rw [if_neg (by omega)] at hk
      have val : rd d k ^^^ (rd d k ^^^ v) &&& ones_r_2 = if k = j then v else rd d k := by
        have := bd' k
        rw [h_ones.2 _ (Nat.lt_of_lt_of_le (xor_lt (a := rd d k) (b := v) (k := 2) rfl (by omega) (by omega)) (by decide))]
        split
        · rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
        · rw [Nat.xor_zero]
      rw [val]
      refine ⟨bd'.wr (by have := bd' k; split <;> omega), fun m hm => ?_⟩
      rw [rd_wr]
      by_cases x : m = k
      · subst x
        rw [if_pos ⟨rfl, by omega⟩]
        by_cases y : m = j
        · rw [if_pos y, if_pos ⟨by omega, y⟩]
        · rw [if_neg y, if_neg (by omega), hk]
      · rw [if_neg (by omega), inv.2 m hm]
        by_cases y : m < k ∧ m = j
        · rw [if_pos y, if_pos (by omega)]
        · rw [if_neg y, if_neg (by omega)]
    · vc
      refine ⟨inv.1, fun m hm => ?_⟩
      refine (inv.2 m hm).trans (Eq.trans ?_ (step m hm))
      rw [← ho]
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
  · vc
    refine ⟨sz_c, fun m hm => ?_⟩
    rw [inv m hm, hd m hm]
    show _ = ((sib O ct.toList).coeff m % 8380417).toNat
    rw [sib_coeff O sz_s (ct := ct.toList) (by rw [xof_s, toList_slice, List.drop_zero]) hm]
    rcases swaps_tern (fun t => (s.toList.getD (t / 8) 0).testBit (t % 8)) (taken s 248) 39 m with h | h | h <;> rw [h] <;> rfl
end Threshold.Code

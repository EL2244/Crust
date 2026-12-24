import MoulinProg.ODef
import MoulinProg.OPartsCode
import MoulinProg.LPoly
import MoulinProg.LFft
import MoulinProg.STag
import Prog.Proof.Pack
/-! Moves, the seed of the matrix, the public key, and the weights of Tie. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
open MM.Share (sym groups)
open Threshold.Pf (Res Coefs Hats IsA IsC IsC8 Tern)
variable {p : Nat} [FermatPrime p]
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)

theorem move_spec {a : Vec} {dst src : Nat} {b : Bytes} (h : Has a src b) (ba : Bnd a 256) (hd : dst + b.length ≤ a.size)
    (hx : dst + b.length ≤ src ∨ src + b.length ≤ dst) (hs : a.size < 2 ^ 41) :
    j_move.Does O [dst, src, b.length] [a] fun _ out => Keeps a (out 0) dst (dst + b.length) ∧ Bnd (out 0) 256 ∧ Has (out 0) dst b := by
  obtain ⟨h1, h2⟩ := has_iff.1 h
  vc_start
  vc_for (∀ n, n < dst ∨ dst + i ≤ n → rd a n = rd a₀ n) ∧ (∀ k, k < i → rd a (dst + k) = b.getD k 0) ∧ Bnd a 256
  · exact ⟨fun _ _ => rfl, fun k hk => by omega, ba⟩
  · have b1 := inv.2.2
    vc
    refine ⟨fun n hn => ?_, fun k hk => ?_, b1.wr (b1 _)⟩
    · rw [rd_wr, if_neg (by omega)]; exact inv.1 n (by omega)
    · rw [rd_wr]; split
      · next c => rw [inv.1 _ (by omega), show k = i by omega]; exact h2 i hi_i
      · exact inv.2.1 k (by omega)
  · vc
    exact ⟨⟨sz_a, inv.1⟩, inv.2.2, has_iff.2 ⟨by omega, inv.2.1⟩⟩
theorem ot_le_digit {a : Vec} (h : Bnd a 256) {n i : Nat} (hi : i < n) : Num.le a.toList 0 n / 256 ^ i % 256 = rd a i := by
  obtain ⟨r, rfl⟩ : ∃ r, n = i + (1 + r) := ⟨n - i - 1, by omega⟩
  have b := le_below (o := 0) (n := i) h
  have b1 := h i
  rw [le_split, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt b, Nat.zero_add, le_split, Nat.zero_add,
    show Num.le a.toList i 1 = rd a i by rw [le_step, Nat.add_zero, getD_toList]; simp [Num.le]]
  omega
/-- Horner's rule on the first i of the values 11, 10, ... -/
def ot_horn (M : Nat) (s : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => ot_horn M s i * M + s (11 - i)
theorem ot_horn_eq (M : Nat) (s : Nat → Nat) : ot_horn M s 12 = Sig.sumTo 12 fun i => s i * M ^ i := by
  simp only [ot_horn, Sig.sumTo, Nat.reduceSub]
  grind
theorem ot_le_nil (n : Nat) : Num.le [] 0 n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [le_step, ih]; simp
/-- The number in a is h modulo 2^256; the first k bytes and the carry c are the first k bytes of a0 times M, plus c0. -/
def OtHolds (a : Vec) (h : Nat) : Prop := Num.le a.toList 0 32 = h % 256 ^ 32
def OtCarry (M : Nat) (a a0 : Vec) (k c c0 : Nat) : Prop := Num.le a.toList 0 k + c * 256 ^ k = Num.le a0.toList 0 k * M + c0
theorem OtCarry.zero (M : Nat) (a : Vec) (c : Nat) : OtCarry M a a 0 c c := by
  rw [OtCarry, show Num.le a.toList 0 0 = 0 from rfl, Nat.pow_zero, Nat.zero_mul, Nat.mul_one]
theorem OtCarry.step {M k c c0 x c' : Nat} {a a0 : Vec} (h : OtCarry M a a0 k c c0) (hk : k < a.size) (e : rd a k = rd a0 k) (hx : x = rd a k * M + c)
    (hc : c' = x / 2 ^ 8) : OtCarry M (wr a k (x % 2 ^ 8)) a0 (k + 1) c' c0 := by
  unfold OtCarry at h ⊢
  rw [le_step, le_step, Nat.zero_add, getD_toList, getD_toList, rd_wr_same hk,
    le_same (c := a.toList) (p := 0) fun t ht => by rw [getD_toList, getD_toList, rd_wr, if_neg (by omega)], ← e, Nat.pow_add_one 256 k, hc]
  generalize 256 ^ k = N at h ⊢
  have u : x % 2 ^ 8 * N + x / 2 ^ 8 * (N * 256) = x * N := by
    rw [show x / 2 ^ 8 * (N * 256) = 256 * (x / 2 ^ 8) * N by ac_rfl, ← Nat.add_mul]
    exact congrArg (· * N) (by omega)
  rw [Nat.add_assoc, u, hx, Nat.add_mul, Nat.add_mul, show rd a k * M * N = rd a k * N * M by ac_rfl]
  omega
theorem OtCarry.done {M c c0 h : Nat} {a a0 : Vec} (e : OtCarry M a a0 32 c c0) (b : Bnd a 256) (i : OtHolds a0 h) : OtHolds a (h * M + c0) := by
  have b := le_below (o := 0) (n := 32) b
  unfold OtCarry at e
  unfold OtHolds at i ⊢
  generalize 256 ^ 32 = N at *
  rw [← Nat.mod_eq_of_lt b, ← Nat.add_mul_mod_self_right _ c N, e, i, Nat.add_mod, Nat.mod_mul_mod, ← Nat.add_mod]
theorem ot_rho_val (l : List FP) : (rhoOf l).val = ot_horn 16291530649 (fun i => (l.getD i 0).val) 12 % 256 ^ 32 := by
  rw [ot_horn_eq]
  exact Eq.trans rfl (congrArg (_ % ·) (show 2 ^ 256 = 256 ^ 32 by decide +kernel))
theorem ot_horn_congr {M : Nat} {s u : Nat → Nat} (h : ∀ i, i < 12 → s i = u i) (n : Nat) : ot_horn M s n = ot_horn M u n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ot_horn, ot_horn, ih, h _ (by omega)]
theorem rho_spec {rho sd : Vec} {l : List FP} (hr : rho.size = 32) (hs : IsV sd 12 (l.getD · 0)) :
    j_rho.Does O [] [rho, sd] fun _ out => (out 0).toList = rhoBytes (rhoOf l) := by
  have bs : Bnd sd 16291530649 := hs.bnd
  have ss := hs.size
  vc_start
  vc
  vc_for Bnd rho 256 ∧ OtHolds rho (ot_horn 16291530649 (rd sd) i)
  · refine ⟨Bnd.zeros (by decide), ?_⟩
    rw [OtHolds, le_same (c := []) (p := 0) fun k _ => by rw [getD_toList, rd_zeros]; rfl, ot_le_nil, ot_horn, Nat.zero_mod]
  · have i1 := inv.1
    have i2 := inv.2
    clear inv
    vc
    vc_for Bnd rho 256 ∧ c < 2 ^ 45 ∧ (∀ n, k ≤ n → rd rho n = rd rho₀ n) ∧ OtCarry 16291530649 rho rho₀ k c c₀
    · exact ⟨i1, by omega, fun _ _ => rfl, OtCarry.zero ..⟩
    · obtain ⟨j1, j2, j3, j4⟩ := inv
      have j5 := j1 k
      vc
      refine ⟨j1.wr (Nat.mod_lt _ (by decide)), by omega, fun n hn => ?_, j4.step (by omega) (j3 k (Nat.le_refl _)) hx hc⟩
      rw [rd_wr, if_neg (by omega)]; exact j3 n (by omega)
    · vc
      refine ⟨inv.1, ?_⟩
      rw [ot_horn, ← hc]
      exact inv.2.2.2.done inv.1 i2
  · vc
    have e : Num.le rho.toList 0 32 = (rhoOf l).val := by
      rw [ot_rho_val, ← ot_horn_congr (s := rd sd) fun i hi => hs.get (by omega)]
      exact inv.2
    generalize rhoOf l = ρ at e ⊢
    refine toList_of_rd (by rw [Pm.length_rho]; omega) fun t ht => ?_
    rw [← ot_le_digit inv.1 (n := 32) (by omega), e, rhoBytes, tab, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (by omega), Option.map_some, Option.getD_some]
theorem ot_ld3_run (s : Vec) (hs : s.size = 3) (bs : Bnd s 256) :
    j_ld3.Does O [] [s] fun r _ => r = rd s 0 + rd s 1 * 2 ^ 8 + rd s 2 * 2 ^ 16 ∧ r < 2 ^ 24 := by
  have := bs 0; have := bs 1; have := bs 2
  vc_start; vc
  omega
theorem ot_encQ_get (l : List Fq) {n : Nat} (hn : n < l.length) :
    (encQ l).getD (3 * n) 0 + (encQ l).getD (3 * n + 1) 0 * 2 ^ 8 + (encQ l).getD (3 * n + 2) 0 * 2 ^ 16 = (l.getD n 0).val := by
  induction l generalizing n with
  | nil => cases hn
  | cons a l ih =>
    have e : encQ (a :: l) = a.val % 256 :: a.val / 256 % 256 :: a.val / 65536 % 256 :: encQ l := by
      simp [encQ, Moulin.le, tab, List.range_succ]
    rw [e]
    cases n with
    | zero => have := valQ_lt a; simp only [Nat.mul_zero, Nat.zero_add, List.getD_cons_zero, List.getD_cons_succ]; omega
    | succ n =>
      rw [show 3 * (n + 1) = 3 * n + 1 + 1 + 1 by omega]
      simp only [List.getD_cons_succ]
      exact ih (by simpa using hn)
theorem pkof_spec {pk rho t : Vec} {k : Key} (hk : pk.size = 1952) (hr : rho.toList = rhoBytes k.ρ) (ht : t.toList = encQ k.t) (hl : k.t.length = 1536) :
    j_pkof.Does O [] [pk, rho, t] fun _ out => (out 0).toList = k.pk := by
  have st : t.size = 4608 := by rw [size_of_toList ht, length_encQ, hl]
  have sr : rho.size = 32 := by rw [size_of_toList hr, Pm.length_rho]
  have bt : Bnd t 256 := Pf.bnd_of_bytes ht (by rw [← encZ_Q]; exact encZ_bytes _)
  vc_start
  vc_for Fill u u₀ (fun n => ((k.t.getD n 0).val + 4095) / 2 ^ 13) n
  · exact Fill.start
  · vc_call ot_ld3_run O _ (size_slice (by omega)) bt.slice
    have e := ot_encQ_get k.t (n := n) (by omega)
    have v := valQ_lt (k.t.getD n 0)
    rw [← ht, getD_toList, getD_toList, getD_toList] at e
    rw [rd_slice_lt (by decide), rd_slice_lt (by decide), rd_slice_lt (by decide), Nat.add_zero, e] at h_j_ld3
    vc
    exact inv.wr (by omega) (by rw [h_j_ld3.1])
  · have hu := inv.is sz_u
    have bu : Bnd u (2 ^ 10) := hu.bnd (by decide) fun n _ => by have := valQ_lt (k.t.getD n 0); omega
    vc
    rw [toList_split (n := 32) (m := 1920) (by simp [hk]), slice_splice_out (by omega), slice_splice_same sr (by omega),
      slice_splice_same sz_pk' (by simp [hk]), hr, h_pack, sz_u, Key.pk_eq, Pm.rows_eq 10 6]
    refine congrArg _ (Pm.pack_congr fun n hn => ?_)
    have s := MLDSA.power2Round_spec ((k.t.getD n 0).val : Nat)
    have v := valQ_lt (k.t.getD n 0)
    rw [hu.2 n hn]
    dsimp only
    rw [Key.t1, Nat.div_add_mod]
    rw [Int.emod_eq_of_lt (by omega) (by show _ < (8380417 : Int); omega)] at s
    omega
theorem tie_spec {o : Ops} (T : Tied O o) {b rid sd : Vec} {y : Y} {s : List FP} {l : Nat} (hb : b.size = 2816) (hr : rid.toList = bytesOf y)
    (hs : sd.toList = encP s ∧ s.length = 12) (hl : l < 86) :
    j_tie.Does O [l] [b, rid, sd] fun _ out => (out 0).size = 2816 ∧ Bnd (out 0) 256 ∧
      ∀ n, n < 2816 → ((rd (out 0) n % 16 : Nat) : Int) - 8 = ((tieOf (tieRows o y s)).getD l []).getD n 0 := by
  have sr : rid.size = 64 := by rw [size_of_toList hr, E2E.PF.bytesOf_length]
  have ss : sd.size = 54 := by rw [size_of_toList hs.1, length_encP, hs.2]; rfl
  have w := Tied.block T (c := .pub (.tie y s l)) (b := 0) (n := 2816) ⟨hs.2, by omega⟩ rfl (by decide) (by decide)
  vc_start
  vc
  have e1 : (slice (wr (zeros 4) 0 70) 0 3).toList = [70, 0, 0] := by decide +kernel
  have e2 : (slice (wr (wr (zeros 4) 0 70) 3 l) 3 1).toList = [l] := by
    rw [toList_slice_map (by simp)]
    show [rd _ 3] = _
    rw [rd_wr_same (by simp)]
  have e3 : input (.pub (.tie y s l)) 0 = [70, 0, 0] ++ (bytesOf y ++ (encP s ++ [l])) := by
    rw [← List.append_assoc (bytesOf y)]; rfl
  rw [e1, e2, hr, hs.1, ← e3, w] at xof_b
  refine ⟨sz_b, bnd_b, fun n hn => ?_⟩
  rw [rd_of_toList xof_b]
  simp [tieOf, tieRows, tab, List.getD_eq_getElem?_getD, hl, hn]
theorem weights_spec (hp : Md p) {w b : Vec} {u : Nat → Int} (hw : w.size = 2816) (hb : b.size = 2816 ∧ Bnd b 256)
    (h : ∀ n, n < 2816 → ((rd b n % 16 : Nat) : Int) - 8 = u n) :
    j_weights.Does O [p] [w, b] fun _ out => IsV (out 0) 2816 fun n => sc p * (u n : Zp p) := by
  have b1 := hb.1
  have b2 := hb.2
  have lp : 256 < p ∧ p < 2 ^ 64 := by rcases hp with e | e <;> omega
  vc_start
  vc_for Fill w w₀ (fun n => (sc p * (u n : Zp p)).val) n
  · exact Fill.start
  · have b3 := b2 n
    vc_call j_sub.spec O (p := p) _ _ hp (by omega) (by omega)
    vc_call j_up.spec O (p := p) _ hp h_j_sub.1
    vc
    refine inv.wr (by omega) ?_
    rw [← val_nat (p := p) h_j_up.1, h_j_up.2, h_j_sub.2, ← h n hi_n, nat_cast, nat_cast]
    rw [Lean.Grind.Ring.intCast_sub, Lean.Grind.Ring.intCast_natCast, ← Lean.Grind.Ring.intCast_natCast 8,
      show ((8 : Nat) : Int) = 8 from rfl]
  · vc
    exact inv.is sz_w
end Threshold.JPf

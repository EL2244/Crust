import MoulinProg.LGaussA
import MoulinProg.LField
/-! Chains of draws from the oracle. -/
namespace Threshold.JPf.G
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.JCode Lean.Grind Classical

theorem _root_.Threshold.JCode.j_chainA.size : j_chainA.data.size = 20 := by decide +kernel
theorem _root_.Threshold.JCode.j_ruleN.size : j_ruleN.data.size = 128 := by decide +kernel
theorem _root_.Threshold.JCode.j_ruleA.size : j_ruleA.data.size = 128 := by decide +kernel
theorem _root_.Threshold.JCode.j_chainA.bnd : Bnd j_chainA.data 36028797018963968 := Bnd.of_all (by decide) (by decide +kernel)
theorem _root_.Threshold.JCode.j_ruleN.bnd : Bnd j_ruleN.data 21 := Bnd.of_all (by decide) (by decide +kernel)
theorem _root_.Threshold.JCode.j_ruleA.bnd : Bnd j_ruleA.data 36028797018963968 := Bnd.of_all (by decide) (by decide +kernel)
theorem chainA_tab : ∀ k, k < 20 → (rd j_chainA.data k : Int) = (Sig.chainPair k).1 := by decide +kernel
theorem rule_tab : ∀ f, f < 64 → 1 ≤ f → Lighter.rule (rowL.sq f 0) = (rd j_ruleN.data f, rd j_ruleA.data f) ∧
    Lighter.rule (rowL.sq f 1280) = (rd j_ruleN.data (f + 64), rd j_ruleA.data (f + 64)) := by decide +kernel
theorem rule_sum : ∀ r, r < 128 → r % 64 ≠ 0 → 155 * Sig.chainSum (rd j_ruleN.data r) (rd j_ruleA.data r) ≤ 17082908041805824 := by decide +kernel
theorem wide_sum : 155 * Sig.chainSum 9 9437184 ≤ 17082908041805824 := by decide +kernel

theorem cut_eq {l : Bytes} {o n : Nat} (h : o + n ≤ l.length) : cut l o n = (List.range n).map fun j => l.getD (o + j) 0 := by
  apply List.ext_getElem
  · simp [cut]; omega
  · intro j h1 h2
    have : o + j < l.length := by simp at h2; omega
    simp [cut, List.getD_eq_getElem?_getD, this]
theorem cut_stream (O : Oracle) (x : Bytes) {t : Nat} (ht : t < 256) :
    cut (stream O .cshake x 4096) (16 * t) 16 = cut (Chunk.bytes (O (.cshake, x, t / 4))) (16 * (t % 4)) 16 := by
  rw [cut_eq (by rw [length_stream]; omega), cut_eq (by rw [length_bytes]; omega)]
  refine List.map_congr_left fun j hj => ?_
  have hj := List.mem_range.1 hj
  rw [getD_stream (by omega), byteAt]
  refine .trans ?_ (E2E.PF.bytesOf_getD (O (.cshake, x, t / 4)) (show 16 * (t % 4) + j < 64 by omega)).symm
  have e : (16 * t + j) / 64 = t / 4 := by omega
  simp only [e]
  exact congrArg (fun u => (O (.cshake, x, t / 4) u).val) (Fin.ext (show (16 * t + j) % 64 = 16 * (t % 4) + j by omega))
/-- The first k terms of Chain(n; a). -/
def upTo (n : Nat) (a : Int) (G : Nat → Int) (k : Nat) : Int :=
  Sig.sumTo (min k n) (fun j => Sig.chainA (j + 1) * G j) + if n < k then a * G n else 0
theorem upTo_lt {n k : Nat} {a : Int} {G : Nat → Int} (h : k < n) : upTo n a G (k + 1) = upTo n a G k + Sig.chainA (k + 1) * G k := by
  unfold upTo
  rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega), if_neg (by omega), if_neg (by omega), Sig.sumTo]; omega
theorem upTo_eq {n : Nat} {a : Int} {G : Nat → Int} : upTo n a G (n + 1) = upTo n a G n + a * G n := by
  unfold upTo
  rw [Nat.min_eq_right (by omega), Nat.min_self, if_pos (by omega), if_neg (by omega)]; omega
theorem upTo_skip {n k : Nat} {a : Nat} {G : Nat → Int} (h : ¬ k < n) (h' : k = n → a = 0) : upTo n a G (k + 1) = upTo n a G k := by
  unfold upTo
  rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega), if_pos (by omega)]
  split
  · rfl
  · rw [h' (by omega)]; simp
theorem upTo_all {n : Nat} {a : Int} {G : Nat → Int} (h : n < 21) : upTo n a G 21 = Sig.chainVal n a G := by
  unfold upTo Sig.chainVal
  rw [Nat.min_eq_right (by omega), if_pos h]
theorem head3 {h : Vec} {l b : Nat} (hs : h.size = 3) (h0 : rd h 0 = l) (h2 : rd h 2 = 0) (hb : b < 256) : (wr h 1 b).toList = l :: le 2 b := by
  rw [toList_eq_map (n := 3) (by rw [size_wr, hs])]
  have : b / 256 = 0 := by omega
  have : b % 256 = b := by omega
  simp [List.range_succ, rd_wr, le, tab, *]

variable (O : Oracle) {o : Ops} (hO : Tied O o)
include hO
theorem chain_run {e key tail : Vec} {c : Call K} {l g n a d : Nat} {blk : Nat → Nat → Nat} (he : e.size = 256) (hk : key.size = 64)
    (hw : Wf c) (hu : use c = .gauss) (hx : ∀ b, input c b = l :: le 2 b ++ key.toList ++ tail.toList) (hl : l < 256) (hi : g < 11)
    (hn : n + d < 21) (ha : a < 2 ^ 55) (h : ∀ (m : Fin 2816) (u : Fin 21), blk m u = ((o.ro c).2.2.2 (m, u)).val) :
    j_chain.Does O [l, g + 11 * d, n, a] [e, key, tail] fun _ out =>
      Is (out 0) 256 fun t => enc (2 ^ 64) (Sig.chainVal n a fun u => Sig.gauss gaussM (blk (256 * g + t) (u + d))) := by
  have blkv : ∀ (k : Nat) (s : Vec), k + d < 21 → s.toList = stream O .cshake (input c (11 * k + (g + 11 * d))) 4096 → ∀ t, t < 256 →
      num (cut s.toList (16 * t) 16) = blk (256 * g + t) (k + d) := fun k s hk hs t ht => by
    have gg := hO.gauss c ⟨256 * g + t, by omega⟩ ⟨k + d, hk⟩ hw hu
    simp only [show (256 * g + t) / 256 = g by omega, show (256 * g + t) % 256 / 4 = t / 4 by omega, show (256 * g + t) % 4 = t % 4 by omega] at gg
    rw [hs, cut_stream O _ ht, show 11 * k + (g + 11 * d) = 11 * (k + d) + g by omega, gg]
    exact (h ⟨256 * g + t, by omega⟩ ⟨k + d, hk⟩).symm
  vc_start
  vc
  vc_for Is e 256 (fun t => enc (2 ^ 64) (upTo n a (fun u => Sig.gauss gaussM (blk (256 * g + t) (u + d))) k)) ∧ rd h 0 = l ∧ rd h 2 = 0
  · refine ⟨⟨by simp [he], fun t _ => ?_⟩, by simp [rd_wr], by simp [rd_wr, rd_zeros]⟩
    rw [rd_zeros]; simp [upTo, Sig.sumTo, enc_zero]
  · vc_split
    · vc_step 2
      have hs := blkv k s (by omega) (by rw [xof_s, hx, head3 sz_h inv.2.1 inv.2.2 (by omega)]; simp)
      have k0 : rd (wr h 1 (11 * k + (g + 11 * d))) 0 = l := (rd_wr_ne (by decide)).trans inv.2.1
      have k2 : rd (wr h 1 (11 * k + (g + 11 * d))) 2 = 0 := (rd_wr_ne (by decide)).trans inv.2.2
      vc_split
      · vc_call gauss_run O inv.1 sz_s bnd_s (j_chainA.bnd k)
        vc
        refine ⟨h_j_gauss.congr fun t ht => ?_, k0, k2⟩
        rw [upTo_lt (by omega), hs t ht, chainA_tab k (by omega), (Sig.chainA_eq k).1]
      · vc_call gauss_run O inv.1 sz_s bnd_s ha
        vc
        refine ⟨h_j_gauss.congr fun t ht => ?_, k0, k2⟩
        have : k = n := by omega
        subst this
        rw [upTo_eq, hs t ht]
    · vc
      exact ⟨inv.1.congr fun t _ => by rw [upTo_skip (by omega) (by omega)], inv.2⟩
  · vc
    exact inv.1.congr fun t _ => by rw [upTo_all (by omega)]
theorem chain_run0 {e key tail : Vec} {c : Call K} {l g n a : Nat} {blk : Nat → Nat → Nat} (he : e.size = 256) (hk : key.size = 64)
    (hw : Wf c) (hu : use c = .gauss) (hx : ∀ b, input c b = l :: le 2 b ++ key.toList ++ tail.toList) (hl : l < 256) (hi : g < 11)
    (hn : n < 21) (ha : a < 2 ^ 55) (h : ∀ (m : Fin 2816) (u : Fin 21), blk m u = ((o.ro c).2.2.2 (m, u)).val) :
    j_chain.Does O [l, g, n, a] [e, key, tail] fun _ out =>
      Is (out 0) 256 fun t => enc (2 ^ 64) (Sig.chainVal n a fun u => Sig.gauss gaussM (blk (256 * g + t) u)) := by
  have := chain_run O hO (d := 0) he hk hw hu hx hl hi (by omega : n + 0 < 21) ha h
  simpa only [Nat.mul_zero, Nat.add_zero] using this
end Threshold.JPf.G

import MoulinProg.ODef
import MoulinProg.OPickCode
import Prog.Proof.Pick2
import Prog.Proof.Offsets
import Prog.Proof.Pack
/-! Scores, the least score, and w1. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
open MM.Share (sym groups)
open Threshold.Pf (Res Coefs Hats IsA IsC IsC8 Tern)
variable (O : Oracle)

/-- w holds w~ + 512. -/
def IsWt (w : Vec) (wt : Nat → Nat → Int) : Prop :=
  Is w 2048 (fun n => (wt (n / 256) (n % 256)).toNat + 512) ∧ ∀ i j, i < 8 → j < 256 → 0 ≤ wt i j ∧ wt i j < 16384
theorem IsWt.bnd {w : Vec} {wt : Nat → Nat → Int} (h : IsWt w wt) : Bnd w 16896 :=
  h.1.bnd (by decide) fun n hn => by have := h.2 (n / 256) (n % 256) (by omega) (by omega); omega
theorem IsWt.at {w : Vec} {wt : Nat → Nat → Int} (h : IsWt w wt) {i j : Nat} (hi : i < 8) (hj : j < 256) :
    (rd w (256 * i + j) : Int) = wt i j + 512 := by
  have a := h.1.2 (256 * i + j) (by omega)
  have b := h.2 i j hi hj
  simp only [show (256 * i + j) / 256 = i by omega, show (256 * i + j) % 256 = j by omega] at a
  omega
def wk (w e : Vec) (k1 n : Nat) : Nat := rd w n + rd e (6656 + 768 * (n / 256) - k1 + n % 256)
def scw (F : Nat → Nat) (e : Vec) (k0 : Nat) : Nat :=
  Num.sumN 8 fun i => Num.sumN 256 fun j => tm (F (256 * i + j) + rd e (512 + 768 * i - k0 + j))
theorem halves' {v e : Vec} {F : Nat → Nat} {k0 : Nat} (hv : Is v 2048 F) (hk : k0 < 512) :
    Num.sumN 256 (g3 (slice v 0 1024) (slice e (512 - k0) 2560)) + Num.sumN 256 (g3 (slice v 1024 1024) (slice e (3584 - k0) 2560)) =
      scw F e k0 := by
  have r : ∀ o p i s t : Nat, s + 256 ≤ 1024 → t + 256 ≤ 2560 → i < 8 → o + s = 256 * i → p + t = 512 + 768 * i - k0 →
      Num.sumN 256 (fun j => tm (rd (slice v o 1024) (s + j) + rd (slice e p 2560) (t + j))) =
        Num.sumN 256 fun j => tm (F (256 * i + j) + rd e (512 + 768 * i - k0 + j)) := fun o p i s t h1 h2 h3 h4 h5 =>
    sumN_same fun j hj => by
      rw [rd_slice_lt (by omega), rd_slice_lt (by omega), ← Nat.add_assoc, ← Nat.add_assoc, h4, h5, hv.2 _ (by omega)]
  have g : ∀ b e, g3 b e = fun j => tm (rd b (0 + j) + rd e (0 + j)) + tm (rd b (256 + j) + rd e (768 + j)) +
      tm (rd b (512 + j) + rd e (1536 + j)) + tm (rd b (768 + j) + rd e (2304 + j)) := fun b e => funext fun j => by rw [g3, Nat.zero_add]
  have all : ∀ F : Nat → Nat, Num.sumN 8 F = F 0 + F 1 + F 2 + F 3 + (F 4 + F 5 + F 6 + F 7) := fun F => by
    simp only [Num.sumN]; omega
  rw [g, g]
  simp only [sumN_add2]
  rw [r 0 _ 0 0 0 (by omega) (by omega) (by omega) (by omega) (by omega),
    r 0 _ 1 256 768 (by omega) (by omega) (by omega) (by omega) (by omega),
    r 0 _ 2 512 1536 (by omega) (by omega) (by omega) (by omega) (by omega),
    r 0 _ 3 768 2304 (by omega) (by omega) (by omega) (by omega) (by omega),
    r 1024 _ 4 0 0 (by omega) (by omega) (by omega) (by omega) (by omega),
    r 1024 _ 5 256 768 (by omega) (by omega) (by omega) (by omega) (by omega),
    r 1024 _ 6 512 1536 (by omega) (by omega) (by omega) (by omega) (by omega),
    r 1024 _ 7 768 2304 (by omega) (by omega) (by omega) (by omega) (by omega), scw, all]
theorem scw_eq {e w : Vec} {A : Mat} {wt : Nat → Nat → Int} (he : Pf.IsE e A) (hw : IsWt w wt) {k : Nat} (hk : k < 8192) :
    (scw (wk w e (k / 512)) e (k % 512) : Int) = Sig.Assemble.score A wt k := by
  rw [Sig.Assemble.score, scw, ← sumTo_sumN]
  refine Sig.sumTo_congr fun i hi => ?_
  rw [← sumTo_sumN]
  refine Sig.sumTo_congr fun j hj => tm_score _ _ ?_
  have := hw.at hi hj
  rw [isE_pk he _ hk hi hj, wk, show (256 * i + j) / 256 = i by omega, show (256 * i + j) % 256 = j by omega]
  omega
theorem scores_spec {sc e w : Vec} {A : Mat} {wt : Nat → Nat → Int} (hs : sc.size = 8192) (he : Pf.IsE e A) (hw : IsWt w wt) :
    j_scores.Does O [] [sc, e, w] fun _ out => (out 0).size = 8192 ∧ Bnd (out 0) (2 ^ 25) ∧
      ∀ k, k < 8192 → (rd (out 0) k : Int) = Sig.Assemble.score A wt k := by
  have be := isE_bnd he
  have be' : Bnd e 65536 := be.mono (by decide)
  have bw := hw.bnd
  have se : e.size = 12288 := he.1
  have sw : w.size = 2048 := hw.1.1
  have b1 : ∀ k n, wk w e k n < 65536 := fun k n => by
    have := bw n; have := be (6656 + 768 * (n / 256) - k + n % 256); unfold wk; omega
  vc_start
  vc_for ∀ k, k < 512 * k1 → rd sc k = scw (wk w e (k / 512)) e (k % 512) ∧ rd sc k < 2 ^ 25
  · intro k hk; omega
  · vc_for ∀ n, n < 256 * r → rd v n = wk w e k1 n
    · intro n hn; omega
    · vc_for ∀ n, n < 256 * r + j → rd v n = wk w e k1 n
      · exact inv
      · vc
        intro n hn
        rw [rd_wr]; split
        · next c =>
          rw [c.1, wk, show (256 * r + j) / 256 = r by omega, show (256 * r + j) % 256 = j by omega]
        · exact inv n (by omega)
      · vc
        exact inv
    · have hv : Is v 2048 (wk w e k1) := ⟨sz_v, inv⟩
      have bv : Bnd v 65536 := hv.bnd (by decide) fun n _ => b1 ..
      vc_for ∀ k, k < 512 * k1 + k0 → rd sc k = scw (wk w e (k / 512)) e (k % 512) ∧ rd sc k < 2 ^ 25
      · assumption
      · vc
        intro k hk
        rw [rd_wr]; split
        · next c =>
          refine ⟨?_, by have := h_half_0.2; have := h_half.2; omega⟩
          rw [h_half_0.1, h_half.1, halves' hv hi_k0, c.1, show (512 * k1 + k0) / 512 = k1 by omega,
            show (512 * k1 + k0) % 512 = k0 by omega]
        · exact inv k (by omega)
      · vc
        exact inv
  · vc
    exact ⟨sz_sc, Bnd.of_lt (by decide) fun k hk => (inv k (by omega)).2, fun k hk => by rw [(inv k hk).1]; exact scw_eq he hw hk⟩
theorem _root_.Threshold.JCode.j_least.spec (sc : Vec) (hs : sc.size = 8192) (bs : Bnd sc (2 ^ 32)) :
    j_least.Does O [] [sc] fun r _ => r < 8192 ∧ ∀ i, i < 8192 → rd sc r < rd sc i ∨ (rd sc r = rd sc i ∧ r ≤ i) := by
  vc_start
  vc
  vc_for Best (rd sc) i best k ∧ best ≤ 4294967296 ∧ k ≤ 8192
  · exact ⟨.inl ⟨rfl, rfl, rfl⟩, by omega, by omega⟩
  · have s := inv.1.step (s := rd sc i) rfl (bs i)
    have b := bs i
    vc_split
    · vc!
      rw [if_pos (by omega), if_pos (by omega)] at s
      exact ⟨s, by omega, by omega⟩
    · vc!
      rw [if_neg (by omega), if_neg (by omega)] at s
      exact ⟨s, inv.2⟩
  · vc
    rcases inv.1 with h | h
    · omega
    · exact ⟨h.1, h.2.2⟩
def highW (e w : Vec) (k n : Nat) : Nat :=
  (rd w n + rd e (512 + 768 * (n / 256) - k % 2 ^ 9 + n % 256) + rd e (6656 + 768 * (n / 256) - k / 2 ^ 9 + n % 256)) / 2 ^ 10 % 2 ^ 4
theorem high_spec {w1 e w : Vec} {k : Nat} {A : Mat} {wt : Nat → Nat → Int} (h1 : w1.size = 2048) (he : Pf.IsE e A) (hw : IsWt w wt) (hk : k < 8192) :
    j_high.Does O [k] [w1, e, w] fun _ out => Is (out 0) 2048 fun n => (Sig.Assemble.w1Of A wt k (n / 256) (n % 256)).toNat := by
  have be := isE_bnd he
  have bw := hw.bnd
  have se : e.size = 12288 := he.1
  have sw : w.size = 2048 := hw.1.1
  vc_start
  vc_for Fill w1 w1₀ (highW e w k) (256 * r)
  · exact Fill.start
  · vc_for Fill w1 w1_0 (highW e w k) (256 * r + j)
    · exact inv
    · vc
      refine inv.wr (by omega) ?_
      rw [highW, show (256 * r + j) / 256 = r by omega, show (256 * r + j) % 256 = j by omega]
    · vc
      exact inv
  · vc
    refine (inv.is sz_w1).congr fun n hn => ?_
    have a := hw.at (i := n / 256) (j := n % 256) (by omega) (by omega)
    rw [Nat.div_add_mod] at a
    rw [Sig.Assemble.w1Of, isE_pk he _ hk (by omega) (by omega), Sig.Pack.high, highW, show 2 ^ 9 = 512 from rfl]
    omega
end Threshold.JPf

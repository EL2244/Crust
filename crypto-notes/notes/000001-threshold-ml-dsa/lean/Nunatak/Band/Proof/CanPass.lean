import Nunatak.Band.Proof.OneLaw.Backward
/-! # The test can pass

Take the nonce `y = 0`. Then `w₁ = 0`, and `ψ` and `ψ'` lie near the middle of `[0, q)`. So each coarse arc is inside and far from
a hint, whatever the offsets are, the band is empty, and the test passes. -/
noncomputable section
namespace Nunatak.Band
open Classical Function Common
open Finset hiding image
open Nunatak.Protocol (Signer pieceOf ModPair complete)
open Gyre.Online (cOf ctOf)
open scoped BigOperators

/-- If the sum lies at least `2M` above zero, the arc of two cells of length at most `M` does not wrap and stays within `2M` of
the sum. -/
theorem arc_near (base vA vB : Fq) (cA cB : ℤ × ℤ) (M : ℤ) (hA0 : cA.1 ≤ vA.val) (hA1 : (vA.val : ℤ) ≤ cA.1 + cA.2 - 1)
    (hB0 : cB.1 ≤ vB.val) (hB1 : (vB.val : ℤ) ≤ cB.1 + cB.2 - 1) (hA : cA.2 ≤ M) (hB : cB.2 ≤ M) (hM : 2 * M ≤ q)
    (hS : 2 * M ≤ (base + vA + vB).val) :
    ((base + vA + vB).val : ℤ) - 2 * M ≤ (arc base cA cB).1 ∧ (arc base cA cB).1 ≤ (base + vA + vB).val ∧
      ((base + vA + vB).val : ℤ) ≤ (arc base cA cB).2 ∧ (arc base cA cB).2 ≤ (base + vA + vB).val + 2 * M := by
  unfold arc
  dsimp only
  have hlo : ((base + (cA.1 : Fq) + (cB.1 : Fq)).val : ℤ) < q := by exact_mod_cast ZMod.val_lt _
  have e : base + vA + vB = ((((base + (cA.1 : Fq) + (cB.1 : Fq)).val : ℤ) + ((vA.val : ℤ) - cA.1) +
      ((vB.val : ℤ) - cB.1) : ℤ) : Fq) := by
    push_cast
    simp only [ZMod.natCast_val, ZMod.cast_id', id]
    ring
  rw [e, ZMod.val_intCast] at hS ⊢
  generalize ((base + (cA.1 : Fq) + (cB.1 : Fq)).val) = lo at *
  simp only [q] at *
  omega

theorem cell_len (w a : ℕ) : (cellAt w a).2 ≤ 2 ^ w := min_le_left _ _

/-- Sums in the middle of `[0, q)`, with `w₁ = 0`, pass the test. -/
theorem accepts_middle (p : Shared) (v : Signer → ModPair) (hw : ∀ k, p.w1 k = 0) (hd : ∀ k, |p.delta k| ≤ 200704)
    (hu : ∀ k, 0 ≤ p.uC k ∧ p.uC k ≤ 15)
    (hz : ∀ i, 4180000 ≤ (p.base.1 i + (v 0).1 i + (v 1).1 i).val ∧ (p.base.1 i + (v 0).1 i + (v 1).1 i).val ≤ 4200000)
    (hr : ∀ k, 4180000 ≤ (p.base.2 k + (v 0).2 k + (v 1).2 k).val ∧ (p.base.2 k + (v 0).2 k + (v 1).2 k).val ≤ 4200000) :
    Accepts p (topsOf v) (finesOf p v) := by
  have z (i) : InsideZ (coarseZ p (topsOf v) i) := by
    have := arc_near (p.base.1 i) ((v 0).1 i) ((v 1).1 i) _ _ (2 ^ 18) (cell_mem 18 _).1 (cell_mem 18 _).2
      (cell_mem 18 _).1 (cell_mem 18 _).2 (cell_len _ _) (cell_len _ _) (by norm_num) (by have := (hz i).1; omega)
    have h := hz i
    unfold InsideZ coarseZ
    simp only [topsOf, topZ_val, q]
    omega
  have r (k) : InsideR (coarseR p (topsOf v) k) ∧ ¬ MayHint p k (coarseR p (topsOf v) k) := by
    have := arc_near (p.base.2 k) ((v 0).2 k) ((v 1).2 k) _ _ (2 ^ 17) (cell_mem 17 _).1 (cell_mem 17 _).2
      (cell_mem 17 _).1 (cell_mem 17 _).2 (cell_len _ _) (cell_len _ _) (by norm_num) (by have := (hr k).1; omega)
    have h := hr k
    have d := abs_le.1 (hd k)
    have u := hu k
    unfold InsideR MayHint rHigh rLow bottom coarseR
    simp only [topsOf, topR_val, q, G, hw k, ZMod.val_zero, if_true]
    omega
  have e : bandOf p (topsOf v) = (∅, ∅) := by
    unfold bandOf
    rw [filter_eq_empty_iff.2 fun i _ h => h (z i),
      filter_eq_empty_iff.2 fun k _ h => h.elim (fun h => h (r k).1) fun h => (r k).2 h.1]
  unfold Accepts
  dsimp only
  rw [e]
  refine ⟨by simp [members], fun i h => absurd h (notMem_empty _), fun k h => absurd h (notMem_empty _), ?_⟩
  refine (card_eq_zero.2 (filter_eq_empty_iff.2 fun k _ => ?_)).trans_le (Nat.zero_le _)
  rw [if_neg (notMem_empty _)]
  exact (r k).2

theorem val_modq {n : ℕ} (x : Vec n ℤ) (i) (h0 : 0 ≤ x i) (h1 : x i < q) : ((modq x i).val : ℤ) = x i := by
  unfold modq
  rw [ZMod.val_intCast, Int.emod_eq_of_lt h0 h1]

/-- **Some hidden nonce piece passes**, whatever the named values, the hidden dither and the offsets are. -/
theorem accepted_draw (H : Bytes → Out) (A : Mat) {s : Pair} (hs : Gyre.Online.Short s) (n : Named) (u : Dither)
    (ζ : Offsets) (mu : Bytes) :
    ∃ x, gOf (update n.X n.J x) = n.g ∧ ∃ σ, (settleOut H A s n x u ζ mu).2 = some σ := by
  have hb : Gyre.Online.Bounds (cOf H mu 0) s (image A s) := Gyre.Online.bounds _ hs _
  generalize hc : cOf H mu 0 = c at hb
  let psi : Vec 5 ℤ := fun i => 8 * ((0 : Vec 5 ℤ) i + scale c s.1 i + G) +
    ditherSum (update (fun K => dither (n.X K)) n.J 0) i - (n.g i).val
  have hD (d : Piece → Vec 5 (ZMod 8)) (i) : 0 ≤ ditherSum d i ∧ ditherSum d i ≤ 21 := by
    have h0 := ZMod.val_lt (d 0 i); have h1 := ZMod.val_lt (d 1 i); have h2 := ZMod.val_lt (d 2 i)
    simp only [ditherSum, Fin.sum_univ_three]
    omega
  have hp (i) : 4180000 ≤ psi i ∧ psi i ≤ 4200000 := by
    have := abs_le.1 (hb.one i)
    have := hD (update (fun K => dither (n.X K)) n.J 0) i
    have := ZMod.val_lt (n.g i)
    simp only [psi, G, Pi.zero_apply]
    omega
  obtain ⟨x, hg, -, hy, hx⟩ := back_nonce (J := n.J) (X := n.X) (g := n.g) (y := 0) (e := scale c s.1) (psi := psi)
    (d := 0) (fun i => abs_le.1 (hb.one i)) (fun _ => rfl) (fun i => by have := hp i; simp only [q]; omega)
  have hr (k) : (A.app (modq 0) - scale c (modq s.2)) k = 523776 * ((0 : ZMod 16).val : Fq) + ((-scale c s.2 k : ℤ) : Fq) := by
    have : A.app (modq 0) k = 0 := by simp [Mat.app, ringMul, modq]
    rw [Pi.sub_apply, this, Gyre.Online.scale_modq_apply]
    simp
  have hhi : highBits (A.app (modq 0) - scale c (modq s.2)) = 0 := funext fun k => by
    have := abs_le.1 (hb.two k)
    rewrite [highBits_form]; exact Common.Regularity.hi_of (hr k) (by omega) (by omega)
  have hlo (k) : lowBits (A.app (modq 0) - scale c (modq s.2)) k = -scale c s.2 k := by
    have := abs_le.1 (hb.two k)
    rewrite [lowBits_form]; exact Common.Regularity.lo_of (hr k) (by omega) (by omega)
  let psi' : Vec 6 ℤ := fun k => 16 * lowBits (A.app (modq 0) - scale c (modq s.2)) k + dSum (update n.u n.J u) k +
    8 * G - (highBits (A.app (modq 0) - scale c (modq s.2)) k).val
  have hU (d : Dither) (k) : 0 ≤ ditherInt d k ∧ ditherInt d k ≤ 15 := by
    have := (d k).isLt
    simp only [ditherInt]
    omega
  have hp' (k) : 4180000 ≤ psi' k ∧ psi' k ≤ 4200000 := by
    have := abs_le.1 (hb.two k)
    have := dSum_range (update n.u n.J u) k
    have := hU (update n.u n.J u 2) k
    simp only [psi', hlo, hhi, G, Pi.zero_apply, ZMod.val_zero]
    omega
  obtain ⟨hw, hψ'⟩ := back_commit (A := A) (u := update n.u n.J u) (psi' := psi') hb hy (fun _ => rfl)
    (fun k => by have := hp' k; simp only [q]; omega)
  rw [hhi] at hw
  have hψ : psiOf (update n.X n.J x) c s = modq psi := funext fun i => by
    have := hx i
    simp only [psiOf, modq, Gyre.Online.scale_modq_apply]
    rw [← this]
    push_cast
    rfl
  refine ⟨x, hg, ?_⟩
  unfold settleOut
  dsimp only
  rw [hw, hc, hψ, hψ', shownOf_eq]
  dsimp only
  rw [if_pos]
  · exact ⟨_, rfl⟩
  have sum := base_add_sent (image A s) c (n.parts A c (0, modq psi', modq psi)) ζ 0 (ditherInt (update n.u n.J u 2))
  rw [sum_parts] at sum
  refine accepts_middle _ _ (fun _ => rfl) hb.low (hU _) (fun i => ?_) (fun k => ?_)
  · have e := congrFun (congrArg Prod.fst sum) i
    simp only [Prod.fst_add, Pi.add_apply] at e
    rw [e]
    have := val_modq psi i (by have := hp i; omega) (by have := hp i; simp only [q]; omega)
    have := hp i
    omega
  · have e := congrFun (congrArg Prod.snd sum) k
    simp only [Prod.snd_add, Pi.add_apply] at e
    rw [e]
    have := val_modq psi' k (by have := hp' k; omega) (by have := hp' k; simp only [q]; omega)
    have := hp' k
    omega
end Nunatak.Band

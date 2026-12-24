import Nunatak.Band.Proof.SignerCoord
/-! # The refined view of a signer's opened attempt: types, windows and classes

The refinement reads, on each coefficient of `ψ`, the sent value of the hidden part less its hidden offset: outside the band
(type 0) the offset within the coarse cell, less its residue modulo 8; on the band, inside the window (type 1), the offset
within the fine cell, less its residue modulo 8; on the band where the fine cell crosses the end of the window (type 2),
nothing. Likewise on `ψ'` with residues modulo 16. Given the refinement, the nonce is known up to the hidden offset, and the
commitment up to its own. -/
noncomputable section
namespace Nunatak.Band
open Classical Finset Function Common
open Nunatak.Protocol (Signer pieceOf ModPair complete)
open scoped BigOperators

section Key
variable (H : Bytes → Out) (mu : Bytes) (A : Mat) (s : Pair) (n : Named)

/-- The type of a coefficient of `ψ`: outside the band, on the band inside the window, or on the band across its end. -/
def typeZ (ω : Draw n × Offsets) (i : Fin (5 * 256)) : Fin 3 :=
  if i ∈ (sBand H mu A s n ω).1 then (if FitsZ H mu A s n ω i then 1 else 2) else 0
def typeR (ω : Draw n × Offsets) (k : Fin (6 * 256)) : Fin 3 :=
  if k ∈ (sBand H mu A s n ω).2 then (if FitsR H mu A s n ω k then 1 else 2) else 0
/-- The hidden offset, in steps of 8 on `ψ` and of 16 on `ψ'`. -/
def hidZ (ω : Draw n × Offsets) (i : Fin (5 * 256)) : ℕ :=
  if typeZ H mu A s n ω i = 0 then vZ H mu A s n ω i % 2 ^ 18 / 8
  else if typeZ H mu A s n ω i = 1 then vZ H mu A s n ω i % 64 / 8 else 0
def hidR (ω : Draw n × Offsets) (k : Fin (6 * 256)) : ℕ :=
  if typeR H mu A s n ω k = 0 then vR H mu A s n ω k % 2 ^ 17 / 16
  else if typeR H mu A s n ω k = 1 then vR H mu A s n ω k % 64 / 16 else 0
/-- The sent value less its hidden offset. -/
def baseZ (ω : Draw n × Offsets) (i : Fin (5 * 256)) : ℕ := vZ H mu A s n ω i - 8 * hidZ H mu A s n ω i
def baseR (ω : Draw n × Offsets) (k : Fin (6 * 256)) : ℕ := vR H mu A s n ω k - 16 * hidR H mu A s n ω k
/-- The refined view of an opened attempt. -/
def sKey (ω : Draw n × Offsets) :
    Vec 6 (ZMod 16) × Offsets × (Fin (5 * 256) → Fin 3 × ℕ) × (Fin (6 * 256) → Fin 3 × ℕ) :=
  ((sView H mu A s n ω).1, ω.2, fun i => (typeZ H mu A s n ω i, baseZ H mu A s n ω i),
    fun k => (typeR H mu A s n ω k, baseR H mu A s n ω k))

/-- The number of values that a coefficient of the nonce takes in a coarse cell, from a base with a given residue modulo 8, and
in a fine cell; likewise for the commitment with residues modulo 16. -/
def winZ0 (b : ℕ) : ℕ := (min (2 ^ 18 * (b / 2 ^ 18 + 1)) q - b + 7) / 8
def winZ1 (b : ℕ) : ℕ := (min (64 * (b / 64 + 1)) q - b + 7) / 8
def winR0 (b : ℕ) : ℕ := (min (2 ^ 17 * (b / 2 ^ 17 + 1)) q - b + 15) / 16
def winR1 (b : ℕ) : ℕ := (min (64 * (b / 64 + 1)) q - b + 15) / 16
/-- The lengths that the shapes read: the coarse and the fine window of each coefficient, from the sent value alone. -/
def zOf (ω : Draw n × Offsets) : (Fin (5 * 256) → ℕ × ℕ) × (Fin (6 * 256) → ℕ × ℕ) :=
  (fun i => (winZ0 (2 ^ 18 * (vZ H mu A s n ω i / 2 ^ 18) + vZ H mu A s n ω i % 8),
      winZ1 (64 * (vZ H mu A s n ω i / 64) + vZ H mu A s n ω i % 8)),
    fun k => (winR0 (2 ^ 17 * (vR H mu A s n ω k / 2 ^ 17) + vR H mu A s n ω k % 16),
      winR1 (64 * (vR H mu A s n ω k / 64) + vR H mu A s n ω k % 16)))
/-- The shape of a coefficient: a window of the coarse length, of the fine length, or one point. -/
def shapeOf (z : ℕ × ℕ) (τ : Fin 3) : Finset Fq :=
  Regularity.span 0 (if τ = 0 then z.1 else if τ = 1 then z.2 else 1)
/-- The base points of the nonce and of the commitment, read from the refined view. -/
def cY (ω : Draw n × Offsets) : Vec 5 Fq := fun i =>
  (((nZ H mu A s n ω i (baseZ H mu A s n ω i) + (n.g i).val - dZ n i) / 8 - G : ℤ) : Fq)
def cW (ω : Draw n × Offsets) : Vec 6 Fq := fun k =>
  (((G : ℤ) * ((sView H mu A s n ω).1 k).val +
    (nR H mu A s n ω k (baseR H mu A s n ω k) + ((sView H mu A s n ω).1 k).val - 8 * G - dR n k) / 16 : ℤ) : Fq)

/-- The run of an opened attempt, for the bounds by moduli and by squares. -/
def openRun : Run (Draw n × Offsets) ((Fin (5 * 256) → ℕ × ℕ) × (Fin (6 * 256) → ℕ × ℕ)) (Fin 3) where
  z := zOf H mu A s n
  pattern ω := (typeZ H mu A s n ω, typeR H mu A s n ω)
  centre ω := A.app (cY H mu A s n ω) - cW H mu A s n ω
  shapeY z i τ := shapeOf (z.1 i) τ
  shapeW z k τ := shapeOf (z.2 k) τ

end Key

/-- The sum of a base and two values in their cells, read in `[0, q)`, is the arc's start plus the two offsets in the cells,
when the arc does not wrap. -/
theorem arc_val (base vA vB : Fq) (cA cB : ℤ × ℤ) (hA0 : cA.1 ≤ vA.val) (hA1 : (vA.val : ℤ) ≤ cA.1 + cA.2 - 1)
    (hB0 : cB.1 ≤ vB.val) (hB1 : (vB.val : ℤ) ≤ cB.1 + cB.2 - 1) (hq : (arc base cA cB).2 < q) :
    ((base + vA + vB).val : ℤ) = (arc base cA cB).1 + ((vA.val : ℤ) - cA.1) + ((vB.val : ℤ) - cB.1) := by
  unfold arc at *
  dsimp only at *
  have hlo : ((base + (cA.1 : Fq) + (cB.1 : Fq)).val : ℤ) < q := by exact_mod_cast ZMod.val_lt _
  have e : base + vA + vB = ((((base + (cA.1 : Fq) + (cB.1 : Fq)).val : ℤ) + ((vA.val : ℤ) - cA.1) +
      ((vB.val : ℤ) - cB.1) : ℤ) : Fq) := by
    push_cast
    simp only [ZMod.natCast_val, ZMod.cast_id', id]
    ring
  rw [e, ZMod.val_intCast, Int.emod_eq_of_lt (by omega) (by omega)]

/-- The cell of a value of `Fq` that the top bits name holds it. -/
theorem cellAt_bounds (w : ℕ) (v : Fq) : (cellAt w (v.val / 2 ^ w)).1 ≤ v.val ∧
    (v.val : ℤ) ≤ (cellAt w (v.val / 2 ^ w)).1 + (cellAt w (v.val / 2 ^ w)).2 - 1 := cell_mem w v


section Split
variable (H : Bytes → Out) (mu : Bytes) (A : Mat) (s : Pair) (n : Named)

theorem vZ_lt (ω : Draw n × Offsets) (i : Fin (5 * 256)) : vZ H mu A s n ω i < q := ZMod.val_lt _
theorem vR_lt (ω : Draw n × Offsets) (k : Fin (6 * 256)) : vR H mu A s n ω k < q := ZMod.val_lt _

/-- On the band inside the window, the window's value moves with the hidden offset. -/
theorem nZ_split_fine (ω : Draw n × Offsets) (i : Fin (5 * 256)) (hf : FitsZ H mu A s n ω i) :
    nZ H mu A s n ω i (vZ H mu A s n ω i) =
      nZ H mu A s n ω i (vZ H mu A s n ω i - 8 * (vZ H mu A s n ω i % 64 / 8)) +
        8 * (vZ H mu A s n ω i % 64 / 8) := by
  have hq := vZ_lt H mu A s n ω i
  set v := vZ H mu A s n ω i with hv
  unfold FitsZ at hf
  rw [← hv] at hf
  have hlen : v % 64 ≤ fineLen v - 1 := by unfold fineLen fineStart; simp only [q] at *; omega
  have e1 : v = fineStart v + v % 64 := by unfold fineStart; omega
  have e2 : v - 8 * (v % 64 / 8) = fineStart v + v % 8 := by unfold fineStart; omega
  have hpos : 1 ≤ fineLen v := by unfold fineLen fineStart; simp only [q] at hq ⊢; omega
  have hlen' : ((v % 64 : ℕ) : ℤ) ≤ (fineLen v : ℤ) - 1 := by
    have h := (Nat.cast_le (α := ℤ)).mpr hlen
    rwa [Nat.cast_sub hpos, Nat.cast_one] at h
  have h8 : ((v % 8 : ℕ) : ℤ) ≤ ((v % 64 : ℕ) : ℤ) := by exact_mod_cast (by omega : v % 8 ≤ v % 64)
  have h1 := nZ_add H mu A s n ω i (fineStart v) (v % 64) (by linarith)
  have h2 := nZ_add H mu A s n ω i (fineStart v) (v % 8) (by linarith)
  rw [e2, h2]
  conv_lhs => rw [e1]
  rw [h1]
  push_cast
  omega


theorem nR_split_fine (ω : Draw n × Offsets) (k : Fin (6 * 256)) (hf : FitsR H mu A s n ω k) :
    nR H mu A s n ω k (vR H mu A s n ω k) =
      nR H mu A s n ω k (vR H mu A s n ω k - 16 * (vR H mu A s n ω k % 64 / 16)) +
        16 * (vR H mu A s n ω k % 64 / 16) := by
  have hq := vR_lt H mu A s n ω k
  set v := vR H mu A s n ω k with hv
  unfold FitsR at hf
  rw [← hv] at hf
  have hlen : v % 64 ≤ fineLen v - 1 := by unfold fineLen fineStart; simp only [q] at *; omega
  have e1 : v = fineStart v + v % 64 := by unfold fineStart; omega
  have e2 : v - 16 * (v % 64 / 16) = fineStart v + v % 16 := by unfold fineStart; omega
  have hpos : 1 ≤ fineLen v := by unfold fineLen fineStart; simp only [q] at hq ⊢; omega
  have hlen' : ((v % 64 : ℕ) : ℤ) ≤ (fineLen v : ℤ) - 1 := by
    have h := (Nat.cast_le (α := ℤ)).mpr hlen
    rwa [Nat.cast_sub hpos, Nat.cast_one] at h
  have h16 : ((v % 16 : ℕ) : ℤ) ≤ ((v % 64 : ℕ) : ℤ) := by exact_mod_cast (by omega : v % 16 ≤ v % 64)
  have h1 := nR_add H mu A s n ω k (fineStart v) (v % 64) (by linarith)
  have h2 := nR_add H mu A s n ω k (fineStart v) (v % 16) (by linarith)
  rw [e2, h2]
  conv_lhs => rw [e1]
  rw [h1]
  push_cast
  omega

theorem aZ_bounds (i : Fin (5 * 256)) : -64 ≤ aZ n i ∧ aZ n i ≤ 64 := by
  have h := (cover3 8 17 (Or.inl rfl) n.J (at3 n.X i)).1
  rw [show Nunatak.cell 17 = 64 by unfold Nunatak.cell; norm_num] at h
  exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

theorem aR_bounds (k : Fin (6 * 256)) : -128 ≤ aR A n k ∧ aR A n k ≤ 128 := by
  have h := (cover3 16 16 (Or.inr rfl) n.J (fun K => x'Of K (wOf A K n.g (n.X K) 0) (n.u K) k)).1
  rw [Nunatak.cell16] at h
  exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩


theorem arc_comm (base : Fq) (cA cB : ℤ × ℤ) : arc base cA cB = arc base cB cA := by
  unfold arc
  dsimp only
  rw [add_right_comm base]
  congr 1
  ring

theorem psi_sum (ω : Draw n × Offsets) (i : Fin (5 * 256)) :
    (sView H mu A s n ω).2.2 i = (sShared H mu A s n ω).base.1 i + (sSent H mu A s n ω 0).1 i +
      (sSent H mu A s n ω 1).1 i := by
  have h := base_add_sent (image A s) (sChal H mu A s n ω) (sParts H mu A s n ω) ω.2 (sView H mu A s n ω).1
    (ditherInt (n.u 2))
  rw [sParts, sum_parts] at h
  have := congrArg (fun p : ModPair => p.1 i) h
  simp only [Prod.fst_add, Pi.add_apply] at this
  exact this.symm

/-- On a coarse arc that is inside, the sum moves with the hidden value in its cell. -/
theorem coarse_lin {base vO : Fq} {cO : ℤ × ℤ} (hO0 : cO.1 ≤ vO.val) (hO1 : (vO.val : ℤ) ≤ cO.1 + cO.2 - 1) (a : ℕ)
    (hin : InsideZ (arc base (cellAt 18 a) cO)) (v : ℕ) (hv : v / 2 ^ 18 = a) (hvq : v < q) :
    1632 ≤ (base + (v : Fq) + vO).val ∧ (base + (v : Fq) + vO).val < q - 1632 ∧
      ((base + (v : Fq) + vO).val : ℤ) = (arc base (cellAt 18 a) cO).1 + ((v : ℤ) - 2 ^ 18 * a) + ((vO.val : ℤ) - cO.1) := by
  have hvv : ((v : Fq)).val = v := ZMod.val_natCast_of_lt hvq
  have hc := cellAt_bounds 18 (v : Fq)
  rw [hvv, hv] at hc
  unfold InsideZ at hin
  have e := arc_val base (v : Fq) vO (cellAt 18 a) cO (by rw [hvv]; exact hc.1) (by rw [hvv]; exact hc.2) hO0 hO1
    (by omega)
  rw [hvv] at e
  have hc1 : (cellAt 18 a).1 = 2 ^ 18 * a := by simp [cellAt]
  rw [hc1] at e hc
  have hL : (cellAt 18 a).2 ≥ 1 := by
    simp only [cellAt]
    have : 2 ^ 18 * a ≤ v := by omega
    simp only [q] at hvq ⊢
    omega
  unfold arc at hin e
  dsimp only at hin e
  refine ⟨?_, ?_, e⟩ <;> omega


theorem window_bounds {S c a : ℤ} (l : 1632 ≤ S) (u : S < q - 1632) (hc : |c| ≤ 196) (ha : -64 ≤ a ∧ a ≤ 64) :
    a ≤ S - 8 * c ∧ S - 8 * c < a + q := by
  have := abs_le.1 hc
  simp only [q] at *
  omega

theorem jS_cases : jS n = 0 ∨ jS n = 1 := by
  unfold jS; split_ifs <;> simp

theorem v_sub_tZ (ω : Draw n × Offsets) (i : Fin (5 * 256)) (v : ℕ) :
    (v : Fq) - tZ H mu A s n ω i = (sShared H mu A s n ω).base.1 i +
      (if jS n = 0 then (v : Fq) + (sSent H mu A s n ω 1).1 i else (sSent H mu A s n ω 0).1 i + (v : Fq)) := by
  rw [tZ, psi_sum]
  rcases jS_cases n with h | h
  · rw [if_pos h, h]; ring
  · rw [if_neg (by rw [h]; decide), h]; ring

/-- **Outside the band the window's value moves with the hidden value in its coarse cell.** -/
theorem nZ_coarse (hs : Gyre.Online.Short s) (ω : Draw n × Offsets) (i : Fin (5 * 256))
    (hin : i ∉ (sBand H mu A s n ω).1) (v : ℕ) (hv : v / 2 ^ 18 = vZ H mu A s n ω i / 2 ^ 18) (hvq : v < q) :
    nZ H mu A s n ω i v = (((v : Fq) - tZ H mu A s n ω i).val : ℤ) - 8 * scale (sChal H mu A s n ω) s.1 i ∧
      (((v : Fq) - tZ H mu A s n ω i).val : ℤ) = (((vZ H mu A s n ω i : Fq) - tZ H mu A s n ω i).val : ℤ) + v -
        vZ H mu A s n ω i ∧ 1632 ≤ ((v : Fq) - tZ H mu A s n ω i).val ∧
        ((v : Fq) - tZ H mu A s n ω i).val < q - 1632 := by
  have hband : InsideZ (coarseZ (sShared H mu A s n ω) (topsOf (sSent H mu A s n ω)) i) := by
    by_contra no
    exact hin (by simp only [sBand, bandAt, bandOf, mem_filter, mem_univ, true_and]; exact no)
  have hb := Gyre.Online.bounds (H (Gyre.Online.ctOf H mu (sView H mu A s n ω).1)) hs (image A s)
  have hcs := hb.one i
  have hwq := vZ_lt H mu A s n ω i
  have lin : ∃ K : ℤ, ∀ w : ℕ, w / 2 ^ 18 = vZ H mu A s n ω i / 2 ^ 18 → w < q →
      1632 ≤ ((w : Fq) - tZ H mu A s n ω i).val ∧ ((w : Fq) - tZ H mu A s n ω i).val < q - 1632 ∧
      (((w : Fq) - tZ H mu A s n ω i).val : ℤ) = K + w := by
    rcases jS_cases n with h | h
    · have hv0 : ((sSent H mu A s n ω 0).1 i).val = vZ H mu A s n ω i := by rw [vZ, h]
      unfold coarseZ at hband
      simp only [topsOf, topZ_val, hv0] at hband
      set vO := (sSent H mu A s n ω 1).1 i
      set cO := cellAt 18 (vO.val / 2 ^ 18)
      refine ⟨(arc ((sShared H mu A s n ω).base.1 i) (cellAt 18 (vZ H mu A s n ω i / 2 ^ 18)) cO).1 -
        2 ^ 18 * ((vZ H mu A s n ω i / 2 ^ 18 : ℕ) : ℤ) + ((vO.val : ℤ) - cO.1), fun w hw hwq => ?_⟩
      rw [v_sub_tZ, if_pos h, ← add_assoc]
      obtain ⟨l, u, e⟩ := coarse_lin (cellAt_bounds 18 vO).1 (cellAt_bounds 18 vO).2 _ hband w hw hwq
      exact ⟨l, u, by rw [e]; ring⟩
    · have hv1 : ((sSent H mu A s n ω 1).1 i).val = vZ H mu A s n ω i := by rw [vZ, h]
      unfold coarseZ at hband
      simp only [topsOf, topZ_val, hv1] at hband
      rw [arc_comm] at hband
      set vO := (sSent H mu A s n ω 0).1 i
      set cO := cellAt 18 (vO.val / 2 ^ 18)
      refine ⟨(arc ((sShared H mu A s n ω).base.1 i) (cellAt 18 (vZ H mu A s n ω i / 2 ^ 18)) cO).1 -
        2 ^ 18 * ((vZ H mu A s n ω i / 2 ^ 18 : ℕ) : ℤ) + ((vO.val : ℤ) - cO.1), fun w hw hwq => ?_⟩
      rw [v_sub_tZ, if_neg (show ¬ (jS n = 0) by rw [h]; decide), ← add_assoc, add_right_comm]
      obtain ⟨l, u, e⟩ := coarse_lin (cellAt_bounds 18 vO).1 (cellAt_bounds 18 vO).2 _ hband w hw hwq
      exact ⟨l, u, by rw [e]; ring⟩
  obtain ⟨K, lin⟩ := lin
  obtain ⟨l1, u1, e1⟩ := lin v hv hvq
  obtain ⟨l2, u2, e2⟩ := lin (vZ H mu A s n ω i) rfl hwq
  refine ⟨?_, by rw [e1, e2]; ring, l1, u1⟩
  have ha := aZ_bounds n i
  unfold nZ
  have e : (v : Fq) - tZ H mu A s n ω i - 8 * scale (sChal H mu A s n ω) (modq s.1) i =
      (((((v : Fq) - tZ H mu A s n ω i).val : ℤ) - 8 * scale (sChal H mu A s n ω) s.1 i : ℤ) : Fq) := by
    rw [Gyre.Online.scale_modq_apply]
    push_cast
    simp only [ZMod.natCast_val, ZMod.cast_id', id]
  rw [e]
  have hcs' : |scale (sChal H mu A s n ω) s.1 i| ≤ 196 := hcs
  have l1' : (1632 : ℤ) ≤ (((v : Fq) - tZ H mu A s n ω i).val : ℤ) := by exact_mod_cast l1
  have u1' : (((v : Fq) - tZ H mu A s n ω i).val : ℤ) < q - 1632 := by
    have : ((q - 1632 : ℕ) : ℤ) = (q : ℤ) - 1632 := by norm_num [q]
    rw [← this]; exact_mod_cast u1
  obtain ⟨w0, w1⟩ := window_bounds l1' u1' hcs' ha
  exact liftW_eq w0 w1

theorem psi'_sum (ω : Draw n × Offsets) (k : Fin (6 * 256)) :
    (sView H mu A s n ω).2.1 k = (sShared H mu A s n ω).base.2 k + (sSent H mu A s n ω 0).2 k +
      (sSent H mu A s n ω 1).2 k := by
  have h := base_add_sent (image A s) (sChal H mu A s n ω) (sParts H mu A s n ω) ω.2 (sView H mu A s n ω).1
    (ditherInt (n.u 2))
  rw [sParts, sum_parts] at h
  have := congrArg (fun p : ModPair => p.2 k) h
  simp only [Prod.snd_add, Pi.add_apply] at this
  exact this.symm

/-- On a coarse arc that is inside, the sum moves with the hidden value in its cell. -/
theorem coarse_linR {base vO : Fq} {cO : ℤ × ℤ} (hO0 : cO.1 ≤ vO.val) (hO1 : (vO.val : ℤ) ≤ cO.1 + cO.2 - 1) (a : ℕ)
    (hin : InsideR (arc base (cellAt 17 a) cO)) (v : ℕ) (hv : v / 2 ^ 17 = a) (hvq : v < q) :
    3264 ≤ (base + (v : Fq) + vO).val ∧ (base + (v : Fq) + vO).val < q - 3264 ∧
      ((base + (v : Fq) + vO).val : ℤ) = (arc base (cellAt 17 a) cO).1 + ((v : ℤ) - 2 ^ 17 * a) + ((vO.val : ℤ) - cO.1) := by
  have hvv : ((v : Fq)).val = v := ZMod.val_natCast_of_lt hvq
  have hc := cellAt_bounds 17 (v : Fq)
  rw [hvv, hv] at hc
  unfold InsideR at hin
  have e := arc_val base (v : Fq) vO (cellAt 17 a) cO (by rw [hvv]; exact hc.1) (by rw [hvv]; exact hc.2) hO0 hO1
    (by omega)
  rw [hvv] at e
  have hc1 : (cellAt 17 a).1 = 2 ^ 17 * a := by simp [cellAt]
  rw [hc1] at e hc
  have hL : (cellAt 17 a).2 ≥ 1 := by
    simp only [cellAt]
    have : 2 ^ 17 * a ≤ v := by omega
    simp only [q] at hvq ⊢
    omega
  unfold arc at hin e
  dsimp only at hin e
  refine ⟨?_, ?_, e⟩ <;> omega


theorem v_sub_tR (ω : Draw n × Offsets) (k : Fin (6 * 256)) (v : ℕ) :
    (v : Fq) - tR H mu A s n ω k = (sShared H mu A s n ω).base.2 k +
      (if jS n = 0 then (v : Fq) + (sSent H mu A s n ω 1).2 k else (sSent H mu A s n ω 0).2 k + (v : Fq)) := by
  rw [tR, psi'_sum]
  rcases jS_cases n with h | h
  · rw [if_pos h, h]; ring
  · rw [if_neg (by rw [h]; decide), h]; ring


theorem window_boundsR {S c a : ℤ} (l : 3264 ≤ S) (u : S < q - 3264) (hc : |c| ≤ 196) (ha : -128 ≤ a ∧ a ≤ 128) :
    a ≤ S + 16 * c ∧ S + 16 * c < a + q := by
  have := abs_le.1 hc
  simp only [q] at *
  omega

/-- **Outside the band the window's value of the commitment moves with the hidden value in its coarse cell.** -/
theorem nR_coarse (hs : Gyre.Online.Short s) (ω : Draw n × Offsets) (k : Fin (6 * 256))
    (hin : k ∉ (sBand H mu A s n ω).2) (v : ℕ) (hv : v / 2 ^ 17 = vR H mu A s n ω k / 2 ^ 17) (hvq : v < q) :
    nR H mu A s n ω k v = (((v : Fq) - tR H mu A s n ω k).val : ℤ) + 16 * scale (sChal H mu A s n ω) s.2 k ∧
      (((v : Fq) - tR H mu A s n ω k).val : ℤ) = (((vR H mu A s n ω k : Fq) - tR H mu A s n ω k).val : ℤ) + v -
        vR H mu A s n ω k ∧ 3264 ≤ ((v : Fq) - tR H mu A s n ω k).val ∧
        ((v : Fq) - tR H mu A s n ω k).val < q - 3264 := by
  have hband : InsideR (coarseR (sShared H mu A s n ω) (topsOf (sSent H mu A s n ω)) k) := by
    by_contra no
    exact hin (by simp only [sBand, bandAt, bandOf, mem_filter, mem_univ, true_and]; exact Or.inl no)
  have hb := Gyre.Online.bounds (H (Gyre.Online.ctOf H mu (sView H mu A s n ω).1)) hs (image A s)
  have hcs := hb.two k
  have hwq := vR_lt H mu A s n ω k
  have lin : ∃ K : ℤ, ∀ w : ℕ, w / 2 ^ 17 = vR H mu A s n ω k / 2 ^ 17 → w < q →
      3264 ≤ ((w : Fq) - tR H mu A s n ω k).val ∧ ((w : Fq) - tR H mu A s n ω k).val < q - 3264 ∧
      (((w : Fq) - tR H mu A s n ω k).val : ℤ) = K + w := by
    rcases jS_cases n with h | h
    · have hv0 : ((sSent H mu A s n ω 0).2 k).val = vR H mu A s n ω k := by rw [vR, h]
      unfold coarseR at hband
      simp only [topsOf, topR_val, hv0] at hband
      set vO := (sSent H mu A s n ω 1).2 k
      set cO := cellAt 17 (vO.val / 2 ^ 17)
      refine ⟨(arc ((sShared H mu A s n ω).base.2 k) (cellAt 17 (vR H mu A s n ω k / 2 ^ 17)) cO).1 -
        2 ^ 17 * ((vR H mu A s n ω k / 2 ^ 17 : ℕ) : ℤ) + ((vO.val : ℤ) - cO.1), fun w hw hwq => ?_⟩
      rw [v_sub_tR, if_pos h, ← add_assoc]
      obtain ⟨l, u, e⟩ := coarse_linR (cellAt_bounds 17 vO).1 (cellAt_bounds 17 vO).2 _ hband w hw hwq
      exact ⟨l, u, by rw [e]; ring⟩
    · have hv1 : ((sSent H mu A s n ω 1).2 k).val = vR H mu A s n ω k := by rw [vR, h]
      unfold coarseR at hband
      simp only [topsOf, topR_val, hv1] at hband
      rw [arc_comm] at hband
      set vO := (sSent H mu A s n ω 0).2 k
      set cO := cellAt 17 (vO.val / 2 ^ 17)
      refine ⟨(arc ((sShared H mu A s n ω).base.2 k) (cellAt 17 (vR H mu A s n ω k / 2 ^ 17)) cO).1 -
        2 ^ 17 * ((vR H mu A s n ω k / 2 ^ 17 : ℕ) : ℤ) + ((vO.val : ℤ) - cO.1), fun w hw hwq => ?_⟩
      rw [v_sub_tR, if_neg (show ¬ (jS n = 0) by rw [h]; decide), ← add_assoc, add_right_comm]
      obtain ⟨l, u, e⟩ := coarse_linR (cellAt_bounds 17 vO).1 (cellAt_bounds 17 vO).2 _ hband w hw hwq
      exact ⟨l, u, by rw [e]; ring⟩
  obtain ⟨K, lin⟩ := lin
  obtain ⟨l1, u1, e1⟩ := lin v hv hvq
  obtain ⟨l2, u2, e2⟩ := lin (vR H mu A s n ω k) rfl hwq
  refine ⟨?_, by rw [e1, e2]; ring, l1, u1⟩
  have ha := aR_bounds A n k
  unfold nR
  have e : (v : Fq) - tR H mu A s n ω k + 16 * scale (sChal H mu A s n ω) (modq s.2) k =
      (((((v : Fq) - tR H mu A s n ω k).val : ℤ) + 16 * scale (sChal H mu A s n ω) s.2 k : ℤ) : Fq) := by
    rw [Gyre.Online.scale_modq_apply]
    push_cast
    simp only [ZMod.natCast_val, ZMod.cast_id', id]
  rw [e]
  have hcs' : |scale (sChal H mu A s n ω) s.2 k| ≤ 196 := hcs
  have l1' : (3264 : ℤ) ≤ (((v : Fq) - tR H mu A s n ω k).val : ℤ) := by exact_mod_cast l1
  have u1' : (((v : Fq) - tR H mu A s n ω k).val : ℤ) < q - 3264 := by
    have : ((q - 3264 : ℕ) : ℤ) = (q : ℤ) - 3264 := by norm_num [q]
    rw [← this]; exact_mod_cast u1
  obtain ⟨w0, w1⟩ := window_boundsR l1' u1' hcs' ha
  exact liftW_eq w0 w1


theorem hidZ_of (ω : Draw n × Offsets) (i : Fin (5 * 256)) :
    (i ∉ (sBand H mu A s n ω).1 → typeZ H mu A s n ω i = 0 ∧ hidZ H mu A s n ω i = vZ H mu A s n ω i % 2 ^ 18 / 8) ∧
    (i ∈ (sBand H mu A s n ω).1 → FitsZ H mu A s n ω i →
      typeZ H mu A s n ω i = 1 ∧ hidZ H mu A s n ω i = vZ H mu A s n ω i % 64 / 8) ∧
    (i ∈ (sBand H mu A s n ω).1 → ¬ FitsZ H mu A s n ω i → typeZ H mu A s n ω i = 2 ∧ hidZ H mu A s n ω i = 0) := by
  refine ⟨fun h => ?_, fun h f => ?_, fun h f => ?_⟩
  · have t : typeZ H mu A s n ω i = 0 := by simp only [typeZ, if_neg h]
    exact ⟨t, by simp only [hidZ, t, if_true]⟩
  · have t : typeZ H mu A s n ω i = 1 := by simp only [typeZ, if_pos h, if_pos f]
    exact ⟨t, by simp only [hidZ, t, if_true]; rfl⟩
  · have t : typeZ H mu A s n ω i = 2 := by simp only [typeZ, if_pos h, if_neg f]
    exact ⟨t, by simp only [hidZ, t]; rfl⟩

theorem hidR_of (ω : Draw n × Offsets) (k : Fin (6 * 256)) :
    (k ∉ (sBand H mu A s n ω).2 → typeR H mu A s n ω k = 0 ∧ hidR H mu A s n ω k = vR H mu A s n ω k % 2 ^ 17 / 16) ∧
    (k ∈ (sBand H mu A s n ω).2 → FitsR H mu A s n ω k →
      typeR H mu A s n ω k = 1 ∧ hidR H mu A s n ω k = vR H mu A s n ω k % 64 / 16) ∧
    (k ∈ (sBand H mu A s n ω).2 → ¬ FitsR H mu A s n ω k → typeR H mu A s n ω k = 2 ∧ hidR H mu A s n ω k = 0) := by
  refine ⟨fun h => ?_, fun h f => ?_, fun h f => ?_⟩
  · have t : typeR H mu A s n ω k = 0 := by simp only [typeR, if_neg h]
    exact ⟨t, by simp only [hidR, t, if_true]⟩
  · have t : typeR H mu A s n ω k = 1 := by simp only [typeR, if_pos h, if_pos f]
    exact ⟨t, by simp only [hidR, t, if_true]; rfl⟩
  · have t : typeR H mu A s n ω k = 2 := by simp only [typeR, if_pos h, if_neg f]
    exact ⟨t, by simp only [hidR, t]; rfl⟩

theorem cast_fine (v c : ℕ) : ((v % 64 / c : ℕ) : ℤ) = v % 64 / c := rfl
/-- Taking off the offset keeps the coarse cell. -/
theorem base_cell {v m c : ℕ} (b : ℕ) (h : v < b) : (v - c * (v % m / c)) / m = v / m ∧ v - c * (v % m / c) < b ∧
    ((v - c * (v % m / c) : ℕ) : ℤ) = (v : ℤ) - c * ((v % m / c : ℕ) : ℤ) := by
  have le : c * (v % m / c) ≤ v % m := Nat.mul_div_le ..
  refine ⟨?_, by omega, by rw [Nat.cast_sub (le.trans (Nat.mod_le ..)), Nat.cast_mul]⟩
  rcases m.eq_zero_or_pos with rfl | pos
  · simp
  · have e := Nat.div_add_mod v m
    have lt := Nat.mod_lt v pos
    rw [show v - c * (v % m / c) = v % m - c * (v % m / c) + m * (v / m) by omega, Nat.add_mul_div_left _ _ pos,
      Nat.div_eq_of_lt (by omega), zero_add]

/-- The window's value at the sent value is that at the base plus the hidden offset. -/
theorem nZ_base (hs : Gyre.Online.Short s) (ω : Draw n × Offsets) (i : Fin (5 * 256)) :
    nZ H mu A s n ω i (vZ H mu A s n ω i) = nZ H mu A s n ω i (baseZ H mu A s n ω i) + 8 * hidZ H mu A s n ω i := by
  obtain ⟨h0, h1, h2⟩ := hidZ_of H mu A s n ω i
  have hq := vZ_lt H mu A s n ω i
  unfold baseZ
  by_cases hb : i ∈ (sBand H mu A s n ω).1
  · by_cases hf : FitsZ H mu A s n ω i
    · rw [(h1 hb hf).2, cast_fine]
      exact nZ_split_fine H mu A s n ω i hf
    · rw [(h2 hb hf).2]; simp
  · rw [(h0 hb).2]
    set v := vZ H mu A s n ω i with hv
    obtain ⟨e1, -, -⟩ := nZ_coarse H mu A s n hs ω i hb v rfl hq
    obtain ⟨c1, c2, hc⟩ := base_cell (m := 2 ^ 18) (c := 8) q hq
    obtain ⟨e2, e3, -⟩ := nZ_coarse H mu A s n hs ω i hb (v - 8 * (v % 2 ^ 18 / 8)) c1 c2
    rw [e1, e2, e3, ← hv, hc, Nat.cast_ofNat]
    ring

theorem nR_base (hs : Gyre.Online.Short s) (ω : Draw n × Offsets) (k : Fin (6 * 256)) :
    nR H mu A s n ω k (vR H mu A s n ω k) = nR H mu A s n ω k (baseR H mu A s n ω k) + 16 * hidR H mu A s n ω k := by
  obtain ⟨h0, h1, h2⟩ := hidR_of H mu A s n ω k
  have hq := vR_lt H mu A s n ω k
  unfold baseR
  by_cases hb : k ∈ (sBand H mu A s n ω).2
  · by_cases hf : FitsR H mu A s n ω k
    · rw [(h1 hb hf).2, cast_fine]
      exact nR_split_fine H mu A s n ω k hf
    · rw [(h2 hb hf).2]; simp
  · rw [(h0 hb).2]
    set v := vR H mu A s n ω k with hv
    obtain ⟨e1, -, -⟩ := nR_coarse H mu A s n hs ω k hb v rfl hq
    obtain ⟨c1, c2, hc⟩ := base_cell (m := 2 ^ 17) (c := 16) q hq
    obtain ⟨e2, e3, -⟩ := nR_coarse H mu A s n hs ω k hb (v - 16 * (v % 2 ^ 17 / 16)) c1 c2
    rw [e1, e2, e3, ← hv, hc, Nat.cast_ofNat]
    ring

/-- **The nonce is the base point plus the hidden offset.** -/
theorem y_split (hs : Gyre.Online.Short s) (ω : Draw n × Offsets) (i : Fin (5 * 256)) :
    drawY n ω.1 i = cY H mu A s n ω i + (hidZ H mu A s n ω i : Fq) := by
  rw [yZ_eq H mu A s n ω i, nZ_base H mu A s n hs ω i, cY]
  have e : (nZ H mu A s n ω i (baseZ H mu A s n ω i) + 8 * (hidZ H mu A s n ω i : ℤ) + (n.g i).val - dZ n i) / 8 =
      (nZ H mu A s n ω i (baseZ H mu A s n ω i) + (n.g i).val - dZ n i) / 8 + hidZ H mu A s n ω i := by
    rw [show nZ H mu A s n ω i (baseZ H mu A s n ω i) + 8 * (hidZ H mu A s n ω i : ℤ) + (n.g i).val - dZ n i =
      nZ H mu A s n ω i (baseZ H mu A s n ω i) + (n.g i).val - dZ n i + (hidZ H mu A s n ω i : ℤ) * 8 by ring]
    exact Int.add_mul_ediv_right _ _ (by norm_num)
  push_cast at e ⊢
  rw [e]
  push_cast
  ring

/-- **The commitment is the base point plus the hidden offset.** -/
theorem w_split (hs : Gyre.Online.Short s) (ω : Draw n × Offsets) (k : Fin (6 * 256)) :
    drawW A n ω.1 k = cW H mu A s n ω k + (hidR H mu A s n ω k : Fq) := by
  rw [wR_eq H mu A s n ω k, nR_base H mu A s n hs ω k, cW]
  have e : (nR H mu A s n ω k (baseR H mu A s n ω k) + 16 * (hidR H mu A s n ω k : ℤ) +
      ((sView H mu A s n ω).1 k).val - 8 * G - dR n k) / 16 =
      (nR H mu A s n ω k (baseR H mu A s n ω k) + ((sView H mu A s n ω).1 k).val - 8 * G - dR n k) / 16 +
        hidR H mu A s n ω k := by
    rw [show nR H mu A s n ω k (baseR H mu A s n ω k) + 16 * (hidR H mu A s n ω k : ℤ) +
      ((sView H mu A s n ω).1 k).val - 8 * G - dR n k = nR H mu A s n ω k (baseR H mu A s n ω k) +
        ((sView H mu A s n ω).1 k).val - 8 * G - dR n k + (hidR H mu A s n ω k : ℤ) * 16 by ring]
    exact Int.add_mul_ediv_right _ _ (by norm_num)
  push_cast at e ⊢
  rw [e]
  push_cast
  ring


/-! ## The classes of the refined view -/

/-- The length of the window of a type, from its base. -/
def lenZ (τ : Fin 3) (b : ℕ) : ℕ := if τ = 0 then winZ0 b else if τ = 1 then winZ1 b else 1
def lenR (τ : Fin 3) (b : ℕ) : ℕ := if τ = 0 then winR0 b else if τ = 1 then winR1 b else 1

theorem shapeZ_eq (ω : Draw n × Offsets) (i : Fin (5 * 256)) :
    shapeOf ((zOf H mu A s n ω).1 i) (typeZ H mu A s n ω i) =
      Regularity.span 0 (lenZ (typeZ H mu A s n ω i) (baseZ H mu A s n ω i)) := by
  obtain ⟨h0, h1, h2⟩ := hidZ_of H mu A s n ω i
  have hq := vZ_lt H mu A s n ω i
  unfold shapeOf lenZ zOf baseZ
  by_cases hb : i ∈ (sBand H mu A s n ω).1
  · by_cases hf : FitsZ H mu A s n ω i
    · obtain ⟨t, e⟩ := h1 hb hf
      rw [t, e]
      simp only [show (1 : Fin 3) ≠ 0 by decide, if_false, if_true]
      rw [show 64 * (vZ H mu A s n ω i / 64) + vZ H mu A s n ω i % 8 = vZ H mu A s n ω i - 8 * (vZ H mu A s n ω i % 64 / 8) by omega]
    · obtain ⟨t, e⟩ := h2 hb hf
      rw [t]
      simp only [show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, if_false]
  · obtain ⟨t, e⟩ := h0 hb
    rw [t, e]
    simp only [if_true]
    rw [show 2 ^ 18 * (vZ H mu A s n ω i / 2 ^ 18) + vZ H mu A s n ω i % 8 = vZ H mu A s n ω i - 8 * (vZ H mu A s n ω i % 2 ^ 18 / 8) by omega]

theorem shapeR_eq (ω : Draw n × Offsets) (k : Fin (6 * 256)) :
    shapeOf ((zOf H mu A s n ω).2 k) (typeR H mu A s n ω k) =
      Regularity.span 0 (lenR (typeR H mu A s n ω k) (baseR H mu A s n ω k)) := by
  obtain ⟨h0, h1, h2⟩ := hidR_of H mu A s n ω k
  have hq := vR_lt H mu A s n ω k
  unfold shapeOf lenR zOf baseR
  by_cases hb : k ∈ (sBand H mu A s n ω).2
  · by_cases hf : FitsR H mu A s n ω k
    · obtain ⟨t, e⟩ := h1 hb hf
      rw [t, e]
      simp only [show (1 : Fin 3) ≠ 0 by decide, if_false, if_true]
      rw [show 64 * (vR H mu A s n ω k / 64) + vR H mu A s n ω k % 16 = vR H mu A s n ω k - 16 * (vR H mu A s n ω k % 64 / 16) by omega]
    · obtain ⟨t, e⟩ := h2 hb hf
      rw [t]
      simp only [show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, if_false]
  · obtain ⟨t, e⟩ := h0 hb
    rw [t, e]
    simp only [if_true]
    rw [show 2 ^ 17 * (vR H mu A s n ω k / 2 ^ 17) + vR H mu A s n ω k % 16 = vR H mu A s n ω k - 16 * (vR H mu A s n ω k % 2 ^ 17 / 16) by omega]

/-- The hidden offset lies within the window of its type. -/
theorem hidZ_lt (ω : Draw n × Offsets) (i : Fin (5 * 256)) :
    hidZ H mu A s n ω i < lenZ (typeZ H mu A s n ω i) (baseZ H mu A s n ω i) := by
  obtain ⟨h0, h1, h2⟩ := hidZ_of H mu A s n ω i
  have hq := vZ_lt H mu A s n ω i
  unfold lenZ baseZ
  by_cases hb : i ∈ (sBand H mu A s n ω).1
  · by_cases hf : FitsZ H mu A s n ω i
    · obtain ⟨t, e⟩ := h1 hb hf
      rw [t, e]
      simp only [show (1 : Fin 3) ≠ 0 by decide, if_false, if_true, winZ1]
      simp only [q] at *
      omega
    · obtain ⟨t, e⟩ := h2 hb hf
      rw [t, e]
      simp only [show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, if_false]
      omega
  · obtain ⟨t, e⟩ := h0 hb
    rw [t, e]
    simp only [if_true, winZ0]
    simp only [q] at *
    omega

theorem hidR_lt (ω : Draw n × Offsets) (k : Fin (6 * 256)) :
    hidR H mu A s n ω k < lenR (typeR H mu A s n ω k) (baseR H mu A s n ω k) := by
  obtain ⟨h0, h1, h2⟩ := hidR_of H mu A s n ω k
  have hq := vR_lt H mu A s n ω k
  unfold lenR baseR
  by_cases hb : k ∈ (sBand H mu A s n ω).2
  · by_cases hf : FitsR H mu A s n ω k
    · obtain ⟨t, e⟩ := h1 hb hf
      rw [t, e]
      simp only [show (1 : Fin 3) ≠ 0 by decide, if_false, if_true, winR1]
      simp only [q] at *
      omega
    · obtain ⟨t, e⟩ := h2 hb hf
      rw [t, e]
      simp only [show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, if_false]
      omega
  · obtain ⟨t, e⟩ := h0 hb
    rw [t, e]
    simp only [if_true, winR0]
    simp only [q] at *
    omega

end Split
end Nunatak.Band

import Sylvanite.Proof.Math.Live.AttemptZ
import Sylvanite.Proof.Math.Live.AttemptRom
import Sylvanite.Proof.Math.Live.AttemptSmall
import Sylvanite.Proof.Math.Nizk.RestartTails
import Sylvanite.Proof.Math.Nizk.Key
import Sylvanite.Proof.Math.Protocol.Bytes.FactsInstance
import Sylvanite.Proof.Math.Protocol.ConcreteLaws
/-! The success rate of a KeyGen attempt. -/
open ENNReal Matrix
namespace Sylvanite.Live
open Privacy Nizk Sample KeyLayout

variable {P : Params} {k : KeyCfg P} {lam a : ℕ} (ok : k.Ok lam a) (H : Hashes P)

include ok in
/-- The key prover restarts when `z` fails its test, and otherwise almost never. -/
theorem key_restart (hg : k.g ≤ 24) (hl : 2 * k.l ≤ 2 ^ k.logD) (hB : k.B ≤ 2 ^ 100) (pk A w)
    (y : Fin k.J → ℤ) {T : ℕ} (hT : T ≤ 2 ^ num(digestBits - 24)) (L : (k.sys H).L) (hL : L.length ≤ T) :
    Pr (((k.sys H).prove pk A w y).run (k.sys H).ro L) (fun o => o.1 = none)
      ≤ Pr (U (Raw k.B)) (fun x => (k.guard (St := PubKey H × P.MatA)).zok (fun r =>
          (((x.binZ 0 k.J (ne P * P.N) *ᵥ KeyCfg.coefZ w + y) r : ℤ) : ZMod P.q)) = false)
        + 1 / 10 ^ 6 := by
  have hb : 256 * (_ + k.ρ * (k.J + 0 + k.nc) + _) + 1 ≤ _ := ok.blocks
  let fr := Front.ofProj (B := k.B) (k.guard (St := PubKey H × P.MatA)) k.noProj
  let qd := k.quad (KeyCfg.key H)
  have wf := ok.num.wf (St := PubKey H) (B := k.B)
    ⟨fun s => fr.A (s, A), fun s => fr.b (s, A), fun s => fr.zok (s, A)⟩
    ⟨fun s => qd.lin (s, A), qd.pairs, fun s => qd.quad (s, A), fun s => qd.tgt (s, A)⟩ ok.blocks
  simp only [ZMod.natCast_zmod_val] at wf
  have := @TailB.ofStreams_restart_le _ _ _ _ _ _ _ Digest _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (k.sys H).decQ wf ok.num.bits_le ok.num.le_q ok.num.g_le ok.num.logN_le (by omega)
    (by omega) (by omega) pk (k.table w y) T L hL
  refine this.trans ?_
  rw [add_assoc, add_assoc]
  refine add_le_add (le_of_eq (Pr_congr _ fun x => ?_)) (le_trans ?_ small_sum)
  · have e := KeyCfg.sim_proj ok H pk A w y x
    change (fr.zok (pk, A) ((KeyCfg.sim ok H).proj pk A w y x) = false) ↔ _
    have : (k.noProj (St := PubKey H × P.MatA)).zok = fun _ => true := by
      funext z; simp [Proj.zok, noProj]
    rw [e]
    simp only [fr, Front.ofProj, this, Bool.and_true]
    rfl
  · rw [KeyCfg.card_digest, ← add_assoc]
    refine add_le_add ?_ (table_small hT ok.num.fresh_le le_rfl)
    refine (add_le_add (add_le_add (mul_inv_pow_le (b := 100) (by omega))
      (mul_inv_pow_le (b := 100) (by omega)))
      (add_le_add (grind_small hg) (pos_small hl ok.num.logN_le))).trans ?_
    calc _ = 4 * ((2 : ℝ≥0∞) ^ 100)⁻¹ := by ring
      _ ≤ _ := by gcongr; norm_num

variable {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  (c : ClientCfg P K)

theorem toA_none (h2 : 2 ^ C.qb ≤ 2 * P.q) (hb : C.qb ≤ 64) (hB : P.N * 256 ≤ 17 * C.B) :
    Pr (U (Fin P.n × Fin P.n → Strm C.B)) (fun r => C.toA r = none)
      ≤ (P.n * P.n * P.N : ℕ) * (2 ^ 256)⁻¹ := by
  have h1 : Pr (U (Strm C.B)) (fun s => C.unifN s = none) ≤ P.N * (2 ^ 256)⁻¹ := by
    have := (Sampler.reads_vec P.q C.qb P.N).uniform_run_blocks hB
    rw [← Pr_map (U (Strm C.B)) C.unifN (· = none), Pr_eq_apply]
    exact (DFunLike.congr_fun this _).trans_le
      ((Sampler.vec_none_le hb _).trans (by gcongr; exact Sampler.rej_le_half h2))
  calc _ ≤ Pr (U (Fin P.n × Fin P.n → Strm C.B)) (fun r => ∃ ij, C.unifN (r ij) = none) :=
        Pr_mono' _ fun r hr => by
          unfold Consts.toA at hr
          split_ifs at hr with h
          simpa only [not_forall, Bool.not_eq_true, Option.isSome_eq_false_iff,
            Option.isNone_iff_eq_none] using h
    _ ≤ ∑ _ij : Fin P.n × Fin P.n, (P.N : ℝ≥0∞) * (2 ^ 256)⁻¹ :=
        (Pr_exists_le _ _).trans (Finset.sum_le_sum fun ij _ =>
          (Pr_U_coord ij fun s => C.unifN s = none).trans_le h1)
    _ = _ := by simp [mul_assoc]

/-- The side conditions of `keyRate_concrete`: `e / 10^6` bounds the failure of the guard's
test, and the rate `α / 1000` is below `a₁ / 10^6` times the rest. -/
def keyCheck (C : Consts P) (k : KeyCfg P) (X : ℕ) (u : ℚ) (e a₁ α : ℕ) : Prop :=
  zCheck C.ladG k.J X k.T2 k.zb u e = true ∧ k.C.g₀.F2 + k.C.g₁.F2 + k.C.g₂.F2 ≤ X ∧
    k.g ≤ 24 ∧ 2 * k.l ≤ 2 ^ k.logD ∧ gaussUnits C.ladG C.Jg ≤ 2 ^ 64 ∧
    2 ^ C.qb ≤ 2 * P.q ∧ C.qb ≤ 64 ∧ P.N * 256 ≤ 17 * C.B ∧ P.n * P.n * P.N ≤ 2 ^ 64 ∧
    e + 2 ≤ 10 ^ 6 ∧ (1000 * α + 2) * 10 ^ 6 ≤ a₁ * (10 ^ 6 - (e + 2))

instance (C : Consts P) (k : KeyCfg P) (X u e a₁ α) : Decidable (keyCheck C k X u e a₁ α) := by
  unfold keyCheck; infer_instance

theorem micro_le {n a b : ℕ} (h : n ≤ 2 ^ b) (hb : b + 20 ≤ a) :
    (n : ℝ≥0∞) / 2 ^ a ≤ 1 / 10 ^ 6 :=
  (mul_inv_pow_le (b := 20) ((Nat.mul_le_mul_right _ h).trans
    (by rw [← pow_add]; exact Nat.pow_le_pow_right two_pos hb))).trans
    (by rw [one_div]; exact ENNReal.inv_le_inv.2 (by norm_num))

include ok in
/-- **KeyGen's rate**, given that the secrets pass (K1) and (K2) with probability at least `a₁ / 10^6`. -/
theorem keyRate_concrete (hJ : k.J = C.Jg) (hg : C.GaussFits C.ladG C.Jg) (hB : k.B ≤ 2 ^ 100)
    {X e a₁ α T : ℕ} {u : ℚ} (h : keyCheck C k X u e a₁ α) (hT : T ≤ 2 ^ num(digestBits - 24))
    (hc : (a₁ : ℝ≥0∞) / 10 ^ 6 ≤ Pr (C.full c k).keyCoins
      fun s => (C.full c k).cert s.wit ∧ s.K2) : (C.full c k).KeyRate T (α / 1000) := by
  obtain ⟨hz, hX, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  obtain ⟨id, B, qb, logN, ψ, lr, lw, lβ, l0, l1, lg, κ, J0, J1, Jg, reps, pd, a1, a2, a3, a4⟩ := C
  obtain rfl : k.J = Jg := hJ
  set C : Consts P :=
    ⟨id, B, qb, logN, ψ, lr, lw, lβ, l0, l1, lg, κ, J0, J1, k.J, reps, pd, a1, a2, a3, a4⟩
  have hD : Close (1 / 10 ^ 6) ((C.full c k).DpkMask.map fun y => y)
      (dGaussVec (fun _ : Fin k.J => width C.ladG) 0) := by
    refine Close.mono ?_ (micro_le (a := 116) h3 (by norm_num))
    have := Consts.gaussL_close hg
    erw [PMF.map_id]
    exact this
  have hS : (T : ℝ≥0∞) / Fintype.card (C.full c k).H.Seed ≤ 1 / 10 ^ 6 := by
    have e : (Fintype.card (C.full c k).H.Seed : ℝ≥0∞) = 2 ^ num(digestBits) := KeyCfg.card_digest
    rw [e]; exact micro_le (a := num(digestBits)) (b := num(digestBits - 24)) hT (by decide)
  have hA := (toA_none (C := C) h4 h5 h6).trans (micro_le (a := 256) h7 (by norm_num))
  have hf := ne_top_of_le_ne_top
    (show (1 / 10 ^ 6 + 1 / 10 ^ 6 : ℝ≥0∞) ≠ ∞ by finiteness) (add_le_add le_rfl hS)
  refine keyRate (φ := (e + 2 : ℕ) / 10 ^ 6) hA hc (fun pk M w hw L hL => ?_)
    hf
    ((add_le_add le_rfl (add_le_add le_rfl hS)).trans ?_)
  · refine (ex_le_add _ fun y _ => key_restart ok C.hashes h1 h2 hB pk M w y hT L hL).trans ?_
    refine (add_le_add (zok_int k.guard (zBound hz) ok.rows (ok.cols.mul_left _) ok.blocksR 0 hD
      ((KeyCfg.sum_coefZ_le hw).trans hX)) le_rfl).trans (le_of_eq ?_)
    rw [← ENNReal.add_div, ← ENNReal.add_div]; push_cast; rw [add_assoc, one_add_one_eq_two]
  · have l1 : ((e + 2 : ℕ) : ℝ≥0∞) / 10 ^ 6 ≤ 1 :=
      ENNReal.div_le_of_le_mul (by rw [one_mul]; exact_mod_cast h8)
    rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness), ENNReal.toReal_mul,
      ENNReal.toReal_sub_of_le l1 one_ne_top, ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness)]
    have h9' : (((1000 * α + 2) * 10 ^ 6 : ℕ) : ℝ) ≤ (a₁ * (10 ^ 6 - (e + 2)) : ℕ) := by
      exact_mod_cast h9
    rw [Nat.cast_mul a₁, Nat.cast_sub h8] at h9'
    simp only [ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
      ENNReal.toReal_natCast, ENNReal.toReal_one]
    push_cast at h9' ⊢
    linarith

end Sylvanite.Live

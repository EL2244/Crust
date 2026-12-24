import Sylvanite.Proof.Math.Live.AttemptKey
import Sylvanite.Proof.Math.Live.AttemptNorm
/-! The success rate of a Blind attempt, under every key. -/
open ENNReal Matrix
namespace Sylvanite.Live
open Privacy Nizk Sample Client Math.Projection

variable {P : Params} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} (ok : c.Ok)

theorem norms_iff (w : P.ClWit) (key : P.FullKey) (h ct) (X₀ X₁ : ℕ) : Norms w key h ct X₀ X₁ ↔
    normSq (flat (ix₀ P) (vec₀ w key h ct)) ≤ X₀ ∧ normSq (flat (ix₁ P) (vec₁ w key ct)) ≤ X₁ := by
  simp only [normSq_flat, Fintype.sum_sum_type, Norms, nsqq_eq, vec₀, vec₁, add_assoc]

include ok in
/-- The client prover restarts when `z₀` or `z₁` fails its test, and otherwise almost never. -/
theorem client_restart (H : Hashes P) (hg : c.g ≤ 24) (hl : 2 * c.l ≤ 2 ^ c.logN)
    (hB : c.B ≤ 2 ^ 64) (hμ : c.μ ≤ 64) (hK : 2 ^ 128 ≤ P.q ^ c.e) (hη : 2 ^ num(digestBits) ≤ P.q ^ c.η)
    (st key w) (y : c.Mask) {T : ℕ} (hT : T ≤ 2 ^ num(digestBits - 24)) (L : (c.sys H).L) (hL : L.length ≤ T) :
    Pr (((c.sys H).prove st key w y).run (c.sys H).ro L) (fun o => o.1 = none)
      ≤ Pr (U (Raw c.B)) (fun x => (c.proj₀ (H := H)).zok (fun r => ∑ j : Fin (n₀ P * P.N),
          x.bin P.q (n₀ P * P.N) 0 r j * flat (ix₀ P) (vec₀ w key st.h st.ct) j
            + (y.1 r : ZMod P.q)) = false)
        + Pr (U (Raw c.B)) (fun x => (c.proj₁ (H := H)).zok (fun r => ∑ j : Fin (n₁ P * P.N),
          x.bin P.q (n₁ P * P.N) 1 r j * flat (ix₁ P) (vec₁ w key st.ct) j
            + (y.2 r : ZMod P.q)) = false)
        + 1 / 10 ^ 6 := by
  have b1 := ok.blkΓ; have b2 := ok.blkγ; have b3 := ok.blkr
  have sm {n : ℕ} (h : n ≤ 17 * c.B) : n * 2 ^ 100 ≤ 2 ^ 256 :=
    (Nat.mul_le_mul_right _ (h.trans (Nat.mul_le_mul_left _ hB))).trans (by norm_num)
  have n1 := sm ((Nat.le_mul_of_pos_right _ (by norm_num)).trans b1)
  have n2 := sm ((Nat.le_mul_of_pos_right _ (by norm_num)).trans b2)
  have n3 := sm (n := c.μ * c.e) (((mul_comm ..).trans_le
    (Nat.mul_le_mul_left _ (hμ.trans (by norm_num)))).trans b3)
  have n4 : c.μ * 2 * 2 ^ 100 ≤ 2 ^ 128 :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hμ)).trans (by norm_num)
  classical
  let fr := (c.tail H).front
  have wf := TailA.ofStreams_wf (St := ClSt H) c.basis
    ⟨fun s => fr.A (s, key), fun s => fr.b (s, key), fun s => fr.zok (s, key)⟩ ok.q_ne ok.q_le
    ok.bits_le ok.g_le ok.logN_le ok.root ok.mu_pos ok.cube ok.cols b1 b2 b3 ok.blkp
  have := @TailA.ofStreams_restart_le _ _ _ _ _ _ _ Digest _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (c.sys H).decQ wf ok.bits_le ok.q_ge ok.g_le ok.logN_le b1 b2 b3 ok.blkp st (c.tab w y) T L hL
  refine this.trans ?_
  rw [add_assoc, add_assoc]
  refine add_le_add ((Pr_mono' _ fun x hx => ?_).trans (Pr_or _ _ _)) (le_trans ?_ small_sum)
  · change fr.zok (st, key) ((c.tail H).front.proj (st, key) x (c.tab w y)) = false at hx
    rw [c.proj_tab] at hx
    simpa only [fr, ClientCfg.tail, TailA.ofStreams, Front.ofProj, Fin.addCases_left,
      Fin.addCases_right, Bool.and_eq_false_iff] using hx
  · rw [KeyCfg.card_digest, ← add_assoc]
    refine add_le_add ?_ (table_small hT (ENNReal.inv_le_inv.2 (by exact_mod_cast hη)) le_rfl)
    have k1 : (2 : ℝ≥0∞) / Fintype.card K ≤ 2 * (2 ^ 128)⁻¹ := by
      rw [div_eq_mul_inv, NumA.card_K c.basis]
      gcongr; exact_mod_cast hK
    have k2 : (c.μ : ℝ≥0∞) * (c.e * (2 ^ 256)⁻¹ + 2 / Fintype.card K)
        ≤ (2 ^ 100)⁻¹ + (2 ^ 100)⁻¹ :=
      calc _ ≤ (c.μ : ℝ≥0∞) * (c.e * (2 ^ 256)⁻¹ + 2 * (2 ^ 128)⁻¹) := by gcongr
        _ = (c.μ * c.e : ℕ) * (2 ^ 256)⁻¹ + (c.μ * 2 : ℕ) * (2 ^ 128)⁻¹ := by push_cast; ring
        _ ≤ _ := add_le_add (mul_inv_pow_le n3) (mul_inv_pow_le n4)
    refine (add_le_add (add_le_add (add_le_add (mul_inv_pow_le n1) (mul_inv_pow_le n2)) k2)
      (add_le_add (grind_small hg) (pos_small hl ok.logN_le))).trans ?_
    calc _ = 6 * ((2 : ℝ≥0∞) ^ 100)⁻¹ := by ring
      _ ≤ _ := by gcongr; norm_num

variable {C : Consts P} (k : KeyCfg P)

/-- The side conditions of `blind_concrete`: `e₀`, `e₁` and `e` (in units of `10^-6`) bound the
failures of the two tests on `z` and of the norms, and add up to at most `f / 1000`. -/
def blindCheck (C : Consts P) (c : ClientCfg P K) (X₀ X₁ : ℕ) (u₀ u₁ : ℚ) (e₀ e₁ e f : ℕ) : Prop :=
  zCheck C.ladY0 c.J₀ X₀ c.T₀ c.zb₀ u₀ e₀ = true ∧ zCheck C.ladY1 c.J₁ X₁ c.T₁ c.zb₁ u₁ e₁ = true ∧
    X₀ ≤ P.B ^ 2 ∧ X₁ ≤ P.W ^ 2 ∧ c.g ≤ 24 ∧ 2 * c.l ≤ 2 ^ c.logN ∧ c.B ≤ 2 ^ 64 ∧ c.μ ≤ 64 ∧
    2 ^ 128 ≤ P.q ^ c.e ∧ 2 ^ num(digestBits) ≤ P.q ^ c.η ∧ encUnits C ≤ 2 ^ 64 ∧
    gaussUnits C.ladY0 C.J0 + gaussUnits C.ladY1 C.J1 ≤ 2 ^ 64 ∧
    e + e₀ + e₁ + 4 ≤ 1000 * f

instance (C : Consts P) (c : ClientCfg P K) (X₀ X₁ u₀ u₁ e₀ e₁ e f) :
    Decidable (blindCheck C c X₀ X₁ u₀ u₁ e₀ e₁ e f) := by unfold blindCheck; infer_instance

include ok in
/-- **Blind's rate.** -/
theorem blind_concrete {pc : Privacy.Consts} (hF : pc.Fits P) (hM : Matches C pc)
    (h0 : c.J₀ = C.J0) (h1 : c.J₁ = C.J1) {kn : NormKnobs} {X₀ X₁ e₀ e₁ f T : ℕ} {u₀ u₁ : ℚ}
    (hn : NormFits pc P kn X₀ X₁) (h : blindCheck C c X₀ X₁ u₀ u₁ e₀ e₁ kn.e f)
    (hT : T ≤ 2 ^ num(digestBits - 24)) :
    (C.full c k).BlindFails T (f / 1000) ∧ (C.full c k).DummyFails T (f / 1000) := by
  obtain ⟨z0, z1, x0, x1, s1, s2, s3, s4, s5, s6, u1, u2, hf⟩ := h
  have hN := normsWhp_concrete hF hM (proofs C.hashes c k) hn
  have g0 := hM.y0; have g1 := hM.y1
  clear hM
  obtain ⟨i, B, qb, logN, ψ, lr, lw, lβ, l0, l1, lg, κ, J0, J1, Jg, reps, pd, a1, a2, a3, a4⟩ := C
  obtain rfl : c.J₀ = J0 := h0
  obtain rfl : c.J₁ = J1 := h1
  set C : Consts P :=
    ⟨i, B, qb, logN, ψ, lr, lw, lβ, l0, l1, lg, κ, c.J₀, c.J₁, Jg, reps, pd, a1, a2, a3, a4⟩
  have d := (Consts.Dmask_close (proofs C.hashes c k) g0 g1 id fun _ _ _ _ => rfl).mono
    (micro_le (a := 116) u2 (by norm_num))
  erw [PMF.map_id] at d
  have d0 := d.map Prod.fst
  have d1 := d.map Prod.snd
  have mc {α β : Type} (p : PMF α) (a : β) : p.map (fun _ => a) = PMF.pure a := PMF.map_const ..
  have mi {α : Type} (p : PMF α) : p.map (fun a => a) = p := PMF.map_id _
  simp only [idealMask, mc, PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.bind_pure,
    PMF.bind_const, mi] at d0 d1
  have hp : ClRestart (C.full c k) X₀ X₁ T ((e₀ + e₁ + 3 : ℕ) / 10 ^ 6) := fun st key w hw L hL => by
    rw [norms_iff] at hw
    refine (ex_le_add _ fun y _ => client_restart ok C.hashes s1 s2 s3 s4 s5 s6 st key w y hT L
      hL).trans ?_
    refine (add_le_add ((ex_add ..).trans_le (add_le_add
      (zok_mod c.proj₀ (zBound z0) ok.dvd₀ (ok.dvdN.mul_left _) ok.blk₀ 0 d0 hw.1)
      (zok_mod c.proj₁ (zBound z1) ok.dvd₁ (ok.dvdN.mul_left _) ok.blk₁ 1 d1 hw.2)))
      le_rfl).trans (le_of_eq ?_)
    simp only [div_eq_mul_inv]; push_cast; ring
  have e : kn.e / 10 ^ 6 + encUnits C / 2 ^ 116 + (e₀ + e₁ + 3 : ℕ) / 10 ^ 6
      ≤ (f / 1000 : ℝ≥0∞) :=
    calc _ ≤ kn.e / 10 ^ 6 + 1 / 10 ^ 6 + (e₀ + e₁ + 3 : ℕ) / (10 ^ 6 : ℝ≥0∞) := by
          exact add_le_add (add_le_add le_rfl (micro_le u1 (by norm_num))) le_rfl
      _ = (kn.e + e₀ + e₁ + 4 : ℕ) / 10 ^ 6 := by simp only [div_eq_mul_inv]; push_cast; ring
      _ ≤ (1000 * f : ℕ) / 10 ^ 6 := by gcongr
      _ = _ := by
          rw [show (10 : ℝ≥0∞) ^ 6 = 1000 * 1000 by norm_num, Nat.cast_mul, Nat.cast_ofNat,
            ENNReal.mul_div_mul_left _ _ (by simp) (by simp)]
  exact ⟨fun _ _ _ _ _ a b L hL => (blindFails hN hp x0 x1 _ _ _ _ _ a b L hL).trans e,
    fun _ _ _ a L hL => (dummyFails hN hp x0 x1 _ _ _ a L hL).trans e⟩

end Sylvanite.Live

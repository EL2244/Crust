import Meta.Num
import Sylvanite.Witness.NizkKeyNormAlg
import Sylvanite.Proof.Math.Protocol.Bytes.Proofs
/-! The honest prover's code, run on the long table, against the verifier without the norm test. -/
open ENNReal
namespace Sylvanite.Witness.Cheat
open Nizk Privacy Params Final
variable {P : Params} (k : KeyCfg P) (H : Hashes P)
open Classical

/-- Tail B of the key proof, where `z` is only required to fit in its `zb` bits. -/
noncomputable def widthOnly (A : P.MatA) : TailB (ZMod P.q) (PubKey H) (Raw k.B) (Fin k.nc) (Fin k.nr)
    k.nr k.k k.l k.η (k.J + 0) k.ρ k.nb k.dq :=
  { underA k H A with front := { (underA k H A).front with
      zok := fun _ z => decide (Fits k.zb fun i => z (Fin.castAdd 0 i)) } }

/-- The real test is this one and the test on the norm. -/
theorem zok_underA (A st z) : (underA k H A).front.zok st z =
    ((widthOnly k H A).front.zok st z &&
      decide (∑ i, (z (Fin.castAdd 0 i)).valMinAbs ^ 2 ≤ (k.T2 : ℤ))) := by
  simp [underA, widthOnly, pull, KeyCfg.tail, TailB.ofStreams, Front.ofProj, Proj.zok, Fits,
    KeyLayout.guard, KeyLayout.noProj]
  congr!

variable {k H}

theorem keyNorm_slack {a} (ok : k.Ok num(level) a) (hg : k.g ≤ 24)
    (hn : k.η * (k.nr + k.ρ * k.nb + k.ρ) + k.ρ * (k.J + k.nc) ≤ 2 ^ 20)
    (hl : k.l ≤ 2 ^ 5 ∧ 2 * k.l ≤ 2 ^ k.logD) (A st W)
    (hz : ∀ x, (widthOnly k H A).front.zok st ((widthOnly k H A).front.proj st x W) = true) :
    Pr ((forger (widthOnly k H A).iop st W).run (ro (unif _)) []) (fun o => o.1 = none)
      ≤ (2 ^ 190)⁻¹ := by
  have key : ∀ a b l B : ℕ, 256 * (a + b + l) + 1 ≤ 17 * B → a + b ≤ 2 ^ 20 → a * 256 ≤ 17 * B ∧
    b * 256 ≤ 17 * B ∧ l * 256 + 1 ≤ 17 * B ∧ a ≤ 2 ^ 20 ∧ b ≤ 2 ^ 20 ∧ 1 ≤ 17 * B := by omega
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := key _ _ _ _ ok.blocks hn
  clear hn
  have u : ∀ {a b : ℕ}, a ≤ b → ((2 : ℝ≥0∞) ^ b)⁻¹ ≤ (2 ^ a)⁻¹ := fun h =>
    ENNReal.inv_le_inv.2 (pow_le_pow_right₀ one_le_two h)
  have v : ∀ n : ℕ, n ≤ 2 ^ 20 → (n : ℝ≥0∞) * (2 ^ 256)⁻¹ ≤ (2 ^ 200)⁻¹ := fun n h => by
    have := div_le_inv_of_nat (x := n) (y := 2 ^ 256) (z := 2 ^ 200)
      ((Nat.mul_le_mul_left _ h).trans (by norm_num))
    rwa [div_eq_mul_inv, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at this
  have h2 : Pr (U (Raw k.B)) (fun x => Raw.grind k.g x = false) ^ 2 ^ 32 ≤ (2 ^ 200)⁻¹ := by
    rw [Raw.grind_false ok.num.g_le k6]
    exact (grind_tail hg).trans (u (by norm_num))
  have h3 : k.l * ((k.l : ℝ≥0∞) / 2 ^ k.logD) ^ 256 ≤ (2 ^ 200)⁻¹ := by
    have : (k.l : ℝ≥0∞) / 2 ^ k.logD ≤ 2⁻¹ := by
      simpa using div_le_inv_of_nat (z := 2) hl.2
    refine le_trans (mul_le_mul' le_rfl (pow_le_pow_left' this _)) ?_
    rw [← ENNReal.inv_pow]; exact v _ (hl.1.trans (by norm_num))
  have h4 := ok.num.fresh_le.trans (u (show 200 ≤ num(digestBits) by norm_num))
  have hΓ : Pr (U (Raw k.B)) (fun x => (widthOnly k H A).decΓ x = none) ≤ (2 ^ 200)⁻¹ := by
    simp only [widthOnly, underA, pull, KeyCfg.tail, TailB.ofStreams]
    exact (Raw.mat_none ok.num.bits_le ok.num.le_q (TailB.rowIx k.nr k.ρ k.nb) k1).trans (v _ k4)
  have hβ : Pr (U (Raw k.B)) (fun x => (widthOnly k H A).decβ x = none) ≤ (2 ^ 200)⁻¹ := by
    simp only [widthOnly, underA, pull, KeyCfg.tail, TailB.ofStreams]
    exact (Raw.mat_none (n := k.J + 0 + k.nc) ok.num.bits_le ok.num.le_q finSumFinEquiv k2).trans
      (v _ k5)
  have wf : (widthOnly k H A).Wf k.g := { pull_wf _ (·, A) (ok.wf H) with }
  refine (TailB.restart_le (D := Digest) _ wf hΓ hβ (Raw.pos_none ok.num.g_le ok.num.logN_le k3) st W
    (T₀ := 0) [] le_rfl).trans ?_
  rw [Pr_eq_zero _ fun x => by simp [hz x], KeyCfg.card_digest, ZMod.card]
  refine (add_le_add (add_le_add le_rfl (add_le_add h2 h3))
    (mul_le_mul' le_rfl (add_le_add h4 (u (show 200 ≤ num(digestBits) by norm_num))))).trans ?_
  have := div_le_inv_of_nat (x := 6) (y := 2 ^ 200) (z := 2 ^ 190) (by norm_num)
  rw [div_eq_mul_inv, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat] at this
  refine le_trans (le_of_eq ?_) this
  generalize ((2 : ℝ≥0∞) ^ 200)⁻¹ = x
  push_cast; ring

/-- Without the norm test, the verifier accepts the long key under every seed and matrix. -/
theorem keyNorm_forges {C : Consts P} {a} (ok : k.Ok num(level) a) (hg : k.g ≤ 24)
    (hn : k.η * (k.nr + k.ρ * k.nb + k.ρ) + k.ρ * (k.J + k.nc) ≤ 2 ^ 20)
    (hl : k.l ≤ 2 ^ 5 ∧ 2 * k.l ≤ 2 ^ k.logD) (col) {v} (h : Wraps k.toKeyLayout v) (ρ A) :
    Forges (whole (widthOnly k C.hashes A).iop) (Sendable (C.pkCodec k) k.l k.logD)
      (forger (widthOnly k C.hashes A).iop ⟨ρ, longKey col v⟩ (longTable col v k.toKeyLayout))
      ⟨ρ, longKey col v⟩ 0 (2 ^ 190)⁻¹ := by
  set T := widthOnly k C.hashes A
  have wf : T.Wf k.g := { pull_wf _ (·, A) (ok.wf C.hashes) with }
  have hq : T.quad.Holds ⟨ρ, longKey col v⟩ (longTable col v k.toKeyLayout) :=
    h.holds col ok.layout (key := KeyCfg.key C.hashes) (st := (⟨ρ, longKey col v⟩, A)) rfl
  have hc := fun c xs => TailB.complete wf _ _ c xs hq
  have po := wf.pos.opens ok.num.l_pos
  refine ⟨fun O π e => ⟨(aim_sound (V := T.iop) (msg := T.iop.msg) (gr := T.iop.grind)
      ⟨fun _ e => e, fun c xs a b => (hc c xs a b).1⟩ po e).2
      fun c xs a b x S _ hS i hi => (hc c xs a b).2 i ((po x S hS).2.2 i hi),
    aim_sendable (V := T.iop) (msg := T.iop.msg) (gr := T.iop.grind) rfl le_rfl
      (fun x S e => (wf.pos.shape x S e).1) (fun st W c xs i hx hi hok => ?_) e⟩,
    fun L hL => ?_⟩
  · change i < 3 at hi
    change (TailB.encMsg _ _ _ _ (T.msg st W c xs)).isSome
    simp only [TailB.msg, hx]
    split_ifs with h0 h1
    · simp [TailB.encMsg, show i = 0 by omega]
    · obtain rfl : i = 1 := by omega
      obtain ⟨x₀, x₁, rfl⟩ := List.length_eq_two.1 hx
      simp only [TailB.encMsg, if_true]
      rw [encZ, if_pos ⟨of_decide_eq_true hok, fun i => i.elim0⟩]; rfl
    · simp only [TailB.encMsg]; rw [if_pos (by omega)]; rfl
  · obtain rfl := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hL)
    exact keyNorm_slack ok hg hn hl A _ _ fun x =>
      decide_eq_true (h.fits col ok.layout ((⟨ρ, longKey col v⟩ : PubKey C.hashes), A) x)

end Sylvanite.Witness.Cheat

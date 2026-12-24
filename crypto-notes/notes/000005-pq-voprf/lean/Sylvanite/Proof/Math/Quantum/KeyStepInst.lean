import Sylvanite.Proof.Math.Quantum.KeyStep
/-! The hypotheses of the step from KeyGen, for the proof systems of the suites. -/
open ENNReal
namespace Sylvanite.Final
open Bridge Suites Quantum Seeding Sylvanite.Cost Nizk Consts Suite
variable {P : Params} {C : Consts P} {F : Type} [Field F] [Fintype F] [Algebra (ZMod P.q) F]
  {cl : ClientCfg P F} {k : KeyCfg P}

set_option maxRecDepth 8000 in
theorem thin_keyHyp {th : ℕ} {hc : cl.Ok} {hn : cl.Norms num(level)} {hk : k.Ok num(level) th} {r cR : ℚ}
    {n b : ℕ} {g : List ℕ} (h : C.Fits) (f : ProofFits cl k)
    (h₀ : ∀ F DL, OmuHyp (C.setup hc hn hk F DL) cl.cp cl.cv k.cp k.cv epsExt epsZkPk (maskLoss cR)
      (1 + (P.p : ℝ≥0∞) / 2 ^ num(64 * wideWords)) (wideMax P) (64 * wideMax P))
    (hz : (KeyCfg.sim hk C.hashes).ZKFirst (C.full cl k).HonPk deltaPk)
    (hp : (C.full cl k).PkHides (KeyCfg.sim hk C.hashes) (C.simZ hk) (maskLoss cR) →
      (C.full cl k).PkHides (KeyCfg.sim hk C.hashes) (gaussZ P.q k.J g b).dist (execLoss cR))
    (hZ : (C.seeded cl k).Faithful (C.coinsCl cl k) (C.coinsPk cl k) epsCoins)
    (hN : (C.full cl k).OmuNums r (cR * (1 + 1 / 2 ^ 20)) n cl.cv)
    (num : 0 ≤ cR ∧ P.q ≤ 2 ^ C.qb ∧ C.qb ≤ 64 ∧ P.N * 256 ≤ 17 * C.B ∧
      256 * (k.cp + 1) ≤ 2 ^ 41 ∧ k.nCoins * P.q ≤ 2 ^ 80 ∧ nAll P * P.N ≤ 2 ^ 20 ∧ P.q ≤ 2 ^ 50 ∧
      (P.e + 2) * P.m ≤ 30)
    {a : ℝ≥0∞} (ha : (C.full cl k).KeyRate (2 ^ 41) a) (har : 1 ≤ ENNReal.ofReal r * a)
    {d sd a₀ c₀} (hd : CodeLaw (bridge h (proofBytes h f)) d sd a₀ c₀) (hc₀ : c₀ ≤ 2 ^ 33) {ρ E pub m}
    (hpub : Thin.Pub ⟨bridge h (proofBytes h f), ρ, E, gaussParts C cl k g b, d, pub⟩ m)
    (hm' : m ≤ 2 ^ 41) (t : (C.full cl k).H.Tag) :
    Thin.KeyHyp ⟨bridge h (proofBytes h f), ρ, E, gaussParts C cl k g b, d, pub⟩ n := by
  obtain ⟨n0, n1, n2, n3, n6, n7, n8, n9, n10⟩ := num
  have h₁ := h₀ (fun _ _ => pure (t, [])) (PMF.pure (C.full cl k).noLogs)
  exact ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨h₁.pkCosts, hz, execLoss_mono _, hp h₁.hides,
      Sylvanite.Cost.full_expands n1 n2 n3 _ _, h₁.key⟩,
      pubHyp (zS := gaussZ P.q k.J g b) hk (reads_gaussZ ..), hZ, hN, n0, n6, pubErr_le n7, ha, har, hd,
      hc₀, hpub, hm'⟩, C.eta_law _ (by omega), rfl, fits ..,
    hardErr_le n8 n9 n10 (hN.p.2.trans (Nat.pow_le_pow_right two_pos (by decide)))⟩

end Sylvanite.Final

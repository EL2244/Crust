import Sylvanite.Spec.Math.Nizk.Adapter
import Sylvanite.Spec.Nizk.Sys
import Sylvanite.Spec.Games
import Sylvanite.Proof.Math.Nizk.RomComplete
import Sylvanite.Proof.Math.Nizk.RomSound
import Sylvanite.Proof.Math.Nizk.RomZk
/-! Extraction and zero knowledge of `Iop.toSys`, two of the properties that the protocol games ask of a proof system. -/
open ENNReal
namespace Sylvanite.Nizk
variable {St St' Ctx Tab Coins Msg Part Leaf X Wit Mask : Type}

variable [Fintype X] [Nonempty X]

variable {P : Iop (St × Ctx) Tab Coins Msg Part Leaf X} {D : Type} [Fintype D] [Inhabited D]
  [DecidableEq D] [Fintype Coins] [Nonempty Coins] {tab : St → Ctx → Wit → Mask → Tab}
  {Rel : St × Ctx → Tab → Prop} {l g : ℕ}

theorem Iop.toSys_extracts {ε a εm} (r : Rbr P Rel ε a) (hp : PosOk P.grind P.pos P.logN l g)
    (hε : ∀ i < P.n, ε i ≤ εm) (hq : epsQuery (2 ^ P.logN) l a g ≤ εm)
    {wit : St → Ctx → Tab → Wit} {RelW : St → Ctx → Wit → Prop}
    (hw : ∀ st ctx W, Rel (st, ctx) W → RelW st ctx (wit st ctx W)) :
    (P.toSys D tab).Extracts RelW (r.sysExt tab wit)
      fun T => T * εm + 3 * T ^ 2 / (Fintype.card D : ℝ≥0∞) := by
  intro ctx α c T hc
  let _ : DecidableEq (Q St Msg Leaf D) := (P.toSys D tab).decQ
  refine le_trans (Privacy.Pr_mono _ fun o _ ⟨L, hL, st, π, hv, hr⟩ => ⟨L, hL, st, π, ?_, ?_⟩)
    (sound_rom (r.comap fun s => (s, ctx s)) hp hε hq hc)
  · by_cases h : π.msgs.length = P.n
    · exact (congrArg (Log.evalLog L) (if_pos h)).symm.trans hv
    · cases (congrArg (Log.evalLog L) (if_neg h)).symm.trans hv
  · exact fun h => hr (hw _ _ _ h)

theorem Hvzk.sysSim_zk [Inhabited X] [Inhabited Msg] [Inhabited Leaf] {Z : Type}
    {leak : St × Ctx → Tab → X → Z} {δ p p₀} (h : Hvzk P Rel leak l δ p p₀) (hn : 2 ≤ P.n)
    (hp : PosOk P.grind P.pos P.logN l g) (hl : l ≤ 2 ^ P.logN) {Hon : St → Ctx → Wit → Prop}
    (hon : ∀ st ctx w y, Hon st ctx w → Rel (st, ctx) (tab st ctx w y)) :
    (h.sysSim D tab).ZK Hon (2 * 2 ^ P.logN + 2 * P.n + P.maxNonce + 1) fun T =>
      δ + (T + 1 : ℕ) * (p₀ + (Fintype.card D : ℝ≥0∞)⁻¹) + (T + T + 1 : ℕ) * p := by
  let _ : DecidableEq (Q St Msg Leaf D) := (P.toSys D tab).decQ
  have hpos (ctx : Ctx) : ∀ x S, (P.comap fun s : St => (s, ctx)).pos x = some S →
      (P.comap fun s : St => (s, ctx)).Opens l S := fun x S e =>
    ⟨(hp.shape x S e).2.1.imp ne_of_lt, (hp.shape x S e).1.le, (hp.shape x S e).2.2⟩
  refine ⟨fun st ctx x z L o ho => ?_, fun st ctx w y hw T L hL Dg hD => ?_⟩
  · refine ((h.comap (·, ctx)).simulate_log (hpos ctx) st x z L o ho).2.trans ?_
    change L.length + (1 + 2 ^ P.logN + 2 * P.n + P.maxNonce + l) ≤ _
    omega
  · exact (h.comap (·, ctx)).zk_rom hn (hpos ctx) (hon st ctx w y hw) L hL Dg hD

end Sylvanite.Nizk

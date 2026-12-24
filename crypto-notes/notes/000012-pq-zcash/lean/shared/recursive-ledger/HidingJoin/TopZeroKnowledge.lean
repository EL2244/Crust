import TowerZeroKnowledge.ZkSimulatorTable
import TowerProofs.MaskedTopTwoLanes
/-! The join with the tower's tops: the image test (Ok, OkS), lzOK and the census give zero knowledge of the verifiers TopL.V, TopL.VS after the key ky. -/
open Finset Classical
namespace TowerProofs.ReferenceVerifier.TopL
open PT WeightExact Fmt IndexMaps
open TowerProofs.SlotProgramsModel.Rgs (dK0)
attribute [local irreducible] instFintypeQ
variable {t : TopL} {adv role prod} {s0 : ℕ}
theorem zk1 (h : t.Ok) (k : lzOK t.f t.p.k (brev t.f.sp s0) ∧ s0 < 2 ^ t.f.sp) (ky x : M) :
    let c := coin0 1024; let dK := dK0; let un := unK dK0 ky; let f := t.f; let P := t.P; let D := f.padsT t.po; let lb := t.lb; let la := t.la; let q := t.q 0; let p := t.p; let p0 := brev f.sp s0; let enc := SlotProgramsModel.fl
    let L := fun x J => prS dK x (brev (f.gg + lb) J); let T := fun x i => prS dK x (2 ^ (f.gg + lb) + brev la i); let dX := fun x => (kl f).x (pubV f (words dK f x))
    let Z := mkL c f P D; let N := (c.core f.X dK (soY (shO f) ((kl f).sys P)) (f.LN + 10) (lvM c un f q p) ([] : List (LvX Q _ M)))
    let c0 := c.rd (5 + f.X) fun w => (w (f.gg + lb), fun i : Fin (f.gg + lb) => w i)
    let pre := fun x => (soS (shO f) ((kl f).slot P.z12)).mlift (f.sp - 4 - lb) lb la (L x) (T x) dK (c.src f.X) c0 (fun i => brev f.sp (D.lw i)) (fun i j => brev f.sp (D.lp i j)) (k1L f) (ktL f lb la) fun k => kpT f 4 (f.gg + k)
    let Rel := fun x V => (soS (shO f) ((kl f).slot P.z12)).Lift V (f.sp - 4 - lb) lb la (L x) (T x)
    let Y := (soS (shO f) ((kl f).slot P.z12)).preL (f.sp - 4 - lb) lb la (T x) (c.src f.X) c0 (k1L f) (ktL f lb la) fun k => kpT f 4 (f.gg + k)
    let V := fun St W (ω : Z.Om N Y (fix Q 32)) => view St (Z.prover N dX pre Y x enc (fix Q 32) (· < 1024) (Ico (128 * (256 * bmT f + 192)) (128 * (256 * bmT f + 256))) p0
      (Z.fO N Y (fix Q 32) (· < 1024) (fun a => 256 * bmT f ≤ a ∧ a < 256 * bmT f + 192) (fun a => 256 * bmT f + 192 ≤ a ∧ a < 256 * bmT f + 256) W ω) (ex0 ω.2.2))
    let V0 := fun St W (ω : Z.Om N Y (fix Q 32)) => view St (Z.simul N dX pre Y x enc (fix Q 32) (· < 1024) (fun a => 256 * bmT f ≤ a ∧ a < 256 * bmT f + 192) (Ico (128 * (256 * bmT f + 192)) (128 * (256 * bmT f + 256))) p0
      (Z.fO N Y (fix Q 32) (· < 1024) (fun a => 256 * bmT f ≤ a ∧ a < 256 * bmT f + 192) (fun a => 256 * bmT f + 192 ≤ a ∧ a < 256 * bmT f + 256) W ω) (ex0 ω.2.2))
    PadCensus.cenB P.z12 f.C f.H adv role prod f.sp s0 (2 ^ (lb + 4)) ((PadCensus.tL ns (9 + f.NT) (klp f) 3 ++ (PadCensus.iL (k1L f) la (f.gg + lb) (ktL f lb la) (fun k => kpT f 4 (f.gg + k)) ++ [])).map D.lw) = true →
    ∀ g0, Z.Hon N dX (fun _ _ => True) Y x g0 → (∀ i, 128 * p.k ≤ i → g0 i = 0) → ∃ W0, (∀ α i, ∀ b < 32, Coin.cdQ (W0 α i) b = Coin.cdQ (g0 i) b ∨ ∃ w : {n // PadCensus.fw f.C f.H adv n = true}, ∃ k < 128, ∃ j < 2 ^ f.gg,
        (soS (shO f) ((kl f).slot P.z12)).pl j ((kl f).cidx (w.1 / 4096) ((w.1 % 4096 - 20) / 16)) = some (i / 64) ∧ ug (brev 11 (SlotProgramsModel.ppos (w.1 % 4096) k % 2048)) = i % 64 ∧ uc (brev 11 (SlotProgramsModel.ppos (w.1 % 4096) k % 2048)) = b) ∧ Z.Bd N dX (fun _ _ => True) Y x (fix Q 32) p0 W0 ∧
      ∀ g, Z.Hon N dX Rel Y x g → (∀ i, 128 * p.k ≤ i → g i = 0) → ∃ W, (∀ α i, ∀ b < 32, Coin.cdQ (W α i) b = Coin.cdQ (g i) b ∨ ∃ w : {n // PadCensus.fw f.C f.H adv n = true}, ∃ k < 128, ∃ j < 2 ^ f.gg,
        (soS (shO f) ((kl f).slot P.z12)).pl j ((kl f).cidx (w.1 / 4096) ((w.1 % 4096 - 20) / 16)) = some (i / 64) ∧ ug (brev 11 (SlotProgramsModel.ppos (w.1 % 4096) k % 2048)) = i % 64 ∧ uc (brev 11 (SlotProgramsModel.ppos (w.1 % 4096) k % 2048)) = b) ∧ Z.Bd N dX Rel Y x (fix Q 32) p0 W ∧ ∀ St y, (pr fun ω => V St W ω = some y) = pr fun ω => V0 St W0 ω = some y := by
  intro c dK un f P D lb la q p p0 enc L T dX Z N c0 pre Rel Y V V0 e g0 H0 z0
  have m : 4096 ≤ c.n := by show 4096 ≤ 1 + 4 * 1024; omega
  obtain ⟨W0, B0, a0⟩ := bd0L un (h.2.1 0) h.2.2.1.num.2.2.2.2.2.2.1 m k _ T x c0 e g0 H0 z0
  refine ⟨W0, a0, B0, fun g H z => ?_⟩
  obtain ⟨W, B, a⟩ := bdL un (h.2.1 0) h.2.2.1.num.2.2.2.2.2.2.1 m k _ L T x c0 e g H z
  exact ⟨W, a, B, zkL dK un (h.2.1 0) h.2.2.1.num.2.2.2.2.2.2 m k.1 (fun m => by have := SlotProgramsModel.toQ_fl m []; rw [List.append_nil] at this; funext i; simp only [dK, dK0, enc, this]; simp [SlotProgramsModel.toQ]) dX L T x W W0 B B0⟩
#print axioms zk1
theorem zk2 (h : t.OkS) (k : lzOK t.f t.p.k (brev t.f.sp s0) ∧ s0 < 2 ^ t.f.sp) (ky x : M) :
    let c := coin0 1024; let dK := dK0; let un := unK dK0 ky; let f := t.f; let P := t.P; let D := f.padsT t.po; let lb := t.lb; let la := t.la; let q := t.q 0; let p := t.p; let p0 := brev f.sp s0; let enc := SlotProgramsModel.fl
    let L := fun x => prS dK x; let T := fun x i => prS dK x (2 ^ (f.gg + lb) + brev la i); let dX := fun x => (kl f).x (pubV f (words dK f x))
    let Z := mkS c f P D lb; let N := (c.core f.X dK (soY (shO f) ((kl f).sys P)) (f.LN + 10) (lvM c un f q p) ([] : List (LvX Q _ M)))
    let c0 := c.rd (f.gg + lb + f.X) fun w (i : Fin 3) => w i
    let pre := fun x => (soS (shO f) ((kl f).slot P.z12)).msort (f.sp - 4 - lb) lb la (L x) (T x) dK (c.src f.X) c0 (fun i => brev f.sp (D.lw i)) (fun i j => brev f.sp (D.lp i j)) (ktT f lb) (fun k => kpT f (lb + 4) (k + 4)) (k1L f + k2S f lb) (fun k => ktL f lb la k + k2S f lb) (kpT f (lb + 4))
    let Rel := fun x V => (soS (shO f) ((kl f).slot P.z12)).Srt V (f.sp - 4 - lb) lb la (L x) (T x)
    let Y := (soS (shO f) ((kl f).slot P.z12)).preS (c.src f.X) (f.sp - 4 - lb) lb la (T x) c0 (ktT f lb) (fun k => kpT f (lb + 4) (k + 4)) (k1L f + k2S f lb) (fun k => ktL f lb la k + k2S f lb) (kpT f (lb + 4))
    let V := fun St W (ω : Z.Om N Y (fix Q 32)) => view St (Z.prover N dX pre Y x enc (fix Q 32) (· < 1024) (Ico (128 * (256 * bmT f + 192)) (128 * (256 * bmT f + 256))) p0
      (Z.fO N Y (fix Q 32) (· < 1024) (fun a => 256 * bmT f ≤ a ∧ a < 256 * bmT f + 192) (fun a => 256 * bmT f + 192 ≤ a ∧ a < 256 * bmT f + 256) W ω) (ex0 ω.2.2))
    let V0 := fun St W (ω : Z.Om N Y (fix Q 32)) => view St (Z.simul N dX pre Y x enc (fix Q 32) (· < 1024) (fun a => 256 * bmT f ≤ a ∧ a < 256 * bmT f + 192) (Ico (128 * (256 * bmT f + 192)) (128 * (256 * bmT f + 256))) p0
      (Z.fO N Y (fix Q 32) (· < 1024) (fun a => 256 * bmT f ≤ a ∧ a < 256 * bmT f + 192) (fun a => 256 * bmT f + 192 ≤ a ∧ a < 256 * bmT f + 256) W ω) (ex0 ω.2.2))
    PadCensus.cenB P.z12 f.C f.H adv role prod f.sp s0 (2 ^ (lb + 4)) ((PadCensus.tL ns (9 + f.NT) (klp f) 3 ++ (PadCensus.tT (ktT f lb) (fun k => kpT f (lb + 4) (k + 4)) (f.gg + lb) 0 ++
      PadCensus.iL (k1L f + k2S f lb) la (f.gg + lb) (fun k => ktL f lb la k + k2S f lb) (kpT f (lb + 4)) ++ [])).map D.lw) = true →
    ∀ g0, Z.Hon N dX (fun _ _ => True) Y x g0 → (∀ i, 128 * p.k ≤ i → g0 i = 0) → ∃ W0, (∀ α i, ∀ b < 32, Coin.cdQ (W0 α i) b = Coin.cdQ (g0 i) b ∨ ∃ w : {n // PadCensus.fw f.C f.H adv n = true}, ∃ k < 128, ∃ j < 2 ^ f.gg,
        (soS (shO f) ((kl f).slot P.z12)).pl j ((kl f).cidx (w.1 / 4096) ((w.1 % 4096 - 20) / 16)) = some (i / 64) ∧ ug (brev 11 (SlotProgramsModel.ppos (w.1 % 4096) k % 2048)) = i % 64 ∧ uc (brev 11 (SlotProgramsModel.ppos (w.1 % 4096) k % 2048)) = b) ∧ Z.Bd N dX (fun _ _ => True) Y x (fix Q 32) p0 W0 ∧
      ∀ g, Z.Hon N dX Rel Y x g → (∀ i, 128 * p.k ≤ i → g i = 0) → ∃ W, (∀ α i, ∀ b < 32, Coin.cdQ (W α i) b = Coin.cdQ (g i) b ∨ ∃ w : {n // PadCensus.fw f.C f.H adv n = true}, ∃ k < 128, ∃ j < 2 ^ f.gg,
        (soS (shO f) ((kl f).slot P.z12)).pl j ((kl f).cidx (w.1 / 4096) ((w.1 % 4096 - 20) / 16)) = some (i / 64) ∧ ug (brev 11 (SlotProgramsModel.ppos (w.1 % 4096) k % 2048)) = i % 64 ∧ uc (brev 11 (SlotProgramsModel.ppos (w.1 % 4096) k % 2048)) = b) ∧ Z.Bd N dX Rel Y x (fix Q 32) p0 W ∧ ∀ St y, (pr fun ω => V St W ω = some y) = pr fun ω => V0 St W0 ω = some y := by
  intro c dK un f P D lb la q p p0 enc L T dX Z N c0 pre Rel Y V V0 e g0 H0 z0
  have m : 4096 ≤ c.n := by show 4096 ≤ 1 + 4 * 1024; omega
  obtain ⟨W0, B0, a0⟩ := bd0S un (h.2.1 0) h.1.2.2.1.num.2.2.2.2.2.2.1 m k _ T x c0 e g0 H0 z0
  refine ⟨W0, a0, B0, fun g H z => ?_⟩
  obtain ⟨W, B, a⟩ := bdS un (h.2.1 0) h.1.2.2.1.num.2.2.2.2.2.2.1 m k _ L T x c0 e g H z
  exact ⟨W, a, B, zkS dK un (h.2.1 0) ⟨h.1.2.2.1.num.2.2.2.2.2.2.1, h.1.2.2.1.num.2.2.2.2.2.2.2.1, h.2.2⟩ m k.1 (fun m => by have := SlotProgramsModel.toQ_fl m []; rw [List.append_nil] at this; funext i; simp only [dK, dK0, enc, this]; simp [SlotProgramsModel.toQ]) dX L T x W W0 B B0⟩
#print axioms zk2
end TowerProofs.ReferenceVerifier.TopL

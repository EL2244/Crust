import HidingJoin.TopZeroKnowledge
import HidingJoin.LeafHidingShapes
import HidingJoin.ImageHidingTest
import TowerBytes.LevelMargins
/-! Hiding from the tests: an image that passes ok and okZ has both lanes in the class of the leaf theorems, and zero knowledge of each top's verifier (the conclusions of zk1, zk2). -/
open Finset Classical
namespace TowerProofs.ReferenceVerifier.TopL
open PT WeightExact Fmt IndexMaps
open TowerProofs.SlotProgramsModel.Rgs (dK0)
attribute [local irreducible] instFintypeQ
variable (t : TopL) (adv : ℕ → Bool) (s0 : ℕ) (ky x : M)
def Z1 : Prop :=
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
    ∀ g0, Z.Hon N dX (fun _ _ => True) Y x g0 → (∀ i, 128 * p.k ≤ i → g0 i = 0) → ∃ W0, (∀ α i, ∀ b < 32, Coin.cdQ (W0 α i) b = Coin.cdQ (g0 i) b ∨ ∃ w : {n // PadCensus.fw f.C f.H adv n = true}, ∃ k < 128, ∃ j < 2 ^ f.gg,
        (soS (shO f) ((kl f).slot P.z12)).pl j ((kl f).cidx (w.1 / 4096) ((w.1 % 4096 - 20) / 16)) = some (i / 64) ∧ ug (brev 11 (SlotProgramsModel.ppos (w.1 % 4096) k % 2048)) = i % 64 ∧ uc (brev 11 (SlotProgramsModel.ppos (w.1 % 4096) k % 2048)) = b) ∧ Z.Bd N dX (fun _ _ => True) Y x (fix Q 32) p0 W0 ∧
      ∀ g, Z.Hon N dX Rel Y x g → (∀ i, 128 * p.k ≤ i → g i = 0) → ∃ W, (∀ α i, ∀ b < 32, Coin.cdQ (W α i) b = Coin.cdQ (g i) b ∨ ∃ w : {n // PadCensus.fw f.C f.H adv n = true}, ∃ k < 128, ∃ j < 2 ^ f.gg,
        (soS (shO f) ((kl f).slot P.z12)).pl j ((kl f).cidx (w.1 / 4096) ((w.1 % 4096 - 20) / 16)) = some (i / 64) ∧ ug (brev 11 (SlotProgramsModel.ppos (w.1 % 4096) k % 2048)) = i % 64 ∧ uc (brev 11 (SlotProgramsModel.ppos (w.1 % 4096) k % 2048)) = b) ∧ Z.Bd N dX Rel Y x (fix Q 32) p0 W ∧ ∀ St y, (pr fun ω => V St W ω = some y) = pr fun ω => V0 St W0 ω = some y
def Z2 : Prop :=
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
    ∀ g0, Z.Hon N dX (fun _ _ => True) Y x g0 → (∀ i, 128 * p.k ≤ i → g0 i = 0) → ∃ W0, (∀ α i, ∀ b < 32, Coin.cdQ (W0 α i) b = Coin.cdQ (g0 i) b ∨ ∃ w : {n // PadCensus.fw f.C f.H adv n = true}, ∃ k < 128, ∃ j < 2 ^ f.gg,
        (soS (shO f) ((kl f).slot P.z12)).pl j ((kl f).cidx (w.1 / 4096) ((w.1 % 4096 - 20) / 16)) = some (i / 64) ∧ ug (brev 11 (SlotProgramsModel.ppos (w.1 % 4096) k % 2048)) = i % 64 ∧ uc (brev 11 (SlotProgramsModel.ppos (w.1 % 4096) k % 2048)) = b) ∧ Z.Bd N dX (fun _ _ => True) Y x (fix Q 32) p0 W0 ∧
      ∀ g, Z.Hon N dX Rel Y x g → (∀ i, 128 * p.k ≤ i → g i = 0) → ∃ W, (∀ α i, ∀ b < 32, Coin.cdQ (W α i) b = Coin.cdQ (g i) b ∨ ∃ w : {n // PadCensus.fw f.C f.H adv n = true}, ∃ k < 128, ∃ j < 2 ^ f.gg,
        (soS (shO f) ((kl f).slot P.z12)).pl j ((kl f).cidx (w.1 / 4096) ((w.1 % 4096 - 20) / 16)) = some (i / 64) ∧ ug (brev 11 (SlotProgramsModel.ppos (w.1 % 4096) k % 2048)) = i % 64 ∧ uc (brev 11 (SlotProgramsModel.ppos (w.1 % 4096) k % 2048)) = b) ∧ Z.Bd N dX Rel Y x (fix Q 32) p0 W ∧ ∀ St y, (pr fun ω => V St W ω = some y) = pr fun ω => V0 St W0 ω = some y
variable {t}
theorem zB_ok {fp : Bool} {z} (h : t.Ok ∧ (fp → t.OkS)) (e : t.zB fp z = true) : if fp then t.Z2 z.1 z.2.2.2 ky x else t.Z1 z.1 z.2.2.2 ky x := by
  obtain ⟨k, e⟩ := Bool.and_eq_true_iff.1 e
  cases fp; exacts [zk1 h.1 (of_decide_eq_true k) ky x e, zk2 (h.2 rfl) (of_decide_eq_true k) ky x e]
end TowerProofs.ReferenceVerifier.TopL
namespace TowerProofs.ByteImages.FTwoLanes.Im
open SlotProgramsModel SliceQuantum ReferenceVerifier GSeal.ImagePinning Leaf TL CellTableRel
variable {σ τ ρ : Type} {I : Im} {a : ListProofImage.Ad σ} {f} {aL : ℕ → AdL τ ρ} {row pin z}
attribute [local irreducible] fmtT fmtK hw hdLanes TL.parts renOk FOneLane.Im.fdBatch em h sf checkL okF fp TL.gU goodP lf Un lu TopL.zB TopL.Z1 TopL.Z2 in
theorem hide_img (o : I.ok a f aL row pin = true) (e : I.okZ a z = true) : (∀ j < 2, let l := (I.tLanes a f).lf j; ∃ h : l.Ok, ∀ j2 ≤ 24,
      Lf.Hid h j2 (mkMin j2 (np l.nl.cb l.nl.NI) l.nl.ZN l.nl.t (8 * l.nl.CX)) ∧ Lf.Hid h j2 (mkAll l.nl.ZN (8 * l.nl.CX))) ∧
    ∀ i < I.nf, I.top i → I.tz a i = I.tl ((I.t0 a f).T 15) (a.lv (1 + i)) i ∧ ∀ ky x, if I.fp i then (I.tz a i).Z2 (z i).1 (z i).2.2.2 ky x else (I.tz a i).Z1 (z i).1 (z i).2.2.2 ky x := by
  refine ⟨fun j l => ⟨((ok_all o).2.2.1.2 j l).1, fun _ => Lf.hid _⟩, fun i l t => ⟨rfl, fun ky x => TopL.zB_ok ky x ?_ ?_⟩⟩
  · simp only [ok, parts, tasks_iff, List.forall_mem_append, List.forall_mem_map, List.mem_range, Bool.and_eq_true] at o
    have := o.2.2 i l; rw [if_pos t, Bool.and_eq_true] at this; exact okF_of rfl rfl rfl this.2
  · simp only [okZ, tasks_iff, List.forall_mem_map, List.mem_range'_1] at e
    exact e i ⟨of_decide_eq_true t, by have : I.ns ≤ i := of_decide_eq_true t; omega⟩
/-- okGraded gives the first premise, at the leaves of FinGraded -/
theorem okGraded_ok (o : okGraded I a f aL row pin = true) : I.ok a (pinF I f) aL row pin = true := (okDisj_ok (Bool.and_eq_true_iff.1 (okTie_all (Bool.and_eq_true_iff.1 o).2).1).2).1
#print axioms hide_img
#print axioms okGraded_ok
end TowerProofs.ByteImages.FTwoLanes.Im

import FaestRefine.Proof.Hash
import Faest.Proof.ProbBasic
/-! The Spec's verifier, run with SHAKE128. -/
namespace FaestRefine
open Aeneas Aeneas.Std Aeneas.Std.WP Result Faest Faest.Ctx TfCore faest tf_core tf_core.bits
variable (E : Env)

theorem Gives.pure {m α} (a : α) : Gives (m := m) (.pure a) a := rfl
theorem Gives.bind {m α β} {p : Prog (RO m) α} {f : α → Prog (RO m) β} {a b} (h : Gives p a) (k : Gives (f a) b) :
    Gives (p.bind f) b := by
  unfold Gives at *; rw [Prog.lift_bind, h]; exact k
theorem setWidth_xof (t x) {n m : Nat} (h : n ≤ m) : (xof t x m).setWidth n = xof t x n := by
  rw [xof, xof, ← take_shake128 _ h, Faest.ofBits_take n _ le_rfl]
  exact bv_ext fun i hi => by simp [-BitVec.getLsbD_eq_getElem, hi, show i < m by omega]
theorem gives_hash (t x) {n : Nat} (h : Nat.ble n 1088) : Gives (E.C.hash t x n) (xof t x n) :=
  congrArg Prog.pure ((congrArg _ (shakeHash_eq ..)).trans (setWidth_xof t x (Nat.le_of_ble_eq_true h)))
theorem gives_mapList {m α β} {f : α → Prog (RO m) β} {g : α → β} (h : ∀ a, Gives (f a) (g a)) (l : List α) :
    Gives (Prog.mapList f l) (l.map g) := by
  induction l with
  | nil => rfl
  | cons a l ih => exact (h a).bind (ih.bind (.pure _))
theorem gives_uhash (iv) : Gives (E.C.uhash iv) (uhash E iv) := by
  unfold Ctx.uhash uhash; split
  exacts [.pure _, gives_hash E _ _ rfl]

/-- What `Ctx.reconstruct` gives. -/
def recon (iv : BitVec 128) (σ : Signature E.P) : Recon E.C :=
  let δ : E.C.Chal := σ.ch3.setWidth _
  let lv := E.C.leaves (uhash E iv) iv (E.C.openedKeys iv δ σ.nodes.toList)
  let Y := E.C.verifierCols δ σ.c (E.C.streams iv lv)
  ⟨hashComs E (E.C.openedComs δ σ.coms lv), E.C.liftRows Y,
    E.C.verifierMasks δ σ.cmult Y (gateHashes E iv (E.C.labels Y)), E.C.labels Y⟩
theorem gives_reconstruct (iv) (σ : Signature E.P) :
    Gives (E.C.reconstruct iv (uhash E iv) (σ.ch3.setWidth _) σ.coms σ.nodes.toList σ.c σ.cmult) (recon E iv σ) :=
  Gives.bind ((gives_mapList (fun _ => gives_hash E _ _ rfl) _).bind (gives_hash E _ _ rfl))
    ((gives_mapList (fun _ => gives_hash E _ _ rfl) _).bind (.pure _))

/-- The last challenge as the verifier recomputes it. -/
def recomputed (pk : PK E.P) (mu : E.C.Mu) (σ : Signature E.P) (v : params.Variant) : BitVec 128 :=
  let lbl := labelFor E pk mu v
  let rc := recon E (xof .H4 (E.C.zH4 σ.ivpre lbl) 128) σ
  let Δ := E.C.delta (σ.ch3.setWidth _)
  let ch1 := xof .H21 (E.C.z1 lbl rc.com σ.c σ.cmult σ.ivpre) (8 * 128 + 64)
  let ch2 := xof .H22 (E.C.z2 ch1 σ.ut (E.C.dTilde ch1 rc Δ σ.ut) σ.d) (3 * 128 + 64)
  let a := unmask E v mu σ.a
  xof .H23 (lastInput E ch2 (E.C.owfVerify pk σ.d rc.Q rc.qbar ch2 Δ a :: a.toList) mu σ.ctr v) 128

def verdict (pk : PK E.P) (msg sig : Bits) (v : params.Variant) : Bool :=
  match Signature.parse E.P sig with
  | none => false
  | some σ => E.C.grindOk σ.ch3 && E.C.openingOk (σ.ch3.setWidth _) σ.nodes.toList &&
      recomputed E pk (xof .H20 (E.C.z0 pk msg) (2 * 128)) σ v == σ.ch3

theorem gives_verifier (pk msg sig v) : Gives (verifier E.C v pk msg sig) (verdict E pk msg sig v) := by
  have tail {σ : Signature E.P} {iv r} {p : BitVec (3 * 128) → Prog E.C.O Bool} (h : Gives (p (uhash E iv)) r) :
      Gives (if !E.C.grindOk σ.ch3 then pure false else (E.C.uhash iv).bind fun uh =>
        if !E.C.openingOk (σ.ch3.setWidth _) σ.nodes.toList then pure false else p uh)
        (E.C.grindOk σ.ch3 && E.C.openingOk (σ.ch3.setWidth _) σ.nodes.toList && r) := by
    cases E.C.grindOk σ.ch3
    · rfl
    · refine (gives_uhash E iv).bind ?_
      cases E.C.openingOk (σ.ch3.setWidth _) σ.nodes.toList
      exacts [rfl, h]
  cases v <;> simp only [verifier, verifyBits, verifyBits', verdict] <;> cases Signature.parse E.P sig <;> try exact .pure _
  on_goal 2 => refine (gives_hash E _ _ rfl).bind ?_
  all_goals
    iterate 2 refine (gives_hash E _ _ rfl).bind ?_
    refine tail ((gives_reconstruct E _ _).bind ?_)
    iterate 3 refine (gives_hash E _ _ rfl).bind ?_
    exact .pure _

end FaestRefine

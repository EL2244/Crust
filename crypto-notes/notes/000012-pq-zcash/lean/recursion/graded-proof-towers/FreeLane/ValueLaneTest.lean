import TowerBytes.ReleaseTest
import FreeLane.IsolationGenerator
/-! The test of an image whose odd lane holds ANY program and whose batch verifier is ANY text: the parts of okBase that the proofs of the steps and the compilation read. -/
namespace TowerProofs.ByteImages.FTwoLanes.OneAttackerJoin
open TowerProofs.BlakeCipher SlotProgramsModel SliceQuantum ReferenceVerifier GSeal.ImagePinning Leaf TL Im ModelParams
variable {σ τ ρ : Type} (I : Im) (a : ListProofImage.Ad σ) (f : ℕ → AdF)
/-- the digest of the batch, as section 3 names it (hdLanes asks that it be fdBatch) -/
def fdR : Q × Q := let r := sec I.m 3; (rq r 432 16, rq r 448 16)
/-- t0 under that digest -/
def wf (t : TL) (d : _root_.Fin (t.n + 1) → Q × Q) (h : Function.Injective fun i => (d i).1) : TL := { t with fd := d, inj := h }
def t1 : TL := wf (I.t0 a f) (fun _ => fdR I) fun _ _ _ => Subsingleton.elim (α := _root_.Fin 1) _ _
variable (aL : AdL τ ρ) (row : ℕ → ℕ) (GC : List ℕ × List ℕ)
/-- layout and tags of the text; both programs stand in the slot -/
def lay (t : TL) : Bool := let k := t.vk 0
  (after (t.body 0)).isEmpty && okH (t.ro 0) (t.tbl 0) kk 1024 (t.rk 0) (t.body 0) 0 0 [] 0 false && Tag.tagK t.VT [t.fd 0] (t.ns 0) (t.body 0) GC.1 GC.2 && decide (t.Un k (t.la 0) (t.em 0) ∧ k.ni = 2 ∧ k.f.ns = k.ni * 2 ^ (k.f.gg + 4) ∧ t.rk 0 < 65536 ∧ 0 < t.ns 0 ∧ t.ns 0 ≤ 65536)
/-- 0 op list, 1 rows => bytes, 2 views, 3 text of L (as in okBase), 4 lay, 5-8 leaf V, 9.. tops -/
def parts (t : TL) : List (Unit → Bool) := I.partsB a t ++ [fun _ => renOk a.VT (a.μ 0) I.R.P, fun _ => let P := t.T 15; let y := a.AT 0 P.tb; checkL P y.1 y.2 (t.kid 0) (t.fd 0) I.h (min (hw I.m 14) 15) I.sf, fun _ => lay GC t] ++
  (t.lf 0).parts aL ++ (List.range I.nf).map fun i _ => let u := I.tl (t.T 15) (a.lv (1 + i)) i; let D := u.f.padsT u.po; 4 ≤ u.f.X && okF u (I.fp i) fun i j => row (D.lp i j)
/-- THE TEST okW: tops only -/
def okW (pin : Rows.D) : Bool := (I.m.size < 2 ^ 37 ∧ I.fd = pin ∧ I.ns = 0 ∧ 0 < I.nf) && tasks (parts I a aL row GC (t1 I a (pinF I f)))
/-- the verifier implements the reference r, less the tags; levels and schedule of the batch -/
def okA (r : Vk → List ReferenceVerifier.Ins) : Bool := let t := t1 I a (pinF I f); let r := r (t.vk 0); TL.gU (t.vk 0) (t.lv 0) && agree t.VT a.vid 1 a.ptr (a.V 0 r) (t.ns 0) 1024 0 (t.body 0) r && Bt.shp (t.ns 0) r
/-- THE TEST okR: no lane -/
def okR : Bool := okA I a f Vk.ref
/-- THE TEST okI: the reference tree behind the lane J -/
def okI (J : Lnx) : Bool := ((t1 I a (pinF I f)).vk 0).lnOk J && okA I a f (·.refI J)
end TowerProofs.ByteImages.FTwoLanes.OneAttackerJoin

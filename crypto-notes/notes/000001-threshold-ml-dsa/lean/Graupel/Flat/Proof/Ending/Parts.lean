import Graupel.Flat.Proof.Ending.Defs
/-! # Flat Graupel: the parts of the last step -/
noncomputable section
namespace Graupel.Flat.Signer.End
open Classical Function Common Common.Hop
open Graupel.Proof.Sign (Caps)
open Graupel.LastMessage (unseen)

/-- A bound on the calls of H that the forger's own steps make. -/
def own (C : Caps) : ℕ := 83 * C.tries + 6
def Keys : Prop := Parts → ∀ (C : Caps) law, C.bits = 400 →
  avg (plainsOn C law) (fun k => if Fine k then 0 else 1) ≤ .ofReal (1 / 2 ^ 198)
def Split : Prop := ∀ C G k (p : Caller), Fine k →
  val (answers C G k (simple C k)) (fun o s => fixed G ((simple C k).forges k.1.pk o s) true) p outset ≤
    val (answers C G k (marked C k)) (anywhere G k) p outset
def Twin : Prop := ∀ C G k (p : Caller), Fine k → val (answers C G k (marked C k)) (anywhere G k) p outset ≤
  .ofReal unseen * val (ghost C G k fun _ b => b) (unwritten G k) p (outset, fun _ => false)
def Defer : Prop := Spread → ∀ C g k (p : Caller), Fine k →
  val (ghost C (merged g) k fun _ b => b) (unwritten (merged g) k) p (outset, fun _ => false) ≤
    val (late C g true k) (ends g k) p onset
def Boxes : Prop := ∀ C law new B, ∃ P : Prog Both Both.Ans Bool,
  boxed C law new B = (lazy bothLaw P (fun _ => none) true).toReal ∧
    ∀ g, fixed g P true = avg (plainsOn C law) fun k => val (late C g new k) (ends g k) (B k.1) onset
def Redrawn : Prop := ∀ C law B (n : ℕ), Few B n →
  boxed C law true B ≤ boxed C law false B + (n + own C) * C.tries * eGate
def Forges : Prop := Spread → Boxes → ∀ C law B (n : ℕ), Few B n → (∀ i, Leaves Key.Hinted (B i)) →
  boxed C law false B ≤ accepted law ((toForger C).run B) + (n + own C) / 2 ^ 512
end Graupel.Flat.Signer.End

import Moulin.Enc
import Model.Cons
/-! Terms of the statements on the coordinator, as in Moulin/Wire and Honest, but below the files with macros. -/
namespace Threshold.Moulin.Terms
open E2E Fields Classical Sig.Assemble

def cut (b : Bytes) (o n : Nat) : Bytes := (b.drop o).take n
def yAt (b : Bytes) (o : Nat) : Y := fun k => Fin.ofNat 256 (b.getD (o + k) 0)
def codesOf (b : Bytes) : List Nat := tab (b.length / 2) fun k => b.getD (2 * k) 0 + 256 * b.getD (2 * k + 1) 0
/-- The test of one side on nonce, side of a kit and challenge, and the first challenge whose side accepts while the other does not. -/
def Accepts (x : Nat → Int) (d : BatchDraw) (z : Nat × Nat × Sig.NP Int) : Prop :=
  let τ := d.nonceKit (z.2.1 / 2); let s := z.2.1 % 2
  liveU (sideU τ.u s) ∧ rowL.Admits ((rowL.expo x (d.nonce z.1) z.2.2 + τ.kept s) % 16291530649) (τ.r s)
noncomputable def selected (x : Nat → Int) (d : BatchDraw) (L : List (Nat × Nat × Sig.NP Int)) : Option Nat :=
  (List.range L.length).find? fun g => decide (Accepts x d (L.getD g (0, 0, 0)) ∧ ¬ Accepts x d (L.getD (g + 1 - 2 * (g % 2)) (0, 0, 0)))
/-- The tests of Assemble at the offset κ: z is short, at most 75 hints are set, and they give the high bits. -/
def Tests (A : Mat) (k : Key) (wt : Nat → Nat → Int) (κ : Nat) (c : Sig.NP Int) (z : Nat → Fq) : Prop :=
  let zz := zOf (polyQ z 0) (fun _ => 0) κ; let t1 := fun i => ofInts fun j => k.t1 i j
  let w := w1Of A wt κ; let hint := hOf A t1 (toq c) zz w
  ShortZ zz ∧ Sig.Encode.weight hint ≤ 75 ∧ ∀ i, i < 8 → ∀ j, j < 256 → useHints A t1 (toq c) zz hint i j = w i j
end Threshold.Moulin.Terms

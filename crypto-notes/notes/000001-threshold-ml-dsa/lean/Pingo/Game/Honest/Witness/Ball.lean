import JointTest.Statement.Steer

/-! # An answer of the hash whose challenge is admissible -/
noncomputable section
namespace Pingo.Honest.Toy
open Common
def answer : Out := fun i => Fin.ofNat 256
  (178795704715169711059740122600900758835239476964295692559653372496311327562967945011144220432149658807708570984322797291779291744855227776 / 256 ^ i.val)
def challenge (k : Fin 256) : ℤ := if Nat.testBit 962048226771933136613616943027579429075072313671613166015713591962789576717 k then 1
  else if Nat.testBit 72850652006671894676345623815712035557697235548651891171563725773722002391056 k then -1 else 0
theorem ball : sampleInBall answer = challenge := funext (by unfold sampleInBall; decide +kernel)
theorem fit : JointTest.Fit challenge := by unfold JointTest.Fit; decide +kernel
end Pingo.Honest.Toy

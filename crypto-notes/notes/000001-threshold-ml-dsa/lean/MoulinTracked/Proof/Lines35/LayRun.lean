import MoulinTracked.Proof.Lines35.KernRun

namespace MoulinTracked.Proof.Lines35.Kern

def wk (n eu ed k : Nat) : Nat :=
  Nat.add (Nat.mul (Nat.pow eu k) (Nat.pow ed (Nat.sub n k))) (Nat.mul (Nat.pow ed k) (Nat.pow eu (Nat.sub n k)))

def partB (tb : List (List Nat)) (cn : Nat) (T : Typ) (S : Sett) (eu ed k1 : Nat) : Nat :=
  Nat.mul (bin T.n1 k1) (sumTo (fun k2 => Nat.mul (bin T.n2 k2) (sumTo (fun k3 => Nat.mul (bin T.n3 k3)
    (sumTo (fun k4 => Nat.mul (bin T.n4 k4) (Nat.mul (term tb cn T S k1 k2 k3 k4)
      (force (Nat.add (Nat.add (Nat.add k1 k2) k3) k4) fun k => force T.N fun n => wk n eu ed k))) (Nat.add T.n4 1)))
    (Nat.add T.n3 1))) (Nat.add T.n2 1))

def chkB (tb : List (List Nat)) (cn : Nat) (T : Typ) (S : Sett) (eu ed lo n m : Nat) : Bool :=
  Nat.blt (Nat.shiftRight (sumTo (fun i => force (Nat.add lo i) (partB tb cn T S eu ed)) n)
    (Nat.sub (Nat.add (Nat.mul 64 (Nat.add S.f T.N)) (Nat.add T.N 5)) 60)) m

end MoulinTracked.Proof.Lines35.Kern

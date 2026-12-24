import Rime.Model.Encoding
/-! # The chosen bytes of the run on the true hashes -/
namespace RimeReal
open Common
/-- The seeds of the two parties, and the secrets that their boxes hold: a root, the key of the pair and the seed of a piece. -/
def seed (j : Fin 2) : Rime.Key := fun _ => if j = 0 then 1 else 2
def root (j : Fin 2) : Rime.Key := fun i => if i.val % 2 = 0 then 9 else if j = 0 then 1 else 2
def pair : Rime.Key := fun _ => 6
def sown (j : Fin 2) : Rime.Key := fun _ => if j = 0 then 7 else 8
def secret (j : Fin 2) : List Rime.Key := [root j, pair, sown j]
/-- The seed of the matrix, the name of the run and the view that the recovery data hold. -/
def rho : Rime.Key := fun _ => 3
def sid : Rime.Dig := fun _ => 4
def view : Rime.Dig := fun _ => 5
/-- The head of the description: version 1, suite 1 with the option 32, two of two parties, three attempts, the name "real". -/
def head : Bytes := [1, 33, 2, 2, 4, 3, 0] ++ Rime.ascii "real"
def message : Bytes := Rime.ascii "message"
end RimeReal

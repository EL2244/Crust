import MoulinMajority.Counted.Proof.Forgery.Plan
open Common Cost
namespace MoulinMajority.Counted.Forgery
open Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val
open Cost.Data (code)

class Throws (E : Library) : Prop where
  bits : ∀ v, E.law 1 v = ((unif (Fin (2 ^ v.snd.nat))).map fun i => num i.val) ∧ E.fee 1 v = v.snd.nat
  mat : ∀ v, E.law 2 v = (unif Mat).map code ∧ E.fee 2 v = 7680 * 25
instance throws {G : Setup} {k : Kit G} {D y t} : Throws { Counted.library k D y with toll := t } := ⟨fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩
instance tolls {E : Library} {y : Prices} : Tolls { E with toll := toll y } y.g where
  bits v := Nat.mul_le_mul_left _ (show (v.size - 1) / 1088 + (v.snd.nat / 1088 + 1) ≤ _ by omega)
  mat v := Nat.mul_le_mul_left _ (show (v.size - 1) / 1088 + 300 ≤ _ by omega)
  hash n := Nat.mul_le_mul_left _ (show ((num n).size - 1) / 1088 + 2 ≤ _ by omega)

def rowsAt (l : List (List ℕ)) (i : ℕ) : ℕ := if i < 48 then 0 else (l.getD ((i - 48) / 16) []).getD ((i - 48) % 16) 0
def hashRow : List ℕ := [2192, 3, 2, 1651, 2, 0, 0, 0, 0, 1, 1, 20, 0, 0, 0, 0]
def prfRow : List ℕ := [1342177540, 5, 246727, 3483, 3, 0, 0, 0, 0, 1, 1, 43, 3264, 0, 1, 0]
def plantRow : List ℕ := [193375, 0, 300, 135362, 3, 0, 0, 0, 0, 2, 1, 0, 27264, 0, 2, 0]
def shelfRow : List ℕ := [2952900000, 17, 246727, 5982, 10, 1127, 1, 25504, 6, 1, 1, 344, 4352, 1088, 1, 0]
def kemNums : ℕ → ℕ := rowsAt [[8321, 3, 3, 3371, 2, 0, 0, 0, 0, 1, 1, 17, 2879, 0, 1, 0],
  [192844, 0, 300, 49066, 2, 0, 0, 0, 0, 2, 1, 0, 25920, 0, 2, 0], hashRow,
  [1342185200, 10, 246727, 6772, 4, 0, 0, 0, 0, 1, 1, 41, 3264, 0, 1, 0], prfRow]
def keyNums : ℕ → ℕ := rowsAt [[10415, 8, 3, 3408, 3, 7753, 0, 0, 2, 1, 1, 16, 2879, 960, 1, 6657], plantRow, hashRow, shelfRow, prfRow]
def sisNums : ℕ → ℕ := rowsAt [[10415, 7, 2, 1204, 3, 7753, 0, 0, 2, 1, 1, 0, 2100, 960, 1, 6657], plantRow, hashRow, shelfRow, prfRow]
end MoulinMajority.Counted.Forgery

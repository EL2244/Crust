import Gyre.Async.Statement.Circuit.Base
open Common Common.Coin

noncomputable section
namespace Gyre.Async.Arith.Prepare
open Classical Finset

variable {S : Type} [AddCommGroup S] [Module Fq S] [One S]

def num (bit : ℕ → S) (i len : ℕ) : S := ∑ j ∈ range len, 2 ^ j • bit (i + j)
def ones (bit : ℕ → S) (i len : ℕ) : S := ∑ j ∈ range len, bit (i + j)
def factor (bit : ℕ → S) (i : Fin 5660) : S := ones bit (23 * (i / 2) + 13) 10 +
  if i.val % 2 = 0 then const 296 else const 941781 + (const 13 - ones bit (23 * (i / 2)) 13)

abbrev Seen := List (List Fq) × Option (Ready Fq)
def cons {α : Type} (v : List Fq) (p : Coin.P (List (List Fq) × α)) : Coin.P (List (List Fq) × α) :=
  (fun r => (v :: r.1, r.2)) <$> p
def noise (N : Coin.P (List (List Fq))) : Coin.P (List (List Fq)) :=
  Coin.unif (Vec 6 Fq) >>= fun g => (List.ofFn g :: ·) <$> N

def numOf (β : Fin 23 → Fin 2) : ℕ := finFunctionFinEquiv β

end Gyre.Async.Arith.Prepare

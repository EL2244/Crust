import Faest.Spec.Scheme
/-! For the files named `Pins`: runs with given dice, and a scheme with 8-bit keys, small enough for the kernel to evaluate. -/
namespace Faest.Pins

/-- The output under the hash `H`, if every die shows 0. -/
def run {m : Nat} {α : Type} (H : Query → BitVec m) : Prog (RO m) α → α
  | .pure a => a
  | .unif _ k => run H (k 0)
  | .query q k => run H (k (H q))

theorem run_bind {m : Nat} {α β : Type} (H : Query → BitVec m) (p : Prog (RO m) α) (f : α → Prog (RO m) β) :
    run H (p.bind f) = run H (f (run H p)) := by
  induction p <;> simp_all [run, Prog.bind]

/-- The output if `ans` answers the queries and the dice show `c, c + 1, …`, modulo their number of faces. -/
def roll {S : Sig} {α : Type} (ans : (q : S.Q) → S.R q) : Prog S α → (c : Nat) → α
  | .pure a, _ => a
  | .unif n k, c => roll ans (k (Fin.ofNat (n + 1) c)) (c + 1)
  | .query q k, c => roll ans (k (ans q)) c

/-- Two trees of four leaves, four grinding bits and no constraints. The public key shows the key.
The tables are not valid, so honest signatures do not verify. -/
def toy : Ctx where
  P := ⟨8, true, 8, 2, 4, 4, 1, 8, 8⟩
  T := ⟨fun _ => 7, 21, #v[1, 2, 4, 8], #v[1, 2, 4, 8], #v[16], #v[3], #v[5]⟩
  E k x := (x.rotateLeft 32 + k.setWidth _ + 1) * 0x9e3779b97f4a7c15f39cc0605cedc835
  owf _ k := k
  ext _ k := k
  cons _ _ _ := []
  skWithX := false

/-- A hash that depends on the number of ones in the input. -/
def ones {m : Nat} (q : Query) : BitVec m := .ofNat m (q.inp.count true * 0x9e3779b97f4a7c15f39cc0605cedc835)

end Faest.Pins

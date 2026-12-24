import Model.Lighter.Def
import Model.Smooth.Kernel
/-! The simulator of a block. It reads neither key nor challenges. -/
namespace Lighter
open Skel Sig E2E Sm
namespace Row
variable (R : Row)
/-- The variance of the rounding noise of f + 1 parties at place n. -/
def tEq (f n : Nat) : Rat := 17424 / 100 * (f + 1 : Nat) * ((sqSum (rule (R.sq f n)).1 + (rule (R.sq f n)).2 ^ 2 : Nat) : Rat)
def ratE (f : Nat) : Dist (Nat → Int) := prodF (fun n => ratGauss (1 / (2 * R.tEq f n)) (2 ^ 72)) (fun _ => 0) (List.range R.d)
/-- The distance of the least admitted value from the lower end of the window, and the probability of one outcome. -/
def off (v : Nat) : Nat := ((v + 1 - R.wlo) % 𝐩 % 𝐠).toNat
def pq (p0 : Rat) (v : Nat) : Rat := p0 * ratBase (𝐩ₙ / (R.L * (𝐩ₙ - 1 : Nat))) ^ R.off v
end Row
def three (a b : Rat) : Dist (Option Bool) :=
  if h : 0 ≤ a ∧ 0 ≤ b ∧ a + b ≤ 1 then ⟨[(some false, a), (some true, b), (none, 1 - a - b)],
    by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro _ (rfl | rfl | rfl) <;> grind, by simp only [Skel.lsum]; grind⟩
  else .pure none
namespace Row
variable (R : Row)
def sim1 (p0 : Rat) (f : Nat) (x : Nat → Int) : Dist Out :=
  (unifNat 𝐩ₙ).bind fun v => (unifNat 𝐩ₙ).bind fun v' => (three (R.pq p0 v) (R.pq p0 v')).bind fun o => (R.ratE f).map fun z =>
    ((v, v'), o.map fun j => (j, fun n => if n < R.d then 𝐪 * R.lam n * x n + z n else 0))
def sim (p0 : Rat) (f : Nat) : Dist (Nat → Out) :=
  R.blockLaw.bind fun x => prodF (fun a => R.sim1 p0 f (R.nonce x a)) (fun _ => ((0, 0), none)) (List.range 32)
end Row
end Lighter

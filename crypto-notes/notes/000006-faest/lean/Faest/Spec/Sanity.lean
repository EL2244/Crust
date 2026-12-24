import Faest.Spec.Statement
/-! # Checks of the games, as propositions. They are proved in `Faest/Proof/Sanity.lean`. -/
namespace Faest
open Prog hiding pure bind

/-- The cipher of the PRG is AES in every set. -/
def CipherIsAES : Prop :=
  ∀ (s : ParamSet) (T : Tables s.params) (skWithX : Bool), (faest s T skWithX).E = aes s.params.lam

/-- Ask `x`, `n` times. -/
def Ctx.asks (C : Ctx) (x : Ctx.WQ) : Nat → Prog C.WSig (Bits × Bits)
  | 0 => .pure ([], [])
  | n + 1 => .query x fun _ => asks C x n

/-- The query bounds allow exactly `qs` signing queries and `q t` queries to oracle `t`. -/
def QueriesCounted : Prop := ∀ (C : Ctx) (q : Tag → Nat) (qs n : Nat),
  (∀ msg, C.WBounded (fun _ => C.asks (.sign msg) n) q qs ↔ n ≤ qs) ∧
  ∀ x, C.WBounded (fun _ => C.asks (.ro x) n) q qs ↔ n ≤ q x.tag

/-- The hypotheses of the theorems hold together for a forger that asks for `2^64` signatures. -/
def Hypotheses : Prop := ∀ (s : ParamSet) (skWithX : Bool), ∃ T,
  let C := faest s T skWithX
  C.TablesOK ∧ C.WBounded (fun _ => C.asks (.sign []) (2 ^ 64)) (fun _ => 0) (2 ^ 64) ∧
    C.P.tau * 2 ^ 64 * C.muBlocks ^ 2 < 2 ^ 128

/-- Ask `x` and `x'`, and test the two answers. -/
def Prog.both {Q R : Type} (x x' : Q) (test : R → R → Bool) : Prog ⟨Q, fun _ => R⟩ Bool :=
  .query x fun a => .query x' fun b => .pure (test a b)

/-- The first `m` bits of the PRG determine its key. -/
def Ctx.PrgInjective (C : Ctx) (m : Nat) : Prop := ∀ iv t r r', C.prg r iv t m = C.prg r' iv t m → r = r'

/-- The oracles are what their names say, and the games for the assumptions are not won for free. -/
structure GamesSanity : Prop where
  /-- the random oracle is a function with independent uniform values -/
  oracle : ∀ m (x x' : Query) (v w : BitVec m),
    probROM (both x x (· == ·) : Prog (RO m) Bool) = 1 ∧
    probROM (.query x fun a => .pure (a == v)) = 1 / 2 ^ m ∧
    (x ≠ x' → probROM (both x x' fun a b => a == v && b == w) = 1 / 2 ^ m * (1 / 2 ^ m))
  range : ∀ m (p : Prog (RO m) Bool), 0 ≤ probROM p ∧ probROM p ≤ 1
  /-- the ideal side of the PRP game is a function with uniform distinct values -/
  perm : ∀ x x' v w : Block, prpIdeal (both x x (· == ·)) = 1 ∧
    (x ≠ x' → prpIdeal (both x x' fun a b => a == v && b == w) =
      if v = w then (0 : Rat) else 1 / 2 ^ 128 * (1 / (2 ^ 128 - 1)))
  /-- A0: a guess against an injective function -/
  guess : ∀ C : Ctx, 2 ≤ C.P.lam → (∀ x k k', C.owf x k = C.owf x k' → k = k') →
    ∀ k, C.advOW (fun _ => .pure k) ≤ 1 / (3 * 2 ^ (C.P.lam - 2))
  /-- no advantage without a call to the challenger -/
  idle : ∀ (C : Ctx) (η : Rat), 0 ≤ η →
    (∀ B, B.AtMost C.isTree 0 → C.advTree η B = 0) ∧ (∀ B, B.AtMost C.isNew 0 → C.advMU η B = 0) ∧
    (∀ B, B.AtMost (fun _ => true) 0 → C.advPRP η B = 0) ∧ ∀ B, B.AtMost C.isSprNew 0 → C.advSPR B = 0
  /-- for every adversary, A2* follows from A2, and A2 from the PRP game -/
  hybrids : ∀ (s : ParamSet) (T : Tables s.params) (skWithX : Bool) (η : Rat), 0 ≤ η →
    let C := faest s T skWithX
    (∀ B, C.advTree ((1 + η) ^ C.nh - 1) B ≤
      (1 + η) ^ C.nh * Ctx.sumTo C.nh fun l => C.advMU η (C.muAdv B l)) ∧
    ∀ B qs, C.MuBounded B qs C.muBlocks → C.P.tau * qs * C.muBlocks ^ 2 < 2 ^ 128 →
      let c := (1 + η) ^ (C.P.tau * qs) * C.renyi qs
      C.advMU (c - 1) B ≤ c * Ctx.sumTo (C.P.tau * qs) fun J => C.advPRP η (C.prpAdv B J)
  /-- A3 and A4 cannot be won against an injective PRG, and there is one in every set -/
  injective : (∀ C : Ctx, (C.PrgInjective C.P.ncom → ∀ B, C.advInj B = 0) ∧
      (C.PrgInjective (2 * C.P.lam) → ∀ B, C.advSPR B = 0)) ∧
    ∀ (s : ParamSet) (T : Tables s.params) (skWithX : Bool), ∃ E,
      let C := { faest s T skWithX with E := E }
      C.PrgInjective C.P.ncom ∧ C.PrgInjective (2 * C.P.lam)
  /-- a tree call is wide exactly when the signer refuses its challenge, and some calls are wide -/
  wide : ∀ (s : ParamSet) (T : Tables s.params) (skWithX : Bool),
    let C := faest s T skWithX
    (∀ mu δ, C.isWideTree (.tree mu δ) = !C.admissible (δ.setWidth _)) ∧ ∃ δ, C.isWideTree (.tree 0 δ)

end Faest

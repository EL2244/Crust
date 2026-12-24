import Frm.TestProg
import Frm.ConEddsa
import Frm.ConSplitKey
import Frm.ConRevDef
/-! Tests of weights, points and dealings for local programs, and of the program with two nonces. -/
namespace Frm.Test.Dealings
open Skel Skel.Prog Skel.Dist Comp Comp.Tests Arith Frm.Con Frm.Sig
open Frm.Lss (msum ksum tags)

/-- The weights 3, −3, 1 at the points 1, 2, 3 add up to 1 and cancel the powers 1 and 2, but not the power 3. -/
theorem weights_sides :
    let w (c : Int) (i : Nat) : Int := c * if i = 1 then 3 else if i = 2 then -3 else 1
    WeightsOn Int (↑·) 2 [1, 2, 3] (w 1) ∧ ¬ WeightsOn Int (↑·) 3 [1, 2, 3] (w 1) ∧ ¬ WeightsOn Int (↑·) 2 [1, 2, 3] (w 2) := by
  refine ⟨⟨Int.one_mul, fun j h x => ?_⟩, fun h => absurd (h.2 2 (by decide) 1) (by decide), fun h => absurd (h.1 1) (by decide)⟩
  match j, h with
  | 0, _ => exact Int.zero_mul x
  | 1, _ => exact Int.zero_mul x

/-- Points are distinct and not 0, and a threshold policy takes lists without repeats from the threshold on. -/
theorem points_sides : Points (fun b : Bool => if b then (1 : Zp 7) else 2) ∧ ¬ Points (fun b : Bool => if b then (1 : Zp 7) else 0) ∧
    ¬ Points (fun _ : Bool => (2 : Zp 7)) ∧
    let ok := (tOf (fun _ : Nat => false) 2).ok
    ok [1, 2] ∧ ok [1, 2, 3] ∧ ¬ ok [1] ∧ ¬ ok [1, 1, 2] :=
  ⟨⟨by decide, by decide⟩, fun h => h.ne false rfl, fun h => absurd (h.inj true false rfl) (by decide), by simp [tOf]⟩

def pt (i : Nat) : Zp 7 := Fin.ofNat 7 i
/-- Products of linear factors, the polynomial that vanishes on a set, and Lagrange coefficients modulo 7 and as integers. -/
theorem coefficients : ell (fun c : Nat => (c : Int)) [2, 3] 5 = 11 * 16 ∧ [0, 1, 2, 4].map (root pt [1, 2]) = [1, 0, 0, 3] ∧
    [1, 2, 3].map (lagrange pt [1, 2, 3]) = [3, 4, 1] ∧ (upShr pt [2]).μ 3 = 10 ∧ (upShr pt [2]).lam [1, 2] 2 = 6 ∧
    (⟨fun i => i + 1, fun _ i => i + 2⟩ : Shr Int Int).ν [] 3 = 20 := by
  refine ⟨by decide, by decide +kernel, ?_, by decide +kernel, ?_, by decide⟩ <;> simp +decide [upShr, lagrange, lag, lprod] <;> decide +kernel

/-- The image is the double, the key is 5, and the challenge is the value of H. -/
def S (uX : List Int) : Sigma Int Int Int Int Int Int :=
  ⟨(2 * ·), fun a b r => by show 2 * (a + r * b) = 2 * a + r * (2 * b); grind, .pure 5, uX, fun y R m => y + 10 * R + 100 * m, id⟩

/-- Linear dealings add a row of coins to a multiple of the secret. With all coefficients 3, Shamir's shares are 5 + 3 i + 3 i². -/
theorem linear_dealings (G : List Int → Rat) :
    (coinsJ Int [1, (2 : Int)] [0, 2]).E (fun c => G [c 0, c 1, c 2]) = ((unif [1, 2]).E fun a => (unif [1, 2]).E fun b => G [a, 0, b]) ∧
    (linDeal (.pure 5) (2 * ·) [3] (fun i j : Nat => (i + j : Int)) [0, 1] (↑·)).E (fun k => G [k.1, k.2 2]) = G [10, 6 + 9 + 10] ∧
    (linSplit (.pure (5 : Int)) (2 * ·) fun i : Nat => (i : Int)).sh (↑·) 5 2 = 12 ∧
    (shamirDeal (S [3]) (fun i : Nat => (i : Int)) 2).E (fun k => G [k.1, k.2 2, k.2 3]) = G [10, 23, 41] ∧
    (shamirKnown (S [3]) (fun i : Nat => (i : Int)) 2).E (fun a => G [a 2, a 3]) = G [18, 36] ∧
    (zs (S [1, 2]) [3, 4, 5]).E (fun u => G [u 3, u 4, u 5]) = ((unif [1, 2]).E fun a => (unif [1, 2]).E fun b => G [-(a + b), a, b]) ∧
    (zs (S [1, 2]) ([] : List Nat)).E (fun u => G [u 3]) = G [0] := by
  simp +decide [coinsJ, linDeal, linSplit, shamirDeal, shamirKnown, zs, coins, row, msum, prodF, setAt, S, E_one, Mod.smul, List.range, List.range.loop]

/-- Each piece is drawn once and goes to the parties that have it. In the split form the piece j0 is the secret. -/
theorem piece_dealings (G : List Nat → Rat) :
    let pub (p : Nat → Nat) := p 0 + 10 * p 1 + 100 * p 2
    let has (i j : Nat) : Bool := i != j
    (pieceDeal (unif [1, 2]) 9 [0, 1] pub has).E (fun k => G [k.1, k.2 0 0, k.2 0 1, k.2 1 0]) =
      ((unif [1, 2]).E fun a => (unif [1, 2]).E fun b => G [a + 10 * b + 900, 9, b, a]) ∧
    let Y := pieceSplit (unif [1, 2]) 9 pub has 1
    Y.gen = unif [1, 2] ∧ Y.pub (· + 3) 7 = 573 ∧ [0, 1, 2].map (Y.sh (· + 3) 7 0) = [9, 7, 5] := by
  simp [pieceDeal, pieceSplit, prodF, setAt]

noncomputable abbrev two (uX : List Int) := twoNonce (S uX) (fun y _ _ _ (j : Nat) => y + j) fun _ i => i - 1
/-- Two nonces are drawn independently. The message is d + ρ e + c λ x, with a binding factor for each member in R, and there is none if the
own images are wrong or after the first reply. -/
theorem two_nonces :
    let B (j : Nat) : Int × Int := if j = 3 then (2, 4) else (6, 8)
    let out (i : Nat) (n : Int × Int) (rs : List (Nat → Int × Int)) :=
      ((two []).step 10 i [3, 4] 1 n 5 rs).prog.out ⟨Unit, .pure (), fun _ x => .pure (x + 1, ())⟩
    (two [1, 2]).law.atoms = [((1, 1), 1 / 4), ((1, 2), 1 / 4), ((2, 1), 1 / 4), ((2, 2), 1 / 4)] ∧ (two []).img (1, 2) = (2, 4) ∧
      (two []).echo 1 = false ∧ ∀ G, (out 3 (1, 2) [B]).E G = G (some (1 + 14 * 2 + 1951 * 2 * 5)) ∧
        (out 4 (3, 4) [B]).E G = G (some (3 + 15 * 4 + 1951 * 3 * 5)) ∧ (out 3 (1, 3) [B]).E G = G none ∧ (out 3 (2, 2) [B]).E G = G none ∧
        (out 3 (1, 2) [B, B]).E G = G none := by
  refine ⟨by decide +kernel, rfl, rfl, ?_⟩
  unfolds [twoNonce, twoNonce.sum, HP.prog, S, Mod.smul]

def keys : List ((SH Nat Int Int ⊕ LAsk Nat Int (Nat → Int × Int) Int ⊕ Nat) ×
    Option (SB Int Int ⊕ LAns Nat Int (Int × Int) Int (Nat → Int × Int) Int Int Int ⊕ Option Int)) :=
  [adv (.inr 3) (.inr none), adv (.inl (.inr (.inl .start))) (.inl (.inr (.inl none))), adv (.inr 2) (.inr (some (2 * (6 - 5)))),
   adv (.inr 1) (.inr (some (2 * 3))), adv (.inl (.inr (.inl (.show 9)))) (.inl (.inr (.inl (some (.inr 27)))))]
/-- After the start the adversary sees the image of each share 3 i + μ i x. The simulators compute it from the known part and the key. -/
theorem keys_run :
    let μ (i : Nat) : Int := if i = 9 then 0 else 1 - i
    Says (realKeys (S [3]) (two [3]) pol (.pure (10, fun i => 3 * i + μ i * 5)) [7]) keys ∧
    Says ((simKeys (S [3]) pol μ (.pure fun i => 3 * i)).on (execC (two [3]) pol (linSplit (.pure 5) (2 * ·) μ) [7])) keys ∧
    Says ((simTwo (S [3]) pol (fun y _ _ _ j => y + j) (fun _ i => i - 1) (fun _ => false) (↑·) (fun _ => -1) [1]).on
      (execC (two [3]) pol (linSplit (.pure 5) (2 * ·) μ) [7])) keys := by
  refine ⟨?_, ?_, ?_⟩ <;> steps [keys, realKeys, simKeys, simTwo, simC, simD, Simu.on, Simu.comp, real, parties, dealer, execC, machine, linSplit, tags,
    oracle, coinsJ, row, msum, ell, prodF, setAt, E_one, S, pol, Mod.smul, List.range, List.range.loop]

end Frm.Test.Dealings

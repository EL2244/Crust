import Frm.TestStd
import Frm.SigStd
import Frm.SigPre
import Frm.SigWide
/-! Tests of the signers, programs, source and condition for signatures from a linear map. -/
namespace Frm.Test
open Skel Skel.Prog Skel.Dist Comp Comp.Tests Frm.Sig

/-- φ multiplies by c modulo 3. -/
def sig3 (c : Fin 3) (u : List (Fin 3)) (enc : Fin 3 → Nat → Nat) : Sigma (Fin 3) (Fin 3) (Fin 3) Nat Nat Nat :=
  ⟨(c * ·), fun a b r => by show c * (a + r * b) = c * a + r * (c * b); grind, .zero, u, fun _ => enc, fun _ => 0⟩

/-- Each clause of the condition refuses a scheme that the others admit, and the bound on images is met with equality. -/
theorem fit_sides :
    let e (r : Fin 3) (m : Nat) := r.val + 3 * m
    ((sig3 1 [0, 1, 2] e).Fit (1 / 3) ∧ (sig3 1 [0, 1, 2] e).Fit (1 / 2) ∧ (sig3 0 [0, 1, 2] e).Fit 1) ∧
    ¬ (sig3 1 [] e).Fit 1 ∧ ¬ (sig3 1 [0, 1] e).Fit 1 ∧ ¬ (sig3 1 [0, 1, 2] e).Fit (1 / 4) ∧ ¬ (sig3 0 [0, 1, 2] e).Fit (1 / 2) ∧
      ¬ (sig3 1 [0, 1, 2] fun _ m => m).Fit 1 ∧ ¬ (sig3 1 [0, 1, 2] fun r _ => r.val).Fit 1 := by
  have v : ∀ c u e r, (unif (sig3 c u e).uX).Pr (fun d => @decide ((sig3 c u e).φ d = r) (Classical.propDecidable _)) =
      (unif u).Pr fun d => c * d == r := fun c u e r => congrArg _ (funext fun d => by simp only [sig3, Bool.beq_eq_decide_eq]; congr)
  have fit : ∀ c p, (∀ r, (unif [0, 1, 2]).Pr (fun d => c * d == r) ≤ p) → (sig3 c [0, 1, 2] fun r m => r.val + 3 * m).Fit p := fun c p h =>
    ⟨nofun, fun t G => ?_, fun r => v .. ▸ h r, fun _ r r' m m' (h : r.val + 3 * m = r'.val + 3 * m') => by omega⟩
  · refine ⟨⟨fit _ _ (by decide +kernel), fit _ _ (by decide +kernel), fit _ _ (by decide +kernel)⟩, fun h => h.ne rfl, fun h => ?_,
      fun h => absurd (v .. ▸ h.spread 0) (by decide +kernel), fun h => absurd (v .. ▸ h.spread 0) (by decide +kernel),
      fun h => absurd (h.inj 0 0 1 0 0 rfl).1 (by decide), fun h => absurd (h.inj 0 0 0 0 1 rfl).2 (by decide)⟩
    exact absurd (h.shift 1 fun z => ind (z == 0)) (by decide +kernel)
  · show (unif [0, 1, 2]).E (fun z : Fin 3 => G (z + t)) = (unif [0, 1, 2]).E G
    match t with | 0 | 1 | 2 => simp only [E, unif, List.map, lsum, List.length, Fin.reduceAdd] <;> grind

/-- The key is 5, φ doubles, nonces come from u, and the challenge is the answer of H. -/
def sigZ (u : List Int) : Sigma Int Int Int Int (List Int) Int :=
  ⟨(2 * ·), fun a b r => by show 2 * (a + r * b) = 2 * a + r * (2 * b); grind, .pure 5, u, fun y r m => [y, r, m], id⟩

/-- The set of each of the n values is named once, its image is shown only where sh says so, and it goes only to members of its set. -/
theorem sig_src : Says (src (Pt := Nat) (sigZ [3]) (· == 1) 2)
    [hon (3, 0) none, adv .pub (some 10), adv (.give 3) none, hon (3, 0) (some (.key 10, 5)), hon (4, 0) none, adv (.hand 1 3) none,
     hon (3, 2) none, adv (.new 1 [3, 4]) (some 6), adv (.new 1 [5]) none, adv (.new 0 [4]) none, adv (.new 2 [3]) none, hon (3, 2) none,
     adv (.hand 1 5) none, adv (.hand 1 3) none, adv (.hand 0 4) none, adv (.hand 0 3) none, adv (.hand 2 3) none,
     hon (3, 2) (some (.slot [3, 4] (some 6), 3)), hon (4, 1) (some (.slot [4] none, 3)), hon (5, 2) none, hon (4, 2) none, hon (3, 1) none,
     hon (3, 3) none] := by
  steps [src, shown, sigZ, iid, E_one]

/-- With record g holding 10^g, slot 1 opens the commitment or the seed first, where there is one, and then the response. -/
theorem sig_programs :
    let v (g : Nat) : Int := 10 ^ g
    Std.trace (late (Pt := Nat) (sigZ [])) 1 [.key 2, .slot [3] none] 8 v 5 [] = .ask [2, 200, 8] (fun h => .ret [(200, 0), (0, 100 + h)]) ∧
    Std.trace (early (Pt := Nat) (sigZ [])) 1 [.key 2, .slot [3] (some 7)] 8 v 5 [] = .ask [2, 7, 8] (fun h => .ret [(0, 100 + h)]) ∧
    Std.trace (seeded (Pt := Nat) (sigZ [])) 1 [.key 2, .slot [3] (some 7), .slot [3] none] 8 v 5 [] =
      .ask [2, 20007, 8] (fun h => .ret [(0, 10000), (0, 11000 + h)]) := by
  simp +decide [Std.trace, Std.hbind, late, early, seeded, sigZ, Mod.smul]

/-- The signer with two nonces d and e shows both images, binds them with ρ, and answers d + ρ e + c x. -/
theorem two_nonces :
    let F := (sigZ [1, 3]).two (Pt := Nat) fun y r r' m => [0, y, r, r', m]
    F.gen.atoms = [((5, 0), 1)] ∧ F.pub (5, 9) = .inl 10 ∧
    (F.pre (5, 0)).atoms = [(((2, 2), 1, 1), 1 / 4), (((2, 6), 1, 3), 1 / 4), (((6, 2), 3, 1), 1 / 4), (((6, 6), 3, 3), 1 / 4)] ∧
    F.fin (5, 9) (2, 6) (1, 3) 8 = .ask [0, 10, 2, 6, 8] fun ρ => .ask [10, 2 + ρ * 6, 8] fun c => .ret (1 + ρ * 3 + c * 5) :=
  ⟨by decide +kernel, rfl, by decide +kernel, rfl⟩

/-- The verifiers refuse where the public data are not a key. -/
theorem sig_not_a_key : (sigZ []).vf (Pt := Nat) (.slot [] (some 10)) 8 (2, 1) = .ret false ∧
    eddsaVf (Pt := Nat) (L := 7) (HY := Int) (1 : Int) (fun y r (m : Int) => [y, r, m]) id 8 (.slot [] none) 8 (0, 0) = .ret false :=
  ⟨rfl, rfl⟩

/-- The challenge of the VRF game is H(x Q) for the bit 1, with Q from H of the public key and the input, and uniform for the bit 0. -/
theorem vrf_challenge :
    let V : Vrf Int Int Int (List Int) Int := ⟨2, .zero, [], fun y m => [y, m], (· + 1), fun _ _ _ _ _ => [], id⟩
    let H : Step Unit (List Int) Int := fun _ l => .pure (l.sum, ())
    (((V.game ([·, 100]) [3, 4]).chal 5 true 8).run H ()).atoms = [((195, ()), 1)] ∧
      (((V.game ([·, 100]) [3, 4]).chal 5 false 8).run H ()).atoms = [((3, ()), 1 / 2), ((4, ()), 1 / 2)] := by
  decide +kernel

end Frm.Test

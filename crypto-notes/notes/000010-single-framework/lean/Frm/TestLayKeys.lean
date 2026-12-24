import Frm.TestBox
import Frm.DlMacInst
import Frm.MacSumJoin
/-! Tests of the premises about MAC keys and values β, and of the laws that the dealers draw them from. -/
namespace Frm.Test.LayKeys
open Skel Skel.Dist Comp Comp.Tests Frm.Mac Frm.Mac.Vs

private theorem half {α : Type} (a b : α) (G) : (unif [a, b]).E G = G a / 2 + G b / 2 := by simp [E, unif, lsum]; grind

/-- The integers have no zero divisors, and the numbers modulo 4 have one. -/
theorem free : Free Int Int ∧ ¬ Free (Fin 4) (Fin 4) := ⟨fun _ _ => Int.mul_eq_zero.1, fun h => absurd (h 2 2 rfl) (by decide)⟩

/-- Keys whose coordinate 1 is a fair bit for the pairs in p. All other places hold 0. -/
def bit (p : Bool → Bool → Bool) : Dist (Keys Bool Int) := (unif [0, 1]).map fun x j i t => if p j i ∧ t = 1 then x else 0

/-- A fair bit among the first two coordinates of each key is guessed with probability 1/2. -/
theorem guess : Guess (bit fun _ _ => true) 2 (1 / 2) ∧ Guess (bit fun _ _ => true) 2 1 ∧ ¬ Guess (bit fun _ _ => true) 2 (1 / 3) ∧
    ¬ Guess (bit fun _ _ => true) 1 (1 / 2) ∧ ¬ Guess (bit (· == ·)) 2 (1 / 2) := by
  have yes : ∀ ε : Rat, 1 / 2 ≤ ε → Guess (bit fun _ _ => true) 2 ε := fun ε h j i a => by
    simp +decide [Pr, bit, half, ind, Nat.forall_lt_succ_right]; grind
  refine ⟨yes _ (by decide +kernel), yes _ (by decide +kernel), fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    (have := h true false fun _ => 0; revert this; simp +decide [Pr, bit, half, Nat.forall_lt_succ_right]; decide +kernel)

/-- Such a key meets the equations α • d = μ for a nonzero d with probability 1/2. -/
theorem sound : Sound Int (bit fun _ _ => true) 2 (1 / 2) ∧ Sound Int (bit fun _ _ => true) 2 1 ∧ ¬ Sound Int (bit fun _ _ => true) 2 (1 / 3) ∧
    ¬ Sound Int (bit fun _ _ => true) 1 (1 / 2) ∧ ¬ Sound Int (bit (· == ·)) 2 (1 / 2) := by
  have yes : ∀ ε : Rat, 1 / 2 ≤ ε → Sound Int (bit fun _ _ => true) 2 ε := fun ε h j i d μ (hd : d ≠ 0) => by
    simp +decide [Pr, bit, half, ind, Mod.smul, Nat.forall_lt_succ_right]; grind
  refine ⟨yes _ (by decide +kernel), yes _ (by decide +kernel), fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    (have := h true false 1 (fun _ => 0) (by decide); revert this; simp +decide [Pr, bit, half, Nat.forall_lt_succ_right]; decide +kernel)

/-- The same for one key for each receiver. -/
theorem sound' :
    let Ω (p : Bool → Bool) : Dist (Al Bool Int) := (unif [0, 1]).map fun x j t => if p j ∧ t = 1 then x else 0
    Sound' Int (Ω fun _ => true) 2 (1 / 2) ∧ Sound' Int (Ω fun _ => true) 2 1 ∧ ¬ Sound' Int (Ω fun _ => true) 2 (1 / 3) ∧
      ¬ Sound' Int (Ω fun _ => true) 1 (1 / 2) ∧ ¬ Sound' Int (Ω id) 2 (1 / 2) := by
  intro Ω
  have yes : ∀ ε : Rat, 1 / 2 ≤ ε → Sound' Int (Ω fun _ => true) 2 ε := fun ε h j d μ (hd : d ≠ 0) => by
    simp +decide [Pr, Ω, half, ind, Mod.smul, Fin.forall_fin_two]; grind
  refine ⟨yes _ (by decide +kernel), yes _ (by decide +kernel), fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    (have := h false 1 (fun _ => 0) (by decide); revert this; simp +decide [Pr, Ω, half, Fin.forall_fin_two]; decide +kernel)

/-- The verifiers true and false have the keys x and y toward the prover true, in coordinate 0. -/
def pair (x y : Int) : Keys Bool Int := fun j i t => if i ∧ t = 0 then (if j then x else y) else 0

/-- Two fair bits are independent keys with one coordinate, and one bit used twice is not. -/
theorem indep :
    let two := (unif [0, 1]).bind fun x => (unif [0, 1]).map (pair x)
    Indep two 1 ∧ Indep two 2 ∧ ¬ Indep two 0 ∧ ¬ Indep ((unif [0, 1]).map fun x => pair x x) 1 ∧ pick id (pair 1 2) (pair 3 4) = pair 1 4 := by
  intro two
  have e : ∀ p x y z w, pick p (pair x y) (pair z w) = pair (if p true then x else z) (if p false then y else w) := fun p x y z w => by
    funext j i t; cases j <;> simp only [pick, pair] <;> split <;> simp [pair]
  have yes : ∀ n, 1 ≤ n → Indep two n := fun n h => ⟨fun p G => by
    cases h : p true <;> cases h' : p false <;> simp [two, half, e, h, h'] <;> grind, fun ω m j i t k => by
    obtain ⟨x, -, m⟩ := supp_bind m; obtain ⟨y, -, rfl⟩ := supp_map m; exact if_neg (by omega)⟩
  refine ⟨yes _ (by decide), yes _ (by decide), fun h => ?_, fun h => ?_, e ..⟩
  · exact absurd (h.short (pair 1 0) ⟨_, .tail _ (.tail _ (.head _)), by decide +kernel⟩ true true 0 (by decide)) (by decide)
  · exact absurd (h.split id fun ω => ind (ω true true 0 == ω false true 0)) (by decide +kernel)

/-- Four values by prover and verifier, in coordinate 0. -/
def four (x y z w : Fin 2) : Bool → Tri Bool Unit (Fin 2) := fun i j _ t => if t = 0 then (if i then (if j then x else y) else if j then z else w) else 0

/-- Independent fair bits are flat in their one coordinate. They are not flat in two, and not if two provers or two verifiers share their values. -/
theorem flatB :
    let u : Dist (Fin 2) := unif [0, 1]
    let V := u.bind fun x => u.bind fun y => u.bind fun z => u.map (four x y z)
    FlatB (Fin 2) V 1 ∧ ¬ FlatB (Fin 2) V 2 ∧ ¬ FlatB (Fin 2) (u.bind fun x => u.map fun y => four x y x y) 1 ∧
      ¬ FlatB (Fin 2) (u.bind fun x => u.map fun y => four x x y y) 1 := by
  intro u V
  refine ⟨fun a h G => ?_, fun h => absurd (h (fun _ _ _ t => if t = 1 then 1 else 0) (fun _ _ _ _ _ => if_neg (by omega)) fun β => ind (β true true () 1 == 0))
    (by decide +kernel), fun h => ?_, fun h => ?_⟩
  · have e : ∀ x y z w, (fun i j k t => four x y z w i j k t + a i j k t) =
        four (x + a true true () 0) (y + a true false () 0) (z + a false true () 0) (w + a false false () 0) := fun x y z w => by
      funext i j k t
      cases t with
      | zero => cases i <;> cases j <;> rfl
      | succ t => rw [h i j k _ (by omega)]; rfl
    have s : ∀ (c : Fin 2) (G : Fin 2 → Rat), u.E G = u.E fun x => G (x + c) := by simp +decide [u, half, Fin.forall_fin_two]; grind
    simp only [V, E_bind, E_map]
    exact (s _ _).trans (E_congr _ fun x => (s _ _).trans (E_congr _ fun y => (s _ _).trans (E_congr _ fun z => (s _ _).trans
      (E_congr _ fun w => congrArg G (e ..).symm))))
  all_goals
    exact absurd (h (four 0 1 0 0) (fun _ _ _ _ _ => if_neg (by omega)) fun β =>
      ind (β true false () 0 == β true true () 0 + β false true () 0 + β false false () 0)) (by decide +kernel)

/-- A fair bit for each receiver in record 0 is flat below record 1, and not below record 2. -/
theorem flat' :
    let u : Dist (Fin 2) := unif [0, 1]
    let b (x y : Fin 2) : Be Bool (Fin 2) 3 := fun g j t => if g = 0 ∧ t = 0 then (if j then x else y) else 0
    let D : Dist (Be Bool (Fin 2) 1) := u.bind fun x => u.map fun y g j _ => b x y g j 0
    Flat' (Fin 2) D 1 ∧ ¬ Flat' (Fin 2) D 2 ∧ Flat' (Fin 2) (.pure (b 1 0)) 0 ∧ ¬ Flat' (Fin 2) (.pure (b 1 0)) 1 := by
  intro u b D
  refine ⟨fun a h G => ?_, fun h => absurd (h (fun g _ _ => if g = 1 then 1 else 0) (fun _ _ _ _ => if_neg (by omega)) fun β => ind (β 1 true 0 == 0))
    (by decide +kernel), fun a h G => ?_, fun h => absurd (h (b 1 0) (fun _ _ _ _ => if_neg (by omega)) fun β => ind (β 0 true 0 == 0)) (by decide +kernel)⟩
  · have e : ∀ x y, (fun g j (t : Fin 1) => b x y g j 0 + a g j t) = fun g j _ => b (x + a 0 true 0) (y + a 0 false 0) g j 0 := fun x y => by
      funext g j t
      cases g with
      | zero => cases j <;> match t with | 0 => rfl
      | succ g => rw [h _ (by omega)]; rfl
    have s : ∀ (c : Fin 2) (G : Fin 2 → Rat), (u.E fun x => G (x + c)) = u.E G := by simp +decide [u, half, Fin.forall_fin_two]; grind
    simp only [D, E_bind, E_map]
    exact (E_congr _ fun x => (E_congr _ fun y => congrArg G (e x y)).trans (s _ fun y => G fun g j _ => b _ y g j 0)).trans
      (s _ fun x => u.E fun y => G fun g j _ => b x y g j 0)
  · simp only [E_pure]; congr; funext g j t; rw [h g (by omega)]; exact Fin.add_zero _

/-- Keys are drawn independently for each verifier, prover and coordinate, and hold 0 elsewhere. -/
theorem key_laws (G) :
    let u : Dist Int := unif [3, 4]
    ((keyLaw [1, 2] [(3 : Int), 4] 1).map fun ω => [ω 1 1 0, ω 1 2 0, ω 2 1 0, ω 2 2 0, ω 1 2 1, ω 5 1 0, ω 1 5 0]).E G =
      (u.E fun a => u.E fun b => u.E fun c => u.E fun d => G [a, b, c, d, 0, 0, 0]) ∧
    ((alLaw [1, 2] [(3 : Int), 4] 1).map fun α => [α 1 0, α 2 0, α 1 1, α 5 0]).E G = u.E fun a => u.E fun b => G [a, b, 0, 0] := by
  simp [keyLaw, alLaw, prodF, iid, setAt]

/-- Values β are drawn for each prover, verifier, row and coordinate, or as one table for the records below a bound, and hold 0 elsewhere. A deal
pairs the coins with the values. -/
theorem value_laws (G) :
    let u : Dist Int := unif [3, 4]
    ((betaLaw Int [1] [7, 8] [(3 : Int), 4] 1).map fun β => [β 1 1 7 0, β 1 1 8 0, β 1 1 7 1, β 1 1 9 0, β 1 2 7 0, β 2 1 7 0]).E G =
      (u.E fun a => u.E fun b => G [a, b, 0, 0, 0, 0]) ∧
    ((beLaw (K := Int) [fun (g : Fin 2) (j : Nat) (_ : Fin 1) => (10 * g + j : Int)]).map fun β => [β 0 3 0, β 1 4 0, β 2 3 0]).atoms = [([3, 14, 0], 1)] ∧
    ((dealLaw (u.map fun x _ => x) (u.map fun y (_ _ : Unit) (_ : Unit) _ => y)).map fun d => [d.1 0, d.2 () () () 0]).E G =
      u.E fun a => u.E fun b => G [a, b] := by
  refine ⟨?_, by decide +kernel, ?_⟩ <;> simp [betaLaw, dealLaw, prodF, Lss.coins, setAt, put]

/-- The instance opens linear maps on records below the bound, and its default value is 0. -/
theorem cap :
    let B : BoxPar Nat Int Int := capBox Int (· == 9) (·.length = 2) 3
    B.adm [1, 2] (fun v => v 1 + 2 * v 2) ∧ ¬ B.adm [1, 3] (· 1) ∧ ¬ B.adm [1] (fun v => v 1 + 1) ∧ B.x0 = 0 :=
  ⟨⟨lin_sides.1, by decide⟩, fun h => absurd h.2 (by decide), fun h => lin_sides.2.2.1 h.1, rfl⟩

end Frm.Test.LayKeys

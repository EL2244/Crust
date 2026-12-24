import Graupel.Keygen.Quantum.Proof.Early.Fixing
import Graupel.Keygen.Program.Witness.Quantum
import MoulinUnaided.Witness.EngineWireTools
import Mathlib.Analysis.Real.Pi.Bounds
/-! # Witnesses and controls for the tosses and for rounds 0 to 22 -/
noncomputable section
namespace Graupel.Keygen.Quantum.Early.Witness
open Classical Function Finset Common MoulinUnaided.EngineWire MoulinUnaided.EngineWire.Tosses
open MoulinUnaided.EngineWire.Witness (Alone honestToss chooser)
open Program (rest setup)
open Program.Quantum.Witness (later one superposed mass_superposed)
open scoped ENNReal

/-! ## The ideal tosses, at each table of the private functions -/
/-- **An honest toss completes in the ideal form**, with the distribution of the toss. -/
def Completes : Prop := ∀ (P : Plan) s j k g, Alone P s j k → P.late s = {j} →
  fixed g (Prod.fst <$> (honestToss P s j k).serve Lifted.ideal (.init P)) = P.μ.map fun v => some (v, default)
/-- **Control.** With no honest holder the adversary knows the value before it commits. -/
def Foreseen : Prop := ∀ (P : Plan) s j k g, Alone P s j k → fixed g (Prod.fst <$> (chooser P s j k).serve Lifted.ideal (.init P)) = .pure True
/-- **A commitment has one value.** Two openings at points that are not written give one pad if they give one first part. -/
def OneValue : Prop := ∀ (P : Plan) g (z : Tosses.State P) s j r r', z.com (s, j, r) = none → z.com (s, j, r') = none → ∃ y y' : P.Fp × P.W,
  fixed g (Lifted.look z (.commit s j r)) = .pure y ∧ fixed g (Lifted.look z (.commit s j r')) = .pure y' ∧ (y.1 = y'.1 → y = y')
section
variable (M : Type) [AddCommGroup M] [Fintype M] [Inhabited M] (V : Type) [Inhabited V] (μ ν : PMF V)
/-- Two holders of a seeded toss. The adversary plays holder 0, holder 1 is late, and a view is the list itself. -/
@[reducible] def duo : Plan :=
  { S := Unit, Id := Fin 2, κ := Fin 2 → M × M, M := M, W := M, Rnd := M, Fp := M, V := V, U := V, enc := .refl _
    μ := μ, ν := ν, who _ := {0, 1}, late _ := {1}, seeded _ := True, list _ k i := k i, N := 2
    few _ := by decide, among _ := by decide }
/-- Commits to x after it has seen the late commitment, hears the opening, reads the toss, and reads G at the total. -/
def rusher (x : M × M → M) (r : M) : Prog (Tosses.Call (duo M V μ ν)) (Tosses.Call.Ans _) (Option (V × V) × V × V) :=
  .ask (.commit () 1) fun c => .ask (.G (.commit () 0 r)) fun y =>
    let k : Fin 2 → M × M := ![(y.1, y.2 + x c), c]
    .ask (.reveal () 1 k) fun r' => .ask (.read () k ![r, r']) fun v => .ask (.G (.commit () 1 r')) fun y' =>
      .ask (.G (.toss () (x c + (c.2 - y'.2)))) fun a => .ask (.G (.crs (x c + (c.2 - y'.2)))) fun b => .ret (v, a, b)
end
/-- **A holder that commits last gains nothing.** The value and the matrices are fresh, and G agrees with them at the total. -/
def Fair : Prop := ∀ (M : Type) [AddCommGroup M] [Fintype M] [Inhabited M] (V : Type) [Inhabited V] (μ ν : PMF V) x r g,
  fixed g (Prod.fst <$> (rusher M V μ ν x r).serve Lifted.ideal (.init _)) = μ.bind fun v => ν.map fun u => (some (v, u), v, u)
section
variable (M : Type) [AddCommGroup M] [Fintype M] [Inhabited M]
/-- One late holder, whose opening has one possible value. First parts, pads and pieces lie in M. -/
@[reducible] def bare : Plan :=
  { S := Unit, Id := Unit, κ := Unit, M := M, W := M, Rnd := Unit, Fp := M, V := Unit, U := Unit, enc := .refl _
    μ := .pure (), ν := .pure (), who _ := {()}, late _ := {()}, seeded _ := False, list _ _ _ := 0, N := 1
    few _ := le_rfl, among _ := Subset.refl _ }
/-- Calls G at the one possible opening, and compares the first part with the commitment. -/
def guesser : Prog (Tosses.Call (bare M)) (Tosses.Call.Ans (bare M)) Prop :=
  .ask (.commit () ()) fun c => .ask (.G (.commit () () ())) fun y => .ret (y.1 = c.1)
end
/-- **Control.** The bound needs its term for hiding. With an opening that is easy to guess, one classical call of G tells the two forms apart,
and for strings of 64 bytes the bound fails once this term is struck out. -/
def TermsNeeded : Prop := ∀ (M : Type) [AddCommGroup M] [Fintype M] [Inhabited M], Lifted.Flat (bare M) ∧
  Acts (· matches .G _) 0 0 1 (fun _ : Unit => guesser M) ∧ Lifted.realChance (guesser M) = 1 ∧
  Lifted.idealChance (guesser M) ≤ 1 / Fintype.card M ∧ (Fintype.card M = 2 ^ 512 → ¬ Near (Lifted.realChance (guesser M))
    (Lifted.idealChance (guesser M)) (Lifted.root (bare M) 0 0 1 1) (Lifted.extra (bare M) 0 0 1 1 - (Lifted.gains (bare M) 0 0 1 1).hideE 1 0 1))
/-- **Control.** From 2 ^ 169 classical calls, from 2 ^ 220 calls in 2 ^ 64 layers, or from 2 ^ 168 calls in 2 ^ 168 layers, the claims say
nothing: any two chances are near. -/
def Void : Prop := ∀ (G : Moulin.Engine.Setup) (Γ : Suite G) (q d h n : ℕ), 2 ^ 169 ≤ h ∨ 2 ^ 220 ≤ q ∧ 2 ^ 64 ≤ d ∨ 2 ^ 168 ≤ q ∧ 2 ^ 168 ≤ d →
  ∀ a b : ℝ, a ≤ 1 → Near a b (Lifted.root Γ.plan q d h n) (Lifted.extra Γ.plan q d h n)

theorem law_serve {P : Plan} {β : Type} (g) (p : Prog (Tosses.Call P) (Tosses.Call.Ans P) β) (z) :
    fixed g (Prod.fst <$> p.serve Lifted.ideal z) = (lawWith (fun x z => fixed g (Lifted.ideal x z)) p z).map Prod.fst := by
  rw [← fixed_serve]; exact fixed_bind' g _ _
theorem completes : Completes := fun P s j k g ⟨h1, h2, h3⟩ h4 => by
  rw [law_serve]
  refine ext_mean fun φ => ?_
  simp [honestToss, lawWith, Lifted.ideal, Lifted.opening, Lifted.piece, Lifted.look, Lifted.total, State.init, mean_map, mean_bind, h1, h2, h3, h4,
    mean_const, fixed, bind, Prog.bind, Functor.map, pure, sample]
theorem foreseen : Foreseen := fun P s j k g ⟨h1, h2, h3⟩ => by
  rw [law_serve]
  simp [chooser, lawWith, Lifted.ideal, Lifted.look, Lifted.total, Lifted.expand, State.init, h1, h2, h3, fixed, bind, Prog.bind, Functor.map, pure,
    call, PMF.pure_map]
theorem fair : Fair := fun M _ _ _ V _ μ ν x r g => by
  have sorted : ({0, 1} : Finset (Fin 2)).sort (· ≤ ·) = [0, 1] := by
    rw [Finset.sort_insert (fun a b : Fin 2 => a ≤ b) (by simp) (by simp), Finset.sort_singleton]
  rw [law_serve]
  refine ext_mean fun φ => ?_
  simp [rusher, lawWith, Lifted.ideal, Lifted.opening, Lifted.piece, Lifted.look, Lifted.total, State.init, mean_map, mean_bind, sorted,
    mean_const, fixed, bind, Prog.bind, Functor.map, pure, sample, call, List.mapM_cons]
theorem oneValue : OneValue := fun P g z s j r r' a b =>
  ⟨_, _, by rw [Lifted.look, a]; rfl, by rw [Lifted.look, b]; rfl, fun e => by dsimp only at e; rw [e]⟩
instance {M : Type} [AddCommGroup M] [Fintype M] [Inhabited M] : (x : Hash (bare M)) → Countable x.Ans
  | .commit .. | .toss .. | .crs _ => inferInstance
instance {M : Type} [AddCommGroup M] [Fintype M] [Inhabited M] : (x : Lifted.Cell (bare M)) → Countable x.Ans
  | .print .. | .pad .. | .toss .. | .crs _ => inferInstance
set_option exponentiation.threshold 600 in
theorem termsNeeded : TermsNeeded := fun M _ _ _ => by
  have real : Lifted.realChance (guesser M) = 1 := by
    refine le_antisymm (Env.pr_le_one ..) ?_
    have := averaged _ _ _ _ Lifted.law (pure True) (Prod.fst <$> (guesser M).serve Lifted.real (.init _)) ind ind fun g => by
      change mean _ ind ≤ mean _ ind
      simp [guesser, Prog.serve, Lifted.real, Lifted.vow, State.init, fixed, bind, Prog.bind, Functor.map, pure, call, sample, ind]
    rw [Lifted.realChance, Env.Pr, Env.law_random, ← mean_ind_true]
    exact (ENNReal.toReal_mono (mean_ne_top _ ind_le_one) this).trans' (by change 1 ≤ (mean (PMF.pure True) ind).toReal; simp [ind])
  have ideal : Lifted.idealChance (guesser M) ≤ 1 / Fintype.card M := by
    have := averaged _ _ _ _ Lifted.Cell.law (Prod.fst <$> (guesser M).serve Lifted.ideal (.init _)) (pure ()) ind
      (fun _ => (Fintype.card M : ℝ≥0∞)⁻¹) fun g => by
      change mean _ ind ≤ mean (PMF.pure ()) _
      simp [guesser, Prog.serve, Lifted.ideal, Lifted.look, State.init, fixed, Prog.bind, Functor.map, pure, sample, mean_bind]
      rw [mean_unif_prod]
      simp only [mean_const]
      rw [show (fun a : M => ind (g (.print () () ()) = a)) = fun a => ind (a = g (.print () () ())) by simp only [eq_comm]]
      simp [mean, ind, unif]
    rw [Lifted.idealChance, Env.Pr, Env.law_random, ← mean_ind_true]
    exact (ENNReal.toReal_mono (by change mean (PMF.pure ()) _ ≠ ⊤; simp) this).trans (by change (mean (PMF.pure ()) _).toReal ≤ _; simp)
  refine ⟨⟨Unit, inferInstance, inferInstance, id, id, ?_, ?_⟩, ⟨⟨one, superposed, fun _ => .ask (.commit () ()) fun c =>
    .ask (.G (.commit () () ())) fun y => .ret (y.1 = c.1)⟩, ⟨mass_superposed, fun _ => ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩,
    fun _ => .refl _⟩, real, ideal, fun card near => ?_⟩
  iterate 2 exact PMF.ext fun _ => by simp [PMF.pure_apply, unif]
  have root {x y : ℝ} (y0 : 0 ≤ y) (h : x ≤ y ^ 2) : √x ≤ y := Real.sqrt_le_iff.2 ⟨y0, h⟩
  have a : √(3 * 7 / 2 ^ 512 : ℝ) ≤ 1 / 2 ^ 10 := root (by norm_num) (by norm_num)
  have b : √(7 / 2 ^ 512 : ℝ) ≤ 1 / 2 ^ 10 := root (by norm_num) (by norm_num)
  have c : (2 * √98 + 3 : ℝ) ^ 2 ≤ (2 * 10 + 3) ^ 2 := by have : √(98 : ℝ) ≤ 10 := root (by norm_num) (by norm_num); gcongr
  have r : Lifted.root (bare M) 0 0 1 1 ≤ 1 / 4 := by
    have p := Real.pi_le_four
    have : 2 * Real.pi * √(3 * 7 / 2 ^ 512) * 7 ≤ 2 * 4 * (1 / 2 ^ 10) * 7 := by gcongr
    simp only [Lifted.root, Lifted.gains, Gains.quantum, smallRange, card]
    norm_num at this b ⊢
    linarith
  have e : Lifted.extra (bare M) 0 0 1 1 - (Lifted.gains (bare M) 0 0 1 1).hideE 1 0 1 ≤ 1 / 32 := by
    simp only [Lifted.extra, Lifted.gains, Gains.quantum, card]
    norm_num at c ⊢
    linarith
  rw [card] at ideal
  have s : √(Lifted.idealChance (guesser M) + _) ≤ 1 / 4 := root (by norm_num) ((add_le_add ideal e).trans (by norm_num))
  rw [Common.Near, real, Real.sqrt_one] at near
  linarith
set_option exponentiation.threshold 600 in
theorem void : Void := fun G Γ q d h n u a b ha => by
  have one (k : ℕ) (l : h ≤ k) : 1 ≤ smallRange q d k (2 ^ 512) := by
    have p := Real.pi_gt_three.le
    have big {x y : ℝ} (x0 : 0 ≤ x) (y0 : 0 ≤ y) (e : 1 ≤ 2 * 3 * x * y) (hx : x ^ 2 ≤ 3 * (2 * q + k) / ((2 ^ 512 : ℕ) : ℝ))
        (hy : y ≤ 2 * √(d * q) + k) : 1 ≤ smallRange q d k (2 ^ 512) :=
      e.trans (by have := Real.le_sqrt_of_sq_le hx; unfold smallRange; gcongr)
    rcases u with u | ⟨u, v⟩ | ⟨u, v⟩
    · have c : (2 ^ 169 : ℝ) ≤ k := by exact_mod_cast u.trans l
      refine big (x := 1 / 2 ^ 171) (y := 2 ^ 169) (by positivity) (by positivity) (by norm_num) ?_ (le_add_of_nonneg_of_le (by positivity) c)
      exact le_trans (by norm_num : _ ≤ (3 * (2 * 0 + 2 ^ 169) / 2 ^ 512 : ℝ)) (by rw [Nat.cast_pow, Nat.cast_ofNat]; gcongr; positivity)
    · have c : (2 ^ 220 : ℝ) ≤ q := by exact_mod_cast u
      have e : (2 ^ 64 : ℝ) ≤ d := by exact_mod_cast v
      have s : (2 ^ 142 : ℝ) ≤ √(d * q) := Real.le_sqrt_of_sq_le (le_trans (by norm_num : _ ≤ (2 ^ 64 * 2 ^ 220 : ℝ)) (by gcongr))
      refine big (x := 1 / 2 ^ 145) (y := 2 * 2 ^ 142) (by positivity) (by positivity) (by norm_num) ?_
        (le_add_of_le_of_nonneg (by gcongr) (by positivity))
      exact le_trans (by norm_num : _ ≤ (3 * (2 * 2 ^ 220 + 0) / 2 ^ 512 : ℝ)) (by rw [Nat.cast_pow, Nat.cast_ofNat]; gcongr; positivity)
    · have c : (2 ^ 168 : ℝ) ≤ q := by exact_mod_cast u
      have e : (2 ^ 168 : ℝ) ≤ d := by exact_mod_cast v
      have s : (2 ^ 168 : ℝ) ≤ √(d * q) := Real.le_sqrt_of_sq_le (le_trans (by norm_num : _ ≤ (2 ^ 168 * 2 ^ 168 : ℝ)) (by gcongr))
      refine big (x := 1 / 2 ^ 171) (y := 2 * 2 ^ 168) (by positivity) (by positivity) (by norm_num) ?_
        (le_add_of_le_of_nonneg (by gcongr) (by positivity))
      exact le_trans (by norm_num : _ ≤ (3 * (2 * 2 ^ 168 + 0) / 2 ^ 512 : ℝ)) (by rw [Nat.cast_pow, Nat.cast_ofNat]; gcongr; positivity)
  refine (Real.sqrt_le_one.2 ha).trans (le_add_of_nonneg_of_le (Real.sqrt_nonneg _) ?_)
  simp only [Lifted.root, Lifted.gains, Gains.quantum, card_piece]
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_of_le (by positivity) (one _ (Nat.le_add_right ..))) (Real.sqrt_nonneg _)

/-! ## An adversary on real messages -/
variable {T N R : ℕ} {C : Finset Party} {Γ : Suite (setup T N C R)}
abbrev Cutter (Γ : Suite (setup T N C R)) := _root_.Quantum.Attacker (Unit × Moulin.Engine.Crs (setup T N C R)) _
  (Two (Asking (rest (later false) T N C R).face Γ) fun _ : Links.Cut.Sides (setup T N C R) => Unit) (ZMod 2)
/-- One call of G on two seeds in superposition, one cut, one message and a fixed output. -/
def peek : Cutter Γ := ⟨one, superposed, fun _ =>
  .layer {0} (fun z => .ask (.inl (.inl (.G (.crs (if z then 1 else 0))))) fun u => .ret (if u = 0 then 0 else 1))
    (.ask (.inr ⊥) fun _ => .ask (.inl (.inl (.begin 0 fun _ => .inl 0))) fun _ => .ret 0)⟩
/-- One message in a layer. -/
def sends : Cutter Γ := ⟨one, superposed, fun _ => .layer {0} (fun _ => .ask (.inl (.inl (.begin 0 fun _ => .inl 0))) fun _ => .ret 0) (.ret 0)⟩
/-- **The premises can be met with one call of G in superposition**, under any PRF and hash. The adversary is not shown to win. As a
control, a message in superposition keeps no caps. -/
def Met : Prop := Program.Quantum.Answers (later false) Option.isSome ∧ ∀ T N C R (Γ : Suite (setup T N C R)),
  let o := onBelow (mark (H := later false) (Γ := Γ) Option.isSome)
  (Acts o 1 1 0 (peek (Γ := Γ)).shadow ∧ (∀ x, Law.Calls (onBelow messages) ((peek (Γ := Γ)).shadow x) 1) ∧
    ∀ d h, ¬ (peek (Γ := Γ)).Caps o 1 0 d h) ∧ ∀ q d h, ¬ (sends (Γ := Γ)).Caps o 1 q d h
theorem met : Met := ⟨Program.Quantum.Witness.suits.1, fun _ _ _ _ _ =>
  ⟨⟨⟨peek, ⟨mass_superposed, fun _ => ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, le_rfl, le_rfl, le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩,
      fun _ => .refl _⟩,
    fun _ => Hop.calls_le (n := 0) (m := 1) (Law.calls_map.2 (Law.calls_mono (Hop.calls_each (n := 0) fun _ => by
      exact ⟨le_rfl, fun _ => trivial⟩) (Nat.mul_zero _).le)) (fun _ => ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩) le_rfl,
    fun _ _ u => Nat.not_succ_le_zero 0 (u.2 ((), ⟨0, 0, 0, 0, 0, 0, 0⟩)).2.1⟩,
  fun _ _ _ u => Bool.false_ne_true ((u.2 ((), ⟨0, 0, 0, 0, 0, 0, 0⟩)).1 true).1⟩⟩
end Graupel.Keygen.Quantum.Early.Witness

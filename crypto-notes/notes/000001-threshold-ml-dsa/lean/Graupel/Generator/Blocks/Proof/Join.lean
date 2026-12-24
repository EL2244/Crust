import Graupel.Generator.Blocks.Proof.Layout
import Graupel.Generator.Main
import Common.Tools.Calls
/-! A block made from 2,048 samples has the distribution of the game on blocks, in the real and in the ideal game. -/
noncomputable section
namespace Graupel.Generator.Blocks
open Common Classical Function Matrix
variable {Q Q' α β : Type} {A : Q → Type} {A' : Q' → Type}

/-- The game draws the seed, and then each call gets a fresh draw. -/
theorem chance_game (real : Bool) (D : Teller) : (game real).chance (fun _ => D) =
    (((unif GeneratorSeed).bind fun K => fresh (fun _ => answer real K) D) true).toReal := by
  have run (K : GeneratorSeed) (T) : Common.fixed (fun _ => ()) (Prod.fst <$>
      (D.serve (game real).host K >>= fun r => (game real).last r.1 r.2).serve (keeps (game real).ν) T) =
      fresh (fun _ => answer real K) D := by
    induction D with
    | ret b => rfl
    | draw p k ih => exact congrArg p.bind (funext ih)
    | ask x k ih => exact congrArg (answer real K).bind (funext ih)
  exact congrArg (fun p : PMF Bool => (p true).toReal) (congrArg (unif GeneratorSeed).bind (funext fun K => run K _))

theorem fresh_each (g : (x : Q) → PMF (A x)) {n : ℕ} (f : Fin n → Prog Q A α) :
    fresh g (each n f) = each n fun i => fresh g (f i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    refine (fresh_bind ..).trans (congrArg (PMF.bind _) (funext fun a => (fresh_bind ..).trans ?_))
    rw [ih]; rfl
theorem each_pmf_map {n : ℕ} (p : Fin n → PMF α) (g : Fin n → α → β) :
    each n (fun i => (p i).map (g i)) = (each n p).map fun v i => g i (v i) := by
  induction n with
  | zero => exact (congrArg PMF.pure (Subsingleton.elim _ _)).trans (PMF.pure_map _ _).symm
  | succ n ih =>
    show ((p 0).map (g 0)).bind _ = PMF.map _ ((p 0).bind _)
    rw [PMF.bind_map, PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun a => ?_)
    show (each n fun i => (p i.succ).map (g i.succ)).bind _ = PMF.map _ (PMF.bind _ _)
    rw [ih, PMF.bind_map, PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun v => ?_)
    refine Eq.trans (congrArg PMF.pure ?_) (PMF.pure_map _ _).symm
    funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp

/-- If each answer is a function of a fresh uniform value, a block is a function of 2,048 uniform values. -/
theorem fresh_block {X : Type} [Fintype X] [Nonempty X] (f : Query 769 16 60 2 ℤ → X → Answer 769 767 60 ℤ) :
    fresh (fun x => (unif X).map (f x)) block = (unif (Fin 8 → Fin 256 → X)).map fun w =>
      (streamsOf fun i a => (f (⟨a / 128, by omega⟩, fun _ => arcs i) (w i a)).1,
        layout fun i a => (f (⟨a / 128, by omega⟩, fun _ => arcs i) (w i a)).2) := by
  have one (x : Query 769 16 60 2 ℤ) : fresh (A := fun _ => Answer 769 767 60 ℤ) (fun x => (unif X).map (f x)) (call x) =
      (unif X).map (f x) := PMF.bind_pure _
  refine (fresh_bind ..).trans ?_
  simp only [fresh_each, one, each_pmf_map, ← unif_pi, PMF.bind_map]
  rfl

theorem real_block (k : Secrets 769 767 60 2) :
    fresh (fun x : Query 769 16 60 2 ℤ => (unif (Fin (767 + 1) → ZMod 769)).map fun a =>
      ((a, fun r => (x.2 r).at (a ⬝ᵥ k r x.1)) : Answer 769 767 60 ℤ)) block = answer true (seedOfSecrets k) := by
  rw [fresh_block, answer, ← unif_streams, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun v => Eq.trans (congrArg PMF.pure ?_) (PMF.pure_map _ _).symm)
  refine Prod.ext rfl ((layout_at fun i a r => v i a ⬝ᵥ k r ⟨a / 128, by omega⟩).trans ?_)
  funext j t π
  simp only [generate, residues, residue_eq, layout]

theorem ideal_block :
    fresh (fun x : Query 769 16 60 2 ℤ => (unif ((Fin (767 + 1) → ZMod 769) × (Fin 60 → ZMod 769))).map fun d =>
      ((d.1, fun r => (x.2 r).at (d.2 r)) : Answer 769 767 60 ℤ)) block = answer false 0 := by
  let e : (Fin 8 → Fin 256 → Fin 768 → ZMod 769) × (Fin 8 → Fin 256 → Fin 60 → ZMod 769) ≃
      (Fin 8 → Fin 256 → (Fin (767 + 1) → ZMod 769) × (Fin 60 → ZMod 769)) :=
    ⟨fun d i a => (d.1 i a, d.2 i a), fun w => (fun i a => (w i a).1, fun i a => (w i a).2), fun _ => rfl, fun _ => rfl⟩
  rw [fresh_block, answer, ← unif_streams, ← unif_residues, PMF.bind_map, PMF.map, ← unif_bind_equiv e, unif_prod]
  refine congrArg (PMF.bind _) (funext fun v => ?_)
  show _ = PMF.map _ (PMF.map _ (PMF.map _ _))
  rw [PMF.map_comp, PMF.map_comp]
  exact congrArg (PMF.bind _) (funext fun u => congrArg PMF.pure (Prod.ext rfl (layout_at u)))

theorem verdict (p : PMF Bool) : (p.bind fun b => PMF.pure (b = true)) True = p true := by
  rw [PMF.bind_apply, tsum_fintype]
  simp [PMF.pure_apply]

theorem fresh_toSamples (g : (x : Query 769 16 60 2 ℤ) → PMF (Answer 769 767 60 ℤ)) (D : Teller) :
    fresh g (toSamples D) = (fresh (fun _ => fresh g block) D).bind fun b => PMF.pure (b = true) := by
  rw [toSamples, fresh_bind, fresh_via]; rfl

theorem advantage_eq (D : Teller) : advantage D = |generator (toSamples D)| := by
  rw [advantage, generator, samples_Pr, samples_Pr, chance_game, chance_game]
  congr 3
  · rw [← unif_seed, PMF.bind_map, ← verdict, PMF.bind_bind]
    refine congrFun (congrArg _ (congrArg (PMF.bind _) (funext fun k => ?_))) True
    rw [fresh_toSamples, Function.comp_apply, ← real_block k]
    exact congrArg (fun g => (fresh (fun _ => fresh g block) D).bind _) (funext fun x => rfl)
  · have same (K : GeneratorSeed) : answer false K = answer false 0 := by
      simp only [answer, Bool.false_eq_true, if_false]
    simp only [same, PMF.bind_const]
    rw [← verdict, fresh_toSamples, ← ideal_block]
    refine congrFun (congrArg _ (congrArg (fun g => (fresh (fun _ => fresh g block) D).bind _) (funext fun x => ?_))) True
    exact unif_prod _

theorem advantage_le (D : Teller) : advantage D ≤ ∑ h, |lweRamp 769 767 16 (toLwe h D)| + 120 / 769 ^ 768 := by
  have near := (from_lwe 769 767 16 60 2 ℤ (toSamples D)).1
  have sum := Finset.abs_sum_le_sum_abs (fun h => lweRamp 769 767 16 (toLwe h D)) Finset.univ
  have tri := abs_sub_abs_le_abs_sub (generator (toSamples D)) (∑ h, lweRamp 769 767 16 (toLwe h D))
  have count : ((60 : ℕ) : ℝ) * (2 : ℕ) / ((769 : ℕ) : ℝ) ^ (767 + 1) = 120 / 769 ^ 768 := by
    congr 1; norm_num
  rw [count] at near
  rw [advantage_eq]
  generalize (120 : ℝ) / 769 ^ 768 = ε at near ⊢
  exact (sub_le_iff_le_add'.1 (tri.trans near)).trans (add_le_add_left sum _)

/-! ## Counts of calls -/
theorem law_mono {o : Q → Bool} {p : Prog Q A α} {a b : ℕ} (h : Law.Calls o p a) (le : a ≤ b) : Law.Calls o p b := by
  induction p generalizing a b with
  | ret x => trivial
  | draw q k ih => exact fun x hx => ih x (h x hx) le
  | ask x k ih => exact ⟨h.1.trans le, fun r => ih r (h.2 r) (Nat.sub_le_sub_right le _)⟩
theorem law_bind {o : Q → Bool} {p : Prog Q A α} {f : α → Prog Q A β} {a b : ℕ} (hp : Law.Calls o p a)
    (hf : ∀ x, Law.Calls o (f x) b) : Law.Calls o (p.bind f) (a + b) := by
  induction p generalizing a with
  | ret x => exact law_mono (hf x) (Nat.le_add_left _ _)
  | draw q k ih => exact fun x hx => ih x (hp x hx)
  | ask x k ih =>
    refine ⟨hp.1.trans (Nat.le_add_right _ _), fun r => ?_⟩
    have := ih r (hp.2 r)
    rwa [show a + b - (o x).toNat = a - (o x).toNat + b by have := hp.1; omega]
theorem law_via {g : (x : Q) → Prog Q' A' (A x)} {c m : ℕ} (hg : ∀ x, Law.Calls (fun _ => true) (g x) c)
    {p : Prog Q A α} (hp : Law.Calls (fun _ => true) p m) : Law.Calls (fun _ => true) (p.via g) (c * m) := by
  induction p generalizing m with
  | ret x => trivial
  | draw q k ih => exact fun x hx => ih x (hp x hx)
  | ask x k ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ m from hp.1)
    rw [mul_add, mul_one]
    exact law_bind (hg x) fun r => ih r (by simpa using hp.2 r)

theorem block_calls : block.Calls (fun _ => true) 2048 :=
  Prog.Calls.bind_le (Prog.Calls.each fun _ => Prog.Calls.each fun _ => Prog.Calls.call_one _)
    (fun _ => Prog.Calls.pure _ 0) (by norm_num)
theorem toSamples_calls {D : Teller} {m : ℕ} (h : Law.Calls (fun _ => true) D m) :
    Law.Calls (fun _ => true) (toSamples D) (2048 * m) :=
  law_bind (b := 0) (law_via (fun _ => block_calls.law) h) fun _ => trivial
theorem toLwe_calls {D : Teller} {m : ℕ} (hD : Law.Calls (fun _ => true) D m) (h : Fin 60) :
    Law.Calls (fun _ => true) (toLwe h D) (2048 * m) := fun _ _ _ _ => by
  refine law_mono (law_via (c := 1) (fun _ => ?_) (toSamples_calls hD)) (one_mul _).le
  exact ⟨le_rfl, fun _ _ _ _ _ => trivial⟩
end Graupel.Generator.Blocks

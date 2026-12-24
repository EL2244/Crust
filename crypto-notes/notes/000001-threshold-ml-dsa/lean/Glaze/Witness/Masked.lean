import Glaze.Proof.Masked

/-! # Lemma V (a) of proofs/glaze-variants.md: the game can be played, and single use is needed

Two honest signers answer under one label. The first answer is uniform, and the two answers sum to the two values. If a
party may answer twice under one label, two answers show the difference of its values, and the simulator fails. -/
noncomputable section
namespace Glaze.Witness
open Finset Common Classical Glaze

variable {Γ : Type} [AddCommGroup Γ] [Fintype Γ]

/-- One label, with two honest signers. -/
def twoSigners : Unit → Finset (Fin 2) := fun _ => univ

/-- Asks party `i` for `v` and then party `j` for `w`, and returns both answers. -/
def askTwo (i j : Fin 2) (v w : Γ) : Prog (Request 2 Unit Γ) (fun _ => Option Γ) (Option Γ × Option Γ) :=
  .ask ⟨i, (), v⟩ fun a => .ask ⟨j, (), w⟩ fun a' => .ret (a, a')

omit [Fintype Γ] in
lemma first_allowed (v : Γ) : (⟨0, (), v⟩ : Request 2 Unit Γ).Allowed twoSigners fun _ _ => none := ⟨mem_univ _, rfl⟩

omit [Fintype Γ] in
lemma first_not_last (v : Γ) (b : Book 2 Unit Γ) (hb : b () 1 = none) :
    ¬ (⟨0, (), v⟩ : Request 2 Unit Γ).Last twoSigners b := fun h => h 1 (mem_univ _) (show (1 : Fin 2) ≠ 0 by decide) hb

omit [AddCommGroup Γ] [Fintype Γ] in
lemma noted_other (v a : Γ) (b : Book 2 Unit Γ) : (⟨0, (), v⟩ : Request 2 Unit Γ).noted b a () 1 = b () 1 :=
  if_neg fun h => absurd h.2 (show (1 : Fin 2) ≠ 0 by decide)

omit [Fintype Γ] in
lemma second_allowed (v a w : Γ) : (⟨1, (), w⟩ : Request 2 Unit Γ).Allowed twoSigners
    ((⟨0, (), v⟩ : Request 2 Unit Γ).noted (fun _ _ => none) a) := ⟨mem_univ _, noted_other v a _⟩

omit [Fintype Γ] in
lemma second_last (v a w : Γ) : (⟨1, (), w⟩ : Request 2 Unit Γ).Last twoSigners
    ((⟨0, (), v⟩ : Request 2 Unit Γ).noted (fun _ _ => none) a) := by
  intro j _ hj
  obtain rfl : j = 0 := (by decide : ∀ j : Fin 2, j ≠ 1 → j = 0) j hj
  exact fun h => by simpa using (Proof.noted_self (fun _ _ => none) (⟨0, (), v⟩ : Request 2 Unit Γ) a).symm.trans h

omit [Fintype Γ] in
lemma second_closing (v a w : Γ) : (⟨1, (), w⟩ : Request 2 Unit Γ).closing twoSigners
    ((⟨0, (), v⟩ : Request 2 Unit Γ).noted (fun _ _ => none) a) = v + w - a := by
  have e : (twoSigners ()).erase 1 = {0} := by decide
  have h := Proof.noted_self (fun _ _ => none) (⟨0, (), v⟩ : Request 2 Unit Γ) a
  simp only at h
  simp only [Request.closing, e, sum_singleton, h, Option.elim_some]
  abel

/-- **The game can be played.** In the protocol the first of two answers is uniform, and the second completes the sum of
the answers to the sum of the two values. -/
theorem masks_played (v w : Γ) : (masked twoSigners).law (askTwo 0 1 v w) =
    (Common.unif Γ).map fun a => (some a, some (v + w - a)) := by
  rw [Proof.masked 2 Unit Γ _ twoSigners]
  refine (PMF.pure_bind _ _).trans ?_
  simp only [askTwo, lawWith, simulated, if_pos (first_allowed v), if_neg (first_not_last v (fun _ _ => none) rfl),
    PMF.bind_map, Function.comp_def, if_pos (second_allowed v _ w), if_pos (second_last v _ w), second_closing,
    PMF.pure_map, PMF.pure_bind, PMF.map_bind]
  rfl

/-- The protocol with no rule of single use: each request of an honest signer of the label is answered. -/
def maskedTwice {N : ℕ} {L : Type} [Fintype L] (H : L → Finset (Fin N)) : Env (Request N L Γ) fun _ => Option Γ where
  σ := Masks N L Γ
  start := Common.unif (Masks N L Γ)
  answer x m := .pure (if x.party ∈ H x.label then some (x.value + padOf H m x.label x.party) else none, m)

/-- The simulator with no rule of single use. -/
def simulatedTwice {N : ℕ} {L : Type} (H : L → Finset (Fin N)) : Env (Request N L Γ) fun _ => Option Γ where
  σ := Book N L Γ
  start := .pure fun _ _ => none
  answer x b :=
    if x.party ∈ H x.label then
      (if x.Last H b then .pure (x.closing H b) else Common.unif Γ).map fun a => (some a, x.noted b a)
    else .pure (none, b)

/-- The difference of two answers. -/
def difference (p : Option Γ × Option Γ) : Γ := p.1.getD 0 - p.2.getD 0

/-- With no rule of single use, two answers of one party show the difference of its values. -/
theorem twice_shows (v w : Γ) : ((maskedTwice twoSigners).law (askTwo 0 0 v w)).map difference = .pure (v - w) := by
  rw [Env.law, PMF.map_bind]
  simp only [askTwo, lawWith, maskedTwice, twoSigners, mem_univ, if_true, PMF.pure_bind, PMF.pure_map, difference,
    Option.getD_some, add_sub_add_right_eq_sub, PMF.bind_const]

/-- The simulator's two answers read neither value. -/
lemma twice_simulated (v w : Γ) : (simulatedTwice twoSigners).law (askTwo 0 0 v w) =
    (Common.unif Γ).bind fun a => (Common.unif Γ).map fun a' => (some a, some a') := by
  have h0 : (0 : Fin 2) ∈ twoSigners () := mem_univ _
  refine (PMF.pure_bind _ _).trans ?_
  simp only [askTwo, lawWith, simulatedTwice, if_pos h0, if_neg (first_not_last v (fun _ _ => none) rfl),
    if_neg (first_not_last w _ (noted_other v _ fun _ _ => none)), PMF.bind_map, Function.comp_def, PMF.pure_map,
    PMF.map_bind]
  rfl

/-- **Control.** With no rule of single use the protocol and the simulator differ, in every group of two or more
elements. -/
theorem single_use_needed [Nontrivial Γ] :
    ¬ ∀ A : Prog (Request 2 Unit Γ) (fun _ => Option Γ) (Option Γ × Option Γ),
      (maskedTwice twoSigners).law A = (simulatedTwice twoSigners).law A := by
  intro h
  obtain ⟨v, hv⟩ := exists_ne (0 : Γ)
  have e : (PMF.pure (v - 0) : PMF Γ) = .pure (0 - 0) := by
    rw [← twice_shows, ← twice_shows, h, h, twice_simulated, twice_simulated]
  have := congrArg PMF.support e
  simp only [PMF.support_pure, sub_zero, Set.singleton_eq_singleton_iff] at this
  exact hv this

end Glaze.Witness

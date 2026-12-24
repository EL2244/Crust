import Common.Tools.Mean
import Graupel.Flat.Witness.Means
import Graupel.Flat.Witness.PaddedSpec
import Graupel.Flat.Witness.Run.Game
/-! # Flat Graupel: steps with pads from a table, and the sum of pads on different contexts -/
noncomputable section
namespace Graupel.Flat.Witness
open Classical Finset Function Common Common.Threshold
open Graupel.Control (Sure)
open Graupel.Turns.Crew (Only)
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {α : Type} {m : Masked} {u : PadTable m} {g : (z : Oracle) → z.Ans}

theorem sure_padding {keys} {p : Code E α} {P} (h : Sure (answers (withPads F m u) g keys) p P) :
    Sure (answers F g keys) (p.via (padding m u)) P := h.via (by
  rintro (_ | _ | ⟨j, ⟨i, k, m', c⟩ | _⟩) <;> try exact rfl
  by_cases e : m = m'
  · subst e
    rw [padding, dif_pos rfl]
    exact (dif_pos rfl).symm
  · rw [padding, dif_neg e]
    exact Control.sure_call.2 (by simp only [answers, withPads, dif_neg e]))
/-- The round in which a party reads its pad on m. -/
def _root_.Graupel.Flat.Masked.stage : Masked → ℕ | .w => 0 | .key => 1 | .value => 2 | .lock | .response => 3
/-- Outside the round of m the step does not read the table. -/
theorem padded_same (late : m ≠ .w) (s : State E) (r : ℕ) {x : Input} (h : stage x ≠ m.stage) : paddedStep m u s r x = ownStep s r x := by
  have only : Only (fun y => padding m u y = call y) (step { Acts.own s.secrets with fits := (Acts.own (E := E) s.secrets).fits } s r x) := by
    refine only_own _ (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)
      (fun m' a b c => ⟨fun _ _ _ _ => dif_neg ?_, fun _ _ _ => rfl⟩) s r
    rintro rfl
    cases m
    exacts [late rfl, h (a rfl), h (b rfl), h (c (.inl rfl)), h (c (.inr rfl))]
  exact (only.via_eq fun _ e => e).trans (via_self _)
theorem chancePadded_eq {C} (win : Goal (scheme F T N) α) (A) : chancePadded F T N m win C A =
    (Env.random Oracle.dist).Pr (sample (unif (PadTable m)) >>= fun u => gameWith (paddedStep m u) win C A) := rfl

/-! ## The sum of the pads -/
/-- A function that moves by each δ under some shift of its uniform input is uniform. -/
theorem unif_of_shift {U G : Type} [Fintype U] [AddCommGroup U] [Fintype G] [AddGroup G] {f : U → G} (s : G → U)
    (h : ∀ u δ, f (s δ + u) = f u + δ) : (unif U).map f = unif G := by
  have one (δ) : (unif U).map f = (unif U).map (f · + δ) := by
    conv_lhs => rw [← unif_map_add (s δ), PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun u => h u δ)
  refine (PMF.bind_const (unif G) _).symm.trans ((congrArg _ (funext one)).trans ((PMF.bind_comm ..).trans ?_))
  exact (congrArg _ (funext fun u => unif_map_add (f u))).trans (PMF.bind_const ..)
theorem pad_table (p : Secrets) (S x) : padValue (withPads F m u) p S m x = ∑ j ∈ S.erase p.id,
    let v := u ((min p.id j, max p.id j), x.view, x.attempt, x.ciphertexts); if p.id < j then v else -v := by
  refine ((sum_subset (subset_univ _) fun j _ n => ?_).symm.trans (sum_congr rfl fun j n => ?_))
  · simp only [if_neg n, neg_zero, ite_self]
  · simp only [if_pos n, withPads, dif_pos]
/-- If two signers read their pads in different contexts, the sum of all pads is uniform. -/
theorem pads_uniform {S : Finset Party} {p : Party → Secrets} (id : ∀ k ∈ S, (p k).id = k) (x : Party → Context) {i j}
    (mi : i ∈ S) (mj : j ∈ S) (ne : x i ≠ x j) (c : m.Pad) :
    (unif (PadTable m)).map (fun u => c + ∑ k ∈ S, padValue (withPads F m u) (p k) S m (x k)) = unif m.Pad := by
  have ij : i ≠ j := fun e => ne (e ▸ rfl)
  let z : (Party × Party) × Digest × Attempt × Digest := ((min i j, max i j), (x i).view, (x i).attempt, (x i).ciphertexts)
  refine unif_of_shift (fun δ => Pi.single z (if i < j then δ else -δ)) fun u δ => ?_
  have miss k l (h : ¬ (k = i ∧ l = j)) (kl : l ≠ k) :
      ((min k l, max k l), (x k).view, (x k).attempt, (x k).ciphertexts) ≠ z := fun e => by
    obtain ⟨a, b⟩ := Prod.mk.inj e
    obtain ⟨lo, hi⟩ := Prod.mk.inj a
    have same : x k = x i := by
      obtain ⟨b, b'⟩ := Prod.mk.inj b
      obtain ⟨b', b''⟩ := Prod.mk.inj b'
      cases hk : x k; cases hi : x i; simp_all
    have : k = j := by
      simp only [Fin.ext_iff, Fin.coe_min, Fin.coe_max, ne_eq] at lo hi h ij kl ⊢
      omega
    exact ne (same.symm.trans (this ▸ rfl))
  have one k (mk : k ∈ S) : padValue (withPads F m (Pi.single z (if i < j then δ else -δ) + u)) (p k) S m (x k) =
      padValue (withPads F m u) (p k) S m (x k) + if k = i then δ else 0 := by
    rw [pad_table, pad_table, id k mk, show (if k = i then δ else 0) = ∑ l ∈ S.erase k, if k = i ∧ l = j then δ else 0 by
      split_ifs with e
      · simp [e, mj, ij.symm]
      · simp [e], ← sum_add_distrib]
    refine sum_congr rfl fun l ml => ?_
    dsimp only
    by_cases e : k = i ∧ l = j
    · obtain ⟨rfl, rfl⟩ := e
      rw [Pi.add_apply, Pi.single_eq_same, if_pos (And.intro rfl rfl)]
      split_ifs <;> abel
    · rw [Pi.add_apply, Pi.single_eq_of_ne (miss k l e (mem_erase.1 ml).1), if_neg e, zero_add, add_zero]
  rw [sum_congr rfl one, sum_add_distrib, sum_ite_eq' S i, if_pos mi, add_assoc]
end Graupel.Flat.Witness

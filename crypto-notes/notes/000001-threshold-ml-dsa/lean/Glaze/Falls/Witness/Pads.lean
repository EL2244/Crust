import Glaze.Falls.Proof.Pads

/-! # Plays on late pads, and a control

Two parties, one plain label and one mixed label are enough. -/

noncomputable section

namespace Glaze.Falls.Witness

open Finset Adaptive Pads
open scoped Classical

variable {Γ : Type} [AddCommGroup Γ]

/-- Under one map the pads of a mixed label cancel: the messages of all members add up to the values. -/
theorem pads_cancel {N : ℕ} {A B : Type} (S : A ⊕ B → Finset (Fin N)) (ℓ : B) (φ : (A → Γ) →+ Γ) (t : Tape N A B Γ)
    (v : Fin N → Γ) :
    (∀ i ∈ S (.inr ℓ), real S [.opens ℓ φ] (.pad (.send i (.inr ℓ) (v i))) t =
      .message (v i + mix S ℓ φ (fun k => ZeroSum.pad S t k i) + ZeroSum.pad S t (.inr ℓ) i)) ∧
    ∑ i ∈ S (.inr ℓ), (v i + mix S ℓ φ (fun k => ZeroSum.pad S t k i) + ZeroSum.pad S t (.inr ℓ) i) = ∑ i ∈ S (.inr ℓ), v i := by
  refine ⟨fun i hi => by simp [real, taken, opening, padActs, ZeroSum.real, ZeroSum.book, ZeroSum.Book.MaySend, hi], ?_⟩
  simp only [mix_pad]
  simp only [mix_sub, ZeroSum.pad, sum_add_distrib, sum_sub_distrib]
  rw [sum_comm (f := fun i j => mix S ℓ φ fun k => t k j i), sum_comm (f := fun i j => t (.inr ℓ) j i)]
  simp

/-- Both parties are in both sets. -/
def both : Unit ⊕ Unit → Finset (Fin 2) := fun _ => univ

/-- The map that reads the one plain pad. -/
def whole : (Unit → Γ) →+ Γ := Pi.evalAddMonoidHom (fun _ => Γ) ()

/-- Control: two maps give a pad away. Party 0 sends `v` under the plain label, which does not close. Both parties send zero under
the mixed label, party 0 on the zero map and party 1 on another. Then the three messages add up to `v`. -/
theorem two_maps (t : Tape 2 Unit Unit Γ) (v : Γ) :
    let pad := ZeroSum.pad both t
    (v + pad (.inl ()) 0) + (0 + mix both () 0 (fun k => pad k 0) + pad (.inr ()) 0) +
      (0 + mix both () whole (fun k => pad k 1) + pad (.inr ()) 1) = v := by
  simp [mix, whole, both, ZeroSum.pad, Fin.sum_univ_two]
  abel

/-- The same three sends under one map (newest first). -/
def sends (v : Γ) : List (Act 2 Unit Unit Γ) :=
  [.pad (.send 1 (.inr ()) 0), .pad (.send 0 (.inr ()) 0), .pad (.send 0 (.inl ()) v), .opens () whole]

/-- Under one map these sends hide `v`: each event on the outputs holds on as many edges for `v` as for `v'`. -/
theorem one_map [Fintype Γ] (v v' : Γ) (E : List (Out 2 Unit Unit Γ) → Prop) :
    Nat.card {t // E ((replay (real both) t (sends v)).map Prod.snd)} =
      Nat.card {t // E ((replay (real both) t (sends v')).map Prod.snd)} := by
  obtain ⟨φ, hφ⟩ := shift both (sends v) fun _ => ⟨0, mem_univ _, notMem_empty _⟩
  obtain ⟨φ', hφ'⟩ := shift both (sends v') fun _ => ⟨0, mem_univ _, notMem_empty _⟩
  have same : ∀ u, (replay (ideal both) u (sends v)).map Prod.snd = (replay (ideal both) u (sends v')).map Prod.snd := fun u => by
    simp [sends, replay, ideal, Pads.read, taken, opening, padActs, fallen, ZeroSum.ideal, ZeroSum.leaks, ZeroSum.leak, ZeroSum.book,
      ZeroSum.Book.step, ZeroSum.Book.MaySend, ZeroSum.Book.Closed, ZeroSum.Book.total, ZeroSum.simulator, both, Fin.forall_fin_two,
      Fin.sum_univ_two]
  refine Nat.card_congr ((φ.trans φ'.symm).subtypeEquiv fun t => ?_)
  rw [hφ, hφ', same]
  simp

/-- The label opens, party 0 sends `v` under it and falls (newest first). -/
def fallAfter (v : Γ) : List (Act 2 Unit Unit Γ) := [.pad (.corrupt 0), .pad (.send 0 (.inr ()) v), .opens () whole]

/-- Party 1 falls, the label opens and party 0 sends `v` under it (newest first). -/
def fallBefore (v : Γ) : List (Act 2 Unit Unit Γ) := [.pad (.send 0 (.inr ()) v), .opens () whole, .pad (.corrupt 1)]

/-- A message and shown edges fit the code of party 0: the message is `v` plus both pads. The edges are those of party `i`. -/
def Explains (v : Γ) (i : Fin 2) (outs : List (Out 2 Unit Unit Γ)) : Prop :=
  ∃ m e, .message m ∈ outs ∧ .masks e ∈ outs ∧
    m = v + ∑ k, if i = 0 then (e k 1).1 - (e k 1).2 else (e k 0).2 - (e k 0).1

/-- In the ideal system the edges that a fall shows fit the message, be the fall after the opening or before it. -/
theorem falls_explained (v : Γ) (u : Tape 2 Unit Unit Γ) :
    Explains v 0 ((replay (ideal both) u (fallAfter v)).map Prod.snd) ∧
      Explains v 1 ((replay (ideal both) u (fallBefore v)).map Prod.snd) := by
  obtain ⟨φ, hφ⟩ := shift both (fallAfter v) fun _ => ⟨1, mem_univ _, by simp [fallAfter, fallen]⟩
  obtain ⟨ψ, hψ⟩ := shift both (fallBefore v) fun _ => ⟨0, mem_univ _, by simp [fallBefore, fallen]⟩
  constructor
  · rw [← φ.apply_symm_apply u, ← hφ]
    simp [Explains, fallAfter, replay, real, taken, opening, padActs, ZeroSum.real, ZeroSum.book, ZeroSum.Book.step,
      ZeroSum.Book.MaySend, both, mix, whole, ZeroSum.pad, ZeroSum.masksOf, Fin.sum_univ_two, add_assoc]
    abel
  · rw [← ψ.apply_symm_apply u, ← hψ]
    simp [Explains, fallBefore, replay, real, taken, opening, padActs, ZeroSum.real, ZeroSum.book, ZeroSum.Book.step,
      ZeroSum.Book.MaySend, both, mix, whole, ZeroSum.pad, ZeroSum.masksOf, Fin.sum_univ_two, add_assoc]
    abel

/-- Control: the simulator of zero sums alone, not read in the new variables, misses on some coins in both plays. -/
theorem reading_needed [Nontrivial Γ] (v : Γ) :
    (∃ u, ¬ Explains v 0 ((replay (ZeroSum.ideal both 0) u (padActs (fallAfter v))).map Prod.snd)) ∧
      ∃ u, ¬ Explains v 1 ((replay (ZeroSum.ideal both 0) u (padActs (fallBefore v))).map Prod.snd) := by
  obtain ⟨x, hx⟩ := exists_ne (0 : Γ)
  obtain ⟨φ, hφ⟩ := ZeroSum.shift both 0 0 (padActs (fallAfter v))
    (fun _ => ⟨1, mem_univ _, by
      simp [fallAfter, padActs, taken, opening, ZeroSum.book, ZeroSum.Book.step, ZeroSum.Book.MaySend, both]⟩) (by simp) (by simp)
  obtain ⟨ψ, hψ⟩ := ZeroSum.shift both 0 0 (padActs (fallBefore v))
    (fun _ => ⟨0, mem_univ _, by
      simp [fallBefore, padActs, taken, opening, ZeroSum.book, ZeroSum.Book.step, ZeroSum.Book.MaySend, both]⟩) (by simp) (by simp)
  refine ⟨⟨φ fun k i _ => if k = .inl () ∧ i = 0 then x else 0, ?_⟩, ψ fun k i _ => if k = .inl () ∧ i = 0 then x else 0, ?_⟩
  · rw [← hφ]
    simp [Explains, fallAfter, replay, taken, opening, padActs, ZeroSum.real, ZeroSum.book, ZeroSum.Book.step,
      ZeroSum.Book.MaySend, both, ZeroSum.pad, ZeroSum.masksOf, hx]
  · rw [← hψ]
    simp [Explains, fallBefore, replay, taken, opening, padActs, ZeroSum.real, ZeroSum.book, ZeroSum.Book.step,
      ZeroSum.Book.MaySend, both, ZeroSum.pad, ZeroSum.masksOf, hx]

end Glaze.Falls.Witness

end

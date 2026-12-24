import Graupel.Adaptive.Quantum.Proof.Tools
/-! # The ideal signer at two states that differ in the strings shown -/
noncomputable section
namespace Graupel.Falls.Sums.Steady
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof
open Graupel.Falls.Signer (Last Strings Round)
variable {Z κ β σ : Type} {V : Z → Type}

/-- The signers and strings of each attempt, and the strings that were shown. -/
abbrev Sealed := Name → Option (Finset Party × (Party → Key))
abbrev Shown := Name → Finset Party
/-- The state with another record of shown strings. -/
def reshown (u : Shown) (s : Signer.State κ β σ) : Signer.State κ β σ := (s.1, s.2.1, { s.2.2 with shown := u })
/-- The string of j in the attempt τ, and 0 if there is none. -/
def stringOf (sl : Sealed) (j : Party) (τ : Name) : Key := (sl τ).elim 0 fun p => if j ∈ p.1 then p.2 j else 0
variable (code : κ → Signer.Code V (Sign.Top.Ans engine) β Batch Dig σ) (last : κ → Last caps V) (key : κ → PK)
theorem last_reshown (e : Last caps V) (stage) {x : Round} (hx : ∀ τ j, x ≠ .string τ j) (u) (n : Strings) :
    e.serve stage x { n with shown := u } = (fun r => (r.1, { r.2 with shown := u })) <$> e.serve stage x n ∧
    Leaves (fun r => r.2.shown = n.shown ∧ (r.2.sealed = n.sealed ∨ ∃ τ H sd, x = .seal τ H ∧
      n.sealed τ = none ∧ r.2.sealed = update n.sealed τ (some (H, sd)))) (e.serve stage x n) := by
  rcases x with ⟨τ, H⟩ | ⟨τ, j⟩ | ⟨τ, l', S, H⟩
  · simp only [Last.serve]
    split
    · by_cases c : H.Nonempty
      · simp only [if_pos c, _root_.map_bind, map_pure, true_and]
        exact leaves_bind (leaves_true _) fun sd _ => leaves_bind (leaves_true _) fun _ _ => ⟨rfl, .inr ⟨τ, H, sd, rfl, ‹_›, rfl⟩⟩
      · simp only [if_neg c]; exact ⟨rfl, rfl, .inl rfl⟩
    · exact ⟨rfl, rfl, .inl rfl⟩
  · exact absurd rfl (hx τ j)
  · simp only [Last.serve]
    split
    · rename_i H' _ _ _
      by_cases c : ¬ n.locked τ ∧ H ⊆ H'
      · rw [if_pos c, if_pos c, Functor.map_map]; exact ⟨rfl, leaves_map _ fun _ => ⟨rfl, .inl rfl⟩⟩
      · rw [if_neg c, if_neg c]; exact ⟨rfl, rfl, .inl rfl⟩
    · exact ⟨rfl, rfl, .inl rfl⟩
theorem hosting_reshown {x : Signer.Call Top Batch} (hx : ∀ τ j, x ≠ .round (.string τ j)) (u) (s : Signer.State κ β σ) :
    Signer.hosting caps code last key x (reshown u s) = (fun r => (r.1, reshown u r.2)) <$> Signer.hosting caps code last key x s := by
  rcases x with z | x | x | x
  any_goals simp only [Signer.hosting, Signer.serve, Functor.map_map]; rfl
  simp only [Signer.hosting, Signer.serve, reshown, (last_reshown _ _ (fun τ j q => hx τ j (q ▸ rfl)) u s.2.2).1, Functor.map_map]
theorem hosting_leaves {x : Signer.Call Top Batch} (hx : ∀ τ j, x ≠ .round (.string τ j)) (s : Signer.State κ β σ) :
    Leaves (fun r => r.2.2.2.shown = s.2.2.shown ∧ (r.2.2.2.sealed = s.2.2.sealed ∨ ∃ τ H sd, x = .round (.seal τ H) ∧
      s.2.2.sealed τ = none ∧ r.2.2.2.sealed = update s.2.2.sealed τ (some (H, sd)))) (Signer.hosting caps code last key x s) := by
  rcases x with z | x | x | x
  any_goals simp only [Signer.hosting, Signer.serve, Functor.map_map]; exact leaves_map _ fun _ => ⟨rfl, .inl rfl⟩
  simp only [Signer.hosting, Signer.serve, Functor.map_map]
  exact leaves_bind (last_reshown _ _ (fun τ j q => hx τ j (q ▸ rfl)) s.2.2.shown s.2.2).2 fun r h =>
    ⟨h.1, h.2.imp_right fun ⟨τ, H, sd, a, b⟩ => ⟨τ, H, sd, a ▸ rfl, b⟩⟩
/-- A string is shown if another signer's string can stay unshown. -/
theorem hosting_string (τ j) (s : Signer.State κ β σ) (D : Finset Party) (m : j ∈ D) (sub : ∀ τ, s.2.2.shown τ ⊆ D)
    (more : ∀ H sd, s.2.2.sealed τ = some (H, sd) → ∃ k ∈ H, k ∉ D) : ∃ (y : Option Key) (u : Shown), (∀ τ, u τ ⊆ D) ∧
      y.getD 0 = stringOf s.2.2.sealed j τ ∧ Signer.hosting caps code last key (.round (.string τ j)) s = pure (y, reshown u s) := by
  simp only [Signer.hosting, Signer.serve, Last.serve, stringOf]
  rcases e : s.2.2.sealed τ with _ | ⟨H, sd⟩
  · exact ⟨none, _, sub, rfl, rfl⟩
  by_cases c : j ∈ H
  · obtain ⟨k, a, b⟩ := more H sd e
    refine ⟨some (sd j), update s.2.2.shown τ (insert j (s.2.2.shown τ)), fun υ => ?_, (if_pos c).symm, ?_⟩
    · by_cases q : υ = τ
      · subst q; rw [update_self]; exact insert_subset m (sub _)
      · rw [update_of_ne q]; exact sub _
    · dsimp only
      rw [if_pos ⟨c, k, mem_erase.2 ⟨fun q => b (q ▸ m), a⟩, fun q => b (sub _ q)⟩]; rfl
  · refine ⟨none, _, sub, (if_neg c).symm, ?_⟩
    dsimp only
    rw [if_neg fun q => c q.1]; rfl

/-! ## Two runs -/
variable (g : (z : Z) → V z) (g₀ : (z : Place) → z.Ans)
/-- The signer at the table g, beside the coins g₀. -/
abbrev host := Up.beside g₀ fun x s => fixed g (Signer.hosting caps code last key x s)
abbrev judge := simJudge (host code last key g g₀) (host code last key g g₀)
/-- The two states differ in the shown strings alone. -/
def Tied (sl : Sealed) (u u' : Shown) (w : Signer.State κ β σ × Signer.State κ β σ) : Prop :=
  w.2 = reshown u' w.1 ∧ w.1.2.2.sealed = sl ∧ w.1.2.2.shown = u
variable {sl : Sealed} {u u' : Shown}
theorem below_both {x : Signer.Call Top Batch} (hx : ∀ τ j, x ≠ .round (.string τ j)) {w} (r : Tied sl u u' w) :
    (judge code last key g g₀).J w (below x) (below x) fun a b w' => a = b ∧ ∃ sl', Tied sl' u u' w' ∧
      (sl' = sl ∨ ∃ τ H sd, x = .round (.seal τ H) ∧ sl τ = none ∧ sl' = update sl τ (some (H, sd))) := by
  obtain ⟨s, s'⟩ := w
  obtain ⟨r, rfl, rfl⟩ := r
  obtain rfl : s' = reshown u' s := r
  intro F F' l
  rw [below, lawWith_call, lawWith_call]
  show avg (fixed g _) F ≤ avg (fixed g (Signer.hosting caps code last key x (reshown u' s))) F'
  rw [hosting_reshown code last key hx, fixed_map, avg_map]
  exact avg_le_avg fun a m => let e := Wide.Wait.fixed_leaves g (hosting_leaves code last key hx s) a m
    l _ _ ⟨rfl, _, ⟨rfl, rfl, e.1⟩, e.2⟩
theorem below_still {x : Signer.Call Top Batch} (hx : ∀ τ j, x ≠ .round (.string τ j)) (hx' : ∀ τ H, x ≠ .round (.seal τ H)) :
    (judge code last key g g₀).Still (fun _ => Tied sl u u') 0 (below x) (below x) := fun _ _ r =>
  Judge.mono _ (below_both code last key g g₀ hx r) fun _ _ _ ⟨e, _, t, c⟩ =>
    ⟨e, c.elim (· ▸ t) fun ⟨τ, H, _, q, _⟩ => absurd q (hx' τ H)⟩
theorem law_string {τ j} {s : Signer.State κ β σ} {y t} (e : Signer.hosting caps code last key (.round (.string τ j)) s = pure (y, t)) :
    lawWith (host code last key g g₀) (below (.round (.string τ j))) s = .pure (y, t) :=
  (lawWith_call ..).trans (congrArg (fixed g) e)
end Graupel.Falls.Sums.Steady

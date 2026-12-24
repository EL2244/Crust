import Glaze.Game.Quantum.At228.Quantum.Proof.Argument.BoardLink
/-! # Part G: the board answers as the ghost does -/
namespace Glaze.Game.At228.Argument
export Glaze.Game.Argument (Able)
end Glaze.Game.At228.Argument
namespace Glaze.Game.At228.Quantum.Argument
export Glaze.Game.Quantum.Argument (Ghost)
end Glaze.Game.At228.Quantum.Argument
namespace Glaze.Game.At228.Quantum.Argument.Board
export Glaze.Game.Quantum.Argument.Board (leaves_fmap leaves_then linked_both linked_lost linked_map linked_pure linked_same surely_of)
end Glaze.Game.At228.Quantum.Argument.Board
namespace Glaze.Game.At228.Quantum.Databases
export Glaze.Game.Quantum.Databases (Linked Surely)
end Glaze.Game.At228.Quantum.Databases
namespace Glaze.Game.At228.Quantum.Databases.Proof
export Glaze.Game.Quantum.Databases.Proof (follows_run)
end Glaze.Game.At228.Quantum.Databases.Proof
noncomputable section
namespace Glaze.Game.At228.Quantum.Argument
open Common hiding Vec
open Function Classical _root_.Quantum
open Databases (Linked Surely)
open At228.Argument (Able)
namespace Board
variable {Γ : Setting} (C : Finset (Party Γ.ρ))
attribute [local irreducible] each pull plant front

theorem flag_stays (n : Noted Γ) (x : Use Γ) (s : Bench Γ × Ghost Γ) (h : s.2.2.2) : Leaves (·.2.2.2.2) (runFive C n x s) := by
  obtain ⟨g, s⟩ := s
  cases x with
  | commit => exact leaves_then _ fun _ => leaves_then _ fun _ => h
  | accept => exact leaves_then _ fun _ => leaves_then _ fun _ => h
  | prove id i c r =>
    simp only [runFive]
    cases g.faked (id, i)
    · exact h
    · refine leaves_then _ fun _ => ?_
      split_ifs <;> exact leaves_then _ fun _ => .inl h
  | verify =>
    refine leaves_then _ fun _ => ?_
    dsimp only; split_ifs
    exacts [leaves_then _ fun _ => leaves_then _ fun _ => .inl h, h]
/-- One simulator, one board, and a pool for each party that committed. -/
def Beside (n : Noted Γ) (s : Bench Γ × Ghost Γ) (t : Bench Γ × Ideal Γ) : Prop :=
  s.1 = t.1 ∧ s.2.2.1 = t.2 ∧ ∀ x ∈ n.committed, s.1.faked x ≠ none
theorem use_linked {cap} {n : Noted Γ} {x : Use Γ} (a : n.Allows C cap x) {s t} (h : Beside n s t) :
    Linked (fun r _ => r.2.2.2.2) (fun r r' => r.1 = r'.1 ∧ Beside (n.after x) r.2 r'.2) 0 (runFive C n x s) (benching C n x t) := by
  obtain ⟨g, e, z, f⟩ := s
  obtain ⟨_, _⟩ := t
  obtain ⟨rfl, rfl, made⟩ := h
  cases x with
  | commit id i B v =>
    refine linked_both _ fun ⟨root, z⟩ => linked_same (I := fun g' : Bench Γ => ∃ m, g'.faked = update g.faked (id, i) (some m))
      (leaves_then _ fun _ => leaves_then _ fun _ => leaves_then _ fun _ => ⟨_, rfl⟩) fun g' ⟨m, hm⟩ => linked_pure (.inr ⟨rfl, rfl, rfl, fun x hx => ?_⟩)
    by_cases c : x = (id, i)
    · simp [hm, c]
    · simpa [hm, update_of_ne c] using made x (hx.resolve_left c)
  | accept r B =>
    refine linked_same (I := fun y : _ × Bench Γ => y.2.faked = g.faked) ?_ fun ⟨_, g'⟩ hg => linked_both _ fun _ =>
      linked_pure (.inr ⟨rfl, rfl, rfl, fun x hx => hg ▸ made x hx⟩)
    unfold Bench.look
    cases g.found r
    exacts [Hop.leaves_map _ fun _ => rfl, rfl]
  | prove id i c r =>
    obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.1 (made _ a.1)
    replace hm : g.faked (id, i) = some m := hm
    simp only [runFive, benching, Bench.opening, hm, Option.elim_some]
    rw [hm, Option.elim_some]
    refine linked_both _ fun ⟨ok, z⟩ => ?_
    by_cases same : ok ↔ Able m.B (e (id, i) c.n) c r
    swap
    · refine linked_lost ?_ _
      dsimp only; split_ifs <;> exact leaves_then _ fun _ _ => .inr same
    by_cases able : Able m.B (e (id, i) c.n) c r
    · simp only [if_pos able, if_pos (same.2 able)]
      exact linked_same (pen_faked ..) fun _ hg => linked_pure (.inr ⟨rfl, rfl, rfl, fun x hx => hg ▸ made x hx⟩)
    · simp only [if_neg able, if_neg (mt same.1 able), pure_bind]
      exact linked_pure (.inr ⟨rfl, rfl, rfl, made⟩)
  | verify r c o =>
    refine linked_both _ fun ok => ?_
    dsimp only
    split_ifs
    · refine linked_both _ fun ⟨_, z⟩ => linked_both _ fun ⟨yes, z⟩ => linked_pure ?_
      cases yes
      exacts [.inl (.inr (by simp)), .inr ⟨rfl, rfl, rfl, made⟩]
    · exact linked_pure (.inr ⟨rfl, rfl, rfl, made⟩)
end Board
open Board

theorem boarded : Boarded := by
  intro Γ C cap q d h m 𝒟 _ caps sends
  rw [deeply_eq, deeply_eq]
  refine ENNReal.toReal_mono (mean_ind_ne_top _ _) (le_of_le_of_eq (Databases.Proof.follows_run mark (Env.random Apart.law).answer (δ := 0)
    (E := fun r => r.1 ∧ ¬ r.2) (E' := id) (s := (five C cap).start) (s' := (six C cap).start) (F := five C cap) (F' := six C cap) (Rel := fun s t => s.1 = t.1 ∧ Beside s.1 s.2 t.2) (Lost := fun s => s.2.2.2.2) (Won := fun _ => False)
    (Board.answers C cap _ _ _) (Board.answers C cap _ _ _) ?_ ?_ ?_ ?_ (fun _ => False.elim) _ (caps.2 ()) sends ⟨rfl, rfl, rfl, fun _ => False.elim⟩ _) (by rw [mul_zero, add_zero]; rfl))
  · rintro (z | x) s t hx ⟨-, e, -⟩
    · simp only [five, six, world₄, serving, Functor.map_map, e]
    · cases hx
  · rintro (z | x) ⟨n, s⟩ ⟨_, t⟩ hx ⟨rfl, e⟩
    · exact (hx rfl).elim
    · simp only [five, six, world₄, serving]
      split_ifs with a
      · exact linked_map (use_linked C a e) (fun _ _ c => .inl c) fun _ _ c => ⟨c.1, rfl, c.2⟩
      · exact linked_pure (.inr ⟨rfl, rfl, e⟩)
  · exact fun r s t _ => linked_pure (.inl And.left)
  · refine fun s up => ⟨?_, fun r => surely_of fun c => c.2 up⟩
    rintro (z | x)
    · exact surely_of (leaves_fmap (Hop.leaves_map _ fun _ => up))
    · simp only [five, world₄, serving]
      split_ifs
      exacts [surely_of (leaves_fmap (flag_stays C _ x _ up)), surely_of up]
end Glaze.Game.At228.Quantum.Argument

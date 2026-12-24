import Graupel.Turns.Crew.Proof.FollowJoinGames
/-! # Graupel by turns: the first states are related, and the wrapper's list only grows -/
noncomputable section
namespace Graupel.Turns.Crew.Follow
open Classical Function Common Common.Threshold Common.Hop
open Graupel.Proof.Text (leaves_then leaves_serve)
variable {E : Evaluator} {F : Primitives E} {Z : Sizes} {C : Finset Party} {α β Q σ : Type} {R : Q → Type}

theorem leaves_imp {P P' : α → Prop} {p : Prog Q R α} (h : Leaves P p) (e : ∀ a, P a → P' a) : Leaves P' p := by
  induction p with
  | ret a => exact e a h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun r => ih r (h r)
theorem leaves_next {P : β → Prop} (p : Prog Q R α) {f : α → Prog Q R β} (h : ∀ a, Leaves P (f a)) : Leaves P (p >>= f) :=
  leaves_bind (leaves_true p) fun a _ => h a
theorem leaves_ite {P : α → Prop} {c : Prop} {_ : Decidable c} {a b : Prog Q R α} (h : Leaves P a) (h' : Leaves P b) :
    Leaves P (ite c a b) := by split_ifs <;> assumption
theorem copied_grows (p : Secrets) (c : Graupel.Code E α) (l : List (HashInput E)) :
    Leaves (l ⊆ ·.2) (copied (F := F) (Z := Z) C p c l) := by
  unfold copied
  induction c generalizing l with
  | ret a => exact List.Subset.refl l
  | draw q k ih => exact fun b => ih b l
  | ask x k ih =>
    refine leaves_bind (P := (l ⊆ ·.2)) (p := listing F.toPrimitives C ask (fun c => pure (zero c.2)) p x l) ?_
      fun r h => leaves_imp (ih r.1 r.2) fun _ => List.Subset.trans h
    cases x
    exacts [leaves_map _ fun _ => List.Subset.refl l, List.subset_cons_self .., leaves_map _ fun _ => List.Subset.refl l]
theorem answer_grows (z state) (u : Side E) : Leaves (u.hashed ⊆ ·.2.hashed) (answer (F := F) (Z := Z) C z state u) := by
  have same {γ : Type} (p : Below F Z γ) : Leaves (u.hashed ⊆ ·.2.hashed) ((·, u) <$> p) := leaves_map _ fun _ => List.Subset.refl _
  rcases z with z | q
  · exact same _
  · exact leaves_ite (leaves_next _ fun keys => leaves_ite
      (leaves_next _ fun _ => leaves_ite (leaves_next _ fun _ => List.Subset.refl _) (List.Subset.refl _)) (same _)) (same _)
theorem act_grows (r x s) (u : Side E) : Leaves (u.hashed ⊆ ·.2.hashed) (act (F := F) (Z := Z) C r x s u) := by
  rcases x with ⟨S, rid, I, msg⟩ | ⟨S, rid, D, msg⟩ | x
  · rw [act]
    split
    · refine leaves_ite (leaves_next _ fun _ => leaves_next _ fun _ => leaves_next _ fun _ => leaves_next _ fun _ => ?_)
        (List.Subset.refl _)
      exact List.Subset.trans (List.subset_cons_self ..) (List.subset_cons_self ..)
    · exact List.Subset.refl _
  · exact leaves_ite (leaves_next _ fun _ => leaves_next _ fun _ => List.Subset.refl _) (List.Subset.refl _)
  · refine leaves_next _ fun y => ?_
    split
    · exact List.Subset.refl _
    · exact List.Subset.refl _
    · exact leaves_bind (copied_grows ..) fun a h => leaves_bind (copied_grows ..) fun b h' => List.Subset.trans h h'
theorem right_grows (x : Move (scheme F Z)) (t : Right F Z) :
    Leaves (t.1.2.hashed ⊆ ·.2.1.2.hashed) (rightHost F Z C x t) := by
  obtain ⟨⟨w, u⟩, d⟩ := t
  refine leaves_then (P := (u.hashed ⊆ ·.1.2.2.hashed)) (leaves_serve
    (P := fun y : _ × Config (scheme F Z) × Side E => u.hashed ⊆ y.2.2.hashed) ?_ _ _) fun _ h => h
  rcases x with z | ⟨i, r, x⟩ | i | ⟨_, x⟩
  · exact leaves_then (answer_grows z w.state u) fun _ h => h
  · rw [hosting_step]
    split_ifs
    · refine leaves_then (P := (u.hashed ⊆ ·.2.hashed)) ?_ fun _ h => h
      cases input Z (w.state i : State E).secrets x
      exacts [List.Subset.refl _, act_grows ..]
    · exact List.Subset.refl _
  · exact List.Subset.refl _
  · exact x.elim

/-- The first states are related. -/
theorem tied_first (g) (table : Table) (share : Party → RQ) (K : Party × Party → Key) (l) :
    let s : Party → State E := fun i => ⟨⟨i, Z.f + 1, Z.N, table, F.hash (.sharing table.toPublished (Z.f + 1) Z.N), share i,
      fun j => K (min i j, max i j)⟩, fun _ => .idle, fun _ => none⟩
    Tied F Z C g table (F.hash (.sharing table.toPublished (Z.f + 1) Z.N))
      (⟨⟨table, C.toList.map .corrupt⟩, s, ()⟩, Late.start, Ghost.start)
      (copyStart F Z C (table, fun i => if i ∈ C then some (s i) else none), ⟨⟨table, C.toList.map .corrupt⟩, s, ()⟩, l) := by
  intro s
  have no {τ O RO} {S : Scheme τ O RO} (D : List τ.Id) {i r x y n} : Event.step (S := S) i r x y n ∉ D.map .corrupt := fun m => by
    obtain ⟨_, -, e⟩ := List.mem_map.1 m; cases e
  have bad {τ O RO} {S : Scheme τ O RO} (D : List τ.Id) (i) : Event.corrupt (S := S) i ∈ D.map .corrupt ↔ i ∈ D :=
    ⟨fun m => let ⟨j, a, e⟩ := List.mem_map.1 m; by cases e; exact a, fun m => List.mem_map.2 ⟨i, m, rfl⟩⟩
  refine ⟨rfl, ⟨⟨rfl, rfl⟩, ⟨fun i => (bad (S := scheme F Z) C.toList i).trans Finset.mem_toList,
      fun i => (bad (S := Graupel.scheme F.toPrimitives (Z.f + 1) Z.N) C.toList i).trans Finset.mem_toList⟩,
      fun _ _ _ _ _ m => (no _ m).elim, fun _ _ _ ⟨_, _, m⟩ => (no _ m).elim, ?_, fun _ ⟨_, _, _, _, ⟨_, _, m⟩, _⟩ => (no _ m).elim,
      fun _ _ _ _ _ m => (no _ m).elim, nofun, nofun, nofun⟩,
    ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ _ _ => trivial, nofun, nofun, nofun, nofun, nofun, fun _ _ => .inl rfl⟩,
    fun _ _ => ⟨rfl, rfl, rfl⟩, fun _ _ => rfl, fun i _ => ?_, fun _ _ _ => trivial, ⟨rfl, rfl, rfl, rfl⟩,
    ⟨List.Subset.refl _, nofun⟩, nofun, nofun, nofun⟩
  · refine le_of_eq_of_le (List.sum_eq_zero fun n m => ?_) (Nat.zero_le _)
    obtain ⟨_, m', rfl⟩ := List.mem_map.1 m
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 m'
    rfl
  · refine congrArg (fun k : Party → Key => (⟨⟨i, Z.f + 1, Z.N, table, F.hash (.sharing table.toPublished (Z.f + 1) Z.N), 0, k⟩,
      fun _ => .idle, fun _ => none⟩ : State E)) (funext fun j => ?_)
    by_cases h : j ∈ C
    · simp only [h, if_true, s, Option.map_some, Option.getD_some, min_comm j i, max_comm j i]
    · simp only [h, if_false, Option.map_none, Option.getD_none]
end Graupel.Turns.Crew.Follow

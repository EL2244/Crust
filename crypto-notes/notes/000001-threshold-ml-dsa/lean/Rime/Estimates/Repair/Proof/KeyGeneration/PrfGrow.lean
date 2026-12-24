import Rime.Estimates.Repair.Proof.KeyGeneration.KemFrame
import Rime.Proof.Oracle.Lifted.Base
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen.Prf
open Classical Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Still.Keygen.Kem
variable {G : Setting} {T : Signer G} (C' : PieceSet G) (ld : Party G) (lv : ℕ)
structure Grows (x : Op T) (s s' : Box' T) : Prop where
  (shares : ∀ i, (s.shares i).isSome → (s'.shares i).isSome)
  (seen : s.seen.isSome → s'.seen.isSome)
  (made : ∀ m, (s.made m).isSome → (s'.made m).isSome)
  (star : ∀ ms ∈ s.star, s'.star = some ms)
  (seeds : s'.seeds = s.seeds ∨ ∃ i, Honest i ∧ s.shares i = none)
  (group : s'.group.isSome → s.group.isSome ∨ ∀ i, Honest i → (s.shares i).isSome)
  (toss : ∀ t ∈ s.toss, s'.toss = some t)
  (seenEq : (∀ c, x ≠ .seen c) → s'.seen = s.seen)
theorem Grows.same {x : Op T} {s s' : Box' T} (a : s'.shares = s.shares := by rfl) (b : s'.seen = s.seen := by rfl)
    (c : s'.made = s.made := by rfl) (d : s'.star = s.star := by rfl) (e : s'.seeds = s.seeds := by rfl)
    (f : s'.group = s.group := by rfl) (t : s'.toss = s.toss := by rfl) : Grows x s s' :=
  ⟨fun i h => a ▸ h, fun h => b ▸ h, fun m h => c ▸ h, fun ms h => d.trans h, .inl e, fun h => .inl (f ▸ h),
    fun _ h => t.trans h, fun _ => b⟩
theorem grows_act (s : Box' T) (x : Op T) : Gives (fun r => Grows x s r.2) (act C' ld lv s x) := by
  cases x
  case make m i pid mine =>
    refine .must fun c => .any fun r => .any fun _ => .pure ⟨fun _ => id, id, fun m' h => ?_, fun _ h => h, .inl rfl, fun h => .inl h,
      fun _ h => h, fun _ => rfl⟩
    by_cases q : m' = m
    · subst q; simp
    · simpa [update_of_ne q] using h
  case star ms =>
    exact .must fun c => .pure ⟨fun _ => id, id, fun _ => id, fun ms' h => absurd (c.1 ▸ h) (by simp), .inl rfl, fun h => .inl h,
      fun _ h => h, fun _ => rfl⟩
  case seen c =>
    simp only [act]
    repeat' first
      | exact Gives.pure ⟨fun _ => id, fun _ => rfl, fun _ => id, fun _ h => h, .inl rfl, fun h => .inl h, fun _ h => h,
          fun h => (h c rfl).elim⟩ | exact Gives.fail
      | refine Gives.any fun _ => ?_ | refine Gives.ite (fun _ => ?_) fun _ => ?_
  case load i E k seed =>
    simp only [act]
    refine .any fun _ => .any fun _ => .any fun _ => .any fun _ => .must fun c => .must fun _ => .must fun _ => .pure
      ⟨fun j h => ?_, id, fun _ => id, fun _ h => h, .inr ⟨i, c.1, c.2⟩, fun h => .inl h, fun _ h => h, fun _ => rfl⟩
    by_cases q : j = i
    · subst q; simp
    · simpa [update_of_ne q] using h
  case toss V cs ds =>
    refine .must fun c => ?_
    repeat' first
      | exact Gives.pure ⟨fun _ => id, id, fun _ => id, fun _ h => h, .inl rfl, fun h => .inl h,
          fun t h => absurd (c ▸ h) (by simp), fun _ => rfl⟩
      | refine Gives.any fun _ => ?_ | refine Gives.ite (fun _ => ?_) fun _ => ?_
  case deal m x =>
    refine .must fun c => ?_
    cases x
    case seed C =>
      by_cases l : Late C' (Deal.seed C) <;> simp only [l, ↓reduceIte] <;>
        refine .ite (fun _ => ?_) fun _ => .map fun _ => Grows.same
      all_goals change Gives _ ((_ <$> _) >>= _); rw [bind_map_left]; exact .any fun _ => .map fun _ => Grows.same
    all_goals split_ifs <;> exact .map fun _ => Grows.same
  case name =>
    simp only [act]
    refine .any fun _ => .any fun _ => .must fun c => .any fun _ => .any fun _ => .must fun _ =>
      .pure ⟨fun _ => id, id, fun _ => id, fun _ h => h, .inl rfl, fun _ => .inr c.2, fun _ h => h, fun _ => rfl⟩
  all_goals
    simp only [act]
    repeat' first
      | exact Gives.pure Grows.same | exact Gives.fail | exact Gives.map fun _ => Grows.same
      | refine Gives.any fun _ => ?_ | refine Gives.ite (fun _ => ?_) fun _ => ?_ | split
theorem grows_answer (s : Box' T) (x : Op T) : Leaves (fun r => Grows x s r.2) (answer C' ld lv x s) := by
  have r (x : Op T) : Leaves (fun r => Grows x s r.2) (refuse C' ld lv s x) := by
    unfold refuse; split_ifs
    · exact Grows.same
    · exact leaves_bind (grows_act C' ld lv s x) fun | some a, u => u a rfl | none, _ => Grows.same
  cases x
  case pub => exact leaves_map _ fun _ => Grows.same
  all_goals exact r _
theorem leaves_and {α Z : Type} {V : Z → Type} {P P' : α → Prop} {p : Prog Z V α} (h : Leaves P p) (h' : Leaves P' p) :
    Leaves (fun a => P a ∧ P' a) p := by
  induction p with
  | ret a => exact ⟨h, h'⟩
  | draw p k ih => exact fun b => ih b (h b) (h' b)
  | ask x k ih => exact fun r => ih r (h r) (h' r)
theorem leaves_mono {α Z : Type} {V : Z → Type} {P P' : α → Prop} {p : Prog Z V α} (h : Leaves P p) (u : ∀ a, P a → P' a) :
    Leaves P' p := by
  have := leaves_bind (P' := P') h (f := Pure.pure) u; rwa [bind_pure] at this
theorem leaves_via {α Z Z' : Type} {V : Z → Type} {V' : Z' → Type} {P : α → Prop} {p : Prog Z V α} (r : (z : Z) → Prog Z' V' (V z)) (h : Leaves P p) :
    Leaves P (p.via r) := by
  induction p with
  | ret a => exact h
  | draw p k ih => exact fun b => ih b (h b)
  | ask z k ih => exact leaves_bind (p := r z) (leaves_true _) fun v _ => ih v (h v)
def Valid (s : Box' T) : Prop :=
  (∀ ms ∈ s.star, ∀ a, Honest a → ms a ∉ s.shown.map (·.1)) ∧ (∀ m ∈ s.shown.map (·.1), m ∈ s.past) ∧
    (s.group.isSome → ∀ i, Honest i → (s.shares i).isSome)
theorem Valid.of_none {s : Box' T} (h1 : s.star = none) (h2 : s.shown = []) (h3 : s.group = none) : Valid s := by
  unfold Valid; rw [h1, h2, h3]; exact ⟨fun ms q => by simp at q, fun m q => by simp at q, fun q => by simp at q⟩
theorem Valid.step {s s' : Box' T} {x : Op T} (v : Valid s) (u : Stepped ld lv s x s') (w : Grows x s s') : Valid s' := by
  have g : s'.group.isSome → ∀ i, Honest i → (s'.shares i).isSome := fun h i hi =>
    w.shares i ((w.group h).elim (fun q => v.2.2 q i hi) fun q => q i hi)
  have of (star : s'.star = s.star) (shown : s'.shown = s.shown) (past : s.past ⊆ s'.past) : Valid s' :=
    ⟨fun ms q a ha => by rw [shown]; exact v.1 ms (star ▸ q) a ha, fun m c => past (v.2.1 m (shown ▸ c)), g⟩
  rcases u with rfl | ⟨-, -, rfl | u⟩
  · exact v
  · exact of rfl rfl fun _ => id
  cases x
  case star ms =>
    obtain ⟨rfl, -, h⟩ := u
    exact ⟨fun ms' q a ha c => (h a ha).1 (v.2.1 _ (by cases q; exact c)), v.2.1, g⟩
  case deal m _ =>
    obtain ⟨k, e | ⟨C, y, e, -, pa, -, -, st⟩⟩ := u
    · exact of k.star e k.past
    · have star : s'.star = s.star := k.star
      refine ⟨fun ms q a ha c => ?_, fun m' c => ?_, g⟩
      · rw [e, List.map_append, List.mem_append] at c
        rcases c with c | c
        · exact v.1 ms (star ▸ q) a ha c
        · simp only [List.map_cons, List.map_nil, List.mem_singleton] at c
          exact st ms (star ▸ q) a ha c
      · rw [e, List.map_append, List.mem_append] at c
        rcases c with c | c
        · exact k.past (v.2.1 m' c)
        · simp only [List.map_cons, List.map_nil, List.mem_singleton] at c
          exact c ▸ pa
  case send => exact of u.1.star u.1.shown u.1.past
  case take => exact of u.1.star u.1.shown u.1.past
  case tries => obtain ⟨-, r, rfl⟩ := u; exact of rfl rfl fun _ => id
  all_goals exact of u.star u.shown u.past
theorem valid_steps {s : Box' T} (v : Valid s) (x : Op T) : Leaves (fun r => Valid r.2) (answer C' ld lv x s) :=
  leaves_mono (leaves_and (answer_steps C' ld lv s x) (grows_answer C' ld lv s x)) fun r u => v.step ld lv u.1 u.2
end Rime.Estimates.Repair.Still.Keygen.Prf

import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Rime.Estimates.Proof.Recorded.Spec
open Common.Hop
noncomputable section
namespace Rime.Estimates.Recorded
open Classical Finset Function Shared.Games Common
variable {G : Setting} {Z α : Type} {V : Z → Type} (g : (z : Z) → V z) {hash : Bytes → Prog Z V Out}

theorem noDraw_pointOf (h : ∀ y, NoDraw (hash y)) (k msg y) : NoDraw (pointOf hash k msg y) := by
  have r (s) : NoDraw (recompute hash k msg s) :=
    noDraw_bind (noDraw_bind (h _) fun _ => noDraw_bind (h _) fun _ => noDraw_pure _) fun _ => noDraw_bind (h _) fun _ => noDraw_pure _
  unfold pointOf
  cases Strong.sigDecode y with
  | none => exact noDraw_pure _
  | some s => exact noDraw_bind (noDraw_bind (r s) fun _ => noDraw_bind (h _) fun _ => noDraw_pure _) fun _ =>
      noDraw_bind (r s) fun _ => noDraw_pure _
theorem noDraw_heads (h : ∀ y, NoDraw (hash y)) (l) : NoDraw (heads hash l) := by
  induction l with
  | nil => exact noDraw_pure _
  | cons x l ih => exact noDraw_bind (h x) fun _ => noDraw_bind ih fun _ => noDraw_pure _
theorem noDraw_new (h : ∀ y, NoDraw (hash y)) (N : Notion G) (k l ctx M y) : NoDraw (verdict N hash k l ctx M y) :=
  noDraw_bind (noDraw_pointOf h ..) fun _ => noDraw_bind (noDraw_heads h _) fun _ => noDraw_pure _
theorem head_point {k msg y x} (h : Hop.eval g (pointOf hash k msg y) = some x) : y.take 48 = take 48 (Hop.eval g (hash x)) := by
  unfold pointOf at h
  cases e : Strong.sigDecode y with
  | none => rw [e] at h; cases h
  | some s =>
    have c : s.ct = y.take 48 := by
      (rewrite [Strong.sigDecode_fun] at e; beta_reduce at e)
      split_ifs at e
      obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e; rfl
    rw [e] at h
    simp only [Option.elim, verify, eval_bind, eval_pure, Option.ite_none_right_eq_some, Option.some.injEq] at h
    rw [← c, ← h.2]; exact h.1.2
theorem mem_heads {l x c} : (x, c) ∈ Hop.eval g (heads hash l) ↔ x ∈ l ∧ c = take 48 (Hop.eval g (hash x)) := by
  induction l with
  | nil => simp [heads]
  | cons y l ih =>
    simp only [heads, eval_bind, eval_pure, List.mem_cons, Prod.mk.injEq, ih]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨h, e⟩)
      exacts [⟨.inl rfl, rfl⟩, ⟨.inr h, e⟩]
    · rintro ⟨rfl | h, e⟩
      exacts [.inl ⟨rfl, e⟩, .inr ⟨h, e⟩]
theorem mem_points {l : Log G} {i ct pts k x} (h : (i, .answer ct pts) ∈ l) (h' : (k, x) ∈ pts) : x ∈ points l :=
  List.mem_flatMap.2 ⟨_, h, List.mem_map.2 ⟨_, h', rfl⟩⟩
theorem eval_new {N : Notion G} {k l ctx M y} : Hop.eval g (verdict N hash k l ctx M y) = true ↔ ctx.length < 256 ∧
    (Hop.eval g (pointOf hash k (format ctx M) y)).isSome ∧
      ¬ (y.take 48 ≠ zero ∧ N l (format ctx M) fun x => (x, y.take 48) ∈ Hop.eval g (heads hash (points l))) := by
  simp only [verdict, eval_bind, eval_pure, decide_eq_true_eq]

end Rime.Estimates.Recorded

import RangeKeys.Proof.FewPlan
import RangeKeys.Proof.FullTop
import RangeKeys.Proof.ListsAsk
/-! # The sessions that a layer names -/
noncomputable section
namespace RangeKeys.Lists
open Common Common.Hop ShortLived Classical Finset Function
variable {K Q Q' σ α β : Type} [DecidableEq K] {R : Q → Type} {R' : Q' → Type}

theorem leaves_fmap' {P : β → Prop} {f : α → β} {p : Prog Q R α} (h : Leaves (fun a => P (f a)) p) : Leaves P (f <$> p) :=
  RangeKeys.leaves_bind h fun _ e => e
theorem leaves_of_fmap {P : β → Prop} {f : α → β} {p : Prog Q R α} (h : Leaves P (f <$> p)) : Leaves (fun a => P (f a)) p := by
  induction p with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun r => ih r (h r)
/-- Notes the session of each call. -/
def noteSessions (sess : Q → Option K) (x : Q) (S : Finset K) : Prog Q R (R x × Finset K) :=
  (·, (sess x).elim S (insert · S)) <$> call x
theorem noting_union (sess : Q → Option K) (p : Prog Q R α) (S T : Finset K) :
    p.serve (noteSessions sess) (S ∪ T) = (fun r => (r.1, S ∪ r.2)) <$> p.serve (noteSessions sess) T := by
  induction p generalizing T with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b T)
  | ask x k ih =>
    refine congrArg (Prog.ask x) (funext fun r => ?_)
    show (k r).serve _ ((sess x).elim (S ∪ T) (insert · (S ∪ T))) = _ <$> (k r).serve _ ((sess x).elim T (insert · T))
    cases sess x with
    | none => exact ih r T
    | some a => rw [Option.elim_some, Option.elim_some, ← union_insert]; exact ih r _
/-- Calls that name at most the session `a` add no other session. -/
theorem noting_within (sess : Q → Option K) {A : Finset K} {p : Prog Q R α} (hp : Only (fun y => ∀ k ∈ sess y, k ∈ A) p) (T : Finset K) :
    Leaves (fun r => r.2 ⊆ T ∪ A) (p.serve (noteSessions sess) T) := by
  induction p generalizing T with
  | ret a => exact subset_union_left
  | draw l k ih => exact fun b => ih b (hp b) T
  | ask x k ih =>
    intro r
    show Leaves _ ((k r).serve _ ((sess x).elim T (insert · T)))
    cases e : sess x with
    | none => exact ih r (hp.2 r) T
    | some a =>
      have ha : a ∈ A := hp.1 a e
      refine leaves_mono (ih r (hp.2 r) _) fun y hy => hy.trans ?_
      rw [Option.elim_some, insert_union]; exact insert_subset (mem_union_right _ ha) Subset.rfl
theorem names_serve {u : ℕ} (sA : Q → Option K) (sB : Q' → Option K) {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (tied : ∀ x s, Only (fun y => ∀ k ∈ sB y, k ∈ (sA x).elim (∅ : Finset K) ({·})) (h x s)) (p : Prog Q R α) (s : σ) (S : Finset K)
    (hp : Leaves (fun r => #(S ∪ r.2) ≤ u) (p.serve (noteSessions sA) ∅)) :
    Leaves (fun r => #(S ∪ r.2) ≤ u) ((p.serve h s).serve (noteSessions sB) ∅) := by
  induction p generalizing s S with
  | ret a => exact hp
  | draw l k ih => exact fun b => ih b s S (hp b)
  | ask x k ih =>
    let A : Finset K := (sA x).elim ∅ ({·})
    have eA : (sA x).elim (∅ : Finset K) (insert · ∅) = A := by simp only [A]; cases sA x <;> rfl
    show Leaves _ (((h x s).bind fun r => (k r.1).serve h r.2).serve (noteSessions sB) ∅)
    rw [Law.serve_bind]
    refine RangeKeys.leaves_bind (noting_within sB (tied x s) ∅) fun r hr => ?_
    rw [← union_empty r.2, noting_union]
    have hk : Leaves (fun r' => #((S ∪ A) ∪ r'.2) ≤ u) ((k r.1.1).serve (noteSessions sA) ∅) := by
      have := hp r.1.1
      simp only [noteSessions] at this
      change Leaves _ ((k r.1.1).serve (noteSessions sA) ((sA x).elim ∅ (insert · ∅))) at this
      rw [eA, ← union_empty A, noting_union] at this
      exact leaves_mono (leaves_of_fmap this) fun y hy => by rwa [union_assoc]
    refine leaves_fmap' (leaves_mono (ih r.1.1 r.1.2 (S ∪ A) hk) fun y hy => (card_le_card ?_).trans hy)
    intro a ha
    have hr' : r.2 ⊆ A := by simpa using hr
    simp only [mem_union] at ha ⊢
    rcases ha with ha | ha | ha
    exacts [.inl (.inl ha), .inl (.inr (hr' ha)), .inr ha]
theorem only_of_calls {o : Q → Bool} {p : Prog Q R α} (h : p.Calls o 0) : Only (fun y => o y = false) p := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih =>
    have : o x = false := by have := h.1; cases e : o x <;> simp_all
    exact ⟨this, fun r => ih r (by simpa [this] using h.2 r)⟩
section
variable {G : Setting} {X : Full.Dealing G} (E : Fin G.f ↪ Party G)
theorem names_of {sess : Q → Option (Fin G.U)} {p : Prog Q R α} {u : ℕ} (h : Names (G := G) sess p u) :
    Leaves (fun r => #(∅ ∪ r.2) ≤ u) (p.serve (noteSessions sess) ∅) := leaves_mono h fun r hr => by simpa using hr
theorem names_to {sess : Q → Option (Fin G.U)} {p : Prog Q R α} {u : ℕ}
    (h : Leaves (fun r => #(∅ ∪ r.2) ≤ u) (p.serve (noteSessions sess) ∅)) : Names (G := G) sess p u :=
  leaves_mono h fun r hr => by simpa using hr
theorem names_fmap {sess : Q → Option (Fin G.U)} {p : Prog Q R α} {u : ℕ} (f : α → β) (h : Names (G := G) sess p u) :
    Names sess (f <$> p) u := by
  unfold Names at h ⊢; rw [serve_map]; exact leaves_fmap' h
theorem plays_tied (x : Full.Move G X) (n) : Only (fun y => ∀ k ∈ (Sum.elim asked fun _ => none : _ → Option (Fin G.U)) y,
    k ∈ (askedFull x).elim (∅ : Finset (Fin G.U)) ({·})) (Full.plays E x n) := by
  let c : RangeKeys.Move G → Bool := fun m => !decide (∀ k ∈ asked m, k ∈ (askedFull x).elim (∅ : Finset (Fin G.U)) ({·}))
  have h := Full.plays_calls E c x n
  have z : (match x with | .base y => (c y).toNat | .seeds κ l => (c (.ask κ l .spares)).toNat | _ => 0) = 0 := by
    cases x with
    | base y =>
      have : ∀ o : Option (Fin G.U), (!decide (∀ k ∈ o, k ∈ o.elim (∅ : Finset (Fin G.U)) ({·}))).toNat = 0 := by
        rintro (_ | k) <;> simp
      exact this _
    | seeds κ l => simp [c, askedFull, asked]
    | _ => rfl
  have h0 : (Full.plays E x n).Calls (onBelow c) 0 := by rw [← z]; exact h
  refine Lists.only_mono (only_of_calls h0) fun y hy => ?_
  rcases y with m | o
  · simpa [c, onBelow] using hy
  · simp
theorem keeps_tied {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (y : RangeKeys.Move G ⊕ Z) (T) :
    Only (fun y' => ∀ k ∈ asked y', k ∈ (Sum.elim asked (fun _ => none) y).elim (∅ : Finset (Fin G.U)) ({·}))
      (keeps (V := RangeKeys.Move.Reply) ν y T) := by
  rcases y with m | z
  · refine only_map _ (only_call ?_)
    intro k hk; simp [Option.mem_def.1 hk]
  · simp only [keeps]; split
    · trivial
    · exact fun _ => trivial
theorem names_toBase {𝒜 : Full.Adversary G X} {u : ℕ} (h : ∀ i, Names askedFull (𝒜 i) u) (i) :
    Names asked (Full.toBase E 𝒜 i) u := by
  unfold Full.toBase aside
  refine names_fmap _ (names_to ?_)
  refine names_serve (Sum.elim asked fun _ => none) asked (keeps_tied _) _ _ ∅ ?_
  refine names_of (names_fmap _ (names_to ?_))
  exact names_serve askedFull _ (plays_tied E) _ _ ∅ (names_of (h i))
end
end RangeKeys.Lists

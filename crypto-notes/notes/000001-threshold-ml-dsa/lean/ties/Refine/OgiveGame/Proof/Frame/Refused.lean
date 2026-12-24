import Refine.OgiveGame.Proof.Bytes.Sets
import Refine.OgiveGame.Proof.Frame.Bare
import Refine.OgiveGame.Proof.Frame.Eval
import Refine.OgiveGame.Proof.Frame.Steps
/-! # Requests that the notes answer alone -/
noncomputable section
namespace Refine.Ogive.Play
open Classical Function Common
open Common.Hop (eval)
open Single
section
variable {f : Shape} {Y : Setup f}
theorem Logged.more {log approved} (h : Logged (Y := Y) log approved) (more) : Logged log (more ++ approved) :=
  fun e m => (h e m).imp fun _ a => ⟨List.mem_append_right _ a.1, a.2⟩
/-- A message that is new at the host is new in the model. -/
theorem Logged.new {log approved M} {G : Goal} (h : Logged (Y := Y) log approved) (fit : Y.Fit) (w : G.New approved M) : G.model log M := by
  cases G
  · refine lt_of_le_of_lt (Finset.card_le_card fun j m => ?_) w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at m ⊢
    exact m.imp id fun ⟨e, me, a, b, c⟩ => let ⟨_, x, y⟩ := h e me; ⟨_, a ▸ x, y (a ▸ c), b⟩
  · rintro ⟨e, me, a, all⟩
    obtain ⟨_, x, -⟩ := h e me
    refine w ⟨_, x, a, fun j u s => ?_⟩
    obtain ⟨l, rfl⟩ := (has_seats_party fit _ j).1 s
    exact (h _ (all l u)).imp fun _ z => z.1
variable {W : World Y} {i : Y.Party} {K : Keeper} {k : Kept Y}
/-- The call r refuses, and the notes drop what the text drops. -/
def Refuses {α : Type} (W : World Y) (i : Y.Party) (K : Keeper) (k : Kept Y) (b : Bytes) (r : Keeper × Step α) : Prop :=
  r.2.toOption = none ∧ done ((bare K).onList b fun _ _ => .error .refused) = (none, bare r.1) ∧ Holds W i r.1 k
theorem refused_list {α : Type} (H : Holds W i K k) (b : Bytes) {step : Keeper → Listing → Step (Keeper × α)}
    (hs : ∀ l rest, K.lists.Perm (l :: rest) → ∀ y, step { K with lists := rest } l ≠ .ok y) : Refuses W i K k b (K.onList b step) := by
  unfold Refuses
  rcases onList_bare K b with ⟨w, a, c⟩ | ⟨l, rest, -, p, sub, -, -, a, c⟩
  · rw [a, c]; exact ⟨rfl, rfl, H⟩
  · rw [a, c]
    cases e : step { K with lists := rest } l with
    | ok y => exact absurd e (hs l rest p y)
    | error w => exact ⟨rfl, rfl, H.sub (fun _ m => m) (fun _ m => m) sub.subset⟩
theorem flags_three [Shake] (φ) (H : Holds W i K k) (T : Tidy K) (e : K.s.g.τ.form = .three) (b) : Refuses W i K k b (K.flags φ b) :=
  refused_list H b fun l rest _ y h => by
    simp only [bind_ok, must_ok] at h
    obtain ⟨q, a, lk, c, -⟩ := h
    have := (pool_ok a).1
    rw [getElem!_pos _ q this, T.base.links e _ (List.getElem_mem this)] at c
    cases c
theorem call_three (H : Holds W i K k) (T : Tidy K) (e : K.s.g.τ.form = .three) (b) : Refuses W i K k b (K.call b) :=
  refused_list H b fun l rest p y h => by
    simp only [bind_ok, must_ok] at h
    obtain ⟨q, -, -, -, x, c, -⟩ := h
    rw [(T.base.here p).1.three e] at c
    cases c
theorem score_pairs [Shake] (φ) (H : Holds W i K k) (e : K.s.g.τ.form ≠ .three) (b) : Refuses W i K k b (K.score φ b) :=
  refused_list H b fun l rest _ y h => by
    simp only [bind_ok, need_ok] at h
    obtain ⟨q, -, -, -, -, c, -⟩ := h
    exact e c.1
theorem release_pairs (φ) (H : Holds W i K k) (e : K.s.g.τ.form ≠ .three) (b) : Refuses W i K k b (K.release φ b) :=
  refused_list H b fun l rest _ y h => by
    simp only [bind_ok, need_ok] at h
    obtain ⟨q, -, -, -, -, c, -⟩ := h
    exact e c.1
theorem reclaim_pairs (H : Holds W i K k) (T : Tidy K) (e : K.s.g.τ.form ≠ .three) (b) : Refuses W i K k b (K.reclaim b) :=
  refused_list H b fun l rest p y h => by
    simp only [bind_ok, need_ok] at h
    obtain ⟨-, -, -, c, -⟩ := h
    exact e ((T.base.here p).1.released c)
theorem decline_holds (H : Holds W i K k) (b : Bytes) : Holds W i (K.decline b).1 k := by
  unfold Keeper.decline
  cases readList b with
  | error w => exact H
  | ok x => exact H.sub (fun _ m => m) (lessNamed_sub ..).subset fun _ m => m
theorem Holds.form (H : Holds W i K k) : K.s.g.τ.form = formOf f := by rw [H.signer.1]; rfl
end

end Refine.Ogive.Play

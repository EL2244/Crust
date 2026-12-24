import Glaze.Game.Proof.RimeKeys.MergesLocal
/-! # Steps that refuse, commands, and the request for a pool -/
noncomputable section
namespace Glaze.Game.RimeKeys.Merging
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Sess
open Finset hiding image
variable {Γ : Setting} {id : B32} {run : ℕ} {i : Party Γ.ρ}

/-- The party holds no such pool, and took at most its coins. -/
def Quiet₂ (s : State₂ Γ) (id : B32) : Prop := s.1.2.1.pools id = none ∧ ∀ r ∈ s.2 id, r.step = 0
def Left {α β : Type} : α ⊕ β → Prop | .inl _ => True | .inr _ => False
def IsJoin : In₂ Γ → Prop | .pool1 .. => True | _ => False
def refusal : (scheme₃ Γ).Out × List (Note (types Γ)) := ((.inner .refused, none), [])
theorem inner_quiet {s : State₂ Γ} {x : In Γ} (ne : ¬ x matches .join ..) (h : s.1.2.1.pools (inPool x) = none) (sent) :
    inner i run sent (.inr x) s = pure (.refused, s) := by
  cases x <;> simp only [inPool] at h <;> first | exact absurd rfl ne | (simp only [inner, control, h]; rfl)
theorem next_quiet (tr pair) {p : Round Γ} (h : p.step = 0) (z : In₂ Γ) : Runs Left (· = none) (p.next tr pair i z) := by
  cases z <;> simp only [Round.next, h, Nat.zero_ne_one, OfNat.zero_ne_ofNat, false_and, if_false] <;>
    first | exact Runs.pure rfl | exact andThen (runs_members fun _ => .call trivial) fun _ => Runs.pure rfl
theorem step₂_quiet {s : State₂ Γ} {z : In₂ Γ} (h : Quiet₂ s (poolOf z)) (ne : ¬ IsJoin z) :
    Runs Left (· = (.inner .refused, s)) (step₂ i run (.inr z) s) := by
  have pool (id : B32) (h : Quiet₂ s id) (z : In₂ Γ) : Runs Left (· = (.inner .refused, s))
      ((s.2 id).elim (pure (Said₂.inner .refused, s)) fun p => do
        let tr ← take 64 <$> call (R := Two (Hashes₂ Γ) Ask₂.Ans) (.inl (.inl s.1.1.pk.encode))
        (·.elim (.inner .refused, s) fun r => (r.1, s.1, update s.2 id (some r.2))) <$> p.next tr s.1.2.2.pair i z) :=
    .elim (fun _ => rfl) fun p e => andThen (mapped (.call trivial) fun _ => trivial) fun _ =>
      .map ((next_quiet _ _ (h.2 p e) z).mono (fun _ => _root_.id) fun _ a => by rw [a]; rfl)
  cases z with
  | pool1 => exact absurd trivial ne
  | pool7 id x =>
    simp only [step₂, outer, via_bind, via_via, via_call, via_map, via_self]
    refine (pool id h _).bind fun r a => ?_
    rw [a, inner_quiet (x := .ready id) Bool.false_ne_true h.1]; exact rfl
  | pool2 id x | pool3 id x | pool4 id x | pool5 id x | pool6 id x => simp only [step₂, outer, via_via, via_call, via_self]; exact pool id h _
  | commit | reveal | score | prove | answer =>
    simp only [step₂, outer, via_map, via_call]
    rw [inner_quiet (by exact Bool.false_ne_true) (by exact h.1)]; first | exact rfl | exact Prod.ext (if_pos rfl) rfl
theorem step_quiet {s : (scheme₃ Γ).State} {z : In₂ Γ} (h : Quiet₂ s.1 (poolOf z)) (ne : ¬ IsJoin z) (os) :
    Runs Left (· = (refusal, s)) ((scheme₃ Γ).step i run (.inr (z, os)) () s) := by
  dsimp only
  refine .ite (fun _ => rfl) fun _ => .map ((Runs.serve (J := (· = (s.2, none))) (fun y w ok e => ?_) (step₂_quiet h ne) rfl).mono
    (fun _ => _root_.id) fun r a => by rw [a.1, a.2]; rfl)
  rcases y with (y | y) | y
  · exact mapped (.call trivial) fun _ => e
  · exact mapped (.call trivial) fun _ => e
  · cases ok

/-- The state with one more approval. -/
def approve (run : ℕ) (M : Bytes) (s : (scheme₃ Γ).State) : (scheme₃ Γ).State :=
  (((s.1.1.1, { s.1.1.2.1 with approved := update s.1.1.2.1.approved run (some M) }, s.1.1.2.2), s.1.2), s.2)
theorem step_sign (r) (s : (scheme₃ Γ).State) : (scheme₃ Γ).step i run (.inl (.sign r)) () s =
    pure (if r.share = holding s.1.1.1 then (((.inner .done, none), []), approve run r.msg s) else (refusal, s)) := by
  dsimp only
  rw [if_neg (by simp [Empty₃])]
  simp only [step₂, outer, Sum.map_inl, via_map, via_call, inner, control, _root_.id]
  split <;> rfl

theorem inner_split (S B) (s : State₂ Γ) : inner i run (fun _ => none) (.inr (.join id S B)) s = pure (.refused, s) ∨
    ∃ k, inner i run (fun _ => none) (.inr (.join id S B)) s = ask₂ (.take id S B) >>= k ∧ k none = pure (.refused, s) := by
  simp only [inner, control]
  split
  · exact .inr ⟨_, rfl, rfl⟩
  · exact .inl rfl
theorem join_split (S B os) (s : (scheme₃ Γ).State) : (scheme₃ Γ).step i run (.inr (.pool1 id S B, os)) () s = pure (refusal, s) ∨
    ∃ k, (scheme₃ Γ).step i run (.inr (.pool1 id S B, os)) () s =
      call (R := Two (Hashes₃ Γ) fun x : Ask₃ Γ => x.1.Ans) (.inr ⟨.take id S B, rfl⟩) >>= k ∧ k none = pure (refusal, s) := by
  dsimp only
  split
  · exact .inl rfl
  simp only [step₂, outer, Sum.map_inr, via_map, via_call]
  rcases inner_split (i := i) (run := run) (id := id) S B s.1 with e | ⟨k, e, e'⟩ <;> rw [e]
  · exact .inl (by simp [refusal])
  · refine .inr ⟨_, by simp only [map_bind, serve_seq, ask₂, serve_call, argue, bind_map_left]; rfl, ?_⟩
    simp [e', refusal]
theorem join_runs (S B os) {s : (scheme₃ Γ).State} (h : Quiet₂ s.1 id) : Runs (fun _ => True) (fun r => (∃ x o, r.1.1 = (.line x, o)) ∨ Quiet₂ r.2.1 id)
    ((scheme₃ Γ).step i run (.inr (.pool1 id S B, os)) () s) := by
  dsimp only
  refine .ite (fun _ => .inr h) fun _ => .map ((Runs.serve (J := fun _ => True) (ok := fun _ => True)
    (P := fun r : Said₂ Γ × State₂ Γ => (∃ x, r.1 = .line x) ∨ Quiet₂ r.2 id) (fun _ _ _ _ => Runs.all _) ?_ trivial).mono
    (fun _ => _root_.id) fun r a => a.1.imp_left fun ⟨x, e⟩ => ⟨x, _, Prod.ext e rfl⟩)
  simp only [step₂, outer, Sum.map_inr, via_map, via_call, inner, control]
  split
  swap; · exact .inr h
  simp only [op, serve_seq, serve_call, operate, ask, serve_map, bind_assoc, map_bind, bind_map_left]
  refine Runs.bind (P := fun r => ∀ p ∈ r.2 id, p.step = 0) ?_ fun r a => ?_
  · refine andThen (Runs.all _) fun o => ?_
    cases o
    · exact h.2
    · refine andThen (Runs.all _) fun _ p e => ?_
      cases (update_self ..).symm.trans e; rfl
  refine Runs.bind (P := fun b => b.1.1 = false → b.2 = r.2) ?_ fun b e => ?_
  · split
    swap; · exact fun _ => rfl
    refine fun d => ?_
    show Runs _ _ (Prog.serve _ (ite _ _ _) _)
    split
    swap; · exact fun _ => rfl
    exact (Runs.serve (J := fun _ => True) (P := fun c : Bool × Vault Γ => c.1 = true) (fun _ _ _ _ => Runs.all _)
      (andThen (Runs.all _) fun _ => Runs.pure rfl) trivial).mono (fun _ => _root_.id) fun c f g => nomatch f.1.symm.trans g
  · obtain ⟨⟨_ | _, v⟩, w⟩ := b
    · cases e rfl; exact .inr ⟨h.1, a⟩
    · exact .inl ⟨_, if_pos rfl⟩

end Glaze.Game.RimeKeys.Merging

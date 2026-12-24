import Refine.Nunatak.Proof.Party.Ready
import Refine.Nunatak.Proof.Out
/-! # The end of a session -/
noncomputable section
namespace Refine.Nunatak
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function Wire
open nunatak (Abort)

variable {O : Oracles} {K : Keys} {p : Party} {x x' : nunatak.party.Party} {y : nunatak.party.Signing} {z : Session}
  {N : Notes} {st : MState} {n n' : Note} {M : Names}
theorem Base.ranges' (h : Base O K p x N st) (s : Ends p (N.party p) N.names st) : Ranges x := by
  intro m hm
  obtain ⟨t, ht⟩ := List.getElem?_of_mem hm
  obtain ⟨b, hb, -⟩ := h.attempts t m ht
  have l := (List.getElem?_eq_some_iff.1 ht).1
  have l' : t < (N.party p).attempts.length := h.marks.length.1 ▸ l
  obtain ⟨m', hm', -⟩ := s.attempts t _ (List.getElem?_eq_getElem l')
  have := (List.getElem?_eq_some_iff.1 hm').1
  rw [← getElem!_pos _ t l', h.marks.get ht, h.marks.length.2.1] at this
  exact ⟨(List.getElem?_eq_some_iff.1 hb).1, this⟩
theorem fold_drop {l : List nunatak.party.Step} {l' : List Stage} (e : List.Forall₂ (fun s u => Step.attempt s = u.attempt) l l')
    (x₀ : nunatak.party.Party) (x : nunatak.party.Party) (n : Note) (m : Marks x n) (k : Like x₀ x)
    (r : ∀ u ∈ l', ∀ t ∈ u.attempt, t < x.attempts.val.length) (v : alloc.vec.Vec nunatak.party.NonceMark)
    (hv : v.val = l.foldl (fun c y => (Step.attempt y).elim c (dropIn x₀ c)) x.nonces.val) :
    Marks { x with nonces := v } (l'.foldl Note.dropStage n) ∧ Like x { x with nonces := v } := by
  induction e generalizing x n with
  | nil => obtain rfl : v = x.nonces := vec_ext hv; exact ⟨m, .refl x⟩
  | @cons s u l l' a _ ih =>
    simp only [List.foldl_cons, a] at hv ⊢
    unfold Note.dropStage at ih ⊢
    cases o : u.attempt with
    | none => simp only [o, Option.elim] at hv ⊢; exact ih x n m k (fun w hw => r w (.tail _ hw)) hv
    | some t =>
      simp only [o, Option.elim] at hv ⊢
      have lt := r u (.head _) t o
      have same : nonceAt x₀ t = nonceAt x t := by
        obtain ⟨b, hb, w⟩ := k.attempt (List.getElem?_eq_getElem lt)
        simp only [nunatak.party.AttemptMark.mk.injEq] at w
        simp [nonceAt, hb, lt, w.2.2.1]
      let w : alloc.vec.Vec nunatak.party.NonceMark := .from (dropIn x x.nonces.val t) (by simp [dropIn])
      obtain ⟨m₁, k₁⟩ := m.drop (x' := { x with nonces := w }) lt (by simp [w]) rfl
      obtain ⟨m₂, k₂⟩ := ih { x with nonces := w } _ m₁ (k.trans k₁) (fun w hw => r w (.tail _ hw))
        (by rw [hv]; congr 1; simp only [w, dropIn, same, alloc.vec.Vec.from_val])
      exact ⟨m₂, k₁.trans k₂⟩
/-- The end of the session restores the relation. -/
theorem end_session_end (h : Base O K p x N st) (e : Ends p (N.party p) N.names st) (r : Ranged (N.party p))
    (steps : List.Forall₂ (fun s u => Step.attempt s = u.attempt) (stepsOf x) (N.party p).steps) :
    nunatak.party.Party.end_session x ⦃ x' => Like x x' ∧ x'.signing = none ∧
      Tracks O K p x' (N.upd p Note.finish) (st.endSession p) ⦄ := by
  have r' : ∀ u ∈ (N.party p).steps, ∀ t ∈ u.attempt, t < x.attempts.val.length := h.marks.length.1 ▸ r
  refine WP.spec_mono (end_session_spec x (h.ranges' e) fun s hs t ht => ?_) fun x' ⟨a, b, c⟩ => ?_
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs
    have := (List.forall₂_iff_get.1 steps).2 j hj (steps.length_eq ▸ hj)
    exact r' _ (List.get_mem _ _) t (this ▸ ht)
  · obtain ⟨m, l⟩ := fold_drop steps x x _ h.marks (.refl x) r' x'.nonces b
    have f : x' = { { x with nonces := x'.nonces } with signing := none } := by rw [← a, ← c]
    have l' : Like x x' := f ▸ l.trans (Like.signing _ none)
    refine ⟨l', a, (h.keep (N' := N.upd p Note.finish) l' ?_ rfl rfl (.endSession st p none)).mirrors a (by simp), by simpa using e.finish⟩
    rw [upd_party, f]; exact m
theorem Mid.attempts (h : Mid O K p x y z N st) :
    List.Forall₂ (fun s u => Step.attempt s = u.attempt) (stepsOf { x with signing := some y }) (N.party p).steps := by
  simp only [stepsOf, Note.steps, h.note, Option.elim]
  exact h.session.steps.imp fun _ _ => StepRel.attempt
/-- The session of a call ends after an abort or a signature. -/
theorem end_session_mid (h : Mid O K p x y z N st) (e : Ends p (N.party p) N.names st) (r : Ranged (N.party p)) :
    nunatak.party.Party.end_session { x with signing := some y } ⦃ x' => Like x x' ∧ x'.signing = none ∧
      Tracks O K p x' (N.upd p Note.finish) (st.endSession p) ⦄ :=
  WP.spec_mono (end_session_end (h.base.signing _) e r h.attempts) fun _ ⟨a, b⟩ => ⟨(Like.signing x _).trans a, b⟩
/-- The session of a party at rest ends. -/
theorem end_session_tracks (h : Tracks O K p x N st) :
    nunatak.party.Party.end_session x ⦃ x' => Like x x' ∧ x'.signing = none ∧
      Tracks O K p x' (N.upd p Note.finish) (st.endSession p) ⦄ := by
  refine end_session_end h.1.base h.2.ends h.2.ranged ?_
  cases o : x.signing with
  | none => simp [stepsOf, o, Note.steps, h.1.noSession o]
  | some y => obtain ⟨z, m⟩ := h.1.mid o; have := m.attempts; simpa only [stepsOf, o] using this

end Refine.Nunatak

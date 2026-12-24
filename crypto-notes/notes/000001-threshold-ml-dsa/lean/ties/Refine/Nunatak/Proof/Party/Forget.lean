import Refine.Nunatak.Proof.Party.Mid
import Refine.Nunatak.Proof.Party.Compact
import Refine.Nunatak.Proof.Forget
/-! # The party forgets what no call can use again -/
noncomputable section
namespace Refine.Nunatak
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function Wire
open nunatak (Abort)

variable {O : Oracles} {K : Keys} {p : Party} {x x' : nunatak.party.Party} {N : Notes} {st : MState} {n : Note}
theorem Marked.live (hm : Marked x n) (m : nunatak.party.AttemptMark) : n.live (attemptNote m) = liveAttempt x m := by
  simp only [Note.live, liveAttempt, attemptNote, hm.nonce?]
  cases x.nonces.val[m.nonce.val]? <;> rfl
theorem Marked.filter (hm : Marked x n) :
    n.attempts.filter n.live = (x.attempts.val.filter (liveAttempt x)).map attemptNote := by
  rw [(marked_iff.1 hm).2.2, List.filter_map, show n.live ∘ attemptNote = liveAttempt x from funext hm.live]
theorem Marked.holds (hm : Marked x n) : n.holds = liveBatch x := funext fun b => by
  rw [Note.holds, hm.filter, List.any_map]; rfl
theorem Marked.forget (hm : Marked x n) (a : n.session = none) (b : n.working.any (·.waits) = false)
    (e₁ : x'.batches.val = sieve x.batches.val (liveBatch x)) (e₂ : x'.nonces.val = x.nonces.val.filter (!·.spent))
    (e₃ : List.Forall₂ (Moved x) x'.attempts.val (x.attempts.val.filter (liveAttempt x))) : Marked x' n.forget := by
  obtain ⟨m₁, m₂, -⟩ := marked_iff.1 hm
  rw [forget_eq a b]
  refine marked_iff.2 ⟨?_, ?_, ?_⟩
  · simp only [hm.holds, m₁, e₁, sieve, List.zipIdx_map, List.filter_map, List.map_map]; rfl
  · simp only [m₂, e₂, List.filter_map]; rfl
  · simp only [hm.filter, List.map_map]
    refine (List.forall₂_eq_eq_eq ▸ (List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (e₃.imp ?_))) :
      x'.attempts.val.map attemptNote = _).symm
    rintro m' m ⟨u, v, w⟩
    simp only [Function.comp, Note.moved, attemptNote, hm.holds, m₂, ← List.map_take, List.countP_map, v, w]
    rw [← u]; rfl
/-- Forgetting keeps the relation. -/
theorem forget_tracks (h : Tracks O K p x N st) : nunatak.party.Party.forget x ⦃ x' => Same x x' ∧
    x'.preparing = x.preparing ∧ Tracks O K p x' (N.upd p Note.forget) st ⦄ := by
  have hw := h.1.marks.2.2
  by_cases busy : x.signing.isSome ∨ (working x).any (·.waits)
  · have e : (N.party p).forget = N.party p := forget_waits (busy.imp (fun b => by
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 b
      obtain ⟨z, m⟩ := h.1.mid hy
      simp [m.note]) fun b => hw ▸ b)
    rw [forget_busy x busy, show N.upd p Note.forget = N by simp [Notes.upd, e]]
    exact (WP.spec_ok _).2 ⟨.refl x, rfl, h⟩
  obtain ⟨hs, hp⟩ : x.signing = none ∧ (working x).any (·.waits) = false := by
    rw [not_or, Bool.not_eq_true, Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at busy; exact busy
  have a := h.1.noSession hs
  have b : (N.party p).working.any (·.waits) = false := hw ▸ hp
  have R := h.1.base.ranges h.2
  refine WP.spec_mono (forget_rust x R hs hp) fun x' ⟨rest, e₁, e₂, e₃⟩ => ?_
  have f : x' = { x with batches := x'.batches, nonces := x'.nonces, attempts := x'.attempts } := by rw [← rest]
  have mk := Marked.forget h.1.marks.1 a b e₁ e₂ e₃
  have M := h.1
  refine ⟨by rw [f]; exact .refl _, by rw [f], Base.mirrors ⟨by rw [f]; exact M.number, by rw [f]; exact M.pieces,
    by rw [f]; exact M.key, ?_, fun y hy => M.batches y ?_, fun m hm => M.nonces m (List.mem_of_mem_filter (e₂ ▸ hm)),
    fun t m' hm => ?_⟩ (by rw [f]; exact hs) (by rw [upd_party, forget_eq a b]; exact a), by simpa using h.2.forget⟩
  · rw [upd_party]
    exact ⟨mk, by rw [forget_eq a b, f]; exact M.marks.2.1, by rw [forget_eq a b, f]; exact hw⟩
  · rw [e₁] at hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
    exact List.fst_mem_of_mem_zipIdx (List.mem_of_mem_filter hz)
  · obtain ⟨l, rfl⟩ := List.getElem?_eq_some_iff.1 hm
    have l' := e₃.length_eq ▸ l
    obtain ⟨u, v, -⟩ := (List.forall₂_iff_get.1 e₃).2 t l l'
    simp only [List.get_eq_getElem] at u v
    have mem := List.getElem_mem l'
    generalize (x.attempts.val.filter (liveAttempt x))[t] = m at u v mem
    obtain ⟨s, hs'⟩ := List.getElem?_of_mem (List.mem_of_mem_filter mem)
    obtain ⟨y, hy, r, hr, q, w⟩ := M.attempts s m hs'
    obtain ⟨lb, eb⟩ := List.getElem?_eq_some_iff.1 hy
    have hy' : x'.batches.val[x'.attempts.val[t].batch.val]? = some y := by
      rw [e₁, v, sieve_place lb (List.any_eq_true.2 ⟨m, mem, by simp⟩), eb]
    have id' : ((N.upd p Note.forget).party p).id t = (N.party p).id s := by
      rw [upd_party, (mk.id hm hy').1, (Marked.id M.marks.1 hs' hy).1, ← u]
    refine ⟨y, hy', r, by rw [id']; exact hr, q, fun i hi => ?_⟩
    have := w i hi
    rw [← u] at this
    exact ⟨this.pieces, this.eta, this.key, this.masked, this.tags⟩
theorem calls_forget (h : Tracks O K p x N st) : nunatak.party.Party.forget x ⦃ x' => Same x x' ∧
    x'.preparing = x.preparing ∧ Follows O K p (change p Note.forget) N st (fun _ _ => True) (.Ok ()) x' fun _ => True ⦄ :=
  WP.spec_mono (forget_tracks h) fun _ ⟨a, b, c⟩ => ⟨a, b, .ok (), _, st, rfl, trivial, c, trivial⟩

end Refine.Nunatak

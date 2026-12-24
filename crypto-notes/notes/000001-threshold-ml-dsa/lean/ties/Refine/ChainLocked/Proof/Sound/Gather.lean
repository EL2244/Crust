import Refine.ChainLocked.Proof.Sound.Parts
/-! # A gather and the rest of the node stay sound -/
noncomputable section
namespace Refine.ChainLocked
open Common Rust Spec Classical
open _root_.Consensus (Suite Proposal Digest quorum)
open Refine.Chain (Listed SignedBy encodeList)
open Refine.Freshet Refine.Freshet.Spec Refine.Freshet.Progress
open Refine.RangeKeys.Spec (cut)
variable [Lock] (S : Suite) (O : Oracles) (C : Scope) (enc : Proposal → Bytes)

/-- The message holds a certificate that passes on its proposal. -/
def Told (m : Bytes) : Prop := ∃ p k c, m = (if k then 2 else 0) :: (enc p ++ c.bytes) ∧ Passes S O C p k c
/-- The signatures stand at the places of the members that made them on the body. -/
def Valid (b : Bytes) (l : List (Option Bytes)) : Prop :=
  l.length = C.s.n ∧ ∀ i σ, l[i]? = some (some σ) → σ.length = 3309 ∧ SignedBy S C.K C.d b i σ
structure KindOk (p : Proposal) (k : Bool) (x : Kind) : Prop where
  (plain : Valid S C (body p k) x.plain) (done : ∀ c ∈ x.done, Passes S O C p k c) (unseen : ∀ m ∈ x.unseen, Told S O C enc m)
structure RowsOk (M : Bytes) (r : Rows) (signed : List (Option Bytes)) : Prop where
  (tab : r.tab = C.tab) (lock : r.tally.lock = 0) (dig : r.tally.dig = digest O C.tab M)
  (settled : Refine.Freshet.Settled O C.s r.tally) (ballots : r.tally.ballots.length = C.s.n) (len : signed.length = C.s.n)
  (long : ∀ σ, some σ ∈ signed → σ.length = 3309)
  (signed : ∀ i, ∀ b ∈ r.tally.ballot (i + 1), ∃ σ, signed[i]? = some (some σ) ∧ SignedBy S C.K C.d (statement C.tab b.check M) i σ)
structure GatherOk (p : Proposal) (g : Gather) : Prop where
  (message : g.message = message C.d p) (rows : RowsOk S O C g.message g.rows g.signed) (kind : ∀ k, KindOk S O C enc p k (g.kind k))
structure EnvOk (e : Env) : Prop where
  (fault : e.fault = false) (out : ∀ m ∈ e.out, Told S O C enc m)
  (notes : ∀ v, ∀ k ∈ e.notes.opened v, ∃ l, C.opened S O k.message l (k.head.drop 64) = some (k.head, k.opened))
variable {S O C enc} {p : Proposal} {g : Gather}

theorem GatherOk.new : GatherOk S O C enc p (.new O C (Spec.message C.d p)) := by
  refine ⟨rfl, ⟨rfl, rfl, rfl, .inl rfl, by simp [Gather.new, Rows.new, Tally.new], by simp [Gather.new], by simp [Gather.new],
    fun i b hb => ?_⟩, fun k => ⟨⟨by simp [Gather.new], fun i σ h => ?_⟩, by simp [Gather.new], by simp [Gather.new]⟩⟩
  · simp only [Gather.new, Rows.new, Tally.new, Tally.ballot, Nat.succ_ne_zero, if_false, List.getElem!_eq_getElem?_getD,
      List.getElem?_replicate] at hb
    split_ifs at hb <;> cases hb
  · simp only [Gather.new, List.getElem?_replicate] at h
    split_ifs at h <;> cases h
theorem GatherOk.set (h : GatherOk S O C enc p g) {k : Bool} {x : Kind} (hx : KindOk S O C enc p k x) :
    GatherOk S O C enc p (g.set k x) :=
  ⟨h.message, h.rows, fun j => by
    by_cases e : j = k
    · subst e; simpa [Gather.set] using hx
    · simpa [Gather.set, Function.update_of_ne e] using h.kind j⟩

theorem content_length {v x : Bytes} {n : ℕ} (h : content v n = some x) : x.length = n := by
  simp only [content] at h
  split_ifs at h with c
  cases h
  simp only [List.length_append, Refine.RangeKeys.Spec.zeros, List.length_replicate]; omega
/-- What a vote that passed its tests holds. -/
theorem test_parts {k : Bool} {M b v : Bytes} {i : ℕ} {x : Held} (h : C.test S k M i b v = some x) : match x with
    | .plain σ => σ.length = 3309 ∧ SignedBy S C.K C.d b i σ
    | .row σ r => σ.length = 3309 ∧ SignedBy S C.K C.d (statement C.tab (r.take 32) M) i σ
    | .share _ => True := by
  simp only [Scope.test] at h
  split_ifs at h
  · obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨c, s⟩ := Option.filter_eq_some_iff.1 hy
    exact ⟨by rw [List.length_take, content_length c]; omega, of_decide_eq_true s⟩
  · obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.1 h; trivial
  · obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨c, s⟩ := Option.filter_eq_some_iff.1 hy
    simp only [unsigned] at c
    split_ifs at c
    exact ⟨content_length c, of_decide_eq_true s⟩

theorem RowsOk.add {M σ v : Bytes} {r y : Rows} {l i} (h : RowsOk S O C M r l) (e : r.add C.s (i + 1) v = .ok y)
    (hl : σ.length = 3309) (hs : SignedBy S C.K C.d (statement C.tab (v.take 32) M) i σ) : RowsOk S O C M y (l.set i (some σ)) := by
  obtain ⟨hi, fresh, b, hb, rfl⟩ := add_parts h.lock h.ballots e
  have got (j : ℕ) : Tally.ballot { r.tally with ballots := r.tally.ballots.set i (some b) } j =
      if j = i + 1 then some b else r.tally.ballot j := by
    simp only [Tally.ballot]
    split_ifs with a c c
    · omega
    · rfl
    · rw [Refine.QuorumLock.get_set (by rw [h.ballots]; omega), if_pos (by omega)]
    · rw [Refine.QuorumLock.get_set (by rw [h.ballots]; omega), if_neg (by omega)]
  refine ⟨h.tab, h.lock, h.dig, h.settled.imp_right (And.imp_right (le_trans · ?_)), by simp [h.ballots], by simp [h.len],
    fun τ hτ => ?_, fun j c hc => ?_⟩
  · refine (List.monotone_filter_right _ fun j hj => ?_).length_le
    obtain ⟨ne, c, hc, k⟩ := of_decide_eq_true hj
    refine decide_eq_true ⟨ne, c, ?_, k⟩
    rw [got, if_neg (by rintro rfl; rw [fresh] at hc; cases hc)]; exact hc
  · rcases List.mem_or_eq_of_mem_set hτ with a | a
    · exact h.long τ a
    · cases a; exact hl
  · rw [got] at hc
    split_ifs at hc with a
    · cases hc
      obtain rfl : j = i := by omega
      exact ⟨σ, by rw [List.getElem?_set_self (by rw [h.len]; exact hi)], hb ▸ hs⟩
    · obtain ⟨τ, e1, e2⟩ := h.signed j c hc
      exact ⟨τ, by rw [List.getElem?_set_ne (by omega)]; exact e1, e2⟩

theorem GatherOk.add (h : GatherOk S O C enc p g) {k : Bool} {i : ℕ} {x : Held} {v : Bytes}
    (t : C.test S k (Spec.message C.d p) i (body p k) v = some x) : GatherOk S O C enc p (g.add C k i x).2 := by
  have t := test_parts t
  cases x with
  | plain σ =>
    refine h.set ⟨⟨by simp [(h.kind k).plain.1], fun j τ e => ?_⟩, (h.kind k).done, (h.kind k).unseen⟩
    rw [List.getElem?_set] at e
    split_ifs at e with a b
    · cases e; exact a ▸ t
    · exact (h.kind k).plain.2 j τ e
  | row σ r =>
    simp only [Gather.add]
    split
    · exact ⟨h.message, h.rows.add ‹_› t.1 (h.message ▸ t.2), h.kind⟩
    · exact h
  | share r =>
    simp only [Gather.add]
    split
    · exact ⟨h.message, h.rows, h.kind⟩
    · exact h

theorem EnvOk.open {e : Env} (h : EnvOk S O C enc e) (view : ℕ) {k : Known} {l}
    (hk : C.opened S O k.message l (k.head.drop 64) = some (k.head, k.opened)) :
    EnvOk S O C enc { e with notes := e.notes.open view k } := by
  refine ⟨h.fault, h.out, fun v y hy => ?_⟩
  simp only [Notes.open, Function.update_apply] at hy
  split_ifs at hy with a
  · cases hy
    cases f : e.notes.opened view with
    | none => exact ⟨l, hk⟩
    | some z => exact h.notes view z f
  · exact h.notes v y hy
theorem EnvOk.settle {e : Env} (h : EnvOk S O C enc e) (view : ℕ) :
    EnvOk S O C enc { e with notes := e.notes.settle view e.now } := by
  refine ⟨h.fault, h.out, fun v y hy => ?_⟩
  simp only [Notes.settle] at hy
  split_ifs at hy
  · cases hy
  · exact h.notes v y hy
theorem EnvOk.openedOn {e : Env} (h : EnvOk S O C enc e) {view M o} (ho : e.notes.openedOn view M = some o) :
    ∃ l, C.opened S O M l (o.1.drop 64) = some o := by
  obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 ho
  obtain ⟨a, b⟩ := Option.filter_eq_some_iff.1 hk
  exact of_decide_eq_true b ▸ h.notes view k a

end Refine.ChainLocked

import StampRelay.StampFormKeys
/-! The live set: pooled, not lapsing, templated at or since the tip, at most 1,000. Every run of it meets the premise Small. -/
namespace LedgerRules.Relay.LiveSet
/-- after a change of the pool: keep what is still pooled, add new templated forms while there is room -/
def grow (L : List Nat) (pooled : Nat → Bool) (T : List Nat) : List Nat :=
  let k := L.filter pooled; k ++ (T.filter (!L.contains ·)).take (1000 - k.length)
theorem grow_le (L : List Nat) (p : Nat → Bool) (T : List Nat) (h : L.length ≤ 1000) : (grow L p T).length ≤ 1000 := by
  have := List.length_filter_le p L
  simp only [grow, List.length_append, List.length_take]; omega
/-- between tips only leaving the pool kills a form -/
theorem grow_keep {L : List Nat} {p : Nat → Bool} {T : List Nat} {k} (m : k ∈ L) (q : p k = true) : k ∈ grow L p T :=
  List.mem_append_left _ (List.mem_filter.2 ⟨m, q⟩)
/-- a form that left the pool is dead, even if a new form has its key in the template -/
theorem grow_dead {L : List Nat} {p : Nat → Bool} {T : List Nat} {k} (m : k ∈ L) (q : p k = false) : k ∉ grow L p T := by
  intro h; rcases List.mem_append.1 h with h | h
  · have := (List.mem_filter.1 h).2; simp [q] at this
  · have := (List.mem_filter.1 (List.mem_of_mem_take h)).2; simp [m] at this
/-- live forms are pooled, if templated ones are -/
theorem grow_pooled {L : List Nat} {p : Nat → Bool} {T : List Nat} (t : ∀ k ∈ T, p k = true) : ∀ k ∈ grow L p T, p k = true := by
  intro k h; rcases List.mem_append.1 h with h | h
  · exact (List.mem_filter.1 h).2
  · exact t k (List.mem_filter.1 (List.mem_of_mem_take h)).1
/-- the template is listable while the live set has room for it -/
theorem grow_tmpl {L : List Nat} {p : Nat → Bool} {T : List Nat} (t : ∀ k ∈ T, p k = true) (r : (L.filter p).length + (T.filter (!L.contains ·)).length ≤ 1000) : ∀ k ∈ T, k ∈ grow L p T := by
  intro k h; by_cases m : k ∈ L
  · exact grow_keep m (t k h)
  · refine List.mem_append_right _ ?_
    rw [List.take_of_length_le (by omega)]; exact List.mem_filter.2 ⟨h, by simp [m]⟩
open StayingRule in
/-- outbidding touches no stamp: while all held members stay pooled and anchors stand, the stamp pool is unchanged (the case of tr_outbid) -/
theorem outbid {α : Type} {mem : α → List Nat} {cl : Nat → Nat} {la : Item α → Nat} {L T : List Nat} {pl : Nat → Bool} {anc : Item α → Bool} {p : Pool α}
    (g : Good mem cl L p) (h : ∀ x ∈ p.l, anc x = true ∧ ∀ k ∈ x.keys, pl k = true) : (stayPool mem cl la (grow L pl T) anc p).l = p.l := by
  apply stay_quiet
  refine List.all_eq_true.2 fun x m => Bool.and_eq_true_iff.2 ⟨(h x m).1, List.all_eq_true.2 fun k mk => ?_⟩
  simpa using grow_keep ((g.2.2.2 x m).2.1 k mk) ((h x m).2 k mk)
open StayingRule in
theorem small_grow {α : Type} {mem : α → List Nat} {cl : Nat → Nat} {L T : List Nat} {pl : Nat → Bool} {anc : Item α → Bool} {p : Pool α} (g : Good mem cl L p) :
    Small (.ex (grow L pl T) anc : Ev α) := grow_le L pl T g.2.2.1
/-- the check: pooled and not lapsing; lk k = last height of mining of form k -/
def sound (lk : Nat → Nat) (h : Nat) (pl : Nat → Bool) (k : Nat) : Bool := pl k && decide (h + 3 ≤ lk k)
theorem live_last {lk h pl} (L T : List Nat) : ∀ k ∈ grow L (sound lk h pl) (T.filter (sound lk h pl)), pl k = true ∧ h + 3 ≤ lk k := fun k m => by
  have := grow_pooled (fun k m => (List.mem_filter.1 m).2) k m; simpa [sound] using this
open StayingRule in
/-- so a cut on the live list, whose last height is a member's, enters with no premise on lapsing -/
theorem cut_live {α : Type} {mem : α → List Nat} {cl lk : Nat → Nat} {L T : List Nat} {pl h} {p : Pool α} {x y : Item α}
    (g : Good mem cl (grow L (sound lk h pl) (T.filter (sound lk h pl))) p) (m : y ∈ p.l) (t : y.u < nw mem y.val)
    (fx : x.aged = false ∧ x.keys = y.keys ∧ mem x.val = y.keys ∧ x.u = y.u ∧ x.w = y.u ∧ (∃ low, x.fee = score y.u low) ∧ x.bytes ≤ 64000 * y.u) (e : ∃ k ∈ y.keys, x.last = lk k) :
    ∃ r, enter mem cl (grow L (sound lk h pl) (T.filter (sound lk h pl))) h p x = .ok r ∧ x ∈ r.1.l := by
  obtain ⟨k, mk, e⟩ := e; obtain ⟨a, b, c, d, f, i, j⟩ := fx
  exact cut_enters g m t ⟨a, b, c, d, f, i, j, e ▸ (live_last L T k ((g.2.2.2 y m).2.1 k mk)).2⟩
open StayingRule in
/-- form 4 lapses at h = 8; at that tip it is dead, the stamp stays on 1..3 and the cut enters -/
theorem tr_lapse : let lk := fun k => if k = 4 then 10 else 50
    go one [.ex (rg 1 4) T, .off 0 (fr (rg 1 4)), .tp (grow [] (sound lk 8 fun _ => true) ((rg 1 4).filter (sound lk 8 fun _ => true))) T Lo, .off 8 (fr [3, 2, 1])] = [[3, 2, 1]] := by decide +kernel
end LedgerRules.Relay.LiveSet
#print axioms LedgerRules.Relay.LiveSet.live_last
#print axioms LedgerRules.Relay.LiveSet.cut_live
#print axioms LedgerRules.Relay.LiveSet.tr_lapse
#print axioms LedgerRules.Relay.LiveSet.outbid
#print axioms LedgerRules.Relay.LiveSet.small_grow
#print axioms LedgerRules.Relay.LiveSet.grow_le
#print axioms LedgerRules.Relay.LiveSet.grow_keep
#print axioms LedgerRules.Relay.LiveSet.grow_dead
#print axioms LedgerRules.Relay.LiveSet.grow_pooled
#print axioms LedgerRules.Relay.LiveSet.grow_tmpl

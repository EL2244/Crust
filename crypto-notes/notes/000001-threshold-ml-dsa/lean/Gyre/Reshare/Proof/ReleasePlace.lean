import Gyre.Reshare.Proof.ReleaseKey
/-! # The places of sets in a batch that has locked -/
noncomputable section
namespace Gyre.Reshare
open Common Gyre.Circuit Classical Finset Polynomial
open Gyre.Engine (Setup Party Poly Rows Header Event View Members Plan Statement Coins Suite Note Ext opensOf Twin opensFrom keyVec
  serve_notes chain consumed addCalls nodup_eraseDups)
open Gyre.Engine (spend sign_after readyIn prepareAll notesBefore_eq_sum chain_spending spendFacts kind_of_note hole_batch sign_eq)
variable {p : Setup} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {ω : Coins p} {s : State p}

/-- The program in the clear after a whole transcript. -/
abbrev clearNode (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) (ω : Coins p) (sid : Sid p) : View p → Plan Fq :=
  fun V => (sharing Γ H E ω sid V).1.map (eval 0)
theorem clearNode_front (G : Γ.Good) (ω : Coins p) (sid : Sid p) (V : View p) : (clearNode Γ H E ω sid V).front =
    ((skeleton Γ H E sid V).1.front.1, (polys Γ H E ω sid V).map (eval 0), (skeleton Γ H E sid V).1.front.2.2) := by
  rw [skeleton_bare G ω, Plan.front_map, Plan.front_map]
theorem readyOf_walk (ω : Coins p) {name : Name p} {w B r : ℕ} {M : Members p} (D : Finset (Party p)) (h : Party p → Option (Header p))
    (V₀ : View p) (L : Finset (Party p)) :
    readyOf (Γ := Γ) E ω ⟨(⟨.sign name w B, r⟩, M), .dealt D h :: V₀, L⟩ = readyIn ((Engine.walk (prepareAll Γ (E name.plain.rho)
      (min B ((size (⟨.sign name w B, r⟩, M) D - 2944) / Γ.len)) (tapeClear ω (⟨.sign name w B, r⟩, M) D h)) V₀).getD []) := by
  unfold readyOf readyIn prepareAll
  simp only [Name.plain]
  congr 1; funext c; cases c <;> rfl
/-- What signing spends after the lock at L. -/
def spending (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) (ω : Coins p) (name : Name p) (w B r : ℕ) (M : Members p) (L : View p)
    (n : ℕ) : Plan Fq := spend Γ H (.of (name.key.1, E name.key.1) name.key.2) name.key.2 (fun i => (keyPoly Γ H E ω name i).eval 0) w n none
      (readyOf E ω ⟨(⟨.sign name w B, r⟩, M), L, ∅⟩)
theorem spending_spec (G : Γ.Good) (ω : Coins p) {name : Name p} {w B r M L} (a : LockedAt Γ H E (⟨.sign name w B, r⟩, M) L) :
    ∃ n, (∀ U, clearNode Γ H E ω (⟨.sign name w B, r⟩, M) (L ++ U) = ((spending Γ H E ω name w B r M L n).run U).1) ∧
      (∀ U, consumed (clearNode Γ H E ω (⟨.sign name w B, r⟩, M)) (L ++ U) =
        consumed (fun V : View p => ((spending Γ H E ω name w B r M L n).run V).1) U) ∧
      ∀ U, TrueView Γ H E ω (⟨.sign name w B, r⟩, M) (L ++ U) → (spending Γ H E ω name w B r M L n).True U := by
  obtain ⟨D, h, W, o, rfl, -⟩ := lock_shown rfl a
  have lk := clear_locks G ω a (by simp) fun i => ((⟨.sign name w B, r⟩ : Task p).name.elim 0 (keyPoly Γ H E ω) i).eval 0
  obtain ⟨-, after⟩ := sign_after (name := name.plain) (h := lk)
  rw [← readyOf_walk ω D h _ ∅] at after
  have ec := clear_eq (H := H) (E := E) G ω (⟨.sign name w B, r⟩, M) D h
  refine ⟨2 * min B ((size (⟨.sign name w B, r⟩, M) D - 2944) / Γ.len), fun U => ?_, fun U => ?_, fun U tv => ?_⟩
  · have h1 := congrArg Prod.fst (after U).1
    have h2 := congrArg Prod.fst (ec (W ++ [.shown o] ++ U))
    exact h2.symm.trans h1
  · have := (after U).2
    rw [notesBefore_eq_sum, notesBefore_eq_sum] at this
    refine Eq.trans ?_ this
    rw [consumed, List.cons_append, List.length_cons, sum_range_succ']
    simp only [List.take_succ_cons, List.take_zero]
    have e0 : (clearNode Γ H E ω (⟨.sign name w B, r⟩, M) []).front.2.2.length = 0 := rfl
    rw [e0, add_zero]
    exact sum_congr rfl fun i _ => congrArg (fun c : Plan Fq => c.front.2.2.length) (congrArg Prod.fst (ec _)).symm
  · have tv : (clear Γ H E ω (⟨.sign name w B, r⟩, M) D h fun i =>
      ((⟨.sign name w B, r⟩ : Task p).name.elim 0 (keyPoly Γ H E ω) i).eval 0).True (W ++ [.shown o] ++ U) := tv
    have e₁ := congrArg Prod.fst (after []).1
    rw [List.append_nil] at e₁
    exact (congrArg (fun c : Plan Fq => c.True U) e₁).mp tv.suffix
/-- No note lies on a set's places after the first. -/
theorem chain_quiet (G : Γ.Good) (ω : Coins p) {name : Name p} {w B r M V₀} (hl : (skeleton Γ H E (⟨.sign name w B, r⟩, M) V₀).2 = true)
    (hn : (skeleton Γ H E (⟨.sign name w B, r⟩, M) V₀).1.front.2.2 ≠ []) {e}
    (he : e ∈ chain (clearNode Γ H E ω (⟨.sign name w B, r⟩, M)) Γ.joint V₀) (hne : e.1 ≠ V₀) :
    (skeleton Γ H E (⟨.sign name w B, r⟩, M) e.1).1.front.2.2 = [] := by
  obtain ⟨L, ⟨U, rfl⟩, a⟩ := exists_lockedAt hl
  obtain ⟨n, h1, -⟩ := spending_spec G ω a
  rw [chain_spending h1] at he
  obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
  have f := fun U => congrArg (·.2.2) (clearNode_front (H := H) (E := E) G ω (⟨.sign name w B, r⟩, M) (L ++ U))
  simp only [h1] at f
  rw [← f] at hn ⊢
  exact ((spendFacts p Γ G H _ _ _ w n _ U).1 hn).2.2 e' he' fun h => hne (by rw [h])
theorem unlocked_note (sid : Sid p) (V : View p) (h : (skeleton Γ H E sid V).2 = false) :
    (skeleton Γ H E sid V).1.front.2.2 = [] := by
  rcases V with _ | ⟨e, V⟩
  · rfl
  cases e <;> try rfl
  rcases sid with ⟨⟨c | ⟨name, w, B⟩ | ⟨old, new⟩, r⟩, M⟩ <;> simp only [skeleton, program] at h ⊢ <;> split_ifs at h ⊢
  · exact (hole_batch _ _).notes _ V h
  · rw [Plan.stop_run]; rfl
  · rw [sign_eq] at h ⊢; exact (hole_batch _ _).notes _ V h
  · rw [Plan.stop_run]; rfl
  · rcases moveRest_run (gifts (S := PUnit) new 0 0) V with ⟨-, a⟩ | ⟨-, a⟩ | ⟨-, a⟩ | ⟨-, -, -, a⟩ <;>
      exact congrArg (fun y : Plan PUnit × Bool => y.1.front.2.2) a
  · rw [Plan.stop_run]; rfl
/-- A place with a note that a member has passed was released. -/
theorem Basic.passed_first (B : Basic Γ H E ω s) {sid : Sid p} (fit : sid.1.Fit) {j x} (hx : s.member sid j = some x) {V e}
    (hV : V ++ [e] <+: x.view) (hn : (skeleton Γ H E sid V).1.front.2.2 ≠ []) :
    (sid, V, (skeleton Γ H E sid V).1.front.2.2.length) ∈ s.first := by
  have hl : (skeleton Γ H E sid V).2 = true := by
    by_contra h; exact hn (unlocked_note sid V (by simpa using h))
  have k3 := kind_of_note hn
  have := B.fits sid j x V e hx (by rintro rfl; exact hn rfl) hV
  rw [k3] at this
  cases e <;> simp only [Event.kind] at this <;> try omega
  obtain ⟨P, -, -, hP⟩ := B.shown sid j x V _ hx hV
  obtain ⟨i, hi⟩ := card_pos.1 (lt_of_lt_of_le (Nat.succ_pos _)
    (honest_many fit.com (fun i hi _ => (B.listed hx).2.1 i (mem_filter.1 hi).2.1) hP))
  obtain ⟨hi, hC⟩ := mem_sdiff.1 hi
  obtain ⟨k, hk⟩ := B.released _ _ _ _ ((mem_filter.1 hi).2.2.resolve_left hC) hl
  rwa [← (B.first.2 _ _ _ hk).2.1]
/-- At the first release of a place, the attempts that earlier releases began are those of the notes before it. -/
theorem count_consumed (G : Γ.Good) (B : Basic Γ H E ω s) (hL : ¬ Lucky Γ H E ω s) {sid : Sid p} (fit : sid.1.Fit) {j x}
    (hx : s.member sid j = some x) (hn : (skeleton Γ H E sid x.view).1.front.2.2 ≠ []) (hf : ¬ ∃ k, (sid, x.view, k) ∈ s.first) :
    ((s.first.filter (·.1 = sid)).map (·.2.2)).sum = consumed (clearNode Γ H E ω sid) x.view := by
  let len (V : View p) := (skeleton Γ H E sid V).1.front.2.2.length
  have e1 : (s.first.filter (·.1 = sid)).map (·.2.2) = ((s.first.filter (·.1 = sid)).map (·.2.1)).map len := by
    rw [List.map_map]
    refine List.map_congr_left fun y hy => ?_
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hy
    obtain rfl : y.1 = sid := by simpa using h2
    exact (B.first.2 y.1 y.2.1 y.2.2 h1).2.1
  have nd : ((s.first.filter (·.1 = sid)).map (·.2.1)).Nodup := by
    refine List.Nodup.map_on (fun y hy y' hy' e => ?_) ((List.Nodup.of_map _ B.first.1).filter _)
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hy
    obtain ⟨h3, h4⟩ := List.mem_filter.1 hy'
    exact List.inj_on_of_nodup_map B.first.1 h1 h3 (Prod.ext (by simp_all) e)
  have e2 : consumed (clearNode Γ H E ω sid) x.view = ∑ V ∈ (range x.view.length).image (x.view.take ·), len V := by
    rw [sum_image fun a ha b hb e => by
      have := congrArg List.length e
      simp only [List.length_take] at this
      have := mem_range.1 ha; have := mem_range.1 hb; omega]
    exact sum_congr rfl fun i _ => by rw [clearNode_front G]
  rw [e1, e2, ← List.sum_toFinset _ nd]
  refine sum_subset (fun V hV => ?_) fun V hV hV' => ?_
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hV)
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hy
    obtain rfl : y.1 = sid := by simpa using h2
    obtain ⟨-, -, j', v, hs⟩ := B.first.2 y.1 y.2.1 y.2.2 h1
    obtain ⟨x', hx', hV', hk, -⟩ := B.said _ _ _ hs
    have hne : y.2.1 ≠ x.view := fun e => hf ⟨y.2.2, e ▸ h1⟩
    rcases B.agree G hL fit hx' hx hV' List.prefix_rfl (hk.elim .inl fun h => .inr (.inl h))
      (.inl (kind_of_note hn)) with h | ⟨U, hU⟩
    · refine mem_image.2 ⟨y.2.1.length, mem_range.2 (lt_of_le_of_ne h.length_le fun e => hne (h.eq_of_length e)), ?_⟩
      exact (List.prefix_iff_eq_take.1 h).symm
    · cases U with
      | nil => exact absurd (by simpa using hU.symm) hne
      | cons e U =>
        exact absurd ⟨_, B.passed_first fit hx' (e := e) (List.IsPrefix.trans ⟨U, by simpa using hU⟩ hV') hn⟩ hf
  · by_contra h0
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hV
    have hi := mem_range.1 hi
    refine hV' (List.mem_toFinset.2 (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨B.passed_first fit hx (e := x.view[i]) ?_
      fun h => h0 (by simp only [h]; rfl), by simp⟩, rfl⟩))
    rw [← List.take_succ_eq_append_getElem]
    exact List.take_prefix _ _
end Gyre.Reshare

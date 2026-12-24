import MoulinUnaided.Witness.Adaptive
/-! # The phases of the relay's run -/
noncomputable section
namespace MoulinUnaided.Adaptive.Witness
open Common Common.Threshold Moulin Finset Classical Function
open IdealSigner (Oracle)
open MoulinUnaided.Witness (table mem_unif pick0 pick_table)
variable {c : RS caps} {ok : Command τ' → Prop} {bad : Finset ℕ} {R : ℕ} {k : ℕ → ℕ} {P : Pub}

/-- A pass, by the form of the board after it. -/
theorem can_pass (S : St ok c bad R k P) {i : ℕ} (hi : i ∉ bad) {p : Place} (hp : p.isCheck) {T : Finset ℕ} (e : P.set p.name = some T)
    (m : i ∈ T) (full : ∀ j ∈ T, j ∉ bad → (j, p) ∈ c.shared.1.sent ∧ (c.shared.1.counted j p.ctx).isSome) (z : c.shared.1.tally i p = 0)
    {L K} (h : Board.opens { c.shared.1 with passed := insert (i, p) c.shared.1.passed } c.log.Corrupt (weightsOf table p) 0 p =
      { c.shared.1 with passed := insert (i, p) c.shared.1.passed, listed := L, kept := K })
    (hL : ∀ t, (c.shared.1.listed t).isSome → (L t).isSome) :
    Can (go i 0 (.inr (.go p))) c fun _ c' => St ok c' bad R k { P with kept := K } ∧ Up c c' ∧ (i, p) ∈ c'.shared.1.passed ∧
      c'.shared.1.listed = L := by
  refine (can_test S hi hp e m full z).mono fun _ c' ⟨h1, h2, h3, h4⟩ => ?_
  rw [h] at h1
  refine ⟨⟨h3, h4, h1 ▸ S.sent, h1 ▸ S.counted, by rw [h1, ← S.pub]; rfl, by rw [h1]; exact S.waits⟩, ⟨h2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by rw [h1]; exact .inl rfl, by rw [h1]⟩
  all_goals rw [h1]
  exacts [Set.subset_insert .., fun _ _ _ => id, fun _ _ _ => id, hL]
theorem can_solo {sid : ℕ} {x : Keyed} (S : St ok c bad R k P) (h0 : 0 ∉ bad) (h1 : 1 ∈ bad) (ex : P.keyed sid = some x)
    (eS : x.S = {0, 1}) (hk : k 0 ≤ 10 * sid) (nk : P.kept sid = none) (rm : #P.begun ≤ 1) {y : Key × Auth × Vec 5 ℤ}
    (hy : x.old.elim (some (key0, 0, dqOf 0 0)) (fun o => (P.kept o).map fun y => (y.1, 0, dqOf 0 0)) = some y) :
    Can (solo sid) c fun _ c' => St ok c' bad R (update k 0 (10 * sid + 10)) { P with kept := update P.kept sid y } ∧ Up c c' ∧
      (c'.shared.1.listed sid).isSome := by
  have e : P.set (true, sid) = some {0, 1} := by simp [Pub.set, ex, eS]
  have m : 0 ∈ ({0, 1} : Finset ℕ) := by simp
  have only {Q : ℕ → Prop} (h : Q 0) : ∀ j ∈ ({0, 1} : Finset ℕ), j ∉ bad → Q j := fun j hj n => by
    rcases mem_insert.1 hj with rfl | hj
    · exact h
    · exact absurd (mem_singleton.1 hj ▸ h1) n
  refine (can_msg S h0 (p := .first sid) rfl e m trivial (by simpa [base, Place.ctx] using hk) rfl rm).then fun _ c₁ ⟨S₁, U₁, a₁⟩ => ?_
  refine (can_msg S₁ h0 (p := .seed sid 0 0) rfl e m a₁ (by simp [base, Place.ctx]) rfl rm).then fun _ c₂ ⟨S₂, U₂, a₂⟩ => ?_
  refine (can_msg S₂ h0 (p := .seedCheck ⟨sid, 0, 0, 0⟩) rfl e m a₂ (by simp [base, Place.ctx]) rfl rm).then fun _ c₃ ⟨S₃, U₃, a₃⟩ => ?_
  refine (can_guess S₃ h0 (p := .seedCheck ⟨sid, 0, 0, 0⟩) rfl e m (only a₃) (by simp)).then fun _ c₄ ⟨S₄, U₄, a₄, z₄, _⟩ => ?_
  obtain ⟨L, hL, hL', hL''⟩ : ∃ L, Board.opens { c₄.shared.1 with passed := insert (0, .seedCheck ⟨sid, 0, 0, 0⟩) c₄.shared.1.passed }
      c₄.log.Corrupt (weightsOf table (.seedCheck ⟨sid, 0, 0, 0⟩)) 0 (.seedCheck ⟨sid, 0, 0, 0⟩) =
      { c₄.shared.1 with passed := insert (0, .seedCheck ⟨sid, 0, 0, 0⟩) c₄.shared.1.passed, listed := L, kept := c₄.shared.1.kept } ∧
      (∀ t, (c₄.shared.1.listed t).isSome → (L t).isSome) ∧ (L sid).isSome := by
    simp only [Board.opens]
    split
    · have : update c₄.shared.1.keyed sid ((c₄.shared.1.keyed sid).map (·.raise c₄.log.Corrupt 0)) = c₄.shared.1.keyed := by
        simp only [raise_zero, Option.map_id']; exact update_eq_self ..
      refine ⟨_, by simp only [this]; rfl, fun t h => ?_, by simp⟩
      by_cases c : t = sid
      · simp [c]
      · simpa [update_of_ne c] using h
    · rename_i n; exact ⟨_, rfl, fun _ => id, Option.isSome_iff_ne_none.2 n⟩
  refine (can_pass S₄ h0 (p := .seedCheck ⟨sid, 0, 0, 0⟩) rfl e m (only ⟨U₄.sent a₃, a₄⟩) z₄ hL hL').then fun _ c₅ ⟨S₅, U₅, a₅, l₅⟩ => ?_
  rw [show c₄.shared.1.kept = P.kept from congrArg Pub.kept S₄.pub] at S₅
  refine (can_msg S₅ h0 (p := .opened ⟨sid, 0, 0, 0⟩ _ _) rfl e m a₅ (by simp [base, Place.ctx]) rfl rm).then fun _ c₆ ⟨S₆, U₆, a₆⟩ => ?_
  refine (can_oracle _).then ?_; rintro _ _ ⟨rfl, rfl⟩
  refine (can_oracle _).then ?_; rintro _ c₆ ⟨rfl, rfl⟩
  refine (can_msg S₆ h0 (p := .lastCheck ⟨sid, 0, 0, 0⟩ _ _ 0 (bitsOf (true, true)) 0) rfl e m a₆ (by simp [base, Place.ctx]) rfl rm).then
    fun _ c₇ ⟨S₇, U₇, a₇⟩ => ?_
  refine (can_guess S₇ h0 (p := .lastCheck ⟨sid, 0, 0, 0⟩ _ _ 0 (bitsOf (true, true)) 0) rfl e m (only a₇) (by simp)).then fun _ c₈ ⟨S₈, U₈, a₈, z₈, _⟩ => ?_
  have k₈ : c₈.shared.1.kept = P.kept := congrArg Pub.kept S₈.pub
  have x₈ : c₈.shared.1.keyed = P.keyed := congrArg Pub.keyed S₈.pub
  refine (can_pass S₈ h0 (p := .lastCheck ⟨sid, 0, 0, 0⟩ _ _ 0 (bitsOf (true, true)) 0) rfl e m (only ⟨U₈.sent a₇, a₈⟩) z₈ (L := c₈.shared.1.listed) (K := update P.kept sid y) ?_ fun _ => id).mono
    fun _ c₉ ⟨S₉, U₉, _, _⟩ => ⟨by simpa [base, Place.ctx, add_assoc] using S₉,
      U₁.trans (U₂.trans (U₃.trans (U₄.trans (U₅.trans (U₆.trans (U₇.trans (U₈.trans U₉))))))),
      U₉.listed _ (U₈.listed _ (U₇.listed _ (U₆.listed _ (l₅ ▸ hL''))))⟩
  have acc : Accepted (bitsOf (true, true)) 0 := ⟨rfl, rfl, fun _ => by simp [q]⟩
  simp only [Board.opens, k₈, x₈, nk, ex, if_true, Option.bind_some, if_pos acc]
  rw [← hy]; rfl

theorem can_agree (S : St ok c bad R k P) {i : ℕ} (hi : i ∉ bad) {x : Command τ'} (o : ok x) {t : Told} {new : Bool}
    (hx : act caps table c.log.Corrupt i R c.shared.1 (.inl x) = ([], c.shared.1.agree c.log.Corrupt i R t new))
    (h : new = false → ∀ o ∈ t.old, (i, o.1) ∈ c.shared.1.stored ∧ c.shared.1.hold o.1 = some o.2) :
    Can (go i R (.inl x)) c fun _ c' => St ok c' bad (R + 1) k P ∧ Up c c' ∧ c'.log.Started i R x ∧
      (new = false → (i, t) ∈ c'.shared.1.agreed) ∧ ((new = true ∨ t.old = none) → c'.shared.1.waits i R = some t) := by
  refine (can_go S hi (.inl x) fun _ e => by cases e; exact ⟨rfl, o⟩).mono fun _ c' ⟨h1, h2, h3, h4⟩ => ?_
  have up (j n t') (z : c.shared.1.waits j n = some t') : update c.shared.1.waits i (update (c.shared.1.waits i) R (some t)) j n = some t' := by
    by_cases ej : j = i
    · subst ej
      have : n ≠ R := (S.waits _ _ _ z).ne
      simpa only [update_self, update_of_ne this] using z
    · simpa only [update_of_ne ej] using z
  have lt (j n t') (z : update c.shared.1.waits i (update (c.shared.1.waits i) R (some t)) j n = some t') : n < R + 1 := by
    by_cases en : n = R
    · omega
    · by_cases ej : j = i
      · subst ej; simp only [update_self, update_of_ne en] at z; exact (S.waits _ _ _ z).trans (Nat.lt_succ_self _)
      · simp only [update_of_ne ej] at z; exact (S.waits _ _ _ z).trans (Nat.lt_succ_self _)
  rw [hx] at h1 h2
  simp only [Board.agree, if_neg fun z => hi ((S.cor i).1 z)] at h1
  have st : c'.log.Started i R x := h2 ▸ ⟨(), [], List.mem_cons_self⟩
  cases new with
  | true =>
    simp only [if_true] at h1
    exact ⟨⟨h3, h4, h1 ▸ S.sent, h1 ▸ S.counted, by rw [h1, ← S.pub]; rfl, by rw [h1]; exact lt⟩, ⟨h2 ▸ later_add _ _, by rw [h1], by rw [h1], by rw [h1], by rw [h1],
      by rw [h1]; exact fun _ _ _ => id, by rw [h1]; exact up, by rewrite [h1]; exact fun _ => id⟩, st, by simp, fun _ => by rw [h1]; simp⟩
  | false =>
    simp only [Bool.false_eq_true, if_false, if_pos (h rfl)] at h1
    refine ⟨⟨h3, h4, h1 ▸ S.sent, h1 ▸ S.counted, by rw [h1, ← S.pub]; rfl, ?_⟩, ⟨h2 ▸ later_add _ _, by rw [h1], by rw [h1], by rw [h1],
      by rw [h1]; exact Set.subset_insert .., by rw [h1]; exact fun _ _ _ => id, ?_, by rewrite [h1]; exact fun _ => id⟩, st,
      fun _ => by rw [h1]; exact .inl rfl, fun z => ?_⟩
    · rw [h1]; dsimp only; split; exacts [lt, fun j n t' z => (S.waits _ _ _ z).trans (Nat.lt_succ_self _)]
    · rw [h1]; dsimp only; split; exacts [up, fun _ _ _ => id]
    · rw [h1]; simp [z.resolve_left (by simp)]
theorem can_store (S : St ok c bad R k P) {i run : ℕ} (hi : i ∉ bad) {t : Told} (w : c.shared.1.waits i run = some t) (m : i ∈ t.c.parties)
    {x y} (ex : P.keyed t.sid = some x) (f : c.shared.1.Fits t x) (ky : P.kept t.sid = some y) :
    Can (go i run (.inr .store)) c fun _ c' => St ok c' bad R k P ∧ Up c c' ∧ (i, t.sid) ∈ c'.shared.1.stored ∧
      c'.log.Noted i run (.key y.1) := by
  refine (can_go S hi (.inr .store) fun _ e => by cases e).mono fun _ c' ⟨h1, h2, h3, h4⟩ => ?_
  have e1 : c.shared.1.keyed t.sid = some x := (congrFun (congrArg Pub.keyed S.pub) _).trans ex
  have e2 : c.shared.1.kept t.sid = some y := (congrFun (congrArg Pub.kept S.pub) _).trans ky
  simp only [act, Board.store, w] at h1 h2
  rw [if_pos ⟨fun z => hi ((S.cor i).1 z), m, ⟨x, e1, f⟩, by simp [e2]⟩] at h1 h2
  exact ⟨⟨h3, h4, h1 ▸ S.sent, h1 ▸ S.counted, by rw [h1, ← S.pub]; rfl, by rw [h1]; exact S.waits⟩, ⟨h2 ▸ later_add _ _, by rw [h1], by rw [h1],
    by rw [h1]; exact Set.subset_insert .., by rw [h1], by rw [h1]; exact fun _ _ _ => id, by rw [h1]; exact fun _ _ _ => id,
    by rewrite [h1]; exact fun _ => id⟩, by rw [h1]; exact .inl rfl, h2 ▸ ⟨_, (), _, List.mem_cons_self, by simp [e2]⟩⟩
theorem can_keying (S : St ok c bad R k P) {t : Told} (st : c.shared.1.KeyStarts c.log.Corrupt caps t) :
    Can (look (.keying t (fun _ => 0, 0) 0)) c fun _ c' => ∃ x : Keyed, x.old = t.old.map (·.1) ∧ x.S = t.S ∧ x.c = t.c ∧
      St ok c' bad R k { P with keyed := update P.keyed t.sid (some x), count := P.count + if x.old = none then (1, 0, 0) else (0, 1, 0) } ∧
      Up c c' := by
  obtain ⟨z, hz⟩ := (fixed table (truth.keying t c.log.Corrupt (fun _ => 0, 0) 0 c.shared.2)).support_nonempty
  obtain ⟨a1, a2, a3, -⟩ := real_keying z hz
  refine (can_look (.keying t (fun _ => 0, 0) 0) (r := ((), c.shared.1.keyStart t.sid z.1, z.2)) ?_).mono ?_
  · rw [show c.shared = (c.shared.1, c.shared.2) from rfl]; simp only [answer, if_pos st, Hop.fixed_map]
    exact (PMF.mem_support_map_iff ..).2 ⟨z, hz, rfl⟩
  · rintro _ _ ⟨-, rfl⟩
    exact ⟨z.1, a1, a2, a3, { S with pub := by rw [← S.pub]; rfl }, { Up.refl c with }⟩
theorem can_batch (S : St ok c bad R k P) {h : Holding τ} (hh : c.shared.1.hold 1 = some h) (st : c.shared.1.Starts caps 0 h {2, 3}) :
    Can (look (.batch 0 1 {2, 3} .small (fun _ => 0, 0) 0 0)) c fun _ c' => ∃ f : (ℕ → Part) × BatchShare, St ok c' bad R k { P with
      batch := update P.batch 0 (some ⟨1, {2, 3}, .small, 0, fun _ => pubDigits .small 0 0, f.1, f.2⟩), count := P.count + (0, 0, 1) } ∧
      Up c c' := by
  obtain ⟨z, hz⟩ := (fixed table (truth.batch c.shared.1 0 1 h.key {2, 3} (({2, 3} : Finset ℕ).filter (¬ c.log.Corrupt ·)) .small (fun _ => 0, 0) 0 0
    c.shared.2)).support_nonempty
  have e : z.1 = ⟨1, {2, 3}, .small, 0, fun _ => pubDigits .small 0 0, z.1.part, z.1.rest⟩ := by
    obtain ⟨_, -, hz⟩ := (PMF.mem_support_bind_iff ..).1 hz
    obtain ⟨_, -, hz⟩ := (PMF.mem_support_bind_iff ..).1 hz
    cases (PMF.mem_support_pure_iff ..).1 hz; rfl
  refine (can_look (.batch 0 1 {2, 3} .small (fun _ => 0, 0) 0 0) (r := ((), c.shared.1.start 0 z.1, z.2)) ?_).mono ?_
  · rw [show c.shared = (c.shared.1, c.shared.2) from rfl]; simp only [answer, hh, if_pos st, Hop.fixed_map]
    exact (PMF.mem_support_map_iff ..).2 ⟨z, hz, rfl⟩
  · rintro _ _ ⟨-, rfl⟩
    exact ⟨(z.1.part, z.1.rest), { S with pub := by rw [← S.pub, ← e]; rfl }, { Up.refl c with }⟩
end MoulinUnaided.Adaptive.Witness

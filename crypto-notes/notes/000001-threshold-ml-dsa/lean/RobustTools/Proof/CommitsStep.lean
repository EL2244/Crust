import RobustTools.Proof.CommitsPut
/-! One act of the caller: calls of the hash, roots, lists, openings and entries that are given. -/
noncomputable section
namespace RobustTools.Proof.Commit
open Finset Function Classical Common Committing
open scoped ENNReal
variable {H : Type} [Fintype H] {S : Committing H}

section Acts
variable {s : S.State} {κ : S.Key} {j : H} {x : S.Seat}
omit [Fintype H] in
theorem reveal_no {ρ} (h : ∀ x, s.seat κ j = some x → ¬ (x.root = none ∧ ¬ x.gone)) : s.reveal κ j ρ = (none, s) := by
  unfold State.reveal; split
  · exact if_neg (h _ ‹_›)
  · rfl
omit [Fintype H] in
theorem reveal_yes {ρ} (h : s.seat κ j = some x) (c : x.root = none ∧ ¬ x.gone) :
    s.reveal κ j ρ = (some (x.m, x.salt), s.put κ j { x with root := some ρ, full := s.Others κ x.frame.P j }) := by
  simp only [State.reveal, h, if_pos c]
omit [Fintype H] in
theorem give_no (h : ∀ x, s.seat κ j = some x → ¬ s.freed x.frame.blind) : s.give κ j = (none, s) := by
  unfold State.give; split
  · exact if_neg (h _ ‹_›)
  · rfl
omit [Fintype H] in
theorem give_yes (h : s.seat κ j = some x) (c : s.freed x.frame.blind) : s.give κ j = (some x.m, s.put κ j { x with gone := True }) := by
  simp only [State.give, h, if_pos c]
theorem test_no {b E} (h : ∀ x ρ, s.seat κ j = some x → x.root = some ρ → ¬ (¬ x.listed ∧ ¬ x.gone)) : s.test κ b j E = pure (none, s) := by
  unfold State.test; split
  · split
    · exact if_neg (h _ _ ‹_› ‹_›)
    · rfl
  · rfl
theorem test_yes {b E ρ} (h : s.seat κ j = some x) (r : x.root = some ρ) (c : ¬ x.listed ∧ ¬ x.gone) : s.test κ b j E =
    (fun ok => (some (ok ∧ (b → s.May κ x)), s.put κ j { x with listed := True })) <$> fits κ x.frame ρ (update E j (x.m, x.salt)) := by
  unfold State.test; simp only [h]; split
  · rename_i ρ' r'; obtain rfl := Option.some.inj (r'.symm.trans r); exact if_pos c
  · rename_i r'; simp [r] at r'
end Acts

namespace Pub
omit [Fintype H] in
theorem state_seat {p : Pub S} {w κ j y} : (p.state w).seat κ j = some y ↔ ∃ x, p.seat κ j = some x ∧ p.fill w κ j x = y :=
  Option.map_eq_some_iff
/-- No root is lost yet, and no salt is hit. -/
def Good (p : Pub S) (T : Tb S) (w : Draws S) : Prop := ¬ p.Zero T w ∧ ¬ p.Hit T w
/-- From each sound state with room for `r` more digests, the rest of the run loses with chance at most `c`. -/
def After {β : Type} (g : β × St S → Draws S → ℝ≥0∞) (r A : ℕ) (c : ℝ≥0∞) : Prop := (∀ y w, g y w ≤ 1) ∧
  ∀ y (p : Pub S) T, p.Inv → p.Clean T → (p.Seen T).encard + r ≤ A → p.Small (p.Good T) (fun w => g (y, p.state w, p.table T w) w) c
/-- The chance to lose at the act `x` or later. -/
def next (p : Pub S) (T : Tb S) (x : S.Act S.Goal) (g : x.Ans (Sums S) × St S → Draws S → ℝ≥0∞) (w : Draws S) : ℝ≥0∞ :=
  mean (eager w x (p.state w, p.table T w)) fun y => if Wrong x (p.state w, p.table T w) y.1 then 1 else g y w

variable {p : Pub S} {T : Tb S} {κ : S.Key} {j : H} {r A : ℕ} {c : ℝ≥0∞} (inv : p.Inv) (clean : p.Clean T)
include clean in
theorem calls {β : Type} (q : S.Code β) {a b : ℕ} (ha : q.Calls isLeaf a) (hb : q.Calls isTop b)
    (size : (p.Seen T).encard + (a + (Fintype.card H + 1) * b + r : ℕ) ≤ A) {g : β × Tb S → Draws S → ℝ≥0∞} (g1 : ∀ y w, g y w ≤ 1)
    (hg : ∀ y ∈ (lawWith p.pub q T).support, p.Clean y.2 → (p.Seen y.2).encard + r ≤ A →
      p.Small (p.Good y.2) (fun w => g (y.1, p.table y.2 w) w) c) :
    p.Small (p.Good T) (fun w => mean (lawWith (rom S) q (p.table T w)) fun y => g y w)
      (c + (a + b) * (A / Fintype.card S.Dg) + a / Fintype.card S.Salt) :=
  run q ha hb clean.tidy size g1 fun y hy t s => (hg y hy t.2.1 s).mono le_rfl fun _ _ x => ⟨⟨fun z => x.1 (zero_tidy t z), x.2⟩, le_rfl⟩

theorem mean_host (x : S.Act S.Goal) (s : St S) (G : x.Ans (Sums S) × St S → ℝ≥0∞) :
    mean (host False x s) G = mean (lawWith (rom S) (steps False x s.1) s.2) fun r => G (r.1.1, r.1.2, r.2) := mean_map ..

include inv clean
theorem step_hash (z : S.Hash) {g} (hg : After g r A c)
    (size : (p.Seen T).encard + ((isLeaf z).toNat + (Fintype.card H + 1) * (isTop z).toNat + r : ℕ) ≤ A) :
    p.Small (p.Good T) (p.next T (.hash z) g)
      (c + ((isLeaf z).toNat + (isTop z).toNat) * (A / Fintype.card S.Dg) + (isLeaf z).toNat / Fintype.card S.Salt) := by
  refine (calls clean (call z) ⟨le_rfl, fun _ => trivial⟩ ⟨le_rfl, fun _ => trivial⟩ size (g := fun y w => g (y.1, p.state w, y.2) w)
    (fun _ _ => hg.1 ..) fun y _ => hg.2 y.1 p y.2 inv).mono le_rfl fun w _ x => ⟨x, le_of_eq ?_⟩
  exact (mean_host ..).trans ((mean_lawWith_map ..).trans (mean_congr _ fun _ _ => if_neg id))

omit inv clean in
/-- An act that changes a seat, shows `φ` and makes no call. -/
theorem step_seat {Y : Type} {x : Chair S} (φ : Draws S → Y) (x' : Y → Chair S) (t : ∀ y, p.Tweak κ j x (x' y))
    (inv' : ∀ y, (p.put κ j (x' y)).Inv) (clean : p.Clean T) (shut : ∀ y, (x' y).root = none → x.root = none)
    (hn : ∀ w₀ w, p.Knows w₀ → ((p.put κ j (x' (φ w₀))).Knows w ↔ p.Knows w ∧ φ w = φ w₀))
    (size : ∀ y, ((p.put κ j (x' y)).Seen T).encard + r ≤ A) {β : Type} {g : β × St S → Draws S → ℝ≥0∞} (hg : After g r A c) (a : Y → β) :
    p.Small (fun w => p.Good T w ∧ ¬ ∃ ρ d, (x' (φ w)).root = some (ρ, d) ∧ p.ZeroAt T w κ j (x' (φ w)) ρ)
      (fun w => g (a (φ w), (p.put κ j (x' (φ w))).state w, p.table T w) w) c := by
  refine Small.shows φ (fun y => p.put κ j (x' y)) (X' := fun y => (p.put κ j (x' y)).Good T)
    (g := fun y w => g (a y, (p.put κ j (x' y)).state w, p.table T w) w) hn (fun w₀ _ => ?_) fun w _ x => ⟨fun z => ?_, fun h => ?_⟩
  · simpa only [(t _).table] using hg.2 (a (φ w₀)) _ T (inv' _) ((t _).clean clean) (size _)
  · exact ((t _).zero z).elim x.1.1 x.2
  · exact x.1.2 ((t _).hit (shut _) h)

theorem step_root (ρ : S.Dg) {g} (hg : After g r A c) (size : (p.Seen T).encard + (1 + r : ℕ) ≤ A) :
    p.Small (p.Good T) (p.next T (.root κ j ρ) g) (c + 1 / S.least) := by
  have e (w) : p.next T (.root κ j ρ) g w = g (((p.state w).reveal κ j ρ).1, ((p.state w).reveal κ j ρ).2, p.table T w) w :=
    (mean_host ..).trans ((mean_pure ..).trans (if_neg id))
  have stay := hg.2 none p T inv clean (le_trans (by gcongr; omega) size)
  by_cases h : ∃ x, p.seat κ j = some x ∧ x.root = none ∧ ¬ x.gone
  swap
  · refine stay.mono le_self_add fun w _ x => ⟨x, le_of_eq ?_⟩
    rw [e, reveal_no fun y hy c => ?_]
    obtain ⟨x, s, rfl⟩ := state_seat.1 hy
    exact h ⟨x, s, by simpa [fill] using c⟩
  obtain ⟨x, hx, shut, here⟩ := h
  let x' (d : S.Entry × S.Salt) : Chair S :=
    { x with root := some (ρ, d), full := ∀ l ∈ (x.frame.P \ S.corrupt).erase j, p.seat κ l ≠ none, risky := p.risk κ j x.frame }
  have t (d) : p.Tweak κ j x (x' d) := ⟨hx, rfl, rfl⟩
  refine (Small.cut (fun _ => hg.1 ..) ((step_seat (fun w => (p.val w κ j x.frame, (w (κ, j)).2)) x' t
    (fun d => (t d).inv inv (inv.given κ j x hx) nofun fun _ hs n => ?_) clean (fun _ => nofun) (fun w₀ w _ => (t _).knows ?_) (fun d => ?_) hg some).mono le_rfl
      fun w _ y => ⟨⟨y.1, fun ⟨_, _, a, z⟩ => y.2 ?_⟩, le_rfl⟩) (root_guess inv clean (x' := x' (0, Classical.arbitrary _)) hx shut here rfl rfl rfl ρ)).mono
      le_rfl fun w _ y => ⟨y, le_of_eq ?_⟩
  · simp only [x', risk, not_or, not_not, not_and_or] at n
    refine ⟨fun l hl => n.1 l (mem_erase.1 hl).2, n.1, n.2.imp_right fun a => ⟨a.1, fun l hl ne y hy s => ?_⟩⟩
    exact by_contra fun k => a.2 ⟨l, hl, ne, y, hy, s, k⟩
  · simp [x', shut, and_comm, eq_comm]
  · refine le_trans ?_ size
    rw [Nat.cast_add, ← add_assoc]
    gcongr
    refine (Set.encard_le_encard fun g h => ?_).trans (Set.encard_insert_le (p.Seen T) ρ)
    rcases (t d).seen h with h | ⟨_, h⟩
    · exact .inr h
    · cases h; exact .inl rfl
  · cases a; exact z
  · rw [e, reveal_yes (state_seat.2 ⟨x, hx, rfl⟩) (by simpa [fill, shut] using here), ← state_put]
    simp [fill, x', State.Others, state]

theorem step_give {g} (hg : After g r A c) (size : (p.Seen T).encard + r ≤ A) : p.Small (p.Good T) (p.next T (.give κ j) g) c := by
  have e (w) : p.next T (.give κ j) g w = g (((p.state w).give κ j).1, ((p.state w).give κ j).2, p.table T w) w :=
    (mean_host ..).trans ((mean_pure ..).trans (if_neg id))
  by_cases h : ∃ x, p.seat κ j = some x ∧ p.freed x.frame.blind
  swap
  · refine (hg.2 none p T inv clean size).mono le_rfl fun w _ x => ⟨x, le_of_eq ?_⟩
    rw [e, give_no fun y hy c => ?_]
    obtain ⟨x, s, rfl⟩ := state_seat.1 hy
    exact h ⟨x, s, c⟩
  obtain ⟨x, hx, free⟩ := h
  let x' (m : S.Entry) : Chair S := { x with gone := True, given := some m }
  have t (m) : p.Tweak κ j x (x' m) := ⟨hx, rfl, rfl⟩
  refine (step_seat (fun w => p.val w κ j x.frame) x' t (fun d => (t d).inv inv (fun _ => ⟨trivial, free⟩) id fun ρ hs n => ?_) clean
    (fun _ => id) (fun w₀ w k => (t _).knows ?_) (fun d => le_trans ?_ size) hg some).mono le_rfl
      fun w _ y => ⟨⟨y, fun ⟨ρ, d, a, z⟩ => y.1 ⟨κ, j, x, ρ, d, hx, a, z⟩⟩, le_of_eq ?_⟩
  · exact (inv.risky κ j x hx ρ hs n).imp_right (And.imp_right fun _ => .inl free)
  · have := ((k κ).1 j x hx).2
    simp only [x', Option.some.injEq, forall_eq', and_assoc]
    exact and_congr_right fun _ => ⟨fun a => ⟨fun m hm => a.trans (this m hm), a⟩, And.right⟩
  · gcongr
    exact fun g h => ((t d).seen h).elim id fun ⟨d, h⟩ => .inr (.inr ⟨κ, j, x, hx, .inr ⟨d, h⟩⟩)
  · rw [e, give_yes (state_seat.2 ⟨x, hx, rfl⟩) free, ← state_put]
    rfl

theorem step_free (b : S.Blind) {g} (hg : After g r A c) (size : (p.Seen T).encard + r ≤ A) :
    p.Small (p.Good T) (p.next T (.free b) g) c := by
  have sum (w κ) : (p.state w).sum κ b = if ∃ j x, p.seat κ j = some x ∧ x.frame.blind = b ∧
      ∀ l ∈ (x.frame.P \ S.corrupt).erase j, p.seat κ l ≠ none then some (p.total w κ) else none := by
    refine if_congr (exists_congr fun j => ?_) ?_ rfl
    · simp [state, fill, State.Others]
    · simp only [state, total, Option.map_map]; rfl
  let next (y : Sums S) : Pub S := { p with freed := update p.freed b True, sums := fun κ => y κ <|> p.sums κ }
  have up {b'} (h : p.freed b') : update p.freed b True b' := by
    by_cases e : b' = b
    · simp [e]
    · rwa [update_of_ne e]
  refine (Small.shows (fun w κ => (p.state w).sum κ b) next (X := p.Good T) (X' := fun y => (next y).Good T)
    (g := fun y w => g (y, (next y).state w, p.table T w) w) (fun w₀ w k => ?_) (fun w₀ _ => hg.2 _ _ T ?_ clean size) fun _ _ => id).mono
    le_rfl fun w _ x => ⟨x, le_of_eq ?_⟩
  · rw [funext_iff, Knows, Knows, ← forall_and]
    refine forall_congr' fun κ => (and_congr_right fun _ => ?_).trans and_assoc.symm
    show (∀ m, ((p.state w₀).sum κ b <|> p.sums κ) = some m → p.total w κ = m) ↔ _
    rw [sum, sum]
    split_ifs
    · have := (k κ).2
      simp only [Option.orElse_eq_orElse, Option.orElse_eq_or, Option.some_or, Option.some.injEq, forall_eq']
      exact ⟨fun a => ⟨fun m hm => a.trans (this m hm), a⟩, And.right⟩
    · simp
  · refine ⟨inv.frame, inv.fin, inv.full, fun κ j x hx h => (inv.given κ j x hx h).imp_right up, fun κ h => ?_,
      fun κ v x hx ρ hs n => (inv.risky κ v x hx ρ hs n).imp_right (And.imp_right (Or.imp_left up))⟩
    by_cases o : p.sums κ = none
    · simp only [next, sum, o] at h
      split_ifs at h with k
      · obtain ⟨j, x, hx, rfl, f⟩ := k
        refine ⟨j, x, hx, fun l hl => ?_, by simp [next]⟩
        by_cases e : l = j
        · simp [next, e, hx]
        · exact f l (mem_erase.2 ⟨e, hl⟩)
      · simp at h
    · obtain ⟨j, x, hx, f, a⟩ := inv.sums κ o
      exact ⟨j, x, hx, f, up a⟩
  · exact (mean_host ..).trans ((mean_pure ..).trans (if_neg id))

omit clean in
/-- A list that fits for a party that may not pass has entries that sum to zero under a root that was risky. -/
theorem zero_of_fits {w : Draws S} (k : p.Knows w) {x : Chair S} (hx : p.seat κ j = some x) {ρ d} (hr : x.root = some (ρ, d))
    {E : H → S.Entry × S.Salt} {y} (hy : y ∈ (lawWith p.pub (fits κ x.frame ρ (update E j d)) T).support) (clean : p.Clean y.2) (ok : y.1)
    (no : ¬ (p.state w).May κ (p.fill w κ j x)) : p.Zero y.2 w := by
  obtain ⟨hs, hρ, st, z⟩ := mem_fits hy ok
  refine ⟨κ, j, x, ρ, d, hx, hr, hs, hρ, by_contra fun n => no ?_, ?_, _, fun l hl => ?_, z⟩
  · refine (inv.risky κ j x hx (by simp [hr]) hs n).imp_right fun a => a.2.imp_right (And.imp_right fun f l hl => ?_)
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (a.1 l hl)
    refine ⟨p.fill w κ l v, by simp [state, hv], fun s => ?_⟩
    have s' : v.root = none := by simpa [fill] using s
    obtain ⟨g, e, e'⟩ := st l (mem_sdiff.1 hl).1
    rw [look, laid, if_neg (by simp [hv, s'])] at e'
    exact clean.2 _ κ l v hv (e'.trans (e.symm.trans (f l hl v hv s')))
  · obtain ⟨g, e, e'⟩ := st j (mem_sdiff.1 (inv.frame κ j x hx).1).1
    rw [look, laid, if_pos ⟨x, hx, ρ, by simp [hr]⟩, hx] at e'
    exact e.trans e'.symm
  · obtain ⟨g, e, e'⟩ := st l hl
    rw [look, laid] at e'
    split_ifs at e' with c
    · obtain ⟨v, hv, ρ', a⟩ := c
      exact .inl ⟨v, hv, by rw [e, ← e', hv]; rfl, (Prod.mk.inj (((k κ).1 l v hv).1 _ _ a)).1.symm⟩
    · exact .inr ⟨_, g, e', e⟩

theorem step_list (E : H → S.Entry × S.Salt) {g} (hg : After g r A c)
    (size : (p.Seen T).encard + (Fintype.card H + (Fintype.card H + 1) * 1 + r : ℕ) ≤ A) : p.Small (p.Good T) (p.next T (.list κ j E) g)
      (c + (Fintype.card H + (1 : ℕ)) * (A / Fintype.card S.Dg) + Fintype.card H / Fintype.card S.Salt) := by
  by_cases h : ∃ x ρ d, p.seat κ j = some x ∧ x.root = some (ρ, d) ∧ ¬ x.listed ∧ ¬ x.gone
  swap
  · refine (hg.2 none p T inv clean (le_trans (by gcongr; omega) size)).mono (le_self_add.trans le_self_add) fun w _ x => ⟨x, le_of_eq ?_⟩
    refine (mean_host ..).trans ?_
    rw [steps, test_no fun y ρ hy r c => ?_]
    · exact (mean_pure ..).trans (if_neg fun a => nomatch a.1)
    obtain ⟨x, s, rfl⟩ := state_seat.1 hy
    obtain ⟨⟨ρ, d⟩, r, -⟩ := Option.map_eq_some_iff.1 r
    exact h ⟨x, ρ, d, s, r, c⟩
  obtain ⟨x, ρ, d, hx, hr, fresh⟩ := h
  let x' : Chair S := { x with listed := True }
  have t : p.Tweak κ j x x' := ⟨hx, rfl, rfl⟩
  have calls' := fits_calls (κ := κ) (update E j d) x.frame ρ
  refine (calls clean _ calls'.1 calls'.2 size (g := fun y w => if y.1 ∧ ¬ (p.state w).May κ (p.fill w κ j x) then 1 else
    g (some (y.1 ∧ (False → (p.state w).May κ (p.fill w κ j x))), (p.put κ j x').state w, y.2) w)
    (fun _ _ => by split_ifs; exacts [le_rfl, hg.1 ..]) fun y hy clean size => ?_).mono le_rfl fun w k a => ⟨a, le_of_eq ?_⟩
  · refine ((hg.2 (some y.1) _ y.2 (t.inv inv (inv.given κ j x hx) id fun ρ hs n => ?_) (t.clean clean) (le_trans ?_ size)).of
      fun w => (t.knows (E := True) (by simp [x'])).trans (and_iff_left trivial)).mono le_rfl fun w k a =>
        ⟨⟨fun z => (t.zero z).elim a.1 fun ⟨ρ, d, e, z⟩ => a.1 ⟨κ, j, x, ρ, d, hx, e, z⟩, fun h => a.2 (t.hit id h)⟩, le_of_eq ?_⟩
    · exact (inv.risky κ j x hx ρ hs n).imp_right (And.imp_right (Or.imp_right (And.imp_right fun f l hl _ => f l hl)))
    · gcongr
      exact fun g h => (t.seen h).elim id fun ⟨d, h⟩ => .inr (.inr ⟨κ, j, x, hx, .inr ⟨d, h⟩⟩)
    · rw [if_neg fun b => a.1 (zero_of_fits inv k hx hr hy clean b.1 b.2), t.table]
      simp
  · have own := ((k κ).1 j x hx).1 ρ d hr
    refine (mean_host ..).trans ?_
    rw [steps, test_yes (ρ := ρ) (state_seat.2 ⟨x, hx, rfl⟩) (by simp [fill, hr]) fresh, mean_lawWith_map, ← state_put, ← own]
    refine mean_congr _ fun y _ => if_congr ?_ rfl rfl
    simp [Wrong, state_seat, hx]
end Pub
end RobustTools.Proof.Commit

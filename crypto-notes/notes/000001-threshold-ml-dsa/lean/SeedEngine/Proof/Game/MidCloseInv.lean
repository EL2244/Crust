import SeedEngine.Proof.Game.MidUnfold
import SeedEngine.Proof.Game.MidStruct
/-! The invariant after an outsider's empty round and after a message of Verdict. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

variable {m : Mid G} {Γ : Ghost G} {pend : Option (G.H × ℕ)} {i j : G.H} {n n' : ℕ} {h h' : Past G} {B : G.Record} {T : G.Track}

namespace Close

theorem put_same {β : Type} (s : G.H → ℕ → β) (i : G.H) (n : ℕ) (b : β) : put s i n b i n = b := by simp [put]

theorem put_other {β : Type} (s : G.H → ℕ → β) {i i' : G.H} {n n' : ℕ} (b : β) (ne : ¬ (i' = i ∧ n' = n)) :
    put s i n b i' n' = s i' n' := by
  unfold put
  by_cases hi : i' = i
  · subst hi
    rw [update_self, update_of_ne (fun e => ne ⟨rfl, e⟩)]
  · rw [update_of_ne hi]

theorem put_put {β : Type} (s : G.H → ℕ → β) (i : G.H) (n : ℕ) (a b : β) : put (put s i n a) i n b = put s i n b := by
  simp [put]

theorem put_eq {β : Type} {s : G.H → ℕ → β} {i : G.H} {n : ℕ} {b : β} (e : s i n = b) : put s i n b = s := by
  subst e; simp [put]

/-- The state after the run has sent, with the new log of Verdict and the new given values. -/
def closed (m : Mid G) (i : G.H) (n : ℕ) (h : Past G) (o : G.Sent) (told : G.Dg → G.H → Option (G.H → G.Ver)) (B : G.Record)
    (g : G.H → ℕ → Option G.Replies) (en : G.H → ℕ → Option (G.Read → G.Entry)) : Mid G :=
  ({ m.1 with runs := put m.1.runs i n (.live (copy (h.after o).L)), told := told },
    { m.2.1 with F := { m.2.1.F with
      records := update m.2.1.F.records h.rid (some { B with given := g })
      stand := put m.2.1.F.stand i n (.going h.rid (if i ∈ h.P.preparers then min (h.sent + 1) (h.P.depth + 1) + 1 else 1))
      entry := en } }, m.2.2)

/-- The two ways of sending that this file covers. -/
def Closing (m : Mid G) (i : G.H) (h : Past G) (o : G.Sent) (told : G.Dg → G.H → Option (G.H → G.Ver)) : Prop :=
  (o = .round 0 ∧ i ∉ h.P.preparers ∧ told = m.1.told) ∨
  ∃ y, o = .verdict y ∧ h.v.len = h.P.last ∧
    told = if i ∈ h.P.preparers then update m.1.told h.v.now (update (m.1.told h.v.now) i (some y)) else m.1.told

theorem set_self (Γ : Ghost G) (i : G.H) (n : ℕ) (h : Past G) : (Γ.set i n h).hist i n = some h := put_same _ _ _ _
theorem set_ne (Γ : Ghost G) (h : Past G) (e : ¬ (j = i ∧ n' = n)) : (Γ.set i n h).hist j n' = Γ.hist j n' := put_other _ _ e

theorem after_req (h : Past G) (o : G.Sent) : (h.after o).L.req = h.L.req := by cases o <;> rfl
theorem after_v (h : Past G) (o : G.Sent) : (h.after o).v = h.v := by cases o <;> rfl
theorem after_P (h : Past G) (o : G.Sent) : (h.after o).P = h.P := by cases o <;> rfl
theorem after_rid (h : Past G) (o : G.Sent) : (h.after o).rid = h.rid := by cases o <;> rfl
theorem after_label (h : Past G) (o : G.Sent) (r : ℕ) : (h.after o).label r = h.label r := by cases o <;> rfl

theorem hist_fwd (hh : Γ.hist i n = some h) (o : G.Sent) (e : Γ.hist j n' = some h') :
    ∃ k, (Γ.set i n (h.after o)).hist j n' = some k ∧ k.L.req = h'.L.req ∧ k.v = h'.v ∧ h'.sent ≤ k.sent := by
  by_cases c : j = i ∧ n' = n
  · obtain ⟨rfl, rfl⟩ := c
    obtain rfl : h = h' := Option.some.inj (hh.symm.trans e)
    exact ⟨_, set_self _ _ _ _, after_req _ _, after_v _ _, Nat.le_succ _⟩
  · exact ⟨h', (set_ne _ _ c).trans e, rfl, rfl, le_rfl⟩

theorem hist_bwd {o : G.Sent} (e : (Γ.set i n (h.after o)).hist j n' = some h') :
    (j = i ∧ n' = n ∧ h' = h.after o) ∨ (¬ (j = i ∧ n' = n) ∧ Γ.hist j n' = some h') := by
  by_cases c : j = i ∧ n' = n
  · obtain ⟨rfl, rfl⟩ := c
    exact .inl ⟨rfl, rfl, (Option.some.inj ((set_self _ _ _ _).symm.trans e)).symm⟩
  · exact .inr ⟨c, (set_ne _ _ c).symm.trans e⟩

theorem pending_of (hs : Inv X M m Γ (some (i, n))) (hh : Γ.hist i n = some h) :
    ∃ B T, m.2.1.F.records h.rid = some B ∧ m.1.tracks h.rid = some T ∧ RunOk X m (some (i, n)) i n h B T ∧ h.sent = h.v.len ∧
      m.1.runs i n = .live (copy h.L) ∧
      m.2.1.F.stand i n = .going h.rid (if i ∈ h.P.preparers then min h.sent (h.P.depth + 1) + 1 else 1) ∧
      ∃ f, m.2.1.F.entry i n = some f ∧
        h.entry (h.sent + 1) = some (f (h.P.early i (Program.held i (m.2.1.F.streams h.P h.rid)))) := by
  obtain ⟨B, T, hB, hT, hr⟩ := hs.run i n h hh
  have c := hr.count
  rw [if_pos rfl] at c
  obtain ⟨c1, c2, k, c3⟩ := c
  have s := hr.state
  rw [c3] at s
  exact ⟨B, T, hB, hT, hr, c1, by rw [c3, s.1], s.2.2, c2⟩

variable {o : G.Sent} {told : G.Dg → G.H → Option (G.H → G.Ver)} {g : G.H → ℕ → Option G.Replies}
  {en : G.H → ℕ → Option (G.Read → G.Entry)}

theorem closed_self (hX : X.Ok M) (hs : Inv X M m Γ (some (i, n))) (hh : Γ.hist i n = some h)
    (hB : m.2.1.F.records h.rid = some B) (hT : m.1.tracks h.rid = some T) (ho : Closing m i h o told)
    (hg : i ∈ h.P.preparers → ∀ r, 1 ≤ r → r ≤ h.sent + 1 → r ≤ h.P.depth + 1 → g i r = some (h.P.replies (h.on r).view.seen)) :
    RunOk X (closed m i n h o told B g en) none i n (h.after o) { B with given := g } T := by
  obtain ⟨B', T', hB', hT', hr, c1, c3, c4, f, c5, c6⟩ := pending_of hs hh
  obtain rfl : B' = B := Option.some.inj (hB'.symm.trans hB)
  obtain rfl : T' = T := Option.some.inj (hT'.symm.trans hT)
  have sh : h.P.Shape X := by have := (hs.good hX hB').shape; rwa [hr.record.2.1] at this
  have ent : ∀ r, 1 ≤ r → r ≤ h.sent + 1 → (h.entry r).isSome := fun r h1 h2 => by
    rcases Nat.lt_or_eq_of_le h2 with l | rfl
    · exact hr.entries r h1 (by omega)
    · rw [c6]; rfl
  rcases ho with ⟨rfl, hp, -⟩ | ⟨y, rfl, hl, -⟩
  · exact { hr with
      count := by rw [if_neg (by simp)]; exact .inr (by show h.sent + 1 = h.v.len + 1; omega)
      joined := fun _ => hr.joined (.inr rfl)
      entries := ent
      state := by
        show match put m.1.runs i n _ i n with | .unused => _ | .joining c => _ | .live c => _ | .over => _
        rw [put_same]
        exact ⟨rfl, .inl (Nat.succ_ne_zero _), put_same _ _ _ _⟩
      last := by show (0 : G.Msg) = _; rw [if_neg fun c => hp c.1]
      given := fun c => absurd c hp
      terms := fun c => absurd c hp
      zero := fun c => absurd c hp
      lists := fun c => absurd c hp
      own := fun p b e e' => ⟨(hr.own p b e e').1.trans (Nat.le_succ _), (hr.own p b e e').2⟩
      done := fun c => absurd c hp
      first := fun _ c => absurd c hp }
  · have sl : h.sent = h.P.last := c1.trans hl
    have d1 : 1 ≤ h.P.last := sh.depth.trans (depth_le_last _)
    exact { hr with
      count := by rw [if_neg (by simp)]; exact .inr (by show h.sent + 1 = h.v.len + 1; omega)
      joined := fun _ => hr.joined (.inr rfl)
      entries := ent
      state := by
        show match put m.1.runs i n _ i n with | .unused => _ | .joining c => _ | .live c => _ | .over => _
        rw [put_same]
        exact ⟨rfl, .inl (Nat.succ_ne_zero _), put_same _ _ _ _⟩
      last := by
        have := hr.last
        show h.L.sent = if i ∈ h.P.preparers ∧ 1 ≤ h.sent + 1 then msg m.1 (min (h.sent + 1) h.P.last)
          (h.label (min (h.sent + 1) h.P.last)) i else 0
        rw [this, show min (h.sent + 1) h.P.last = min h.sent h.P.last by omega]
        exact if_congr (and_congr_right fun _ => by omega) rfl rfl
      given := hg
      terms := fun c p a b => by
        have := hr.terms c p a b
        have le : h.P.round p ≤ h.sent := (sh.round_last p).trans sl.ge
        rw [if_pos le] at this
        exact (if_pos (le.trans (Nat.le_succ _))).mpr this
      zero := fun c r y a _ b => hr.zero c r y a (b.trans sl.ge) b
      lists := fun c r a _ b => hr.lists c r a (b.trans sl.ge) b
      own := fun p b e e' => ⟨(hr.own p b e e').1.trans (Nat.le_succ _), (hr.own p b e e').2⟩
      done := fun c y a _ => hr.done c y a ((when_le_last sh y).trans sl.ge)
      first := fun _ _ => by show h.sent + 1 = h.P.last + 1; omega }

theorem rec_after (hB : m.2.1.F.records h.rid = some B) {rid : G.Dg} {B₀ : G.Record} (e : m.2.1.F.records rid = some B₀) :
    ∃ g₀, (closed m i n h o told B g en).2.1.F.records rid = some { B₀ with given := g₀ } ∧
      (rid ≠ h.rid → g₀ = B₀.given) ∧ (rid = h.rid → g₀ = g ∧ B₀ = B) := by
  by_cases c : rid = h.rid
  · subst c
    obtain rfl : B₀ = B := Option.some.inj (e.symm.trans hB)
    exact ⟨g, by simp only [closed, update_self], fun k => absurd rfl k, fun _ => ⟨rfl, rfl⟩⟩
  · exact ⟨B₀.given, (update_of_ne c _ _).trans e, fun _ => rfl, fun k => absurd k c⟩

theorem rec_before (hB : m.2.1.F.records h.rid = some B) {rid : G.Dg} {B₁ : G.Record}
    (e : (closed m i n h o told B g en).2.1.F.records rid = some B₁) :
    ∃ B₀ g₀, m.2.1.F.records rid = some B₀ ∧ B₁ = { B₀ with given := g₀ } ∧
      ((∀ j, g j 0 = B.given j 0) → ∀ j, g₀ j 0 = B₀.given j 0) := by
  by_cases c : rid = h.rid
  · subst c
    simp only [closed, update_self] at e
    exact ⟨B, g, hB, (Option.some.inj e).symm, id⟩
  · exact ⟨B₁, B₁.given, (update_of_ne c _ _).symm.trans e, rfl, fun _ _ => rfl⟩

theorem closed_after (hh : Γ.hist i n = some h) {rid : G.Dg} {y : G.Spot} (c : Closed m Γ rid y) :
    Closed (closed m i n h o told B g en) (Γ.set i n (h.after o)) rid y := by
  obtain ⟨j, k, h₀, a1, a2, a3, a4, a5, a6⟩ := c
  by_cases c : j = i ∧ k = n
  · obtain ⟨rfl, rfl⟩ := c
    obtain rfl : h = h₀ := Option.some.inj (hh.symm.trans a1)
    refine ⟨j, k, _, set_self _ _ _ _, ?_⟩
    cases o <;> exact ⟨a2, a3, a4, a5.trans (Nat.le_succ _), a6⟩
  · exact ⟨j, k, h₀, (set_ne _ _ c).trans a1, a2, a3, a4, a5, a6⟩

theorem closed_name (hs : Inv X M m Γ (some (i, n))) (hh : Γ.hist i n = some h) (hB : m.2.1.F.records h.rid = some B) {rid : G.Dg} {B₀ : G.Record}
    (hn : NameOk X M m Γ rid B₀ T) (g₀ : G.H → ℕ → Option G.Replies) (h0 : ∀ j, g₀ j 0 = B₀.given j 0) :
    NameOk X M (closed m i n h o told B g en) (Γ.set i n (h.after o)) rid { B₀ with given := g₀ } T := by
  obtain ⟨-, -, -, -, -, -, c3, -⟩ := pending_of hs hh
  have fwd {j k h₀} (e : Γ.hist j k = some h₀) := hist_fwd hh o e
  exact { hn with
    started := fun j => ⟨(hn.started j).1.trans ⟨fun ⟨k, h₀, a, b⟩ => by
        obtain ⟨h₁, e, -, e2, -⟩ := fwd a
        exact ⟨k, h₁, e, by rw [← b]; exact congrArg View.rid e2⟩,
      fun ⟨k, h₁, a, b⟩ => by
        rcases hist_bwd a with ⟨rfl, rfl, rfl⟩ | ⟨-, e⟩
        exacts [⟨_, h, hh, (after_rid _ _).symm.trans b⟩, ⟨k, h₁, e, b⟩]⟩, (hn.started j).2⟩
    stage := by
      obtain ⟨a, b, c, d, e⟩ := hn.stage
      refine ⟨a, b, c, d, e.imp_right fun ⟨j, k, h₀, e1, e2, e3, e4⟩ => ?_⟩
      obtain ⟨h₁, f1, f2, f3, -⟩ := fwd e1
      exact ⟨j, k, h₁, f1, by rw [← e2]; exact congrArg View.rid f3, by rw [Past.P, f2]; exact e3, by rw [f3]; exact e4⟩
    main := hn.main.imp_right fun ⟨j, k, h₀, e1, e2, e3, e4⟩ => by
      obtain ⟨h₁, f1, f2, f3, -⟩ := fwd e1
      exact ⟨j, k, h₁, f1, by rw [← e2]; exact congrArg View.rid f3, by rw [Past.P, f2]; exact e3, by rw [f3]; exact e4⟩
    doom := fun d => (hn.doom d).imp_left fun ⟨j, k, h₀, r, e1, e2, e3, e4⟩ => by
      obtain ⟨h₁, f1, f2, f3, -⟩ := fwd e1
      exact ⟨j, k, h₁, r, f1, by rw [← e2]; exact congrArg View.rid f3, by rw [Past.P, f2]; exact e3, by rw [f3]; exact e4⟩
    spoil := by
      have := hn.spoil
      revert this
      cases T.spoil with
      | none => exact id
      | some W =>
        rintro ⟨a1, a2, a3, a4, a5, a, a6, a7, a8⟩
        refine ⟨a1, a2, a3, a4, a5, a, a6, a7, fun B₁ e => ?_⟩
        obtain ⟨B₂, g₂, e2, rfl, -⟩ := rec_before hB e
        exact a8 B₂ e2
    unborn := fun j => (h0 j).trans (hn.unborn j)
    recorded := fun y b e => ⟨(hn.recorded y b e).1, (hn.recorded y b e).2.imp_left (closed_after hh)⟩
    first := fun g' ys e => by
      obtain ⟨v, a1, a2, a3, a4, a5, a6, ⟨i', n', h', out, b1, b2, b3, b4⟩, a8⟩ := hn.first g' ys e
      have ne : ¬ (i' = i ∧ n' = n) := by rintro ⟨rfl, rfl⟩; rw [c3] at b3; cases b3
      exact ⟨v, a1, a2, a3, a4, a5, a6, ⟨i', n', h', out, (set_ne _ _ ne).trans b1, b2, (put_other _ _ ne).trans b3,
        (put_other _ _ ne).trans b4⟩, a8⟩ }

theorem inv_after (hX : X.Ok M) (hs : Inv X M m Γ (some (i, n))) (hh : Γ.hist i n = some h)
    (hB : m.2.1.F.records h.rid = some B) (ho : Closing m i h o told) (hg₀ : ∀ j, j ≠ i → g j = B.given j)
    (h0 : ∀ j, g j 0 = B.given j 0)
    (hg : i ∈ h.P.preparers → ∀ r, 1 ≤ r → r ≤ h.sent + 1 → r ≤ h.P.depth + 1 → g i r = some (h.P.replies (h.on r).view.seen)) :
    Inv X M (closed m i n h o told B g en) (Γ.set i n (h.after o)) none := by
  obtain ⟨B', T, hB', hT, hr, c1, c3, c4, f, c5, c6⟩ := pending_of hs hh
  obtain rfl : B' = B := Option.some.inj (hB'.symm.trans hB)
  have sl : i ∈ h.P.preparers → h.sent = h.P.last := fun c => by
    rcases ho with ⟨-, hp, -⟩ | ⟨y, -, hl, -⟩
    exacts [absurd c hp, c1.trans hl]
  refine ⟨{ hs.base with salt := fun j a e => ?_, once := fun j k k' h₁ h₂ e1 e2 e => ?_ }, fun j k h₁ e => ?_, fun j k e => ?_,
    fun rid B₁ e => ?_, fun rid e => ?_, fun r d j => ?_, fun d j => ?_, fun d e => ?_, hs.holds⟩
  · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hs.base.salt j a e
    refine ⟨a1, a2, a3, a4, (set_ne _ _ ?_).trans a5, fun k h₁ e1 => ?_⟩
    · rintro ⟨rfl, e'⟩; rw [show (closed m j n h o told B' g en).2.1.F.count j = m.2.1.F.count j from rfl] at e'
      rw [e', hh] at a5; cases a5
    · rcases hist_bwd e1 with ⟨rfl, rfl, rfl⟩ | ⟨-, e2⟩
      exacts [by rw [after_req]; exact a6 _ _ hh, a6 _ _ e2]
  · rcases hist_bwd e1 with ⟨rfl, rfl, rfl⟩ | ⟨-, a⟩ <;> rcases hist_bwd e2 with ⟨e3, rfl, rfl⟩ | ⟨-, b⟩
    · rfl
    · exact hs.base.once _ _ _ _ _ hh b (by rw [← e, after_req])
    · subst e3; exact hs.base.once _ _ _ _ _ a hh (by rw [e, after_req])
    · exact hs.base.once _ _ _ _ _ a b e
  · rcases hist_bwd e with ⟨rfl, rfl, rfl⟩ | ⟨ne, a⟩
    · refine ⟨_, T, ?_, by rw [after_rid]; exact hT, closed_self hX hs hh hB hT ho hg⟩
      rw [after_rid]; simp only [closed, update_self]
    · obtain ⟨B₀, T₀, b1, b2, b3⟩ := hs.run j k h₁ a
      obtain ⟨g₀, d1, d2, d3⟩ := rec_after (i := i) (n := n) (o := o) (told := told) (g := g) (en := en) hB b1
      have np : some (i, n) ≠ some (j, k) := fun e => ne (by cases e; exact ⟨rfl, rfl⟩)
      have gj : g₀ j = B₀.given j := by
        by_cases c : h₁.rid = h.rid
        · obtain ⟨rfl, rfl⟩ := d3 c
          refine hg₀ j ?_
          rintro rfl
          exact ne ⟨rfl, (hs.same_run hX a hh c).1⟩
        · rw [d2 c]
      refine ⟨_, T₀, d1, b2, { b3 with
        count := by have := b3.count; rw [if_neg np] at this; rw [if_neg (by simp)]; exact this
        joined := fun c => b3.joined (.inl (c.resolve_right (by simp)))
        state := ?_
        given := fun c r a1 a2 a3 => by show g₀ j r = _; rw [gj]; exact b3.given c r a1 a2 a3 }⟩
      have := b3.state
      simp only [closed, put_other _ _ ne]
      revert this
      cases m.1.runs j k with
      | live c => exact fun ⟨a1, a2, a3⟩ => ⟨a1, .inl (a2.resolve_right np), a3⟩
      | _ => exact id
  · have ne : ¬ (j = i ∧ k = n) := by rintro ⟨rfl, rfl⟩; rw [set_self] at e; cases e
    obtain ⟨a1, a2, a3, -⟩ := hs.idle j k ((set_ne _ _ ne).symm.trans e)
    exact ⟨(put_other _ _ ne).trans a1, (put_other _ _ ne).trans a2, a3, by simp⟩
  · obtain ⟨B₀, g₀, a, rfl, z⟩ := rec_before hB e
    obtain ⟨T₀, b1, b2⟩ := hs.name rid B₀ a
    exact ⟨T₀, b1, closed_name hs hh hB b2 g₀ (z h0)⟩
  · refine hs.blank rid ?_
    by_cases c : rid = h.rid
    · subst c; simp only [closed, update_self] at e; cases e
    · exact (update_of_ne c _ _).symm.trans e
  · refine (hs.sent r d j).trans ⟨fun ⟨k, h₀, a1, a2, a3, a4, a5, a6⟩ => ?_, fun ⟨k, h₁, a1, a2, a3, a4, a5, a6⟩ => ?_⟩
    · obtain ⟨h₁, f1, f2, f3, f4⟩ := hist_fwd hh o a1
      exact ⟨k, h₁, f1, by rw [Past.P, f2]; exact a2, a3, a4.trans f4, by rw [Past.P, f2]; exact a5,
        by rw [a6, Past.label, Past.label, f3]⟩
    · rcases hist_bwd a1 with ⟨rfl, rfl, rfl⟩ | ⟨-, b⟩
      · rw [after_P] at a2 a5; rw [after_label] at a6
        exact ⟨_, h, hh, a2, a3, a5.trans (sl a2).ge, a5, a6⟩
      · exact ⟨k, h₁, b, a2, a3, a4, a5, a6⟩
  · have old := hs.told d j
    have keep : (∃ k h₀, Γ.hist j k = some h₀ ∧ j ∈ h₀.P.preparers ∧ h₀.sent = h₀.P.last + 1 ∧ d = h₀.v.now) →
        ∃ k h₀, (Γ.set i n (h.after o)).hist j k = some h₀ ∧ j ∈ h₀.P.preparers ∧ h₀.sent = h₀.P.last + 1 ∧ d = h₀.v.now :=
      fun ⟨k, h₀, a1, a2, a3, a4⟩ => ⟨k, h₀, (set_ne _ _ (by
        rintro ⟨rfl, rfl⟩
        obtain rfl : h = h₀ := Option.some.inj (hh.symm.trans a1)
        have := sl a2; omega)).trans a1, a2, a3, a4⟩
    show (told d j).isSome ↔ _
    by_cases hp : i ∈ h.P.preparers
    · rcases ho with ⟨-, hp', -⟩ | ⟨y, rfl, hl, rfl⟩
      · exact absurd hp hp'
      rw [if_pos hp]
      by_cases c : d = h.v.now ∧ j = i
      · obtain ⟨rfl, rfl⟩ := c
        rw [update_self, update_self]
        exact iff_of_true rfl ⟨n, _, set_self _ _ _ _, hp, by show h.sent + 1 = h.P.last + 1; rw [sl hp], rfl⟩
      · have : update m.1.told h.v.now (update (m.1.told h.v.now) i (some y)) d j = m.1.told d j := by
          by_cases c1 : d = h.v.now
          · subst c1; rw [update_self, update_of_ne fun k => c ⟨rfl, k⟩]
          · rw [update_of_ne c1]
        rw [this]
        refine old.trans ⟨keep, fun ⟨k, h₁, a1, a2, a3, a4⟩ => ?_⟩
        rcases hist_bwd a1 with ⟨rfl, rfl, rfl⟩ | ⟨-, b⟩
        exacts [absurd ⟨a4, rfl⟩ c, ⟨k, h₁, b, a2, a3, a4⟩]
    · have : told = m.1.told := by
        rcases ho with ⟨-, -, e⟩ | ⟨y, -, -, e⟩
        exacts [e, e.trans (if_neg hp)]
      rw [this]
      refine old.trans ⟨keep, fun ⟨k, h₁, a1, a2, a3, a4⟩ => ?_⟩
      rcases hist_bwd a1 with ⟨rfl, rfl, rfl⟩ | ⟨-, b⟩
      exacts [absurd (after_P h o ▸ a2) hp, ⟨k, h₁, b, a2, a3, a4⟩]
  · obtain ⟨rid, B₀, ys, a1, a2⟩ := hs.made d e
    obtain ⟨g₀, d1, -⟩ := rec_after (i := i) (n := n) (o := o) (told := told) (g := g) (en := en) hB a1
    exact ⟨rid, _, ys, d1, a2⟩

end Close
end SeedEngine.Proof.Game

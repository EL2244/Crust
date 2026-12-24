import Seed.Proof.PhaseDigestsMove
/-! # What the translation has hashed covers all that members, log and board hold -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Phase.Real
open Classical Finset Common
open scoped ENNReal
variable {F : Type} [Field F] {K G Col I V Dg Tl Root Bs Sd Cn EK DK Ct Hs α β : Type} {k f : ℕ}
  [Fintype Bs] [Fintype EK] [Fintype Ct] {w : Game F (kinds F Bs EK Ct f) K G Col I V Dg Tl Root k f}
  {kem : Kem Sd Cn EK DK Ct K} {c : Code w.toCore Hs} {h h' : In w.toCore Hs → Hs} {L L' : Finset (In w.toCore Hs)} {J J' : Finset Hs}
  {j : F} {ω ω' : Om Sd Cn Hs w} {xs ys : List (DCall w.toCore Hs)} {u : DCall w.toCore Hs} {a : St Hs w} {y : Inbox F (τ w.toCore Hs)}

theorem upGot_fst (b : Got F (τ w.toCore Hs)) : (upGot h c L j b).1 = upB h c L b.1 := by
  obtain ⟨b, t⟩ := b
  cases b <;> rfl
theorem mem_shown {o : Post F w.τ} {t} : t ∈ shown h c y o ↔
    (∃ i ∈ w.base.committee, t = .part (o.2.2.1 i) ∨ t = .slice (o.2.2.2 i)) ∨ (∃ r, o.1 = .run r ∧ t = .run r) ∨
    (∃ r, o.1 = .counted r ∧ t = inCounted h c r) ∨ (∃ r, o.1 = .go r ∧ t = inGo h c r) ∨
    (∃ r s, o.1 = .run r ∧ o.2.1 = .state s ∧ ∃ i ∈ w.base.committee, ∃ v d b, y.1 .deal i = some (v, .deal d, b) ∧
      t = .id (h (.run r), i, d)) ∨ (∃ r, o.2.1 = .gather (some r) ∧ t = inRead h c r.1) ∨
    ∃ r, o.2.1 = .decide (some r) ∧ t = inGo h c r := by
  obtain ⟨v, b, ps, sl⟩ := o
  unfold shown
  rw [mem_union, mem_union, mem_union, mem_image, mem_image]
  constructor
  · rintro (((⟨i, m, rfl⟩ | ⟨i, m, rfl⟩) | m) | m)
    · exact .inl ⟨i, m, .inl rfl⟩
    · exact .inl ⟨i, m, .inr rfl⟩
    · split at m
      · exact .inr (.inl ⟨_, ‹_›, mem_singleton.1 m⟩)
      · exact .inr (.inr (.inl ⟨_, ‹_›, mem_singleton.1 m⟩))
      · exact .inr (.inr (.inr (.inl ⟨_, ‹_›, mem_singleton.1 m⟩)))
      · cases m
    · refine .inr (.inr (.inr (.inr ?_)))
      split at m
      · obtain ⟨i, m1, m2⟩ := mem_biUnion.1 m
        split at m2
        · exact .inl ⟨_, _, ‹_›, ‹_›, i, m1, _, _, _, ‹_›, mem_singleton.1 m2⟩
        · cases m2
      · exact .inr (.inl ⟨_, ‹_›, mem_singleton.1 m⟩)
      · exact .inr (.inr ⟨_, ‹_›, mem_singleton.1 m⟩)
      · cases m
  · rintro (⟨i, m, rfl | rfl⟩ | ⟨r, e, rfl⟩ | ⟨r, e, rfl⟩ | ⟨r, e, rfl⟩ | ⟨r, s, e, e', i, m, _, _, _, k, rfl⟩ |
      ⟨r, e, rfl⟩ | ⟨r, e, rfl⟩)
    · exact .inl (.inl (.inl ⟨i, m, rfl⟩))
    · exact .inl (.inl (.inr ⟨i, m, rfl⟩))
    iterate 3 cases e; exact .inl (.inr (mem_singleton_self _))
    · cases e; cases e'; exact .inr (mem_biUnion.2 ⟨i, m, by simp only [k, mem_singleton]⟩)
    all_goals cases e; cases v <;> exact .inr (mem_singleton_self _)

section Posted
variable {v : Step → F → Option (Got F w.τ)} {o : Post F w.τ} (h0 : (0 : F) ∉ w.base.committee)
  (hc : Clear h L' J') (hL : L ⊆ L') (hi : Closed h L J') (hs : shown h c y o ⊆ L') (rd : Ready h c L v o)
  (src : ∀ s i b t, v s i = some (b, t) → i ∈ w.base.committee ∧ OkB h c L J' b ∧
    ∃ l t', y.1 s i = some (l, dgB h c b, t'))
include hc hL hi hs rd
theorem Ready.made : Made h c L' o.1 := by
  have k := rd.ctx
  obtain ⟨v, b⟩ := o
  cases v
  case run => exact hs (mem_shown.2 (.inr (.inl ⟨_, rfl, rfl⟩)))
  case counted => exact ⟨Neat.mono hc hL Subset.rfl hi k, hs (mem_shown.2 (.inr (.inr (.inl ⟨_, rfl, rfl⟩))))⟩
  case go => exact ⟨k.1.mono hc hL Subset.rfl hi, hL k.2, hs (mem_shown.2 (.inr (.inr (.inr (.inl ⟨_, rfl, rfl⟩)))))⟩
  all_goals trivial
include src
omit rd in
theorem held_new {r s} (e1 : o.1 = .run r) (e2 : o.2.1 = .state s) {i d t} (e : v .deal i = some (.deal d, t)) :
    BackP h c L' d.1 ∧ inId h c (r, i, d) ∈ L' :=
  let ⟨k1, k2, l, t', k3⟩ := src _ _ _ _ e
  ⟨congrArg Prod.fst (Body.deal.inj (k2.mono hc hL Subset.rfl hi).1),
    hs (mem_shown.2 (.inr (.inr (.inr (.inr (.inl ⟨r, s, e1, e2, i, k1, l, _, t', k3, rfl⟩))))))⟩
include h0
theorem Ready.ok : OkB h c L' J' o.2.1 := by
  have k := rd.body
  have p (i) (hi : i ∈ w.base.committee) : .part (o.2.2.1 i) ∈ L' ∧ .slice (o.2.2.2 i) ∈ L' :=
    ⟨hs (mem_shown.2 (.inl ⟨i, hi, .inl rfl⟩)), hs (mem_shown.2 (.inl ⟨i, hi, .inr rfl⟩))⟩
  obtain ⟨l, b, ps, sl⟩ := o
  rcases b with _ | _ | _ | _ | (_ | t) | (_ | _) | _ | _ | (_ | _) | _ | _ | _
  case deal => exact okB_deal hc.1 k.2 fun i hi => k.1 ▸ (p i hi).1
  case state =>
    obtain ⟨r, e, k1, k2⟩ := k
    refine okB_state h0 hc.1 fun i t m => ?_
    obtain ⟨d, b, e1, e2⟩ := k2 i t m
    rw [e1]
    exact ⟨(src _ _ _ _ e2).1, hL k1, held_new hc hL hi hs src e rfl e2⟩
  case spread => exact (okB_spread hc.1 k.2 fun i hi => k.1 ▸ (p i hi).2).1
  case gather.some =>
    refine okB_gather h0 hc.1 (k.1.mono hc hL Subset.rfl hi) (hL k.2.1)
      (hs (mem_shown.2 (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, rfl, rfl⟩)))))))) fun i t m => ?_
    obtain ⟨b, e⟩ := k.2.2 i t m
    exact ⟨(src _ _ _ _ e).1, Body.spread.inj ((src _ _ _ _ e).2.1.mono hc hL Subset.rfl hi).1⟩
  case decide.some =>
    exact okB_go h0 hc.1 (k.1.mono hc hL Subset.rfl hi) (hL k.2)
      (hs (mem_shown.2 (.inr (.inr (.inr (.inr (.inr (.inr ⟨_, rfl, rfl⟩))))))))
  case spreadKeys.some => exact (okB_spread hc.1 k.2 fun i hi => k.1 ▸ (p i hi).2).2
  all_goals exact okB_bare trivial
theorem Ready.closed (nm : ∀ i ∈ w.base.committee, ∀ b, y.1 .deal i = some b → ∀ δ ∈ names b.2.1, Known h L J' δ) :
    ∀ t ∈ shown h c y o, ∀ δ ∈ inner t, Known h L' J' δ := fun t m δ mδ => by
  have md := rd.made hc hL hi hs
  have k := rd.body
  rcases mem_shown.1 m with ⟨i, -, rfl | rfl⟩ | ⟨r, -, rfl⟩ | ⟨r, e, rfl⟩ | ⟨r, e, rfl⟩ |
    ⟨r, s, e, -, i, mi, l, d, b, e', rfl⟩ | ⟨r, e, rfl⟩ | ⟨r, e, rfl⟩
  · cases mδ
  · cases mδ
  · cases mδ
  · rw [e] at md
    rcases mem_insert.1 mδ with rfl | mδ
    · exact known_of md.1.1
    · obtain ⟨i, -, mδ⟩ := mem_biUnion.1 mδ
      obtain ⟨t, e1, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toFinset.1 mδ)
      obtain ⟨-, -, b1, b2⟩ := md.1.2 i t e1
      simpa only [dgId, b1.zero h0, Option.map_none, Option.getD_none] using known_of b2
  · rw [e] at md
    rw [mem_singleton.1 mδ]; exact known_of md.2.1
  · rw [e] at md
    rcases mem_insert.1 mδ with rfl | mδ
    · exact known_of md
    · exact (nm i mi _ e' δ mδ).mono hL Subset.rfl
  · rw [e] at k
    rcases mem_insert.1 mδ with rfl | mδ
    · exact known_of (hL k.2.1)
    · obtain ⟨i, -, mδ⟩ := mem_biUnion.1 mδ
      dsimp only at mδ
      cases e1 : r.1.2 i with
      | none => rw [e1] at mδ; cases mδ
      | some t =>
        rw [e1] at mδ
        obtain ⟨b, e2⟩ := k.2.2 i t e1
        exact ((src _ _ _ _ e2).2.1.2.2 δ mδ).mono hL Subset.rfl
  · rw [e] at k
    rw [mem_singleton.1 mδ]; exact known_of (hL k.2)
end Posted

variable (kem c) in
abbrev TameAt (ω : Om Sd Cn Hs w) (a : St Hs w) : Prop := Tame ω.2.1 c (gOf kem ω).plan a.2.1 a.2.2 a.1
theorem named_first {s i b} (hi : i ∈ w.base.committee) (e : y.1 s i = some b) :
    ∀ δ ∈ namesC b.1 ∪ names b.2.1, Known ω.2.1 a.2.1 (barred ω a (.act (.round j y))) δ := fun _ m =>
  known_named (mem_biUnion.2 ⟨i, hi, mem_biUnion.2 ⟨s, mem_steps s, mem_union_left _ (by rwa [e])⟩⟩)
theorem named_second {s i b} (hi : i ∈ w.base.committee) (e : y.2 s i = some b) :
    ∀ δ ∈ namesC b.1 ∪ names b.2, Known ω.2.1 a.2.1 (barred ω a (.act (.round j y))) δ := fun _ m =>
  known_named (mem_biUnion.2 ⟨i, hi, mem_biUnion.2 ⟨s, mem_steps s, mem_union_right _ (by rwa [e])⟩⟩)
theorem counts_mem (ht : TameAt kem c ω a) {v s i b} (e : (gOf kem ω).Counts a.1 v s i b) : i ∈ w.base.committee :=
  e.2.2.elim (ht.exposed ·) fun m => (ht.log _ m).1
theorem inbox_first {s i b} (e : (inbox kem c ω a j y).1 s i = some b) : (gOf kem ω).Counts a.1 b.1 s i b.2.1 ∧
    ∃ b', y.1 s i = some b' ∧ Parses ω.2.1 b'.2.1 ∧ b = (upCtx ω.2.1 c a.2.1 b'.1, upGot ω.2.1 c a.2.1 j b'.2) := by
  obtain ⟨e1, e2⟩ := Option.filter_eq_some_iff.1 e
  obtain ⟨b', e3, rfl⟩ := Option.map_eq_some_iff.1 e1
  obtain ⟨e4, e5⟩ := Option.filter_eq_some_iff.1 e3
  exact ⟨of_decide_eq_true e2, b', e4, of_decide_eq_true e5, rfl⟩
theorem inbox_ok (h0 : (0 : F) ∉ w.base.committee) (ht : TameAt kem c ω a) {s i b}
    (e : (inbox kem c ω a j y).1 s i = some b) : i ∈ w.base.committee ∧
      OkC ω.2.1 c a.2.1 (barred ω a (.act (.round j y))) b.1 ∧
      OkB ω.2.1 c a.2.1 (barred ω a (.act (.round j y))) b.2.1 ∧ ∃ l t, y.1 s i = some (l, dgB ω.2.1 c b.2.1, t) := by
  obtain ⟨k, b', e1, e2, rfl⟩ := inbox_first e
  have hi := counts_mem ht k
  dsimp only
  rw [upGot_fst]
  exact ⟨hi, okC_up h0 fun δ m => named_first hi e1 δ (mem_union_left _ m),
    ok_up h0 e2 fun δ m => named_first hi e1 δ (mem_union_right _ m), b'.1, b'.2.2, by rw [dg_upB h0 e2, e1]⟩
theorem inbox_ok' (h0 : (0 : F) ∉ w.base.committee) (ht : TameAt kem c ω a) {s i b}
    (e : (inbox kem c ω a j y).2 s i = some b) : OkC ω.2.1 c a.2.1 (barred ω a (.act (.round j y))) b.1 ∧
      OkB ω.2.1 c a.2.1 (barred ω a (.act (.round j y))) b.2 := by
  obtain ⟨e1, k⟩ := Option.filter_eq_some_iff.1 e
  obtain ⟨b', e2, rfl⟩ := Option.map_eq_some_iff.1 e1
  obtain ⟨e3, k'⟩ := Option.filter_eq_some_iff.1 e2
  have n := named_second (ω := ω) (a := a) (j := j) (counts_mem ht (of_decide_eq_true k)) e3
  exact ⟨okC_up h0 fun δ r => n δ (mem_union_left _ r), ok_up h0 (of_decide_eq_true k') fun δ r =>
    n δ (mem_union_right _ r)⟩
theorem out_round {τ : Types} {g : Host F τ} {σ : Scene F τ} {x o} (e : g.out σ j x = some o) : j ∈ g.plan.committee ∧
    round g.plan (g.tablesOf (σ.mem j) (g.filtered σ x)) (g.env j) (σ.mem j) (g.filtered σ x) = some o :=
  let ⟨a, b⟩ := Option.ite_none_right_eq_some.1 e; ⟨(mem_sdiff.1 a.1).1, b⟩
theorem Closed.more (hi : Closed h L J) (hJ : J ⊆ J') : Closed h L J' := fun t m δ e => (hi t m δ e).mono Subset.rfl hJ

theorem round_good (h0 : (0 : F) ∉ w.base.committee) (ht : TameAt kem c ω a)
    (e1 : L = grown kem c ω a (.act (.round j y)))
    (e2 : J = barred ω a (.act (.round j y))) (hc : Clear ω.2.1 L J) {m' o} (e : outOf kem c ω a j y = some (m', o)) :
    Holds ω.2.1 c (gOf kem ω).plan L J m' ∧ ∀ t ∈ o, Ready ω.2.1 c a.2.1
      (view (gOf kem ω).plan (a.1.mem j) (inbox kem c ω a j y)).1 t ∧ OkC ω.2.1 c L J t.1 ∧ OkB ω.2.1 c L J t.2.1 ∧
      ∀ p ∈ shown ω.2.1 c y t, ∀ δ ∈ inner p, Known ω.2.1 L J δ := by
  subst e1 e2
  have hJ : a.2.2 ⊆ barred ω a (.act (.round j y)) := subset_union_left
  have lt := ht.toLite.mono hc le_grown hJ ht.closed
  have hi := ht.closed.more hJ
  have fed : Fed ω.2.1 c _ _ (inbox kem c ω a j y) := fun s i b e => let ⟨k1, k2, k3, _⟩ := inbox_ok h0 ht e
    ⟨k1, k2.mono hc le_grown Subset.rfl hi, k3.mono hc le_grown Subset.rfl hi⟩
  obtain ⟨hj, hr⟩ := out_round e
  have nt := (lt.mem j).noted' fed
  rcases round_cases hr with ⟨-, rfl, rfl, -⟩ | ⟨rfl, k⟩ | ⟨n, s, b, ps, sl, mv, rfl, rfl⟩
  · exact ⟨by constructor <;> simp [Phase.next], nofun⟩
  · refine ⟨?_, nofun⟩
    rcases k with ⟨l, -, rfl⟩ | ⟨t, l, e1, rfl | ⟨s, -, -, rfl⟩⟩
    · exact (lt.mem j).noted fed noted_catchUp (.inr l)
    · exact nt
    · refine { nt with go := fun k => ?_ }
      have := nt.went.1 k
      rw [noted_noted.1.rest] at this
      dsimp only at this
      rw [l] at this
      cases t <;> first | (simp at this; done) | cases e1
  · have hs : shown ω.2.1 c y (context (gOf kem ω).plan n s, b, ps, sl) ⊆ grown kem c ω a (.act (.round j y)) := by
      simp only [grown, e]; exact subset_union_right
    have old : Holds ω.2.1 c (gOf kem ω).plan a.2.1 (barred ω a (.act (.round j y))) _ :=
      ((ht.mem j).mono (hc.mono le_grown Subset.rfl) Subset.rfl hJ ht.closed).noted'
        (y := inbox kem c ω a j y) fun s i b e => let ⟨k1, k2, k3, _⟩ := inbox_ok h0 ht e; ⟨k1, k2, k3⟩
    have rd := ready_move old mv
    have src : ∀ s i b t, (view (gOf kem ω).plan (a.1.mem j) (inbox kem c ω a j y)).1 s i = some (b, t) → _ :=
      fun s i b t e => let ⟨k1, _, k3, k4⟩ := inbox_ok h0 ht (under_eq e); And.intro k1 (And.intro k3 k4)
    have md := rd.made hc le_grown hi hs
    refine ⟨holds_move nt mv md fun e i d t e' _ => ?_, fun t m => ?_⟩
    · subst e
      cases mv
      exact held_new hc le_grown hi hs src rfl rfl e'
    · cases m
      exact ⟨rd, md.ok h0 hc.1, rd.ok h0 hc le_grown hi hs src, rd.closed h0 hc le_grown hi hs src
        fun i hi b e δ m => named_first hi e δ (mem_union_right _ m)⟩
theorem tame_step (h0 : (0 : F) ∉ w.base.committee) (ht : TameAt kem c ω a)
    (hc : Clear ω.2.1 (grown kem c ω a u) (barred ω a u)) : TameAt kem c ω (hstep kem c ω a u) := by
  have hJ : a.2.2 ⊆ barred ω a u := subset_union_left
  have lt := ht.toLite.mono hc le_grown hJ ht.closed
  have b0 : .part none ∈ grown kem c ω a u ∧ .slice none ∈ grown kem c ω a u := ⟨le_grown ht.base.1, le_grown ht.base.2⟩
  have cl : ∀ t ∈ a.2.1, ∀ δ ∈ inner t, Known ω.2.1 (grown kem c ω a u) (barred ω a u) δ := fun t m δ e =>
    (ht.closed t m δ e).mono le_grown hJ
  rcases u with (i | i | ⟨j, y⟩ | t) | _ | t | _ | _
  case hash => exact ⟨lt, b0, fun t' m δ e => (mem_insert.1 m).elim
    (fun k => (known_named (u := .hash t) (k ▸ e)).mono le_grown Subset.rfl) fun m => cl _ m δ e⟩
  case act.corrupt =>
    refine ⟨?_, b0, cl⟩
    simp only [hstep, upAct, Host.step]
    split_ifs with c1 c2
    · exact ⟨lt.mem, lt.log, lt.board, lt.exposed, lt.final⟩
    · exact ⟨lt.mem, lt.log, lt.board, insert_subset c2.1 lt.exposed, lt.final⟩
    · exact lt
  case act.erase => exact ⟨⟨lt.mem, lt.log, lt.board, lt.exposed, lt.final⟩, b0, cl⟩
  case act.fix =>
    refine ⟨?_, b0, cl⟩
    simp only [hstep, upAct, Host.step]
    split_ifs
    · exact ⟨lt.mem, lt.log, lt.board, lt.exposed, lt.final⟩
    · exact lt
  case act.round =>
    simp only [TameAt, hstep, upAct, Host.step]
    cases e : (gOf kem ω).out a.1 j (upX ω.2.1 c a.2.1 j y) with
    | none => exact ⟨lt, b0, fun t m => cl t (by simpa [grown, outOf, e] using m)⟩
    | some o =>
      obtain ⟨m', o⟩ := o
      obtain ⟨k1, k2⟩ := round_good h0 ht rfl rfl hc e
      refine ⟨⟨fun i => ?_, fun t m => ?_, fun n s b m i t e' => ?_, lt.exposed, fun n u m => ?_⟩, b0,
        fun t m => ?_⟩
      · by_cases k : i = j
        · subst k; simpa only [Function.update_self] using k1
        · simpa only [Function.update_of_ne k] using lt.mem i
      · rcases List.mem_append.1 m with m | m
        · obtain ⟨t', e1, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 m)
          exact ⟨(out_round e).1, (k2 _ e1).2.1, (k2 _ e1).2.2.1⟩
        · exact lt.log t m
      · dsimp only at m
        split_ifs at m
        · cases e1 : a.1.board n s with
          | some b' => rw [e1] at m; cases m; exact lt.board n s _ e1 i t e'
          | none =>
            rw [e1] at m
            cases m
            obtain ⟨t', e2, rfl⟩ := Option.map_eq_some_iff.1 e'
            exact (inbox_ok h0 ht (under_eq e2)).2.2.1.mono hc le_grown Subset.rfl (ht.closed.more hJ)
        · exact lt.board n s b m i t e'
      · dsimp only at m
        split_ifs at m
        · cases e1 : a.1.final n with
          | some b' => rw [e1] at m; cases m; exact lt.final n _ e1
          | none =>
            rw [e1] at m
            cases m
            refine ⟨fun s i b r => ?_, fun s i b r => (inbox_ok' h0 ht r).imp
              (·.mono hc le_grown Subset.rfl (ht.closed.more hJ)) (·.mono hc le_grown Subset.rfl (ht.closed.more hJ))⟩
            obtain ⟨b', r', rfl⟩ := Option.map_eq_some_iff.1 r
            exact ⟨(inbox_ok h0 ht r').2.1.mono hc le_grown Subset.rfl (ht.closed.more hJ),
              (inbox_ok h0 ht r').2.2.1.mono hc le_grown Subset.rfl (ht.closed.more hJ)⟩
        · exact lt.final n u m
      · rcases mem_union.1 m with m | m
        · exact cl t m
        · rw [outOf, e] at m
          cases o with
          | none => cases m
          | some o => exact (k2 o rfl).2.2.2 t m
  all_goals exact ⟨lt, b0, cl⟩
theorem tame_after (h0 : (0 : F) ∉ w.base.committee) (hf : Fair kem c ω xs) : TameAt kem c ω (hafter kem c ω xs) := by
  induction xs with
  | nil => exact ⟨⟨fun _ => by constructor <;> simp [hafter], nofun, nofun, empty_subset _, nofun⟩, by simp [hafter],
      fun t m => by rcases (by simpa [hafter] using m : t = _ ∨ t = _) with rfl | rfl <;> nofun⟩
  | cons u xs ih => exact tame_step h0 (ih (hf.mono (List.suffix_cons _ _))) hf
end Seed.Phase.Real

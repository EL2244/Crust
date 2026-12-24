import MoulinCores.Proof.Engine.SimEnterRecord
import MoulinCores.Proof.Engine.Basic

/-! # An entry keeps the invariant of the functionality and the names -/
noncomputable section
namespace MoulinCores.Run.Enter
variable [Draws]
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Circuits Frame Frame.Order Over
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {N : Counts} {X : F.Rules C C'}

/-- The state after an entry in round `r`, with the hidden stream `a` and the record `B'`. -/
def stepTo (f : (F.setting C C').Func) (rid : F.Dg) (a : F.Sources × F.Values) (B' : (F.setting C C').Record) (j : p.Party) (m r : ℕ) :
    (F.setting C C').Func := { f with
  hid := update f.hid rid a, records := update f.records rid (some B'), stand := put f.stand j m (.going rid (r + 1))
  entry := put f.entry j m none }
/-- The entry is allowed. -/
structure Step (f : (F.setting C C').Func) (j : p.Party) (m : ℕ) (rid : F.Dg) (r : ℕ) (B : (F.setting C C').Record) (o : F.Order) : Prop where
  (stand : f.stand j m = .going rid r) (record : f.records rid = some B) (x : B.x = .inl o) (depth : Enterable B o r) (stage : r ≤ B.stage + 1)
/-- What an entry changes in the record. -/
structure Moved (o : F.Order) (j : p.Party) (r : ℕ) (B B' : (F.setting C C').Record) : Prop where
  (x : B'.x = B.x) (req : B'.req = B.req) (car : B'.car = B.car) (las : B'.las = B.las) (named : B'.named = B.named) (stage : B'.stage = B.stage)
  (spoiled : B'.spoiled = B.spoiled) (first : B'.first = B.first) (priv : ∀ l, (B'.priv l).isSome = (B.priv l).isSome)
  given : ∃ e, B'.given = put B.given j r (some e)
  terms : ∀ a l, (B'.terms (.terms a) l).isSome ↔ (B.terms (.terms a) l).isSome ∨ (Sends o j r a ∧ l = j)
  own : ∀ y, (B'.own y).isSome → (B.own y).isSome ∨ ¬ B.req.prog.Formed y

theorem put_apply {G : Setting} {β : Type} (s : G.H → ℕ → β) (i n b l k) : put s i n b l k = if l = i ∧ k = n then b else s l k := by
  by_cases e : l = i <;> simp [Setting.put, e, update_apply]
variable {f : (F.setting C C').Func} {j : p.Party} {m r : ℕ} {rid : F.Dg} {B B' : (F.setting C C').Record} {o : F.Order}
  {a : F.Sources × F.Values} {s₁ : Vec 5 ℤ} {T : Tab (ZV F C C')}
theorem Moved.given_iff (h : Moved o j r B B') (l r') : (B'.given l r').isSome ↔ (l = j ∧ r' = r) ∨ (B.given l r').isSome := by
  obtain ⟨e, he⟩ := h.given
  rw [he, put_apply]; split_ifs with c <;> simp [c]
theorem Moved.joined (h : Moved o j r B B') : B'.Joined ↔ B.Joined := by simp only [Record.Joined, h.req, h.priv]
theorem Moved.hand (h : Moved o j r B B') (t) : B'.hand t = B.hand t := by simp only [Record.hand, h.req, h.car, h.las]
theorem stepTo_record {rid' B''} : (stepTo f rid a B' j m r).records rid' = some B'' ↔
    (rid' = rid ∧ B'' = B') ∨ (rid' ≠ rid ∧ f.records rid' = some B'') := by
  by_cases e : rid' = rid <;> simp [stepTo, e, eq_comm]
theorem stepTo_stand (l k) : (stepTo f rid a B' j m r).stand l k = if l = j ∧ k = m then .going rid (r + 1) else f.stand l k := put_apply ..
theorem stepTo_streams {rid' P} (h : rid' ≠ rid) : (stepTo f rid a B' j m r).streams P rid' = f.streams P rid' := by
  cases e : f.known <;> simp [stepTo, Func.streams, e, update_of_ne h]
theorem stepTo_self {P} (h : f.known.isSome) : ∃ k, f.known = some k ∧ (stepTo f rid a B' j m r).streams P rid = pick a (k P rid) ∧
    f.streams P rid = pick (f.hid rid) (k P rid) := by
  obtain ⟨k, e⟩ := Option.isSome_iff_exists.1 h
  exact ⟨k, e, by simp [stepTo, Func.streams, e], by simp [Func.streams, e]⟩

namespace Step
variable (S : Sound X s₁ f T) (h : Step f j m rid r B o)
include S h
theorem facts : 1 ≤ r ∧ (B.priv j).isSome ∧ B.Joined ∧ (∀ r', (B.given j r').isSome ↔ 1 ≤ r' ∧ r' < r) ∧ j ∉ C ∧ j ∈ F.preparers o.crew ∧
    o.size ≤ F.most ∧ B.req = o.request (X.layout o) := by
  obtain ⟨a, B₀, b, c, d, -, e⟩ := S.going j m rid r h.stand
  obtain rfl := Option.some.inj (b.symm.trans h.record)
  obtain ⟨o₀, x, s, q, -, -, -, -, z⟩ := S.request rid _ b
  obtain rfl := Sum.inl.inj (x.symm.trans h.x)
  exact ⟨a, c, d, e, (z j c).1, (z j c).2, s, q⟩
theorem first_none : B.first = none := by
  obtain ⟨a, -, -, e, c, d, -⟩ := h.facts S
  rcases hf : B.first with _ | ⟨g, y⟩
  · rfl
  · have := (e r).1 ((S.first rid B o g y h.record h.x hf).1.given j d c r a h.depth); omega
variable (M : Moved o j r B B')
include M
theorem runsOn {l k rid'} : RunsOn (stepTo f rid a B' j m r) l k rid' ↔ RunsOn f l k rid' := by
  have n := h.first_none S
  unfold RunsOn
  rw [stepTo_stand]
  split_ifs with c
  · obtain ⟨rfl, rfl⟩ := c
    rw [h.stand]
    constructor <;> rintro (z | ⟨_, z⟩ | ⟨_, _, _, z, -⟩) <;> cases z <;> exact .inr (.inl ⟨_, rfl⟩)
  · refine or_congr_right (or_congr_right ⟨?_, ?_⟩) <;> rintro ⟨out, B₀, y, u, v, w⟩
    · rcases stepTo_record.1 v with ⟨rfl, rfl⟩ | ⟨-, v⟩
      · simp [M.first, n] at w
      · exact ⟨out, B₀, y, u, v, w⟩
    · refine ⟨out, B₀, y, u, stepTo_record.2 (.inr ⟨?_, v⟩), w⟩
      rintro rfl
      obtain rfl := Option.some.inj (v.symm.trans h.record)
      simp [n] at w
/-- A record with a first pass is another one. -/
theorem passed_other {rid' B₀ z} (v : (stepTo f rid a B' j m r).records rid' = some B₀) (w : B₀.first = some z) :
    rid' ≠ rid ∧ f.records rid' = some B₀ := by
  rcases stepTo_record.1 v with ⟨rfl, rfl⟩ | v
  · simp [M.first, h.first_none S] at w
  · exact v
omit M in
theorem other_of_first {rid' B₀ z} (v : f.records rid' = some B₀) (w : B₀.first = some z) : rid' ≠ rid := by
  rintro rfl
  obtain rfl := Option.some.inj (v.symm.trans h.record)
  simp [h.first_none S] at w
theorem sound : Sound X s₁ (stepTo f rid a B' j m r) T := by
  obtain ⟨r1, pj, jn, gv, jc, jp, sz, rq⟩ := h.facts S
  have old {rid' B₀} (v : f.records rid' = some B₀) : ∃ B₁, (stepTo f rid a B' j m r).records rid' = some B₁ ∧
      (B₁ = B₀ ∨ (rid' = rid ∧ B₀ = B ∧ B₁ = B')) := by
    by_cases e : rid' = rid
    · subst e; exact ⟨B', stepTo_record.2 (.inl ⟨rfl, rfl⟩), .inr ⟨rfl, Option.some.inj (v.symm.trans h.record), rfl⟩⟩
    · exact ⟨B₀, stepTo_record.2 (.inr ⟨e, v⟩), .inl rfl⟩
  have other {l k} (e : RunsOn f l k rid) (c : ¬ (l = j ∧ k = m)) : l ≠ j := by
    rintro rfl; exact c ⟨rfl, S.once l k m rid e (.inr (.inl ⟨r, h.stand⟩))⟩
  refine ⟨fun _ _ _ => S.known rid B h.record, fun l e => ?_, fun l k e => ?_, fun rid' B₀ v => ?_, fun l k rid' e => ?_, fun l k rid' r' e => ?_,
    fun l k k' rid' u v => S.once l k k' rid' ((h.runsOn S M).1 u) ((h.runsOn S M).1 v), fun rid' B₀ o₀ v x l => ?_,
    fun rid' B₀ o₀ g y v x w => ?_, fun g e => ?_, S.holds, fun rid' B₀ v y e => ?_, fun l k out e => ?_, S.counted, fun rid' B₀ v => ?_⟩
  · obtain ⟨u, v, w, z⟩ := S.salt l e
    refine ⟨u, v, ?_, z⟩
    rw [stepTo_stand, if_neg]; exact w
    rintro ⟨rfl, c⟩
    have := h.stand; rw [← show f.count l = m from c, w] at this; cases this
  · rw [stepTo_stand, if_neg]; exact S.later l k e
    rintro ⟨rfl, rfl⟩
    have := h.stand; rw [S.later l k e] at this; cases this
  · rcases stepTo_record.1 v with ⟨rfl, rfl⟩ | ⟨-, v⟩
    · obtain ⟨o₀, a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈⟩ := S.request _ _ h.record
      exact ⟨o₀, M.x ▸ a₁, a₂, M.req ▸ a₃, M.spoiled ▸ a₄, M.x ▸ a₅, fun t => by rw [M.hand, M.req]; exact a₆ t, M.stage ▸ a₇,
        fun l e => a₈ l (M.priv l ▸ e)⟩
    · exact S.request _ _ v
  · rw [stepTo_stand] at e; split_ifs at e with c
    obtain ⟨B₀, v, u, w⟩ := S.joined l k rid' e
    obtain ⟨B₁, v₁, rfl | ⟨rfl, rfl, rfl⟩⟩ := old v
    · exact ⟨_, v₁, u, w⟩
    · refine ⟨_, v₁, M.priv l ▸ u, fun r' => Option.not_isSome_iff_eq_none.1 fun z => ?_⟩
      rcases (M.given_iff l r').1 z with z | z
      · exact other (.inl e) c z.1
      · simp [w r'] at z
  · rw [stepTo_stand] at e; split_ifs at e with c
    · obtain ⟨rfl, rfl⟩ := c
      obtain ⟨rfl, rfl⟩ := Stand.going.inj e
      refine ⟨by omega, B', stepTo_record.2 (.inl ⟨rfl, rfl⟩), M.priv l ▸ pj, M.joined.2 jn, by have := h.stage; rw [M.stage]; omega, fun r' => ?_⟩
      rw [M.given_iff, gv]; simp only [true_and]; omega
    · obtain ⟨u, B₀, v, w₁, w₂, w₃, w₄⟩ := S.going l k rid' r' e
      obtain ⟨B₁, v₁, rfl | ⟨rfl, rfl, rfl⟩⟩ := old v
      · exact ⟨u, _, v₁, w₁, w₂, w₃, w₄⟩
      · refine ⟨u, _, v₁, M.priv l ▸ w₁, M.joined.2 w₂, M.stage ▸ w₃, fun r'' => ?_⟩
        rw [M.given_iff, w₄]; simp [other (.inr (.inl ⟨r', e⟩)) c]
  · rcases stepTo_record.1 v with ⟨rfl, rfl⟩ | ⟨-, v⟩
    · obtain rfl := Sum.inl.inj (x.symm.trans (M.x.trans h.x))
      obtain ⟨u, w⟩ := S.given _ _ _ h.record h.x l
      refine ⟨fun r' z => ?_, fun b => ?_⟩
      · rw [M.joined, M.priv, M.stage]
        rcases (M.given_iff l r').1 z with ⟨rfl, rfl⟩ | z
        · exact ⟨jn, pj, h.stage⟩
        · exact u r' z
      · rw [M.terms, w, M.given_iff, Sends]
        constructor
        · rintro (⟨a, b, c⟩ | ⟨⟨a, b, c⟩, rfl⟩)
          exacts [⟨a, b, .inr c⟩, ⟨a, c, .inl ⟨rfl, b.symm⟩⟩]
        · rintro ⟨a, b, ⟨rfl, c⟩ | c⟩
          exacts [.inr ⟨⟨a, c.symm, b⟩, rfl⟩, .inl ⟨a, b, c⟩]
    · exact S.given _ _ _ v x l
  · obtain ⟨ne, v⟩ := h.passed_other S M v w
    obtain ⟨u₁, u₂, u₃⟩ := S.first _ _ _ _ _ v x w
    rw [stepTo_streams ne]
    exact ⟨u₁, u₂, fun rid'' B₁ y' v' w' => u₃ _ _ _ (h.passed_other S M v' w').2 w'⟩
  · obtain ⟨rid', B₀, y, v, w⟩ := S.made g e
    exact ⟨rid', B₀, y, stepTo_record.2 (.inr ⟨h.other_of_first S v w, v⟩), w⟩
  · rcases stepTo_record.1 v with ⟨rfl, rfl⟩ | ⟨-, v⟩
    · rw [M.req]; exact (M.own y e).elim (S.own _ _ h.record y) id
    · exact S.own _ _ v y e
  · rw [stepTo_stand] at e; split_ifs at e with c
    obtain ⟨rid', B₀, y, got, v, w, z⟩ := S.passed l k out e
    have ne := h.other_of_first S v w
    exact ⟨rid', B₀, y, got, stepTo_record.2 (.inr ⟨ne, v⟩), w, by rwa [stepTo_streams ne]⟩
  · rcases stepTo_record.1 v with ⟨rfl, rfl⟩ | ⟨-, v⟩
    · rw [show B₀.las = B.las from congrArg (·.las) (M.hand (f.streams B.req.prog rid')), M.req]; exact S.las _ _ h.record
    · exact S.las _ _ v

omit S h M in
theorem at_iff {s s' : F.Home C C'} (hs : s'.toFront = s.toFront) {name n o' rid' B₀} : At s' (stepTo f rid a B' j m r) name n o' rid' B₀ ↔
    (rid' = rid ∧ B₀ = B' ∧ s.orders[n]? = some o' ∧ name n = some rid ∧ B'.x = .inl o') ∨ (rid' ≠ rid ∧ At s f name n o' rid' B₀) := by
  have : s'.orders = s.orders := congrArg Front.orders hs
  simp only [At, stepTo_record, this]
  constructor
  · rintro ⟨a, b, ⟨rfl, rfl⟩ | ⟨c, d⟩, e⟩
    exacts [.inl ⟨rfl, rfl, a, b, e⟩, .inr ⟨c, a, b, d, e⟩]
  · rintro (⟨rfl, rfl, a, b, e⟩ | ⟨c, a, b, d, e⟩)
    exacts [⟨a, b, .inl ⟨rfl, rfl⟩, e⟩, ⟨a, b, .inr ⟨c, d⟩, e⟩]
omit S in
/-- A batch after the entry, read before it. -/
theorem at_back {s s' : F.Home C C'} (hs : s'.toFront = s.toFront) {name n o' rid' B₀} (e : At s' (stepTo f rid a B' j m r) name n o' rid' B₀) :
    (rid' = rid ∧ B₀ = B' ∧ o' = o ∧ At s f name n o rid B) ∨ (rid' ≠ rid ∧ At s f name n o' rid' B₀) := by
  rcases (at_iff hs).1 e with ⟨a, b, c, d, x⟩ | e
  · obtain rfl := Sum.inl.inj (x.symm.trans (M.x.trans h.x))
    exact .inl ⟨a, b, rfl, c, d, h.record, h.x⟩
  · exact .inr e
omit S in
theorem at_forth {s s' : F.Home C C'} (hs : s'.toFront = s.toFront) {name n o' rid' B₀} (e : At s f name n o' rid' B₀) :
    (rid' = rid ∧ B₀ = B ∧ o' = o ∧ At s' (stepTo f rid a B' j m r) name n o rid B') ∨
      (rid' ≠ rid ∧ At s' (stepTo f rid a B' j m r) name n o' rid' B₀) := by
  by_cases c : rid' = rid
  · subst c
    obtain rfl := Option.some.inj (e.2.2.1.symm.trans h.record)
    obtain rfl := Sum.inl.inj (e.2.2.2.symm.trans h.x)
    exact .inl ⟨rfl, rfl, rfl, (at_iff hs).2 (.inl ⟨rfl, rfl, e.1, e.2.1, M.x.trans h.x⟩)⟩
  · exact .inr ⟨c, (at_iff hs).2 (.inr ⟨c, e⟩)⟩
theorem names {s : F.Home C C'} {name} (H : Names N s f name) (y) : Names N { s with noise := y } (stepTo f rid a B' j m r) name := by
  have back := fun {n o' rid' B₀} => h.at_back (a := a) M (s := s) (s' := { s with noise := y }) rfl (name := name) (n := n) (o' := o')
    (rid' := rid') (B₀ := B₀)
  have forth := fun {n o' rid' B₀} => h.at_forth (a := a) M (s := s) (s' := { s with noise := y }) rfl (name := name) (n := n) (o' := o')
    (rid' := rid') (B₀ := B₀)
  refine { H with
    named := fun n o' e => ?_, unlisted := fun rid' B₀ o' v x e l hl => ?_, status := ⟨fun n o' rid' B₀ e l => ?_, H.status.2⟩
    runs := ⟨fun l k n e => ?_, fun l k n o' rid' B₀ e hl u => ?_⟩, batch := fun g n e => ?_
    results := fun l n => ⟨(H.results l n).1, fun out e => ?_⟩ }
  · obtain ⟨rid', B₀, u⟩ := H.named n o' e
    rcases forth u with ⟨-, -, rfl, u⟩ | ⟨-, u⟩ <;> exact ⟨_, _, u⟩
  · rcases stepTo_record.1 v with ⟨rfl, rfl⟩ | ⟨-, v⟩
    · have := H.unlisted _ _ _ h.record (M.x ▸ x) e l hl
      exact Option.not_isSome_iff_eq_none.1 (by rw [M.priv, this]; simp)
    · exact H.unlisted _ _ _ v x e l hl
  · rcases back e with ⟨-, rfl, rfl, u⟩ | ⟨-, u⟩
    · rw [M.priv]; exact H.status.1 _ _ _ _ u l
    · exact H.status.1 _ _ _ _ u l
  · obtain ⟨u₁, u₂, o', rid', B₀, u, hl, u₃⟩ := H.runs.1 l k n e
    have st : (stepTo f rid a B' j m r).stand l k ≠ .idle := by rw [stepTo_stand]; split_ifs; simp; exact u₂
    have ru : (stepTo f rid a B' j m r).stand l k = .over ∨ RunsOn (stepTo f rid a B' j m r) l k rid' := by
      refine u₃.imp (fun z => ?_) (h.runsOn S M).2
      rw [stepTo_stand, if_neg]; exact z
      rintro ⟨rfl, rfl⟩; rw [h.stand] at z; cases z
    rcases forth u with ⟨rfl, -, rfl, u⟩ | ⟨-, u⟩ <;> exact ⟨u₁, st, _, _, _, u, hl, ru⟩
  · rcases back e with ⟨rfl, -, rfl, v⟩ | ⟨-, v⟩ <;> exact H.runs.2 _ _ _ _ _ _ v hl ((h.runsOn S M).1 u)
  · obtain ⟨o', rid', B₀, z, u, w, q⟩ := H.batch g n e
    rcases forth u with ⟨c, -⟩ | ⟨-, u'⟩
    · exact (h.other_of_first S u.2.2.1 w c).elim
    · exact ⟨_, _, _, _, u', w, q⟩
  · obtain ⟨u, k, v, w⟩ := (H.results l n).2 out e
    refine ⟨u, k, v, ?_⟩
    rw [stepTo_stand, if_neg]; exact w
    rintro ⟨rfl, rfl⟩; rw [h.stand] at w; cases w
end Step

end MoulinCores.Run.Enter

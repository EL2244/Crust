import Refine.SeedEngineFirm.Proof.BuiltRules.Finish
import Refine.SeedEngineFirm.Proof.BuiltRules.Runs
import Refine.SeedEngineFirm.Proof.Honest.Batch.Built
/-! # The plans of batches -/
noncomputable section
namespace Refine.SeedEngineFirm.Builder.Tidy
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open Refine.SeedEngine Refine.SeedEngine.Batch
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Tallied)
open Build (word vec snoc need told bare addNode addShown addStep Makes word_val vec_val snoc_val vec_nil need_refused)
open Full (Firm Unturned plainUse gives mem_get get_left get_right prefix_get addRow addNodes drawnIn apart maskedIn maskedStep toldStep
  mem_vec lone slotOf)
open Honest (Sited Slotted IsLast)
open Dispute (placeOf lineOf LinesAt OwnWires)
variable {P : Plan} {l : List Line} {b k p q : ℕ} {L : Line}

theorem last_one {α : Type} {v : List α} {x : α} (h : x ∈ v) (u : ∀ y ∈ v, y = x) : v.getLast? = some x := by
  rw [List.getLast?_eq_some_getLast (List.ne_nil_of_mem h), u _ (List.getLast_mem _)]
theorem one_of {α β : Type} [Inhabited α] {v : List α} {f : α → List β} (h : (v.flatMap f).Nodup) {x y a} (hx : x ∈ v) (hy : y ∈ v) (h1 : a ∈ f x)
    (h2 : a ∈ f y) : x = y := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
  obtain rfl := Full.nodup_flat h hi hj (getElem!_pos v i hi ▸ h1) (getElem!_pos v j hj ▸ h2)
  rfl
/-- Place p gives the wire of the line, or else its reply. -/
def Hits (P : Plan) (L : Line) (p : ℕ) : Prop :=
  (∃ w ∈ L.wire, (step P p).out = some w) ∨ L.wire = none ∧ ∃ u ∈ L.public, (step P p).public = some u
theorem masked_out {s : Step} {a} (h : a ∈ Dispute.masked s) : ∃ o ∈ s.out, o.val = a.2.1 := by
  simp only [Dispute.masked, Option.mem_def, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨_, -, o, x, _, -, rfl⟩ := h
  exact ⟨o, x, rfl⟩
theorem place_list (P : Plan) (k : ℕ) : ∃ v : List ℕ, placeOf P k = v.getLast? ∧ ∀ p, p ∈ v ↔ p < P.steps.val.length ∧
    ((∃ w ∈ (line P k).wire, ∃ a ∈ Dispute.masked (step P p), a.2.1 = w.val) ∨ (line P k).wire = none ∧ Dispute.masked (step P p) = none ∧
      (line P k).public ≠ none ∧ (step P p).public = (line P k).public) :=
  ⟨_, rfl, fun p => by rw [List.mem_filter, List.mem_range]; cases (line P k).wire <;> simp⟩
theorem hits_of (h : (∃ w ∈ L.wire, ∃ a ∈ Dispute.masked (step P p), a.2.1 = w.val) ∨ L.wire = none ∧ Dispute.masked (step P p) = none ∧
    L.public ≠ none ∧ (step P p).public = L.public) : Hits P L p := by
  refine h.imp (fun ⟨w, e, a, x, y⟩ => ?_) fun ⟨e, _, x, y⟩ => ?_
  · obtain ⟨o, z, v⟩ := masked_out x
    exact ⟨w, e, z.trans (congrArg some (UScalar.eq_of_val_eq (v.trans y)))⟩
  · obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 x
    exact ⟨e, u, hu, y.trans hu⟩
theorem own_wires (g : (P.steps.val.flatMap gives).Nodup) : OwnWires P := by
  refine (g.map fun _ _ => UScalar.eq_of_val_eq (ty := .Usize)).sublist ?_
  unfold Dispute.given
  rw [List.map_flatMap, List.map_flatMap]
  refine List.Sublist.flatMap_right _ fun s _ => ?_
  cases e : Dispute.masked s with
  | none => simp
  | some a =>
    obtain ⟨o, x, y⟩ := masked_out e
    simp [gives, show s.out = some o from x, y, Function.comp_def]
theorem class_of {c : Tallied} {t : Test} (T : TestIn P c t) (h : k ∈ Slots.order t) : classOf (line P k).ring = classOf t.ring := by
  rcases T.rules with r | r | r | ⟨-, r⟩ <;> rw [r.ring] <;> rcases List.mem_append.1 h with h | h
  any_goals rw [(r.whole k h).2.1]
  iterate 3 rw [show (line P k).ring = _ from (r.small k h).2.1]; rfl
  obtain ⟨_, e, -⟩ := (r.small k h).2.1
  rw [e]; rfl

variable (F : FirmOk P)
include F
theorem kept_or_open (hp : p < P.steps.val.length) : let s := step P p
    (s.kind = .Kept → ∃ a o, s.mask = some a ∧ s.out = some o ∧ ∃ x ∈ Dispute.masked s, x.2.1 = o.val) ∧
    (s.kind = .Open → Dispute.masked s = none ∧ s.public.isSome) ∧ ∀ o ∈ s.out, (node P o.val).op = .Shown := by
  have x := (F.steps p hp).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  dsimp only at x ⊢
  generalize step P p = s at *
  refine ⟨fun e => ?_, fun e => ?_, fun o ho => ?_⟩
  · rw [e] at x
    obtain ⟨⟨a, o, u, x1, x2, x3, -⟩, -⟩ := x
    exact ⟨a, o, x1, x2, _, by simp [Dispute.masked, x1, x2, x3]; rfl, rfl⟩
  · rw [e] at x
    exact ⟨by simp [Dispute.masked, x.1.1], x.1.2.2⟩
  · revert x
    cases s.kind <;> simp +contextual [show s.out = some o from ho]
theorem rowed_hits (hp : p < P.steps.val.length) (r : Build.Rowed (step P p) L) : Hits P L p := by
  obtain ⟨x, y, -⟩ := kept_or_open F hp
  rcases r.2.2.2 with ⟨e, r1, -⟩ | ⟨e, r1, r2⟩
  · obtain ⟨_, o, -, z, -⟩ := x e
    exact .inl ⟨o, r1.trans z, z⟩
  · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (y e).2
    exact .inr ⟨r1, u, r2.trans hu, hu⟩
variable (E : Ended P l b)
include E
theorem one_place (hp : p < P.steps.val.length) (hq : q < P.steps.val.length) (x : Hits P L p) (y : Hits P L q) : p = q := by
  rcases x with ⟨w, x1, x2⟩ | ⟨x1, u, x2, x3⟩ <;> rcases y with ⟨v, y1, y2⟩ | ⟨y1, v, y2, y3⟩
  · obtain rfl := Option.mem_unique x1 y1
    exact Full.nodup_flat E.gives hp hq (List.mem_append_left _ (Option.mem_toList.2 x2)) (List.mem_append_left _ (Option.mem_toList.2 y2))
  · cases y1.symm.trans x1
  · cases x1.symm.trans y1
  · obtain rfl := Option.mem_unique x2 y2
    exact (F.fresh q hq u y3).2 p hp x3
theorem place_of (hp : p < P.steps.val.length) (r : Build.Rowed (step P p) (line P k)) : placeOf P k = some p := by
  obtain ⟨v, e, m⟩ := place_list P k
  refine e ▸ last_one ((m p).2 ⟨hp, ?_⟩) fun y hy => one_place F E ((m y).1 hy).1 hp (hits_of ((m y).1 hy).2) (rowed_hits F hp r)
  obtain ⟨x, y, -⟩ := kept_or_open F hp
  rcases r.2.2.2 with ⟨e, r1, -⟩ | ⟨e, r1, r2⟩
  · obtain ⟨_, o, -, z, v⟩ := x e
    exact .inl ⟨o, r1.trans z, v⟩
  · exact .inr ⟨r1, (y e).1, r2 ▸ Option.isSome_iff_ne_none.1 (y e).2, r2.symm⟩
omit F in
theorem not_late {w : ℕ} (h : w < b) : ∀ D ∈ dealers P, w ∉ lateOf D := fun D hD y =>
  absurd (E.late.2 w (List.mem_flatMap.2 ⟨D, hD, y⟩)) (by omega)
omit F in
theorem not_last {w : ℕ} (h : w < b) : ¬ IsLast P w := fun ⟨D, hD, y⟩ => not_late E h D hD (by simp [lateOf, nats, y])
variable (run : P.run = false)
include run
theorem kinds (hL : L ∈ l) : Claimed P L ∨ RowOf P L := by
  have B := Proof.Safe.batch_of F run
  rcases (E.lines.2.2.2 L hL).2 with x | x | ⟨s, hs, _, _, _, _, _, _, x1, x2, -⟩ | x
  exacts [.inl x, .inr x, by obtain ⟨_, -, -, -, -, y⟩ := (B.flow.forms s hs _ x2).2; simp [y] at x1, absurd x.1 B.alone.1]
/-- A line with a place is the row of this place, and comes before the rows of the link. -/
theorem row_of (hk : k < P.lines.val.length) (h : p ∈ placeOf P k) : p < P.steps.val.length ∧ k < l.length ∧
    Honest.Repeats (line P k) (step P p) := by
  obtain ⟨v, e, m⟩ := place_list P k
  obtain ⟨hp, x⟩ := (m p).1 (List.mem_of_getLast? (e ▸ h))
  replace x := hits_of x
  have lt : k < l.length := by
    by_contra o
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 o)
    have : line P (l.length + j) ∈ (dealers P).flatMap dealerRows := by
      unfold line; rw [E.lines.1] at hk ⊢; rw [get_right]; exact mem_get (by simpa using hk)
    obtain ⟨D, hD, y⟩ := List.mem_flatMap.1 this
    have B := (Proof.Safe.batch_of F run).link
    rw [if_pos (by by_contra z; simp [dealers, Option.not_isSome_iff_eq_none.1 z] at hD)] at B
    have g := (B.1.dealers D hD).rows.2.2.1.2
    simp only [dealerRows, List.mem_cons, List.not_mem_nil, or_false] at y
    rcases y with y | y <;> rw [y] at x <;> rcases x with ⟨_, ⟨⟩, x⟩ | ⟨-, _, ⟨⟩, -⟩
    cases g.symm.trans ((kept_or_open F hp).2.2 _ x)
  have mem : line P k ∈ l := by unfold line; rw [E.lines.1, get_left _ lt]; exact mem_get lt
  refine ⟨hp, lt, ?_⟩
  rcases kinds F E run mem with y | ⟨s, hs, y⟩
  · rcases x with ⟨_, x, -⟩ | ⟨-, _, x, -⟩
    exacts [(nomatch y.1.2.1.symm.trans x), nomatch y.1.2.2.symm.trans x]
  · obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hs
    rw [Batch.Proof.step_eq hq] at y
    exact one_place F E hq hp (rowed_hits F hq y.2.2.2.2) x ▸ y
theorem lines_at (bd : Binds P) (un : ∀ i < P.lines.val.length, i ∈ under P 0) : LinesAt P := by
  have B := Proof.Safe.batch_of F run
  have get {i} (hi : i < l.length) : line P i = l[i]! := by unfold line; rw [E.lines.1, get_left _ hi]
  refine ⟨fun k hk p h => ?_, fun p hp h => ?_, fun t ht k hk e => ?_⟩
  · obtain ⟨hp, lt, r⟩ := row_of F E run hk h
    refine ⟨r.1, r.2.1.symm, r.2.2.1.symm, r.2.2.2.2, last_one (List.mem_filter.2 ⟨List.mem_range.2 hk, decide_eq_true h⟩) fun j hj => ?_,
      fun D hD w hw => not_late E ((E.lines.2.2.2 _ (get lt ▸ mem_get lt)).1 w hw) D hD⟩
    obtain ⟨j1, j2⟩ := List.mem_filter.1 hj
    obtain ⟨-, lj, r'⟩ := row_of F E run (List.mem_range.1 j1) (of_decide_eq_true j2)
    have x := rowed_hits F hp r.2.2.2.2
    have y := rowed_hits F hp r'.2.2.2.2
    rw [get lt] at x r
    rw [get lj] at y r'
    obtain ⟨-, n1, n2, -⟩ := E.lines
    rw [List.filterMap_eq_flatMap_toList] at n1 n2
    rcases x with ⟨w, x1, x2⟩ | ⟨x1, u, x2, x3⟩ <;> rcases y with ⟨v, y1, y2⟩ | ⟨y1, v, y2, y3⟩
    · cases x2.symm.trans y2
      exact Full.nodup_flat n1 lj lt (Option.mem_toList.2 y1) (Option.mem_toList.2 x1)
    · rcases r.2.2.2.2.2.2.2 with z | z <;> rcases r'.2.2.2.2.2.2.2 with z' | z' <;> simp_all
    · rcases r.2.2.2.2.2.2.2 with z | z <;> rcases r'.2.2.2.2.2.2.2 with z' | z' <;> simp_all
    · cases x3.symm.trans y3
      exact Full.nodup_flat n2 lj lt (Option.mem_toList.2 y2) (Option.mem_toList.2 x2)
  · obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 ((F.steps p hp).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i hi).2.2.2.1
    obtain ⟨_, -, -, -, -, y⟩ := (B.flow.forms _ (mem_get hp) f hf).2
    obtain ⟨L, hL, -, -, -, r⟩ := bd.rows _ (mem_get hp) f hf y
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hL
    rw [Batch.Proof.line_eq hk] at r
    exact List.getLast?_isSome.2 (List.ne_nil_of_mem (List.mem_filter.2 ⟨List.mem_range.2 hk, decide_eq_true (place_of F E hp r)⟩))
  · obtain ⟨c, hc, -⟩ := B.tally
    have T := F.tallies.2 c (by simp [hc])
    have u := un k hk
    rw [under, hc] at u
    rw [hc] at ht
    obtain ⟨t', ht', y⟩ := List.mem_flatMap.1 u
    have pw : c.tests.val.Pairwise fun a b => classOf a.ring = classOf b.ring → a = b :=
      (List.pairwise_map.1 ((by simp [classOf] : List.Pairwise (classOf · ≠ classOf ·) _).sublist T.rings.2)).imp fun x z => absurd z x
    have : Std.Symm fun a b : Test => classOf a.ring = classOf b.ring → a = b := ⟨fun _ _ x z => (x z.symm).symm⟩
    exact pw.forall_of_forall (fun _ _ _ => rfl) ht' ht ((class_of (T.tests t' ht') y).symm.trans e) ▸ y
theorem slotted (en : Honest.Entered P) : Slotted P := by
  have B := Proof.Safe.batch_of F run
  have plain {s} (hs : s ∈ P.steps.val) {f} (hf : f ∈ s.form) : s.inner = none ∧ reads f = formWires f :=
    let ⟨L, hL, x, _, _, y⟩ := (B.flow.forms s hs f hf).2; ⟨y, Build.reads_none (x ▸ B.search.plain.2.1 L hL)⟩
  have place {s} (hs : s ∈ P.steps.val) {f} (hf : f ∈ s.form) (w) (hw : w ∈ nats s.mask.toList ++ formWires f ++ dotWires s) :
      (node P w).slot = s.slot := by
    have y := E.slots.2 s hs
    rw [List.append_assoc] at hw
    refine (List.mem_append.1 hw).elim (fun o => ?_) fun o => ((y.2.2 f hf).1 w o).2
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 o
    exact ((y.1 v (Option.mem_toList.1 hv)).2 (by simp [show s.form = some f from hf])).2
  refine ⟨⟨E.late.1, en, fun D hD => ⟨fun u hu y => ?_, (E.link D hD).2⟩⟩, fun w hw => ?_, fun x hx => ⟨fun a ha => ((E.slots.1 x hx).1 a ha).2,
    (E.slots.1 x hx).2⟩, fun s hs => ⟨fun a ha o ho => ?_, fun a ha => ?_⟩, fun s hs f hf => ⟨fun w hw => ?_, ((E.slots.2 s hs).2.2 f hf).2.1⟩,
    fun L hL => ?_, fun c hc t ht => (E.tests c hc t ht).2⟩
  · obtain ⟨i, hi, y⟩ := List.mem_flatMap.1 y
    obtain ⟨a, ha, y⟩ := List.mem_map.1 y
    have := E.numbers _ (mem_get ((B.dealers.2.2 D hD i).1 hi).1) a ha
    have := (E.link D hD).1 u hu
    omega
  · obtain ⟨x, y⟩ := List.mem_filter.1 hw
    exact (E.given w (List.mem_range.1 x) (.inl (of_decide_eq_true y))).imp id List.mem_flatMap.1
  · obtain ⟨_, x, y⟩ := ((E.slots.2 s hs).1 a ha).1 o ho
    exact y.2.trans x.2.symm
  · obtain ⟨_, x, y⟩ := (E.slots.2 s hs).2.1 a ha
    exact y.2.trans x.2.symm
  · rw [(plain hs hf).2] at hw
    exact ⟨place hs hf w hw, not_last E (E.forms s hs f hf (plain hs hf).1 w hw)⟩
  have st := Build.reads_none (B.search.plain.2.1 L hL)
  rcases List.mem_append.1 (E.lines.1 ▸ hL) with o | o
  · have lt (w) (hw : w ∈ rowWires { L with parts := .new _ }) : ¬ IsLast P w := not_last E ((E.lines.2.2.2 L o).1 w (by
      simp only [rowWires, nats, List.map_append, List.mem_append] at hw ⊢
      rcases hw with y | (y | y) | y
      exacts [.inl y, .inr (.inl (.inl y)), by simp at y, .inr (.inr y)]))
    rcases kinds F E run o with ⟨x1, x2, -, s, x3, x4⟩ | ⟨s, hs, x1, x2, -, x3, -, -, x4, x5⟩
    · rw [show L.slot = some s from x3]
      exact fun w hw => ⟨(x4 w (by simpa [rowWires, st, x1.2.1, x2, nats] using hw)).2, lt w hw⟩
    · rw [x4]
      refine fun w hw => ⟨?_, lt w hw⟩
      simp only [rowWires, st, nats, List.map_append, List.mem_append] at hw
      rcases hw with y | (y | y) | y
      · exact place hs x1 w (by simp [y])
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 y
        obtain ⟨e, y1, -⟩ := x5.resolve_right fun z => by simp [z.2.1] at hv
        obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hs
        rw [Batch.Proof.step_eq hp] at *
        obtain ⟨a, _, y2, -⟩ := (kept_or_open F hp).1 e
        obtain ⟨_, z1, z2⟩ := ((E.slots.2 _ hs).1 a y2).1 v (y1 ▸ Option.mem_toList.1 hv)
        exact (z2.2.trans z1.2.symm).trans (place hs x1 _ (by simp [y2, nats]))
      · simp at y
      · refine place hs x1 w (List.mem_append_right _ ?_)
        simpa [dotWires, x3, ← x2, List.map_flatMap] using y
  · obtain ⟨D, hD, y⟩ := List.mem_flatMap.1 o
    simp only [dealerRows, List.mem_cons, List.not_mem_nil, or_false] at y
    rcases y with rfl | rfl
    · intro w hw
      have hw : w = D.left.val ∨ w = D.right.val ∨ w = D.claims.val := by simpa [rowWires, reads, formWires, starWires, nats, vec_val] using hw
      refine ⟨UScalar.eq_of_val_eq ((E.link D hD).2 w (by simp; tauto)), fun ⟨D', hD', e⟩ => ?_⟩
      obtain rfl := one_of E.late.1 hD hD' (a := w) (by simp [lateOf, nats]; tauto) (by simp [lateOf, nats, e])
      have := (List.nodup_flatMap.1 E.late.1).1 D hD
      simp only [lateOf, nats, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons] at this
      omega
    · rintro _ ⟨⟩
      exact ⟨D, hD, rfl⟩
theorem low_own (w) (hw : w < P.nodes.val.length) (a) (e : (node P w).op = .Low a) : w < P.own_wires.val :=
  (E.given w hw (.inr ⟨a, e⟩)).resolve_right fun m => by
    obtain ⟨D, hD, y⟩ := List.mem_flatMap.1 m
    have K := (Proof.Safe.batch_of F run).link
    rw [if_pos (by by_contra c; simp [dealers, Option.not_isSome_iff_eq_none.1 c] at hD)] at K
    obtain ⟨a1, a2, a3, a4⟩ := (K.1.dealers D hD).rows
    simp only [lateOf, nats, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at y
    have : (node P w).op = .Given := by rcases y with rfl | rfl | rfl | rfl; exacts [a1.2, a2.2, a3.2, a4.2]
    cases e.symm.trans this
omit F E run in
theorem batch_rules : BatchRules := fun c n h hn P hP => by
  obtain ⟨F, run, bd, -, un, -⟩ := closes_holds c n h hn P hP
  obtain ⟨l, b, E⟩ := ended h hn P hP
  obtain ⟨k, hk, -⟩ := (Proof.Safe.batch_of F run).tally
  have en := Honest.Parts.entered h hn P hP
  exact ⟨sited_of F E.gives (by simp [hk]) fun k hk t ht => (E.tests k hk t ht).1, slotted F E run en, en, own_wires E.gives, E.late.1,
    lines_at F E run bd un, E.streams, low_own F E run, l, E.lines.1, fun L hL => (kinds F E run hL).imp_left (·.1)⟩

end Refine.SeedEngineFirm.Builder.Tidy

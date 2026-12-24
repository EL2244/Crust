import Graupel.Adaptive.Keygen.Proof.Whole.Plan
/-! # In many sessions names count only by their keys -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Entire
open Classical Finset Function Common Common.Threshold MoulinUnaided.EngineWire
open Moulin.Engine (Crs)
open Net (Seat Base)
open Rounds (Joint Line Nonces)
open ManyRounds (Move Among Halls halls placed fresh seated)
open RoundsKeyed (joint Naming)
open Made (Alike Fronts Stages Sim Both reads tossing low_cells order_sim answer_sim After)
set_option exponentiation.threshold 512
variable {T N : ℕ} {J : Joint N} {m : ℕ} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {n Q : ℕ} {K K' : RoundsKeyed.Keys m}

/-! ## Lists of sessions -/
section
variable {α σ : Type} [BEq α] {P : σ → σ → Prop} {l l' : List (α × σ)}
theorem lookup_rel (h : List.Forall₂ (fun y y' => y.1 = y'.1 ∧ P y.2 y'.2) l l') (s : α) : Option.Rel P (l.lookup s) (l'.lookup s) := by
  induction h with
  | nil => exact .none
  | @cons a b _ _ e _ ih =>
    obtain ⟨a, x⟩ := a
    obtain ⟨_, x'⟩ := b
    obtain ⟨⟨⟩, e⟩ := e
    simp only [List.lookup_cons]
    cases s == a
    exacts [ih, .some e]
omit [BEq α] in
theorem map_rel (h : List.Forall₂ (fun y y' => y.1 = y'.1 ∧ P y.2 y'.2) l l') {f f' : α × σ → α × σ}
    (e : ∀ y y', y.1 = y'.1 → P y.2 y'.2 → (f y).1 = (f' y').1 ∧ P (f y).2 (f' y').2) :
    List.Forall₂ (fun y y' => y.1 = y'.1 ∧ P y.2 y'.2) (l.map f) (l'.map f') :=
  List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (h.imp fun _ _ q => e _ _ q.1 q.2))
omit [BEq α] in
theorem map_eq {β : Type} (h : List.Forall₂ (fun y y' => y.1 = y'.1 ∧ P y.2 y'.2) l l') {f : α × σ → β}
    (e : ∀ y y', P y.2 y'.2 → f y = f y') : l.map f = l'.map f := by
  induction h with
  | nil => rfl
  | cons q _ ih => rw [List.map_cons, List.map_cons, ih, e _ _ q.2]
end
variable (K K') in
def Rooms (u u' : Halls (N := N) (ManyRounds.Stage T (joint J m) F)) : Prop := (u.1 = u'.1 ∧ u.2.1 = u'.2.1) ∧
  List.Forall₂ (fun y y' => y.1 = y'.1 ∧ Stages K K' y.2 y'.2) u.2.2 u'.2.2
variable (K K') in
/-- The keys that a name has before any reply agree. -/
def Level : Prop := K.2 = K'.2 ∧ ∀ i, Alike K K' i default default
theorem stages_fresh (z : Level K K') (L : List Party) : Stages K K' (fresh T (joint J m) F L) (fresh T (joint J m) F L) :=
  ⟨rfl, ⟨rfl, fun _ => rfl⟩, ⟨rfl, z.2⟩, rfl⟩
theorem stages_seated (L j x) {v v' : ManyRounds.Stage T (joint J m) F} (a : Stages K K' v v') :
    Stages K K' (seated L j x v) (seated L j x v') := by
  obtain ⟨b, y, w⟩ := v
  obtain ⟨b', y', w'⟩ := v'
  obtain ⟨rfl, ⟨rfl, me⟩, rings, same⟩ := a
  unfold seated
  dsimp only
  split_ifs
  · refine ⟨rfl, ⟨rfl, fun i => ?_⟩, rings, same⟩
    dsimp only
    by_cases c : i = j
    · rw [c, update_self]; exact me _
    · rw [update_of_ne c]; exact me i
  · exact ⟨rfl, ⟨rfl, me⟩, rings, same⟩
abbrev Answered {α : Type} (K K' : RoundsKeyed.Keys m) (r r' : α × Halls (N := N) (ManyRounds.Stage T (joint J m) F)) : Prop :=
  r.1 = r'.1 ∧ Rooms K K' r.2 r'.2
theorem within_sim (z : Level K K') (s) {x x' : Wire.Call (joint J m).late T N F} {Rel : x.Ans → x'.Ans → Prop}
    (shared : ManyRounds.Shared x ↔ ManyRounds.Shared x') (fits : ManyRounds.Fits s x ↔ ManyRounds.Fits s x')
    (h : ∀ v v', Stages K K' v v' → Sim (fun r r' => Rel r.1 r'.1 ∧ Stages K K' r.2 r'.2)
      ((Wire.answer _ T N loads F (.inl x) v).via (reads K)) ((Wire.answer _ T N loads F (.inl x') v').via (reads K'))) {u u'} (a : Rooms K K' u u') :
    Sim (fun r r' => Option.Rel Rel r.1 r'.1 ∧ Rooms K K' r.2 r'.2) ((halls T _ loads F Q none (.within s x) u).via (reads K))
      ((halls T _ loads F Q none (.within s x') u').via (reads K')) := by
  obtain ⟨b, L, l⟩ := u
  obtain ⟨b', L', l'⟩ := u'
  obtain ⟨⟨rfl, rfl⟩, all⟩ := a
  simp only [halls, via_ite, via_map, ← shared, ← fits]
  refine .ite (fun _ => (h _ _ (stages_fresh z L)).map fun _ _ r => ⟨.some r.1, ⟨rfl, rfl⟩, all⟩) fun _ => ?_
  have look := lookup_rel all s
  dsimp only at look
  generalize l.lookup s = o at look ⊢
  generalize l'.lookup s = o' at look ⊢
  rcases look with e | _
  · by_cases q : ManyRounds.Fits s x
    · simp only [Option.filter_some, q, decide_true, if_true, Option.elim_some, via_map]
      refine (h _ _ e).map fun _ _ r => ⟨.some r.1, ⟨rfl, rfl⟩, map_rel all fun y y' c d => ?_⟩
      rw [← c]; split_ifs; exacts [⟨rfl, r.2⟩, ⟨c, d⟩]
    · simp only [Option.filter_some, q, decide_false]
      exact .ret ⟨.none, ⟨rfl, rfl⟩, all⟩
  · exact .ret ⟨.none, ⟨rfl, rfl⟩, all⟩
theorem fall_sim (i) {u u'} (a : Rooms K K' u u') : Sim (Answered K K') ((halls T (joint J m) loads F Q none (.fall i) u).via (reads K))
    ((halls T _ loads F Q none (.fall i) u').via (reads K')) := by
  obtain ⟨b, L, l⟩ := u
  obtain ⟨b', L', l'⟩ := u'
  obtain ⟨⟨rfl, rfl⟩, all⟩ := a
  refine .ret ?_
  dsimp only
  split_ifs
  · refine ⟨congrArg some (map_eq all fun y y' e => ?_), ⟨rfl, rfl⟩, map_rel all fun y y' c e => ⟨c, e.1, e.2.1, e.2.2.1, ?_⟩⟩
    · simp only [ManyRounds.shown, e.2.1.1, e.2.2.2]; rfl
    · simp only [ManyRounds.fell, e.2.2.2]
  · exact ⟨rfl, ⟨rfl, rfl⟩, all⟩
theorem seat_sim (z : Level K K') (s j x) {u u'} (a : Rooms K K' u u') : Sim (Answered K K')
    ((halls T (joint J m) loads F Q none (.seat s j x) u).via (reads K)) ((halls T _ loads F Q none (.seat s j x) u').via (reads K')) := by
  obtain ⟨b, L, l⟩ := u
  obtain ⟨b', L', l'⟩ := u'
  obtain ⟨⟨rfl, rfl⟩, all⟩ := a
  refine .ret ⟨rfl, ⟨rfl, rfl⟩, ?_⟩
  have look : l'.lookup s = none ↔ l.lookup s = none := by
    have := lookup_rel all s
    dsimp only at this
    generalize l.lookup s = o at this ⊢
    generalize l'.lookup s = o' at this ⊢
    cases this <;> simp
  simp only [placed, look, ← all.length_eq, reduceCtorEq, if_false]
  refine map_rel ?_ fun y y' c d => ?_
  · split_ifs
    exacts [List.rel_append all (.cons ⟨rfl, stages_fresh z L⟩ .nil), all]
  · rw [← c]; split_ifs; exacts [⟨rfl, stages_seated _ _ _ d⟩, ⟨c, d⟩]

/-! ## Under the moves -/
variable (T J m F) in
abbrev Low := Halls (N := N) (ManyRounds.Stage T (joint J m) F) × Tosses.State ((joint J m).plan ∅)
variable (loads Q K) in
/-- The sessions, the tags and the tosses, over the oracles. -/
def beneath (x : Among T (joint J m) F ⊕ Rounds.Below (joint J m)) (v : Low T J m F) : Prog (RoundsKeyed.Cell N) RoundsKeyed.Cell.Ans
    (Two (Among.Ans T _ F) (Rounds.Below.Ans _) x × Low T J m F) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> ((ManyRounds.below T _ loads F Q x v.1).serve tossing v.2).via fun z => RoundsKeyed.under J m K (.inl z)
theorem inner_eq (s x) (u : SessionsKeyed.Stage T J m F) :
    ((SessionsKeyed.inner T J m loads F n Q s x u).via fun z => RoundsKeyed.under J m K (.inl z)) =
    (fun r => (r.1.1, (r.1.2, r.2.1), r.2.2)) <$> (ManyRounds.ownMoves T _ F n s x u.1.1).serve (beneath loads Q K) (u.1.2, u.2) := by
  have e := serve_serve_pair (ManyRounds.below T (joint J m) loads F Q) tossing (ManyRounds.ownMoves T _ F n s x u.1.1) u.1.2 u.2
  rw [SessionsKeyed.inner, via_map]
  erw [e]
  rw [via_map, via_serve, Functor.map_map]
  refine congrArg₂ Functor.map rfl (congrArg (fun g => Prog.serve g _ _) (funext₂ fun x v => ?_))
  exact via_map ..
variable (K K') in
def Lows (v v' : Low T J m F) : Prop := Rooms K K' v.1 v'.1 ∧ v.2 = v'.2
variable (loads Q K K') in
abbrev Twice {α α' : Type} := Both (α := α) (α' := α') (beneath (T := T) (J := J) (F := F) loads Q K) (beneath loads Q K') (Lows K K')
variable (s : Crs (Base N))
omit s in
theorem two_among {x x' : Among T (joint J m) F} {Rel : x.Ans → x'.Ans → Prop}
    (h : ∀ v v', Rooms K K' v v' → Sim (fun r r' => Rel r.1 r'.1 ∧ Rooms K K' r.2 r'.2)
      ((halls T _ loads F Q none x v).via (reads K)) ((halls T _ loads F Q none x' v').via (reads K'))) :
    Twice loads Q K K' Rel (call (R := Two (Among.Ans T _ F) (Rounds.Below.Ans _)) (.inl x)) (call (R := Two (Among.Ans T _ F) (Rounds.Below.Ans _)) (.inl x')) := by
  refine Both.call (g := beneath loads Q K) (g' := beneath loads Q K') (x := .inl x) (x' := .inl x') fun v v' a => ?_
  rw [beneath, beneath, ManyRounds.below, ManyRounds.below, low_cells, low_cells, Functor.map_map, Functor.map_map]
  exact (h _ _ a.1).map fun _ _ r => ⟨r.1, r.2, a.2⟩
theorem two_toss (x) : Twice (T := T) (F := F) loads Q K K' Eq ((ManyRounds.own T (joint J m) F s).toss x) ((ManyRounds.own T _ F s).toss x) :=
  Both.call (g := beneath loads Q K) (g' := beneath loads Q K') (x := .inr (.inr x)) (x' := .inr (.inr x)) fun v v' a => by
    show Sim _ (.draw (Tosses.host true x v.2) _) (.draw (Tosses.host true x v'.2) _)
    rw [← a.2]
    exact .draw fun _ => .ret ⟨rfl, a.1, rfl⟩
theorem two_tag {a a' : Naming m} {p p' y} (k : Sum.elim (K.1 (RoundsKeyed.between y)) id a = Sum.elim (K'.1 (RoundsKeyed.between y)) id a') :
    Twice (T := T) (F := F) loads Q K K' Eq ((ManyRounds.own T (joint J m) F s).tag ((a, p), y)) ((ManyRounds.own T _ F s).tag ((a', p'), y)) :=
  Both.call (g := beneath loads Q K) (g' := beneath loads Q K') (x := .inr (.inl (.inr ((a, p), y)))) (x' := .inr (.inl (.inr ((a', p'), y))))
    fun v v' b => by
    show Sim (R := RoundsKeyed.Cell.Ans) _ (.ask (.inr (.inr (.inr (Sum.elim (K.1 (RoundsKeyed.between y)) id a, RoundsKeyed.hashed J y)))) _)
      (.ask (.inr (.inr (.inr (Sum.elim (K'.1 (RoundsKeyed.between y)) id a', RoundsKeyed.hashed J y)))) _)
    rw [← k]
    exact .ask fun _ => .ret ⟨rfl, b⟩
theorem two_tags {l l' : Line (joint J m)} {i : Seat N} (a : Alike K K' i.party l.names l'.names) (c d x) : Twice (T := T) (F := F) loads Q K K' Eq
    (Rounds.tags (ManyRounds.own T _ F s).tag l i c d x) (Rounds.tags (ManyRounds.own T _ F s).tag l' i c d x) :=
  .each fun j => .ite (fun _ => two_tag s (a (Seat.party j))) fun _ => .pure rfl
theorem two_tested {l l' : Line (joint J m)} {i : Seat N} (a : Alike K K' i.party l.names l'.names) (C c d x t) :
    Twice (T := T) (F := F) loads Q K K' Eq (Rounds.tested (ManyRounds.own T _ F s).tag C l i c d x t)
      (Rounds.tested (ManyRounds.own T _ F s).tag C l' i c d x t) := by
  refine Both.map (.each fun j => .ite (fun _ => (two_tag s ?_).map fun _ _ q => by rw [q]) fun _ => .pure rfl) fun _ _ q => by rw [q]
  have := a (Seat.party j)
  rwa [min_comm, max_comm] at this

/-! ## The moves in the engine -/
section
variable {u u' : Rounds.Front (joint J m)} (f : Fronts K K' u u') (C : Finset Party)
include f
theorem two_reply (j : Seat N) (i r y g) {a a'} (al : Alike K K' j.party a a') : Twice (T := T) (F := F) loads Q K K' (After K K')
    (Rounds.moves n (ManyRounds.own T _ F s) C (.reply j i r y g a) u) (Rounds.moves n (ManyRounds.own T _ F s) C (.reply j i r y g a') u') := by
  obtain ⟨first, nonces, listed, names⟩ := f.2.1 j i
  simp only [Rounds.moves, ← f.1, ← nonces, ← listed]
  refine .elim _ (.pure ⟨rfl, f⟩) fun ⟨b, c, ns⟩ => .ite (fun _ => .pure ⟨rfl, f⟩) fun _ => ?_
  refine Both.bind (Rel := Eq) (.elim _ (.pure rfl) fun _ => two_tested s names _ _ _ _ _) fun _ _ q => q ▸ .ite (fun _ => .pure ⟨rfl, f⟩) fun _ => ?_
  refine Both.bind (Rel := Eq) (.elim _ (.pure rfl) fun _ => two_toss (T := T) (J := J) (F := F) s (.read ..)) fun _ _ q =>
    q ▸ .elim _ (.pure ⟨rfl, f⟩) fun x => ?_
  refine (Both.sample _).bind fun w _ q => q ▸ ?_
  have new : Alike K K' j.party (if b.dg = [] then a else (u.lines j i).names) (if b.dg = [] then a' else (u'.lines j i).names) := by
    split_ifs; exacts [al, names]
  refine Both.bind (Rel := Eq) (.elim _ (.pure rfl) fun _ => (two_toss s _).map fun _ _ q => by rw [q]) fun _ _ q => q ▸ ?_
  refine Both.bind (Rel := Eq) (.elim _ (.pure rfl) fun _ => two_tags s (by exact new) _ _ _) fun _ _ q =>
    q ▸ .pure ⟨rfl, f.put _ _ _ ⟨first, rfl, rfl, new⟩⟩
theorem two_early (x : Rounds.Move T (joint J m) F) (l₁ : ∀ z, x ≠ .look z) (l₂ : ∀ z, x ≠ .late z) (np : ∀ j i t, x ≠ .pass j i t)
    (nr : ∀ j i r y g a, x ≠ .reply j i r y g a) : Twice loads Q K K' (After K K')
      (Rounds.moves n (ManyRounds.own T _ F s) C x u) (Rounds.moves n (ManyRounds.own T _ F s) C x u') := by
  cases x with
  | late x => exact absurd rfl (l₂ x)
  | start j =>
    simp only [Rounds.moves, ← f.1]
    refine .ite (fun _ => .pure ⟨rfl, f⟩) fun _ => (Both.sample _).map fun r _ q => q ▸ ⟨rfl, f.put _ _ _ ⟨rfl, (f.2.1 ..).2⟩⟩
  | «begin» j i ns =>
    obtain ⟨first, nonces, listed, names⟩ := f.2.1 j i
    simp only [Rounds.moves, ← f.1, ← nonces, ← first]
    refine .ite (fun _ => .pure ⟨rfl, f⟩) fun _ => (two_toss s _).bind fun _ _ q => q ▸ (two_toss s _).bind fun _ _ q => q ▸
      (two_toss s _).bind fun _ _ q => q ▸ .pure ⟨rfl, f.put _ _ _ ⟨rfl, rfl, rfl, names⟩⟩
  | reply => exact absurd rfl (nr _ _ _ _ _ _)
  | pass j i t => exact absurd rfl (np _ _ _)
  | hash x => exact (two_toss s _).map fun _ _ q => ⟨q, f⟩
  | look z => exact absurd rfl (l₁ z)
  | tape j => exact .pure ⟨by rw [f.1], f⟩
  | opening y j => exact .ite (fun _ => (two_toss s _).map fun _ _ q => ⟨by rw [q], f⟩) fun _ => .pure ⟨rfl, f⟩
end

/-! ## All moves -/
variable (K K') in
def Desks (u u' : ManyRounds.Desk (joint J m)) : Prop := Fronts K K' u.front u'.front ∧
  (∀ i s, Option.Rel (fun y y' => y.1.nonces = y'.1.nonces ∧ y.2 = y'.2 ∧ Alike K K' i y.1.names y'.1.names) (u.went i s) (u'.went i s)) ∧
  u.gone = u'.gone ∧ u.fallen = u'.fallen
abbrev Served {α : Type} (K K' : RoundsKeyed.Keys m) (r r' : α × ManyRounds.Desk (joint J m)) : Prop := r.1 = r'.1 ∧ Desks K K' r.2 r'.2
variable {u u' : ManyRounds.Desk (joint J m)} (f : Desks K K' u u') (z : Level K K')
include f
theorem all_reply (j : Seat N) (i r y g) {a a'} (al : Alike K K' j.party a a') : Twice (T := T) (F := F) loads Q K K' (Served K K')
    (ManyRounds.ownMoves T _ F n s (.early (.reply j i r y g a)) u) (ManyRounds.ownMoves T _ F n s (.early (.reply j i r y g a')) u') := by
  simp only [ManyRounds.ownMoves, ManyRounds.moves, ← f.2.2.2]
  exact (two_reply s f.1 _ j i r y g al).map fun _ _ q => ⟨congrArg some q.1, q.2, f.2.1, f.2.2.1, rfl⟩
include z
theorem all_begin (a i x y w k x' y' w' k') : Twice (T := T) (F := F) loads Q K K' (Served K K')
    (ManyRounds.ownMoves T _ F n s (.within a (.order i (.begin x y w k))) u)
    (ManyRounds.ownMoves T _ F n s (.within a (.order i (.begin x' y' w' k'))) u') := by
  have e := f.2.1 i a
  simp only [ManyRounds.ownMoves, ManyRounds.moves]
  generalize u.went i a = o at e ⊢
  generalize u'.went i a = o' at e ⊢
  rcases e with @⟨p, p', -, past, names⟩ | _
  · refine Made.Both.map (Rel := Option.Rel Eq) (two_among (x := .within a (.order i (.begin a p.2 p.1.names k)))
      (x' := .within a (.order i (.begin a p'.2 p'.1.names k'))) fun v v' b => within_sim (Rel := Eq)
        (x := .order i (.begin a p.2 p.1.names k)) (x' := .order i (.begin a p'.2 p'.1.names k')) z a Iff.rfl Iff.rfl
        (fun v v' b => order_sim z.1 i (.inr ⟨_, _, _, k, _, k', rfl, ?_, names⟩) b) b) fun _ _ q => ⟨?_, f⟩
    · rw [past]
    · rcases q with rfl | _ <;> rfl
  · exact .pure ⟨rfl, f⟩
theorem all_moves (x : Move T (joint J m) F) (l₁ : ∀ z, x ≠ .early (.look z)) (l₂ : ∀ a z, x ≠ .within a (.look z))
    (nr : ∀ j i r y g a, x ≠ .early (.reply j i r y g a)) :
    Twice loads Q K K' (Served K K') (ManyRounds.ownMoves T _ F n s x u) (ManyRounds.ownMoves T _ F n s x u') := by
  have plain (a) (x : Wire.Call (joint J m).late T N F) (nl : ∀ z, x ≠ .look z) (nb : ∀ i a b n k, x ≠ .order i (.begin a b n k)) :
      Twice loads Q K K' (Served K K') ((·, u) <$> call (R := Two (Among.Ans T _ F) (Rounds.Below.Ans _)) (.inl (.within a x)))
        ((·, u') <$> call (R := Two (Among.Ans T _ F) (Rounds.Below.Ans _)) (.inl (.within a x))) :=
    (two_among (x := .within a x) (x' := .within a x) (Rel := Option.Rel Eq) fun _ _ b =>
      within_sim z a Iff.rfl Iff.rfl (fun _ _ => answer_sim z.1 x nl nb) b).map fun _ _ q => ⟨by rcases q with rfl | _ <;> rfl, f⟩
  have early (x : Rounds.Move T (joint J m) F) (l₁ : ∀ z, x ≠ .look z) (l₂ : ∀ z, x ≠ .late z) (np : ∀ j i t, x ≠ .pass j i t)
      (nr : ∀ j i r y g a, x ≠ .reply j i r y g a) : Twice loads Q K K' (Served K K')
      ((fun r => (some r.1, { u with front := r.2 })) <$> Rounds.moves n (ManyRounds.own T _ F s) u.fallen x u.front)
      ((fun r => (some r.1, { u' with front := r.2 })) <$> Rounds.moves n (ManyRounds.own T _ F s) u'.fallen x u'.front) :=
    f.2.2.2 ▸ (two_early s f.1 u.fallen x l₁ l₂ np nr).map fun _ _ q => ⟨congrArg some q.1, q.2, f.2.1, f.2.2.1, rfl⟩
  cases x with
  | within a x =>
    rcases x with x | x | x | ⟨i, _ | _⟩ | x | x | ⟨j, x⟩
    · exact plain a (.move x) nofun nofun
    · exact plain a (.stream x) nofun nofun
    · exact plain a (.hash x) nofun nofun
    · exact all_begin s f z _ _ _ _ _ _ _ _ _ _
    · exact plain a (.order i (.reply ..)) nofun nofun
    · exact plain a (.fall x) nofun nofun
    · exact absurd rfl (l₂ a x)
    · exact plain a (.seat j x) nofun nofun
  | fall i =>
    refine (two_among (x := .fall i) (x' := .fall i) (Rel := Eq) fun _ _ => fall_sim i).map fun r _ q => q ▸ ⟨rfl, ?_⟩
    dsimp only
    split_ifs
    exacts [⟨f.1, f.2.1, f.2.2.1, congrArg (insert i) f.2.2.2⟩, f]
  | pass j i t =>
    obtain ⟨first, nonces, listed, names⟩ := f.1.2.1 j i
    simp only [ManyRounds.ownMoves, ManyRounds.moves, ← f.1.1, ← nonces, ← f.2.2.1, ← f.2.2.2]
    refine .elim _ (.pure ⟨rfl, f⟩) fun ⟨a, k, b⟩ => .ite (fun _ => .pure ⟨rfl, f⟩) fun _ => (two_tested s names _ _ _ _ _).bind fun _ _ q => q ▸
      .ite (fun _ => .pure ⟨rfl, f⟩) fun _ => (two_among (x := .seat ..) (x' := .seat ..) (Rel := Eq) fun _ _ => seat_sim z _ _ _).map
        fun _ _ _ => ⟨rfl, f.1, fun p y => ?_, rfl, rfl⟩
    dsimp only
    by_cases c : p = j.party
    · subst c; rw [update_self, update_self]
      by_cases d : y = b
      · subst d; rw [update_self, update_self]; exact .some ⟨nonces, rfl, names⟩
      · rw [update_of_ne d, update_of_ne d]; exact f.2.1 _ _
    · rw [update_of_ne c, update_of_ne c]; exact f.2.1 _ _
  | early x =>
    cases x with
    | late | pass => exact .pure ⟨rfl, f⟩
    | start j => exact early (.start j) nofun nofun nofun nofun
    | «begin» j i ns => exact early (.begin j i ns) nofun nofun nofun nofun
    | reply => exact absurd rfl (nr _ _ _ _ _ _)
    | hash x => exact early (.hash x) nofun nofun nofun nofun
    | look x => exact absurd rfl (l₁ x)
    | tape j => exact early (.tape j) nofun nofun nofun nofun
    | opening y j => exact early (.opening y j) nofun nofun nofun nofun
omit f z
theorem moved_sim {x x' : Move T (joint J m) F} {u u' : SessionsKeyed.Stage T J m F} (tw : Twins K K' u u') {Rel : x.Ans → x'.Ans → Prop}
    (h : Desks K K' u.1.1 u'.1.1 → Twice loads Q K K' (fun r r' => Rel r.1 r'.1 ∧ Desks K K' r.2 r'.2)
      (ManyRounds.ownMoves T _ F n s x u.1.1) (ManyRounds.ownMoves T _ F n s x' u'.1.1)) :
    Sim (fun r r' => Rel r.1 r'.1 ∧ Twins K K' r.2 r'.2) ((SessionsKeyed.inner T J m loads F n Q s x u).via fun z => RoundsKeyed.under J m K (.inl z))
      ((SessionsKeyed.inner T J m loads F n Q s x' u').via fun z => RoundsKeyed.under J m K' (.inl z)) := by
  rw [inner_eq, inner_eq]
  refine (h ⟨tw.front, tw.went, tw.gone, tw.fallen⟩ (u.1.2, u.2) (u'.1.2, u'.2) ⟨⟨tw.heads, tw.halls⟩, tw.tosses⟩).map ?_
  rintro r r' ⟨⟨a, f⟩, ⟨b, c⟩, d⟩
  exact ⟨a, f.1, f.2.1, f.2.2.1, f.2.2.2, b, c, d⟩
variable (z : Level K K') {u u' : SessionsKeyed.Stage T J m F} (tw : Twins K K' u u')
include tw
/-- A reply may name alike keys. -/
theorem sim_reply (j : Seat N) (i r y g) {a a'} (al : Alike K K' j.party a a') : Sim (fun r r' => r.1 = r'.1 ∧ Twins K K' r.2 r'.2)
    ((SessionsKeyed.inner T J m loads F n Q s (.early (.reply j i r y g a)) u).via fun z => RoundsKeyed.under J m K (.inl z))
    ((SessionsKeyed.inner T J m loads F n Q s (.early (.reply j i r y g a')) u').via fun z => RoundsKeyed.under J m K' (.inl z)) :=
  moved_sim s tw (x := .early (.reply j i r y g a)) (x' := .early (.reply j i r y g a')) (Rel := Eq) fun f => all_reply s f j i r y g al
include z
/-- A move that is no look gives the same answer on twins. -/
theorem sim_plain (x) (l₁ : ∀ z, x ≠ .early (.look z)) (l₂ : ∀ a z, x ≠ .within a (.look z)) (nr : ∀ j i r y g a, x ≠ .early (.reply j i r y g a)) :
    Sim (fun r r' => r.1 = r'.1 ∧ Twins K K' r.2 r'.2) ((SessionsKeyed.inner T J m loads F n Q s x u).via fun z => RoundsKeyed.under J m K (.inl z))
      ((SessionsKeyed.inner T J m loads F n Q s x u').via fun z => RoundsKeyed.under J m K' (.inl z)) :=
  moved_sim s tw (x := x) (x' := x) (Rel := Eq) fun f => all_moves s f z x l₁ l₂ nr
/-- An order to begin may carry any marks. -/
theorem sim_begin (a i x y w k k') : Sim (fun r r' => r.1 = r'.1 ∧ Twins K K' r.2 r'.2)
    ((SessionsKeyed.inner T J m loads F n Q s (.within a (.order i (.begin x y w k))) u).via fun z => RoundsKeyed.under J m K (.inl z))
    ((SessionsKeyed.inner T J m loads F n Q s (.within a (.order i (.begin x y w k'))) u').via fun z => RoundsKeyed.under J m K' (.inl z)) :=
  moved_sim s tw (x := .within a (.order i (.begin x y w k))) (x' := .within a (.order i (.begin x y w k'))) (Rel := Eq)
    fun f => all_begin s f z a i x y w k x y w k'
end Graupel.Adaptive.Keygen.Entire

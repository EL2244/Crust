import Graupel.Adaptive.Keygen.Proof.Made.RenamesWire
/-! # In all rounds names count only by their keys -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Made
open Classical Finset Function Common Common.Threshold MoulinUnaided.EngineWire
open Moulin.Engine (Crs)
open Net (Seat Base)
open Rounds (Joint Move Line)
open RoundsKeyed (joint Naming)
set_option exponentiation.threshold 512
variable {T N : ℕ} {J : Joint N} {m : ℕ} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {n : ℕ} {K K' : RoundsKeyed.Keys m}

/-! ## Under the moves -/
variable (T J m F) in
abbrev Low := Wire.Stage (joint J m).late T N F × Tosses.State ((joint J m).plan ∅)
def tossing : (x : Rounds.Below (joint J m)) → Tosses.State ((joint J m).plan ∅) →
    Prog (RoundsKeyed.Inner J m) (RoundsKeyed.Inner.Ans J m) (Rounds.Below.Ans _ x × Tosses.State ((joint J m).plan ∅))
  | .inl z, t => (·, t) <$> call z | .inr x, t => sample (Tosses.host true x t)
variable (loads K) in
/-- The later rounds, the tags and the tosses, over the oracles. -/
def beneath (x : Wire.Call (joint J m).late T N F ⊕ Rounds.Below (joint J m)) (v : Low T J m F) : Prog (RoundsKeyed.Cell N) RoundsKeyed.Cell.Ans
    (Two (Wire.Call.Ans _ T N F) (Rounds.Below.Ans _) x × Low T J m F) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> ((Rounds.below T _ loads F x v.1).serve tossing v.2).via fun z => RoundsKeyed.under J m K (.inl z)
theorem inner_eq (s x) (u : RoundsKeyed.Stage T J m F) : ((RoundsKeyed.inner T J m loads F n s x u).via fun z => RoundsKeyed.under J m K (.inl z)) =
    (fun r => (r.1.1, (r.1.2, r.2.1), r.2.2)) <$> (Rounds.tracked n (Rounds.own T _ F s) x u.1.1).serve (beneath loads K) (u.1.2, u.2) := by
  have e := serve_serve_pair (Rounds.below T (joint J m) loads F) tossing (Rounds.tracked n (Rounds.own T _ F s) x u.1.1) u.1.2 u.2
  rw [RoundsKeyed.inner, via_map]
  erw [e]
  rw [via_map, via_serve, Functor.map_map]
  refine congrArg₂ Functor.map rfl (congrArg (fun g => Prog.serve g _ _) (funext₂ fun x v => ?_))
  exact via_map ..
theorem low_cells {α : Type} (p : Wire.Code (joint J m).late α) (z) : (((Rounds.cells _ p).serve tossing z).via fun y =>
    RoundsKeyed.under J m K (.inl y)) = (·, z) <$> p.via (reads K) := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
  | ask x k ih =>
    show (reads K x).bind _ = ((reads K x).bind _).bind _
    exact (congrArg (reads K x).bind (funext ih)).trans (bind_assoc (m := Prog _ _) (reads K x) _ _).symm
variable (K K') in
def Lows (v v' : Low T J m F) : Prop := Stages K K' v.1 v'.1 ∧ v.2 = v'.2
variable (loads K K') in
abbrev Two' {α α' : Type} := Both (α := α) (α' := α') (beneath (T := T) (J := J) (F := F) loads K) (beneath loads K') (Lows K K')
variable (s : Crs (Base N)) (e : K.2 = K'.2)
theorem two_later {x x' : Wire.Call (joint J m).late T N F} (ns : ∀ j y, x ≠ .seat j y) (ns' : ∀ j y, x' ≠ .seat j y) {Rel}
    (h : ∀ v v', Stages K K' v v' → Sim (fun r r' => Rel r.1 r'.1 ∧ Stages K K' r.2 r'.2)
      ((Wire.answer _ T N loads F (.inl x) v).via (reads K)) ((Wire.answer _ T N loads F (.inl x') v').via (reads K'))) :
    Two' loads K K' Rel ((Rounds.own T _ F s).later x) ((Rounds.own T _ F s).later x') := by
  have b (x : Wire.Call (joint J m).late T N F) (ns : ∀ j y, x ≠ .seat j y) (v) :
      Rounds.below T _ loads F (.inl x) v = Rounds.cells _ (Wire.answer _ T N loads F (.inl x) v) := by
    cases x <;> first | rfl | exact absurd rfl (ns _ _)
  refine Both.call (g := beneath loads K) (g' := beneath loads K') (x := .inl x) (x' := .inl x') fun v v' a => ?_
  rw [beneath, beneath, b x ns, b x' ns', low_cells, low_cells, Functor.map_map, Functor.map_map]
  exact (h _ _ a.1).map fun _ _ r => ⟨r.1, r.2, a.2⟩
theorem two_toss (x) : Two' (T := T) (F := F) loads K K' Eq ((Rounds.own T (joint J m) F s).toss x) ((Rounds.own T _ F s).toss x) :=
  Both.call (g := beneath loads K) (g' := beneath loads K') (x := .inr (.inr x)) (x' := .inr (.inr x)) fun v v' a => by
    show Sim _ (.draw (Tosses.host true x v.2) _) (.draw (Tosses.host true x v'.2) _)
    rw [← a.2]
    exact .draw fun _ => .ret ⟨rfl, a.1, rfl⟩
theorem two_tag {a a' : Naming m} {p p' y} (k : Sum.elim (K.1 (RoundsKeyed.between y)) id a = Sum.elim (K'.1 (RoundsKeyed.between y)) id a') :
    Two' (T := T) (F := F) loads K K' Eq ((Rounds.own T (joint J m) F s).tag ((a, p), y)) ((Rounds.own T _ F s).tag ((a', p'), y)) :=
  Both.call (g := beneath loads K) (g' := beneath loads K') (x := .inr (.inl (.inr ((a, p), y)))) (x' := .inr (.inl (.inr ((a', p'), y)))) fun v v' b => by
    show Sim (R := RoundsKeyed.Cell.Ans) _ (.ask (.inr (.inr (.inr (Sum.elim (K.1 (RoundsKeyed.between y)) id a, RoundsKeyed.hashed J y)))) _)
      (.ask (.inr (.inr (.inr (Sum.elim (K'.1 (RoundsKeyed.between y)) id a', RoundsKeyed.hashed J y)))) _)
    rw [← k]
    exact .ask fun _ => .ret ⟨rfl, b⟩
theorem two_enter (j i k) : Two' (T := T) (F := F) loads K K' Eq ((Rounds.own T (joint J m) F s).enter j i k) ((Rounds.own T _ F s).enter j i k) :=
  Both.call (g := beneath loads K) (g' := beneath loads K') (x := .inl (.seat j.party (Rounds.rows s j k))) (x' := .inl (.seat j.party (Rounds.rows s j k))) fun v v' a => by
    obtain ⟨⟨b, x, w⟩, z⟩ := v
    obtain ⟨⟨b', x', w'⟩, z'⟩ := v'
    obtain ⟨⟨rfl, ⟨rfl, me⟩, rings, same⟩, rfl⟩ := a
    refine .ret ⟨rfl, ⟨rfl, ⟨rfl, fun i => ?_⟩, rings, same⟩, rfl⟩
    dsimp only
    by_cases c : i = j.party
    · rw [c, update_self]; exact me _
    · rw [update_of_ne c]; exact me i
theorem two_tags {l l' : Line (joint J m)} {i : Seat N} (a : Alike K K' i.party l.names l'.names) (c d x) : Two' (T := T) (F := F) loads K K' Eq
    (Rounds.tags (Rounds.own T _ F s).tag l i c d x) (Rounds.tags (Rounds.own T _ F s).tag l' i c d x) :=
  .each fun j => .ite (fun _ => two_tag s (a (Seat.party j))) fun _ => .pure rfl
theorem two_tested {l l' : Line (joint J m)} {i : Seat N} (a : Alike K K' i.party l.names l'.names) (C c d x t) : Two' (T := T) (F := F) loads K K' Eq
    (Rounds.tested (Rounds.own T _ F s).tag C l i c d x t) (Rounds.tested (Rounds.own T _ F s).tag C l' i c d x t) := by
  refine Both.map (.each fun j => .ite (fun _ => (two_tag s ?_).map fun _ _ q => by rw [q]) fun _ => .pure rfl) fun _ _ q => by rw [q]
  have := a (Seat.party j)
  rwa [min_comm, max_comm] at this

/-! ## The moves -/
variable (K K') in
def Lines (j : Seat N) (a a' : Line (joint J m)) : Prop :=
  a.first = a'.first ∧ a.nonces = a'.nonces ∧ a.listed = a'.listed ∧ Alike K K' j.party a.names a'.names
variable (K K') in
def Fronts (u u' : Rounds.Front (joint J m)) : Prop := u.world = u'.world ∧ (∀ j i, Lines K K' j (u.lines j i) (u'.lines j i)) ∧
  ∀ i, Option.Rel (fun y y' => y.1.nonces = y'.1.nonces ∧ y.2 = y'.2 ∧ Alike K K' i y.1.names y'.1.names) (u.went i) (u'.went i)
theorem Fronts.put {u u' : Rounds.Front (joint J m)} (f : Fronts K K' u u') (w j i) {l l'} (a : Lines K K' j l l') :
    Fronts K K' (u.put w j i l) (u'.put w j i l') := by
  refine ⟨rfl, fun j' i' => ?_, f.2.2⟩
  simp only [Rounds.Front.put]
  by_cases c : j' = j
  · subst c
    rw [update_self, update_self]
    by_cases c : i' = i
    · subst c; rwa [update_self, update_self]
    · rw [update_of_ne c, update_of_ne c]; exact f.2.1 _ _
  · rw [update_of_ne c, update_of_ne c]; exact f.2.1 _ _
variable {u u' : Rounds.Front (joint J m)} (f : Fronts K K' u u') (C : Finset Party)
abbrev After {α : Type} (K K' : RoundsKeyed.Keys m) (r r' : α × Rounds.Front (joint J m)) : Prop := r.1 = r'.1 ∧ Fronts K K' r.2 r'.2
include f
theorem two_reply (j : Seat N) (i r y g) {a a'} (al : Alike K K' j.party a a') : Two' (T := T) (F := F) loads K K' (After K K')
    (Rounds.moves n (Rounds.own T _ F s) C (.reply j i r y g a) u) (Rounds.moves n (Rounds.own T _ F s) C (.reply j i r y g a') u') := by
  obtain ⟨first, nonces, listed, names⟩ := f.2.1 j i
  simp only [Rounds.moves, ← f.1, ← nonces, ← listed]
  refine .elim _ (.pure ⟨rfl, f⟩) fun ⟨b, c, ns⟩ => .ite (fun _ => .pure ⟨rfl, f⟩) fun _ => ?_
  refine Both.bind (Rel := Eq) (.elim _ (.pure rfl) fun _ => two_tested s names _ _ _ _ _) fun _ _ q => q ▸ .ite (fun _ => .pure ⟨rfl, f⟩) fun _ => ?_
  refine Both.bind (Rel := Eq) (.elim _ (.pure rfl) fun _ => two_toss (T := T) (J := J) (F := F) s (.read ..)) fun _ _ q => q ▸ .elim _ (.pure ⟨rfl, f⟩) fun x => ?_
  refine (Both.sample _).bind fun w _ q => q ▸ ?_
  have new : Alike K K' j.party (if b.dg = [] then a else (u.lines j i).names) (if b.dg = [] then a' else (u'.lines j i).names) := by
    split_ifs; exacts [al, names]
  refine Both.bind (Rel := Eq) (.elim _ (.pure rfl) fun _ => (two_toss s _).map fun _ _ q => by rw [q]) fun _ _ q => q ▸ ?_
  refine Both.bind (Rel := Eq) (.elim _ (.pure rfl) fun _ => two_tags s (by exact new) _ _ _) fun _ _ q => q ▸ .pure ⟨rfl, f.put _ _ _ ⟨first, rfl, rfl, new⟩⟩
include e
theorem two_begin (i x y z k x' y' z' k') : Two' (T := T) (F := F) loads K K' (After K K')
    (Rounds.moves n (Rounds.own T _ F s) C (.late (.order i (.begin x y z k))) u)
    (Rounds.moves n (Rounds.own T _ F s) C (.late (.order i (.begin x' y' z' k'))) u') := by
  have w := f.2.2 i
  simp only [Rounds.moves]
  generalize u.went i = a at w ⊢
  generalize u'.went i = a' at w ⊢
  rcases w with ⟨nonces, past, names⟩ | _
  · refine Both.map (Rel := Eq) (two_later s (x := .order i _) (x' := .order i _) (fun _ _ => nofun) (fun _ _ => nofun) fun v v' b =>
      order_sim e i (.inr ⟨_, _, _, k, _, k', rfl, ?_, names⟩) b) fun _ _ q => ⟨q, f⟩
    rw [nonces, past]
  · exact .pure ⟨rfl, f⟩
theorem two_moves (x : Move T (joint J m) F) (l₁ : ∀ z, x ≠ .look z) (l₂ : ∀ z, x ≠ .late (.look z)) (nr : ∀ j i r y g a, x ≠ .reply j i r y g a) :
    Two' loads K K' (After K K') (Rounds.moves n (Rounds.own T _ F s) C x u) (Rounds.moves n (Rounds.own T _ F s) C x u') := by
  have plain (x : Wire.Call (joint J m).late T N F) (ns : ∀ j y, x ≠ .seat j y) (nl : ∀ z, x ≠ .look z) (nb : ∀ i a b n k, x ≠ .order i (.begin a b n k)) :
      Two' loads K K' (After K K') ((·, u) <$> (Rounds.own T _ F s).later x) ((·, u') <$> (Rounds.own T _ F s).later x) :=
    (two_later s ns ns (Rel := Eq) fun _ _ => answer_sim e x nl nb).map fun _ _ q => ⟨q, f⟩
  cases x with
  | late x =>
    rcases x with x | x | x | ⟨i, _ | _⟩ | x | x | ⟨j, x⟩
    · exact plain (.move x) nofun nofun nofun
    · exact plain (.stream x) nofun nofun nofun
    · exact plain (.hash x) nofun nofun nofun
    · exact two_begin s e f C _ _ _ _ _ _ _ _ _
    · exact plain (.order i (.reply ..)) nofun nofun nofun
    · exact plain (.fall x) nofun nofun nofun
    · exact absurd rfl (l₂ x)
    · exact .pure ⟨rfl, f⟩
  | start j =>
    simp only [Rounds.moves, ← f.1]
    refine .ite (fun _ => .pure ⟨rfl, f⟩) fun _ => (Both.sample _).map fun r _ q => q ▸ ⟨rfl, f.put _ _ _ ⟨rfl, (f.2.1 ..).2⟩⟩
  | «begin» j i ns =>
    obtain ⟨first, nonces, listed, names⟩ := f.2.1 j i
    simp only [Rounds.moves, ← f.1, ← nonces, ← first]
    refine .ite (fun _ => .pure ⟨rfl, f⟩) fun _ => (two_toss s _).bind fun _ _ q => q ▸ (two_toss s _).bind fun _ _ q => q ▸
      (two_toss s _).bind fun _ _ q => q ▸ .pure ⟨rfl, f.put _ _ _ ⟨rfl, rfl, rfl, names⟩⟩
  | reply => exact absurd rfl (nr _ _ _ _ _ _)
  | pass j i t =>
    obtain ⟨first, nonces, listed, names⟩ := f.2.1 j i
    have w : (u'.went j.party).isSome = (u.went j.party).isSome := by
      have := f.2.2 j.party
      generalize u.went j.party = a at this ⊢
      generalize u'.went j.party = a' at this ⊢
      cases this <;> rfl
    simp only [Rounds.moves, ← f.1, w]
    refine .elim _ (.pure ⟨rfl, f⟩) fun ⟨a, k⟩ => .ite (fun _ => .pure ⟨rfl, f⟩) fun _ => (two_tested s names _ _ _ _ _).bind fun _ _ q => q ▸
      .ite (fun _ => .pure ⟨rfl, f⟩) fun _ => (two_enter s _ _ _).map fun _ _ _ => ⟨rfl, rfl, f.2.1, fun p => ?_⟩
    dsimp only
    by_cases c : p = j.party
    · subst c; rw [update_self, update_self]; exact .some ⟨nonces, rfl, names⟩
    · rw [update_of_ne c, update_of_ne c]; exact f.2.2 p
  | hash x => exact (two_toss s _).map fun _ _ q => ⟨q, f⟩
  | look z => exact absurd rfl (l₁ z)
  | tape j => exact .pure ⟨by rw [f.1], f⟩
  | opening y j => exact .ite (fun _ => (two_toss s _).map fun _ _ q => ⟨by rw [q], f⟩) fun _ => .pure ⟨rfl, f⟩
omit f e
def felled (C : Finset Party) : (x : Move T (joint J m) F) → x.Ans T _ F → Finset Party
  | .late (.fall i), a => if a.isSome then insert i C else C
  | _, _ => C
theorem tracked_eq {Q : Type} {R : Q → Type} (P : Rounds.Parts T (joint J m) F R) (x u) :
    Rounds.tracked n P x u = (fun r => (r.1, r.2, felled u.2 x r.1)) <$> Rounds.moves n P u.2 x u.1 := by
  refine congrArg₂ Functor.map (funext fun ⟨a, _⟩ => ?_) rfl
  rcases x with (_ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ | _ | _ <;> first | rfl | (cases a <;> rfl)
theorem moved_coupled {x x' : Move T (joint J m) F} {u u' : RoundsKeyed.Stage T J m F} (tw : Twins K K' u u') {Rel : x.Ans T _ F → x'.Ans T _ F → Prop}
    (h : Fronts K K' u.1.1.1 u'.1.1.1 → Two' loads K K' (fun r r' => Rel r.1 r'.1 ∧ Fronts K K' r.2 r'.2)
      (Rounds.moves n (Rounds.own T _ F s) u.1.1.2 x u.1.1.1) (Rounds.moves n (Rounds.own T _ F s) u.1.1.2 x' u'.1.1.1))
    (fell : ∀ a a' C, Rel a a' → felled C x a = felled C x' a') (t) :
    Coupled (fun r r' => Rel r.1.1 r'.1.1 ∧ r.2 = r'.2 ∧ Twins K K' r.1.2 r'.1.2) 1 0 (moved T J loads F n K s x u t) (moved T J loads F n K' s x' u' t) := by
  rw [moved, moved, inner_eq, inner_eq, tracked_eq, tracked_eq, serve_map, serve_map, Functor.map_map, Functor.map_map, ← tw.fallen]
  refine (((h ⟨tw.world, tw.lines, tw.went⟩ (u.1.2, u.2) (u'.1.2, u'.2) ⟨⟨tw.ended, tw.seats, tw.ring, tw.signing⟩, tw.tosses⟩).map
    (Rel' := fun r r' => Rel r.1 r'.1 ∧ Twins K K' r.2 r'.2) ?_).coupled _ t).mono (fun _ _ r => ⟨r.1.1, r.2, r.1.2⟩) le_rfl le_rfl
  rintro r r' ⟨⟨a, f⟩, ⟨b, c, d, g⟩, z⟩
  exact ⟨a, f.1, f.2.1, f.2.2, fell _ _ _ a, b, c, d, g, z⟩
attribute [local irreducible] Coupled Both Rounds.moves in
theorem renames : Renames := fun T N J m loads E F n K K' s u u' t e tw => by
  intro Same
  refine ⟨fun x l₁ l₂ nr => ?_, fun j i r y g a a' al => ?_, fun i x y z k k' => ?_⟩
  · exact moved_coupled s tw (x := x) (x' := x) (Rel := Eq) (fun f => two_moves s e f _ x l₁ l₂ nr) (fun _ _ _ q => q ▸ rfl) t
  · exact moved_coupled s tw (x := .reply j i r y g a) (x' := .reply j i r y g a') (Rel := Eq)
      (fun f => two_reply s f _ j i r y g al) (fun _ _ _ _ => rfl) t
  · exact moved_coupled s tw (x := .late (.order i (.begin x y z k))) (x' := .late (.order i (.begin x y z k'))) (Rel := Eq)
      (fun f => two_begin s e f _ i x y z k x y z k') (fun _ _ _ _ => rfl) t
end Graupel.Adaptive.Keygen.Made

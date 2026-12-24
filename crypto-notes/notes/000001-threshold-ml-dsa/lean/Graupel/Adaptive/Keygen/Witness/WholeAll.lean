import Graupel.Adaptive.Keygen.Witness.WholeSpec
import Graupel.Adaptive.Keygen.Witness.WholePath
import Graupel.Adaptive.Keygen.Witness.RoundsKeyedAll
import Graupel.Adaptive.Keygen.Proof.Whole.Renames
/-! # The joined game: the path of the relay stays open -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Entire.Control
open Classical Finset Function Common Common.Threshold Common.Channels
open Graupel.Control (May chance_pos)
open Graupel.Keygen.Links (Coins)
open Keyed.Control (Fair)
open Net (Seat)
open Net.Control (may_mono may_bind may_serve)
open Rounds.Control (simple)
open ManyRounds (Move Among)
open RoundsKeyed (joint Book Stays under up pot cells_pot)
open RoundsKeyed.Control (shown may_read may_and may_split may_strings)
open SessionsKeyed (inner)
open Made (Slot Label Drawn Side Sim)
set_option exponentiation.threshold 512
variable {T N : ℕ} {J : Rounds.Joint N} {E : Evaluator} {F : Primitives E} {c : Count} {n Q : ℕ} {α : Type} {s : Moulin.Engine.Crs (Net.Base N)}

/-! ## Moves of the game below -/
section
variable {m : ℕ} {loads : Table → Prop}
theorem inner_pot (x u) : inner T J m loads F n Q s x u = (fun r => (r.1.1.1, (r.1.1.2, r.1.2), r.2)) <$>
    ((ManyRounds.ownMoves T _ F n s x u.1.1).serve (ManyRounds.below T _ loads F Q) u.1.2).serve pot u.2 := rfl
def gone (u : SessionsKeyed.Stage T J m F) : List Party := u.1.2.2.1
theorem fallen_new (L : List Party) : fallen T N F (ManyRounds.fresh T (joint J m) F L).2.2.2.1 = L.toFinset := ManyRounds.Control.fallen_fresh L
theorem inner_look {a} {z : Wire.Secret (joint J m).late} {u : SessionsKeyed.Stage T J m F} (e : Wire.Shown (gone u).toFinset z) :
    inner T J m loads F n Q s (.within a (.look z)) u = .ask (.inl (.inr (.inr z))) fun y => .ret (some (some y), u) := by
  obtain ⟨⟨k, b, L, l⟩, t⟩ := u
  have e' : Wire.Shown (fallen T N F (ManyRounds.fresh T (joint J m) F L).2.2.2.1) z := (fallen_new L).symm ▸ e
  simp only [inner_pot, ManyRounds.ownMoves, ManyRounds.moves, serve_map, serve_call, ManyRounds.below, cells_pot, Functor.map_map,
    ManyRounds.halls, ManyRounds.Shared, if_true, Wire.answer, if_pos e']
  rfl
theorem inner_hidden {a} {z : Wire.Secret (joint J m).late} {u : SessionsKeyed.Stage T J m F} (e : ¬ Wire.Shown (gone u).toFinset z) :
    inner T J m loads F n Q s (.within a (.look z)) u = .ret (some none, u) := by
  obtain ⟨⟨k, b, L, l⟩, t⟩ := u
  have e' : ¬ Wire.Shown (fallen T N F (ManyRounds.fresh T (joint J m) F L).2.2.2.1) z := (fallen_new L).symm ▸ e
  simp only [inner_pot, ManyRounds.ownMoves, ManyRounds.moves, serve_map, serve_call, ManyRounds.below, cells_pot, Functor.map_map,
    ManyRounds.halls, ManyRounds.Shared, if_true, Wire.answer, if_neg e']
  rfl
theorem inner_fall (j) (u : SessionsKeyed.Stage T J m F) : inner T J m loads F n Q s (.fall j) u = if Many.Falls T N (gone u) j then
    .ret (some (u.1.2.2.2.map fun y => ManyRounds.shown j y.2), ({ u.1.1 with fallen := insert j u.1.1.fallen }, u.1.2.1, j :: gone u,
      u.1.2.2.2.map fun y => (y.1, ManyRounds.fell j y.2)), u.2) else .ret (none, u) := by
  obtain ⟨⟨k, b, L, l⟩, t⟩ := u
  simp only [inner_pot, ManyRounds.ownMoves, ManyRounds.moves, serve_map, serve_call, ManyRounds.below, cells_pot, Functor.map_map,
    ManyRounds.halls, gone, ne_eq, reduceCtorEq, not_false_eq_true, and_true]
  by_cases q : Many.Falls T N L j
  · rw [if_pos q]; exact (if_pos q).symm
  · rw [if_neg q]; exact (if_neg q).symm
/-- A move other than a fall keeps the list of fallen parties. -/
theorem inner_still {x : Move T (joint J m) F} (nf : ∀ j, x ≠ .fall j) (u : SessionsKeyed.Stage T J m F) :
    Stays (fun _ => True) (fun r => gone r.2 = gone u) (inner T J m loads F n Q s x u) := by
  let G : Among T (joint J m) F ⊕ Rounds.Below (joint J m) → Prop := fun y => ∀ j, y ≠ .inl (.fall j)
  have any {Q β : Type} {R : Q → Type} (p : Prog Q R β) := RoundsKeyed.stays (Keyed.keeps_all p)
  have low {β : Type} (p : Prog (Rounds.Below (joint J m)) (Rounds.Below.Ans _) β) : Stays G (fun _ => True)
      (p.via fun z => call (R := Two (Among.Ans T (joint J m) F) (Rounds.Below.Ans _)) (.inr z)) := (any p).via fun _ _ => ⟨nofun, fun _ => trivial⟩
  have early (x) (e : ManyRounds.Control.Early x) (C f) : Stays G (fun _ => True) (Rounds.moves n (ManyRounds.own T (joint J m) F s) C x f) := by
    rw [ManyRounds.Control.via_moves (P := ManyRounds.Control.bare T _ F s) (P' := ManyRounds.own T _ F s)
      (g := fun z => call (R := Two (Among.Ans T (joint J m) F) (Rounds.Below.Ans _)) (.inr z))
      (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl) e]
    exact low _
  have h : Stays G (fun _ => True) (ManyRounds.ownMoves T (joint J m) F n s x u.1.1) := by
    rcases x with ⟨a, y | y | y | ⟨i, _ | _⟩ | y | y | _⟩ | j | ⟨j, i, t⟩ | (_ | _ | _ | _ | _ | _ | _ | _ | _)
    case within.order.begin =>
      simp only [ManyRounds.ownMoves, ManyRounds.moves]; cases u.1.1.went i a; exacts [trivial, ⟨nofun, fun _ => trivial⟩]
    case fall => exact absurd rfl (nf j)
    case pass =>
      simp only [ManyRounds.ownMoves, ManyRounds.moves]
      generalize Option.bind _ _ = o
      rcases o with _ | o
      · trivial
      refine .ite (fun _ => trivial) fun _ => Stays.bind (P := fun _ => True) ?_ fun _ _ => .ite (fun _ => trivial) fun _ => ⟨nofun, fun _ => trivial⟩
      rw [ManyRounds.Control.via_tested (P := ManyRounds.Control.bare T _ F s) (P' := ManyRounds.own T _ F s)
        (g := fun z => call (R := Two (Among.Ans T (joint J m) F) (Rounds.Below.Ans _)) (.inr z)) fun _ => rfl]
      exact low _
    case early.late => trivial
    case early.pass => trivial
    all_goals first | exact ⟨nofun, fun _ => trivial⟩ | exact (early _ (by trivial) _ _).map fun _ _ => trivial
  rw [inner_pot]
  refine ((h.serve (G' := fun _ => True) (I := fun v => v.2.1 = gone u) (fun y v g e => ?_) rfl).serve (G' := fun _ => True) (I := fun _ => True)
    (fun _ _ _ _ => any _) trivial).map fun _ e => e.1.2
  rcases y with y | z
  swap; · exact ⟨trivial, fun _ => e⟩
  obtain ⟨a, L, l⟩ := v
  refine Stays.via (G := fun _ => True) ?_ fun _ _ => any _
  rcases y with ⟨b, y⟩ | j | _ | _
  · refine .ite (fun _ => (any _).map fun _ _ => e) fun _ => ?_
    generalize Option.filter _ _ = o
    cases o; exacts [e, (any _).map fun _ _ => e]
  · exact absurd rfl (g j)
  · exact e
  · exact e
def Plain : Move T (joint J m) F → Prop
  | .within _ x => Keyed.Control.Plain (.inl x) | .early (.reply _ i _ _ _ names) => names = default ∧ i = 0 | .early (.look _) => False | _ => True
theorem plain_forging (when msg s) : Fair Plain (fun _ => True) (ManyRounds.Control.embedded T (joint J m) F (fun _ => .inl 0)
    (Rounds.Control.forging T (joint J m) F when 21 msg) s) := by
  refine Fair.map ((RoundsKeyed.Control.plain_forging when 21 msg s).via fun x e => ?_) fun _ _ => trivial
  rcases x with (_ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ | _ | _ <;> exact ⟨e, fun _ => trivial⟩
end

/-! ## One move under keys from the KEM -/
theorem sim_may {Z β : Type} {V : Z → Type} {g : (z : Z) → V z} {Rel : α → β → Prop} {p : Prog Z V α} {p' P} (h : Sim Rel p p') (e : May g p P) :
    May g p' fun b => ∃ a, Rel a b ∧ P a := by
  induction h with
  | ret r => exact ⟨_, r, e⟩
  | draw _ ih => exact e.imp fun b u => ⟨u.1, ih b u.2⟩
  | ask _ ih => exact ih _ e
variable {K₀ : Type} {κ : Capsule K₀} {d : Drawn n κ N} {q : Coins} {z : Fin n}
abbrev Deep (κ : Capsule K₀) (N : ℕ) := Two (RoundsKeyed.Cell.Ans (N := N)) fun _ : K₀ × Label κ N => Key
def down (J : Rounds.Joint N) (n : ℕ) : (y : RoundsKeyed.Inner J (2 * n) ⊕ Side κ N) →
    Prog (RoundsKeyed.Cell N ⊕ K₀ × Label κ N) (Deep κ N) (Two (RoundsKeyed.Inner.Ans J _) (Side.Ans κ) y)
  | .inl y => (under J _ 0 (.inl y)).via fun y => call (Sum.inl y)
  | .inr (.inl y) => call (Sum.inl (Sum.inr (Sum.inr y))) | .inr (.inr y) => call (Sum.inr y)
/-- The answers on the path: those under keys, and halves 0. -/
def flat (J : Rounds.Joint N) (n : ℕ) (q : Coins) : (y : RoundsKeyed.Cell N ⊕ K₀ × Label κ N) → Deep κ N y
  | .inl y => shown J (2 * n) q y | .inr _ => 0
abbrev Both (T : ℕ) (J : Rounds.Joint N) (F : Primitives E) (n : ℕ) := (Book (N := N) (2 * n) × Made.Holding n N) × SessionsKeyed.Stage T J (2 * n) F
variable (Q s) in
def beside {m : ℕ} {Z : Type} {V : Z → Type} (loads : Table → Prop) : (x : Move T (joint J m) F ⊕ Z) → SessionsKeyed.Stage T J m F →
    Prog (RoundsKeyed.Inner J m ⊕ Z) (Two (RoundsKeyed.Inner.Ans J m) V) (Two (Move.Ans T _ F) V x × SessionsKeyed.Stage T J m F)
  | .inl x, u => up J m (inner T J m loads F n Q s x u) | .inr z, u => (·, u) <$> call (Sum.inr z)
variable (Q d s) in
def host (x : Call T J F n κ) (u : Both T J F n) : Prog (RoundsKeyed.Cell N ⊕ K₀ × Label κ N) (Deep κ N) (x.Ans × Both T J F n) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> ((answer T J F n κ d 0 x u.1).serve (beside (n := n) Q s fun _ => True) u.2).via (down J n)
theorem may_under {p : Prog (RoundsKeyed.Inner J (2 * n)) (RoundsKeyed.Inner.Ans J _) α} {P} (h : May (simple q) p P) :
    May (shown J (2 * n) q) (p.via fun y => under J (2 * n) 0 (.inl y)) P := by
  induction p with
  | ret a => exact h
  | draw l k ih => exact h.imp fun b u => ⟨u.1, ih b u.2⟩
  | ask y k ih => rcases y with (y | y | y | y) | y <;> exact ih _ h
theorem may_down {p : Prog (RoundsKeyed.Inner J (2 * n)) (RoundsKeyed.Inner.Ans J _) α} {P}
    (h : May (shown J (2 * n) q) (p.via fun y => under J (2 * n) 0 (.inl y)) P) : May (flat (κ := κ) J n q) ((up J _ p).via (down J n)) P := by
  have := may_read (g' := flat (κ := κ) J n q) (f := Sum.inl) (φ := fun _ => id) (fun _ => rfl) h
  rw [via_via] at this
  rw [up, via_via]
  exact (congrArg (fun g => May _ (p.via g) P) (funext fun y => by rcases y with (y | y | y | y) | y <;> rfl)).mpr this
theorem level {m} : Level (m := m) 0 0 := ⟨rfl, fun _ _ => rfl⟩
theorem may_formed {ct : Slot N n → κ.CT} (y p) (v : Both T J F n) : May (flat J n q) ((formed T J F n κ ct z y p).serve (host Q s d) v) (·.2 = v) := by
  have half (a l) (v : Both T J F n) : May (flat J n q) ((ask T J F n κ (.half a l)).serve (host Q s d) v) (·.2 = v) := by
    obtain ⟨⟨b, w⟩, u⟩ := v
    rw [ask, serve_call, host, answer, serve_map, serve_call, beside, via_map, via_map]
    exact rfl
  exact may_serve (may_mono (half ..) fun r e => may_serve (may_mono (half ..) fun r' e' => e'.trans e))
/-- u is the state of ManyRounds and v that of this game. -/
structure Knows (k : Known n κ N) (u : SessionsKeyed.Stage T J (2 * n) F) (v : Both T J F n) : Prop where
  twins : Twins 0 0 u v.2
  known : ∀ j, (k j).isSome ↔ j ∈ gone u
  held : ∀ j : Seat N, ∃ a, v.1.2 j 0 = some a ∧ Made.Alike 0 0 j.party default a
section
attribute [local irreducible] SessionsKeyed.inner
variable {k : Known n κ N} {u : SessionsKeyed.Stage T J (2 * n) F} {v : Both T J F n} (knows : Knows k u v) {ct : Slot N n → κ.CT}
abbrev Goes (Q : ℕ) (d : Drawn n κ N) (s : Moulin.Engine.Crs (Net.Base N)) (q : Coins) (v : Both T J F n) {β : Type}
    (p : Player T J F n κ (β × Known n κ N)) (P : β × SessionsKeyed.Stage T J (2 * n) F → Prop) : Prop :=
  May (flat J n q) (p.serve (host Q s d) v) fun r => ∃ u, P (r.1.1, u) ∧ Knows r.1.2 u r.2
include knows
theorem go {x x' : Move T (joint J (2 * n)) F} {P} (h : May (simple q) (inner T J _ (fun _ => True) F n Q s x u) P) (nf : ∀ j, x ≠ .fall j)
    (same : x'.Ans → x.Ans) (f : x'.Ans → Book (N := N) (2 * n))
    (e : answer T J F n κ d 0 (.move x) v.1 = (fun r => (same r, f r, v.1.2)) <$> call (Sum.inl x'))
    (sim : Sim (fun r r' => r.1 = same r'.1 ∧ Twins 0 0 r.2 r'.2) ((inner T J _ (fun _ => True) F n Q s x u).via fun z => under J _ 0 (.inl z))
      ((inner T J _ (fun _ => True) F n Q s x' v.2).via fun z => under J _ 0 (.inl z))) :
    Goes Q d s q v ((·, k) <$> ask T J F n κ (.move x)) P := by
  rw [Goes, serve_map, ask, serve_call, host, e, serve_map, serve_call, beside, via_map]
  refine may_bind (may_bind (may_bind (may_mono (may_down (sim_may sim (may_under (may_and h (inner_still nf u))))) ?_)))
  rintro r ⟨a, ⟨e, tw⟩, p, still⟩
  exact ⟨a.2, (congrArg (fun y => P (y, a.2)) e).mp p, tw, still ▸ knows.known, knows.held⟩
theorem goes_fall {j P} (h : May (simple q) (inner T J _ (fun _ => True) F n Q s (.fall j) u) P) :
    Goes Q d s q v (lifted T J F n κ ct z (.fall j) k) P := by
  have law : Stays (fun _ => True) (fun r => gone r.2 = if r.1.isSome then j :: gone u else gone u)
      (inner T J _ (fun _ => True) F n Q s (.fall j) u) := by
    rw [inner_fall]; split_ifs <;> exact rfl
  simp only [lifted]
  split_ifs with l
  · have party : Seat.party (⟨j, l⟩ : Seat N) = j := Fin.ext (Nat.mod_eq_of_lt j.2)
    rw [Goes, serve_map, ask, serve_call, host, answer, serve_map, party]
    erw [serve_call]
    rw [beside, via_map]
    refine may_bind (may_bind (may_bind (may_mono (may_down (sim_may (sim_plain s level knows.twins (.fall j) nofun nofun nofun)
      (may_under (may_and h law)))) ?_)))
    rintro ⟨_ | y, w⟩ ⟨⟨_, a⟩, ⟨rfl, tw⟩, p, still⟩
    · exact ⟨a, p, tw, still ▸ knows.known, knows.held⟩
    refine ⟨a, p, tw, fun i => ?_, knows.held⟩
    rw [show gone a = j :: gone u from still]
    by_cases e : i = j
    · subst e; simp
    · simpa [e] using knows.known i
  · rw [inner_fall, if_neg fun e => l e.1] at h
    exact ⟨u, h, knows⟩
theorem goes_pair {b a i j x P} (pair : (i, j) = Keyed.pairOf x) (ne : x.1 ≠ x.2.1)
    (h : May (simple q) (inner T J _ (fun _ => True) F n Q s (.within b (.look (.inl ((a, i, j), x)))) u) P) :
    Goes Q d s q v (lifted T J F n κ ct z (.within b (.look (.inl ((a, i, j), x)))) k) P := by
  have lt : ¬ j < i := by cases pair; exact not_lt.2 min_le_max
  simp only [lifted]
  rcases e : ((k i).map (·, j)).or ((k j).map (·, i)) with _ | y
  · rw [inner_hidden] at h
    · exact ⟨u, h, knows⟩
    simp only [Option.or_eq_none_iff, Option.map_eq_none_iff] at e
    rintro (l | l | l)
    exacts [lt l, by simpa [e.1] using (knows.known i).2 (List.mem_toFinset.1 l), by simpa [e.2] using (knows.known j).2 (List.mem_toFinset.1 l)]
  · rw [inner_look] at h
    · refine may_serve (may_mono (may_formed ..) fun r e => ?_)
      rw [e, serve_map, ask, serve_call, host, answer, if_neg ne, serve_map, serve_call, beside, via_map, via_map]
      exact ⟨u, h, knows⟩
    refine .inr ((Classical.em (i ∈ gone u)).imp List.mem_toFinset.2 fun l => List.mem_toFinset.2 ((knows.known j).1 ?_))
    have := mt (knows.known i).1 l
    cases e₁ : k i <;> cases e₂ : k j <;> simp_all
theorem goes_own {b y P} (h : May (simple q) (inner T J _ (fun _ => True) F n Q s (.within b (.look (.inr y))) u) P) :
    Goes Q d s q v (lifted T J F n κ ct z (.within b (.look (.inr y))) k) P := by
  simp only [lifted]
  rcases e : k (RoundsKeyed.label J _ y).2.1 with _ | w
  · rw [inner_hidden] at h
    · exact ⟨u, h, knows⟩
    intro l
    have := (knows.known (RoundsKeyed.label J _ y).2.1).2 (List.mem_toFinset.1 (by cases y <;> exact l))
    simp [e] at this
  · rw [inner_look (RoundsKeyed.shown_own (List.mem_toFinset.2 ((knows.known _).1 (by rw [e]; rfl))))] at h
    exact ⟨u, h, knows⟩
theorem step {x : Move T (joint J (2 * n)) F} (plain : Plain x) {P}
    (h : May (simple q) (inner T J _ (fun _ => True) F n Q s x u) P) : Goes Q d s q v (lifted T J F n κ ct z x k) P := by
  rcases x with ⟨b, x | x | x | ⟨i, ⟨x, y, a, keys⟩ | _⟩ | j | (⟨⟨a, i, j⟩, x⟩ | y) | _⟩ | j | _ |
    (_ | _ | _ | ⟨j, i, r, x, t, names⟩ | _ | _ | _ | _ | _)
  case within.order.begin =>
    exact go knows h nofun (x' := .within b (.order i (.begin x y a fun j => if (SessionsKeyed.holding v.1.1 b i j).isRight then 1 else 0)))
      id (fun _ => v.1.1) rfl (sim_begin s level knows.twins b i x y a _ _)
  case fall => exact goes_fall knows h
  case within.look.inl => exact goes_pair knows plain.1 plain.2 h
  case within.look.inr => exact goes_own knows h
  case early.reply =>
    obtain ⟨rfl, rfl⟩ := plain
    obtain ⟨a, held, alike⟩ := knows.held j
    refine go knows h nofun (x' := .early (.reply j 0 r x t a)) id (fun y => if y.join.isSome ∧ v.1.1.named j 0 = none then
      { v.1.1 with named := update v.1.1.named j (update (v.1.1.named j) 0 a) } else v.1.1) ?_ (sim_reply s knows.twins j 0 r x t alike)
    simp only [answer, named, held]; rfl
  case early.look => exact plain.elim
  all_goals exact go knows h nofun id (fun _ => v.1.1) rfl (sim_plain s level knows.twins _ nofun nofun nofun)
end
theorem transfer {ct} {p : ManyRounds.Control.Player T (joint J (2 * n)) F α} (plain : Fair Plain (fun _ => True) p) {k u v P}
    (knows : Knows k u v) (h : May (simple q) (p.serve (inner T J _ (fun _ => True) F n Q s) u) P) :
    May (flat J n q) ((p.serve (lifted T J F n κ ct z) k).serve (host Q s d) v) fun r => ∃ u, P (r.1.1, u) ∧ Twins 0 0 u r.2.2 := by
  induction p generalizing k u v with
  | ret a => exact ⟨u, h, knows.twins⟩
  | draw l f ih => exact h.imp fun b e => ⟨e.1, ih b (plain b e.1) knows e.2⟩
  | ask x f ih =>
    refine may_serve (may_mono (step knows plain.1 (may_split h)) fun r ⟨_, e, e'⟩ => ?_)
    exact ih r.1.1 (plain.2 _) e' e

/-! ## The claims -/
theorem may_hand (j : Seat N) (y) {v : Both T J F n} (none' : v.1.1.fallen = ∅) (new : v.1.2 j z = none) :
    May (flat J n q) (host Q s d (.hand j z y) v) fun r => r.2.2 = v.2 ∧ r.2.1.1 = v.1.1 ∧ ∃ a, Made.Alike (m := 2 * n) 0 0 j.party default a ∧
      r.2.1.2 = update v.1.2 j (update (v.1.2 j) z (some a)) := by
  obtain ⟨⟨b, w⟩, u⟩ := v
  dsimp only at none' new
  rw [host, answer, if_neg (by simp [none', new]), Common.via_serve]
  refine may_bind (may_serve (may_mono (Net.Control.may_each (I := fun _ v => v = u)
    (P := fun _ (a : RoundsKeyed.Naming (2 * n)) _ => a = default ∨ a = .inr (0 + 0)) (fun p v e => ?_) rfl) ?_))
  · split_ifs
    exacts [⟨e, .inl rfl, fun _ _ _ => id⟩, ⟨e, .inr rfl, fun _ _ _ => id⟩]
  rintro ⟨k, _⟩ ⟨rfl, all⟩
  refine ⟨rfl, rfl, _, fun p => ?_, rfl⟩
  unfold Made.spread
  split_ifs with l
  · let φ (a : RoundsKeyed.Naming (2 * n)) : Prop := (0 : Key) = Sum.elim (fun _ => 0) id a
    exact (all ⟨p, l⟩).elim (fun e => (congrArg φ e).mpr rfl) fun e => (congrArg φ e).mpr (add_zero (0 : Key)).symm
  · rfl
attribute [local irreducible] Moulin.Engine.crs Moulin.Engine.draws ManyRounds.ownMoves ManyRounds.below pot in
theorem opened_eq {m loads} (X : ManyRounds.Adversary T (joint J m) F) : Prod.fst <$> Prog.serve pot (do
      let s ← Moulin.Engine.draws Moulin.Engine.crs
      let r ← ((X s).serve (ManyRounds.ownMoves T _ F n s) (.start _)).serve (ManyRounds.below T _ loads F Q) (default, [], [])
      Rounds.cells _ (ManyRounds.won T _ F c r.1.1 r.2) : Prog (Rounds.Below (joint J m)) (Rounds.Below.Ans _) Prop) (.init _) =
    Moulin.Engine.draws Moulin.Engine.crs >>= fun s => (X s).serve (inner T J m loads F n Q s) (.start T J m F) >>= fun r =>
      (ManyRounds.won T _ F c r.1 r.2.1.2).via fun z => call (R := RoundsKeyed.Inner.Ans J m) (.inl z) := by
  rw [serve_seq, RoundsKeyed.serve_draws, bind_map_left, _root_.map_bind]
  refine congrArg _ (funext fun s => ?_)
  have e : inner T J m loads F n Q s = fun x u => (fun r => (r.1.1, r.1.2, r.2)) <$> ((fun r => (r.1.1, r.1.2, r.2)) <$>
      (ManyRounds.ownMoves T _ F n s x u.1.1).serve (ManyRounds.below T _ loads F Q) u.1.2).serve pot u.2 := by
    funext x u; rw [inner_pot, serve_map, Functor.map_map]
  dsimp only
  rw [serve_seq, serve_serve_pair (ManyRounds.ownMoves T _ F n s), serve_map, serve_serve_pair, Functor.map_map, bind_map_left,
    _root_.map_bind, e]
  refine congrArg _ (funext fun r => ?_)
  exact (congrArg _ (cells_pot _ _)).trans ((Functor.map_map ..).trans (id_map _))
attribute [local irreducible] Moulin.Engine.crs Moulin.Engine.draws SessionsKeyed.inner ManyRounds.won in
theorem played_eq {m loads} {Z : Type} {V : Z → Type} (X) : SessionsKeyed.played (V := V) T J m loads F c n Q X =
    Moulin.Engine.draws Moulin.Engine.crs >>= fun s => (X s).serve (beside (n := n) Q s loads) (.start T J m F) >>= fun r =>
      up J m ((ManyRounds.won T _ F c r.1 r.2.1.2).via fun z => call (Sum.inl z)) :=
  congrArg _ (funext fun s => congrArg (fun h => Prog.serve h (X s) _ >>= _) (funext₂ fun x _ => by cases x <;> rfl))
theorem won_eq {m} {K K' : RoundsKeyed.Keys m} {u u' : SessionsKeyed.Stage T J m F} (tw : Twins K K' u u') (f) :
    ManyRounds.won T _ F c f u.1.2 = ManyRounds.won T _ F c f u'.1.2 := by
  have := lookup_rel tw.halls f.1
  unfold ManyRounds.won
  generalize u.1.2.2.2.lookup f.1 = a at this ⊢
  generalize u'.1.2.2.2.lookup f.1 = a' at this ⊢
  rcases this with e | _
  · simp only [Option.elim_some, ← e.2.1.1, ← e.2.2.2]
  · rfl
theorem may_draw {Z β : Type} {V : Z → Type} {g : (z : Z) → V z} {μ : PMF α} {f : α → Prog Z V β} {P} (a) (m : a ∈ μ.support) (h : May g (f a) P) :
    May g (sample μ >>= f) P := ⟨a, m, h⟩
theorem twins_start {m} : Twins (m := m) 0 0 (SessionsKeyed.Stage.start T J m F) (SessionsKeyed.Stage.start T J m F) :=
  ⟨⟨rfl, fun _ _ => ⟨rfl, rfl, rfl, fun _ => rfl⟩, fun _ => .none⟩, fun _ _ => .none, rfl, rfl, ⟨rfl, rfl⟩, .nil, rfl⟩
attribute [local irreducible] Moulin.Engine.crs Moulin.Engine.draws SessionsKeyed.inner ManyRounds.won Rounds.Control.forging ManyRounds.Control.embedded in
theorem won : Won := fun T N J E F c n Q K₀ κ z when msg two room most zero cap skip few => by
  obtain ⟨q, h⟩ := ManyRounds.Control.path (J := joint J (2 * n)) (F := F) (c := c) (n := n) (msg := msg) two room most (by omega) cap skip few
  rw [show (Rounds.Control.pot (J := joint J (2 * n))) = pot from funext₂ fun x _ => by cases x <;> rfl, opened_eq] at h
  obtain ⟨d, hd⟩ := (Made.drawn (N := N) n κ).support_nonempty
  unfold forge
  refine chance_pos (g := flat J n q) _ ?_ (may_draw d hd (may_draw 0 (PMF.mem_support_uniformOfFintype _) ?_))
  · rintro ((z | x | (z | z) | z) | z)
    exacts [Rounds.Control.simple_mem (J := joint J (2 * n)) q (.inl (.inl z)), PMF.mem_support_uniformOfFintype _,
      PMF.mem_support_uniformOfFintype _, PMF.mem_support_uniformOfFintype _, PMF.mem_support_uniformOfFintype _, PMF.mem_support_uniformOfFintype _]
  refine (congrArg (fun g => May _ (Prog.via g _) id) (funext fun x => by rcases x with _ | _ | _ <;> rfl : _ = down J n)).mpr ?_
  rw [played_eq, via_bind, RoundsKeyed.via_draws]
  refine may_strings (fun s h => ?_) h
  rw [serve_map, serve_serve_pair, Functor.map_map, bind_map_left, via_bind, Common.via_serve]
  refine (congrArg (fun g => May _ (Prog.serve g _ _ >>= _) id) (funext₂ fun _ _ => via_map .. : _ = host Q s d)).mpr ?_
  simp only [forging]
  refine may_bind (may_serve (may_mono (Net.Control.may_each (h := host Q s d) (I := fun k v => v.2 = .start T J _ F ∧ v.1.1.fallen = ∅ ∧
      ∀ j : Seat N, k ≤ j.val → v.1.2 j z = none) (P := fun (j : Seat N) _ v => ∃ a, v.1.2 j z = some a ∧ Made.Alike (m := 2 * n) 0 0 j.party default a)
    (fun j v ⟨e, e', new⟩ => ?_) ⟨rfl, rfl, fun _ _ => rfl⟩) ?_))
  · rw [ask, serve_call]
    refine may_mono (may_hand j _ e' (new j le_rfl)) ?_
    rintro r ⟨a, b, x, alike, w⟩
    refine ⟨⟨a.trans e, b ▸ e', fun k lt => ?_⟩, ⟨x, by rw [w, update_self, update_self], alike⟩, fun k _ ne => ?_⟩
    · rw [w, update_of_ne (by rintro rfl; omega)]; exact new k (by omega)
    · rw [w, update_of_ne ne]; exact id
  rintro ⟨_, v⟩ ⟨⟨e, -, -⟩, held⟩
  rw [serve_map]
  have knows : Knows (κ := κ) (fun _ => none) (.start T J _ F) v :=
    ⟨by rw [show v.2 = _ from e]; exact twins_start, fun _ => ⟨nofun, nofun⟩, fun j => by have := held j; rwa [zero] at this⟩
  refine may_bind (may_mono (transfer (plain_forging when msg s) knows (may_split h)) ?_)
  rintro r ⟨u, p, tw⟩
  refine may_down (may_under ?_)
  exact (congrArg (fun y => May _ (Prog.via _ y) id) (won_eq tw r.1.1)).mp p
theorem shows : Shows := fun T N J E F n K₀ κ d own j loads Q s b w u q => by
  refine ⟨u.1.2.2.2.map fun y => ManyRounds.shown j.party y.2, { b with fallen := insert j.party b.fallen },
    (({ u.1.1 with fallen := insert j.party u.1.1.fallen }, u.1.2.1, j.party :: gone u, u.1.2.2.2.map fun y => (y.1, ManyRounds.fell j.party y.2)), u.2), ?_, List.length_map ..,
    mem_insert_self ..⟩
  rw [answer, serve_map]
  erw [serve_call]
  dsimp only
  rw [inner_fall, if_pos (show Many.Falls T N (gone u) j.party from q)]
  rfl
theorem waits : Waits := fun T N J E F n K₀ κ d own j b w i r x t a e => by simp only [answer, named, e]; rfl
theorem agree : Agree := fun T J E F K₀ κ d own H good => by
  have g0 := good (1, 0, 0); have g1 := good (0, 0, 1)
  simp only at g0 g1
  simp [answer, RoundsKeyed.Book.start, each, outcome, call, bind, Prog.bind, pure, Made.spread]
  erw [g0, g1]
  exact congrArg Sum.inr (add_comm (G := Key) _ _)
theorem claims : Claims := ⟨won, shows, waits, agree⟩
end Graupel.Adaptive.Keygen.Entire.Control

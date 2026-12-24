import Graupel.Adaptive.Keygen.Witness.MadeSpec
import Graupel.Adaptive.Keygen.Witness.MadeKeysAll
import Graupel.Adaptive.Keygen.Witness.RoundsKeyedAll
import Graupel.Adaptive.Keygen.Proof.Made.Renames
import Graupel.Adaptive.Keygen.Proof.Rounds.Lays
/-! # Keys from the KEM: the path of the relay stays open -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Made.Control
open Classical Finset Function Common Common.Threshold Common.Channels
open Graupel.Control (May chance_pos)
open Graupel.Keygen.Links (Coins)
open Keyed.Control (Fair)
open Net (Seat)
open Net.Control (may_mono may_bind may_serve)
open Rounds.Control (simple)
open RoundsKeyed (joint Book Stays beside up ending serve_move inner_look)
open RoundsKeyed.Control (Plain shown may_read may_and may_split may_strings inner_hidden)
set_option exponentiation.threshold 512
variable {T N : ℕ} {J : Rounds.Joint N} {E : Evaluator} {F : Primitives E} {c : Count} {n : ℕ} {α : Type} {s : Moulin.Engine.Crs (Net.Base N)}

/-! ## Moves on twins -/
theorem Sim.may {Z β : Type} {V : Z → Type} {g : (z : Z) → V z} {Rel : α → β → Prop} {p : Prog Z V α} {p' P} (h : Sim Rel p p') (e : May g p P) :
    May g p' fun b => ∃ a, Rel a b ∧ P a := by
  induction h with
  | ret r => exact ⟨_, r, e⟩
  | draw _ ih => exact e.imp fun b u => ⟨u.1, ih b u.2⟩
  | ask _ ih => exact ih _ e
section
variable {m : ℕ} {loads : Table → Prop} {K : RoundsKeyed.Keys m}
theorem moved_sim {x x' : Rounds.Move T (joint J m) F} {u u' : RoundsKeyed.Stage T J m F} (tw : Twins K K u u') {Rel : x.Ans T _ F → x'.Ans T _ F → Prop}
    (h : Fronts K K u.1.1.1 u'.1.1.1 → Two' loads K K (fun r r' => Rel r.1 r'.1 ∧ Fronts K K r.2 r'.2)
      (Rounds.moves n (Rounds.own T _ F s) u.1.1.2 x u.1.1.1) (Rounds.moves n (Rounds.own T _ F s) u.1.1.2 x' u'.1.1.1))
    (fell : ∀ a a' C, Rel a a' → felled C x a = felled C x' a') : Sim (fun r r' => Rel r.1 r'.1 ∧ Twins K K r.2 r'.2)
      ((RoundsKeyed.inner T J m loads F n s x u).via fun z => RoundsKeyed.under J m K (.inl z)) ((RoundsKeyed.inner T J m loads F n s x' u').via fun z => RoundsKeyed.under J m K (.inl z)) := by
  rw [inner_eq, inner_eq, tracked_eq, tracked_eq, serve_map, serve_map, Functor.map_map, Functor.map_map, ← tw.fallen]
  refine (h ⟨tw.world, tw.lines, tw.went⟩ (u.1.2, u.2) (u'.1.2, u'.2) ⟨⟨tw.ended, tw.seats, tw.ring, tw.signing⟩, tw.tosses⟩).map ?_
  rintro r r' ⟨⟨a, f⟩, ⟨b, c, d, g⟩, z⟩
  exact ⟨a, f.1, f.2.1, f.2.2, fell _ _ _ a, b, c, d, g, z⟩
def gone (u : RoundsKeyed.Stage T J m F) : Finset Party := fallen T N F u.1.2.2.2.2.1
/-- A move other than a fall keeps the set of fallen parties. -/
theorem inner_still {x : Rounds.Move T (joint J m) F} (nf : ∀ j, x ≠ .late (.fall j)) (u : RoundsKeyed.Stage T J m F) :
    Stays (fun _ => True) (fun r => gone r.2 = gone u) (RoundsKeyed.inner T J m loads F n s x u) := by
  let G : Wire.Call (joint J m).late T N F ⊕ Rounds.Below (joint J m) → Prop := fun y => ∀ j, y ≠ .inl (.fall j)
  have calm {β : Type} {P} {p : Prog _ (Two (Wire.Call.Ans (joint J m).late T N F) (Rounds.Below.Ans _)) β} (h : Rounds.Calm (·.isRight) P p) :
      Stays G (fun _ => True) p := by
    induction p with
    | ret a => trivial
    | draw l k ih => exact fun b _ => ih b (h b)
    | ask y k ih => exact ⟨fun j e => by subst e; exact absurd h.1 nofun, fun r => ih r (h.2 r)⟩
  have h : Stays G (fun _ => True) (Rounds.moves n (Rounds.own T (joint J m) F s) u.1.1.2 x u.1.1.1) := by
    by_cases late : ∃ y, x = .late y
    · obtain ⟨y, rfl⟩ := late
      rcases y with y | y | y | ⟨i, _ | _⟩ | y | y | _
      case order.begin => simp only [Rounds.moves]; cases u.1.1.1.went i; exacts [trivial, ⟨nofun, fun _ => trivial⟩]
      case fall => exact absurd rfl (nf y)
      case seat => trivial
      all_goals exact ⟨nofun, fun _ => trivial⟩
    by_cases pass : ∃ j i t, x = .pass j i t
    · obtain ⟨j, i, t, rfl⟩ := pass
      simp only [Rounds.moves]
      generalize Option.bind _ _ = o
      rcases o with _ | o
      · trivial
      exact .ite (fun _ => trivial) fun _ => (calm (Rounds.calm_tested ..)).bind fun _ _ => .ite (fun _ => trivial) fun _ => ⟨nofun, fun _ => trivial⟩
    exact calm (Rounds.calm_moves s _ x _ (fun y e => late ⟨y, e⟩) fun j i t e => pass ⟨j, i, t, e⟩)
  have any {Q β : Type} {R : Q → Type} (p : Prog Q R β) := RoundsKeyed.stays (Keyed.keeps_all p)
  rw [RoundsKeyed.inner_eq]
  have h' : Stays G (fun _ => True) (Rounds.tracked n (Rounds.own T (joint J m) F s) x u.1.1) := h.map fun _ _ => trivial
  refine Stays.map (P := fun r => fallen T N F r.1.2.2.2.2.1 = gone u) (((h'.serve (G' := fun _ => True) (g := Rounds.below T _ loads F)
    (s := u.1.2) (I := fun v => fallen T N F v.2.2.2.1 = gone u) (fun y v g e => ?_) rfl).serve (G' := fun _ => True) (I := fun _ => True)
      (g := RoundsKeyed.pot) (fun _ _ _ _ => any _) trivial).mono fun _ e => e.1.2) fun _ e => by exact e
  rcases y with y | z
  swap; · exact ⟨trivial, fun _ => e⟩
  by_cases seat : ∃ j x, y = .seat j x
  · obtain ⟨j, x, rfl⟩ := seat; exact e
  have q : Rounds.below T _ loads F (.inl y) v = Rounds.cells _ (Wire.answer (joint J m).late T N loads F (.inl y) v) := by
    cases y <;> first | rfl | exact absurd ⟨_, _, rfl⟩ seat
  rw [q]
  exact (RoundsKeyed.stays ((Keyed.keeps_leaves (Rounds.answer_still (fun i c => g i (congrArg _ c)) v)).mono fun _ r => r.1.trans e)).via
    fun _ _ => any _
end

/-! ## One move under keys from the KEM -/
variable {K₀ : Type} {κ : Capsule K₀} {d : Drawn n κ N} {q : Coins} {z : Fin n}
abbrev Low (κ : Capsule K₀) (N : ℕ) := Two (RoundsKeyed.Cell.Ans (N := N)) fun _ : K₀ × Label κ N => Key
def down (J : Rounds.Joint N) (n : ℕ) (K : RoundsKeyed.Keys (2 * n)) : (y : RoundsKeyed.Inner J (2 * n) ⊕ Side κ N) →
    Prog (RoundsKeyed.Cell N ⊕ K₀ × Label κ N) (Low κ N) (Two (RoundsKeyed.Inner.Ans J _) (Side.Ans κ) y)
  | .inl y => (RoundsKeyed.under J _ K (.inl y)).via fun y => call (Sum.inl y)
  | .inr (.inl y) => call (Sum.inl (Sum.inr (Sum.inr y))) | .inr (.inr y) => call (Sum.inr y)
/-- The answers on the path: those under keys, and halves 0. -/
def flat (J : Rounds.Joint N) (n : ℕ) (q : Coins) : (y : RoundsKeyed.Cell N ⊕ K₀ × Label κ N) → Low κ N y
  | .inl y => shown J (2 * n) q y | .inr _ => 0
abbrev State (T : ℕ) (J : Rounds.Joint N) (F : Primitives E) (n : ℕ) := (Book (N := N) (2 * n) × Holding n N) × RoundsKeyed.Stage T J (2 * n) F
variable (d s) in
def host (x : Call T J F n κ) (u : State T J F n) : Prog (RoundsKeyed.Cell N ⊕ K₀ × Label κ N) (Low κ N) (x.Ans × State T J F n) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> ((answer T J F n κ d 0 x u.1).serve (beside (fun _ => True) n s) u.2).via (down J n 0)
theorem may_under {p : Prog (RoundsKeyed.Inner J (2 * n)) (RoundsKeyed.Inner.Ans J _) α} {P} (h : May (simple q) p P) :
    May (shown J (2 * n) q) (p.via fun y => RoundsKeyed.under J (2 * n) 0 (.inl y)) P := by
  induction p with
  | ret a => exact h
  | draw l k ih => exact h.imp fun b u => ⟨u.1, ih b u.2⟩
  | ask y k ih => rcases y with (y | y | y | y) | y <;> exact ih _ h
theorem may_down {p : Prog (RoundsKeyed.Inner J (2 * n)) (RoundsKeyed.Inner.Ans J _) α} {P}
    (h : May (shown J (2 * n) q) (p.via fun y => RoundsKeyed.under J (2 * n) 0 (.inl y)) P) : May (flat (κ := κ) J n q) ((up J _ p).via (down J n 0)) P := by
  induction p with
  | ret a => exact h
  | draw l k ih => exact h.imp fun b u => ⟨u.1, ih b u.2⟩
  | ask y k ih => rcases y with (y | y | y | y) | y <;> exact ih _ h
theorem host_half (k l) (v : State T J F n) : host s d (.half k l) v = .ask (.inr (k, l)) fun y => .ret (y, v) := rfl
theorem host_pair (k) {x : Keygen.Links.Input J.late.Name J.late.Hist} (ne : x.1 ≠ x.2.1) (v : State T J F n) :
    host s d (.pair k x) v = .ask (.inl (.inr (.inr (.inl (.inl (k, J.late.hashed x)))))) fun y => .ret (y, v) := by
  rw [host, answer, if_neg ne]; rfl
/-- u is the state of Rounds and v that of this game. -/
structure Knows (k : Known n κ N) (u : RoundsKeyed.Stage T J (2 * n) F) (v : State T J F n) : Prop where
  twins : Twins 0 0 u v.2
  known : ∀ j, (k j).isSome ↔ j ∈ gone u
  held : ∀ j : Seat N, ∃ a, v.1.2 j 0 = some a ∧ Alike 0 0 j.party default a
section
attribute [local irreducible] RoundsKeyed.inner
variable {k : Known n κ N} {u : RoundsKeyed.Stage T J (2 * n) F} {v : State T J F n} (knows : Knows k u v) {ct : Slot N n → κ.CT}
abbrev Goes (d : Drawn n κ N) (s : Moulin.Engine.Crs (Net.Base N)) (q : Coins) (v : State T J F n) {β : Type} (p : Player T J F n κ (β × Known n κ N))
    (P : β × RoundsKeyed.Stage T J (2 * n) F → Prop) : Prop := May (flat J n q) (p.serve (host s d) v) fun r => ∃ u, P (r.1.1, u) ∧ Knows r.1.2 u r.2
include knows
theorem go {x x' : Rounds.Move T (joint J (2 * n)) F} {P} (h : May (simple q) (RoundsKeyed.inner T J _ (fun _ => True) F n s x u) P) (nf : ∀ j, x ≠ .late (.fall j))
    (same : x'.Ans T _ F → x.Ans T _ F) (f : x'.Ans T _ F → Book (N := N) (2 * n))
    (e : answer T J F n κ d 0 (.move x) v.1 = (fun r => (same r, f r, v.1.2)) <$> call (Sum.inl x'))
    (sim : Sim (fun r r' => r.1 = same r'.1 ∧ Twins 0 0 r.2 r'.2) ((RoundsKeyed.inner T J _ (fun _ => True) F n s x u).via fun z => RoundsKeyed.under J _ 0 (.inl z))
      ((RoundsKeyed.inner T J _ (fun _ => True) F n s x' v.2).via fun z => RoundsKeyed.under J _ 0 (.inl z))) :
    Goes d s q v ((·, k) <$> ask T J F n κ (.move x)) P := by
  rw [Goes, serve_map, ask, serve_call, host, e, serve_map, serve_move, via_map]
  refine may_bind (may_bind (may_bind (may_mono (may_down (Sim.may sim (may_under (may_and h (inner_still nf u))))) ?_)))
  rintro r ⟨a, ⟨e, tw⟩, p, still⟩
  exact ⟨a.2, show P (same r.1, a.2) from e ▸ p, tw, still ▸ knows.known, knows.held⟩
theorem goes_fall {j P} (h : May (simple q) (RoundsKeyed.inner T J _ (fun _ => True) F n s (.late (.fall j)) u) P) :
    Goes d s q v (lifted T J F n κ ct z (.late (.fall j)) k) P := by
  have law : Stays (fun _ => True) (fun r => gone r.2 = if r.1.isSome then insert j (gone u) else gone u)
      (RoundsKeyed.inner T J _ (fun _ => True) F n s (.late (.fall j)) u) := by
    obtain ⟨⟨a, b, t, w, g, l⟩, y⟩ := u
    rw [RoundsKeyed.inner_fall, Wire.answer]
    split_ifs
    · exact rfl
    rw [One.signing_corrupt]
    split_ifs
    exacts [One.fallen_corrupt g j, rfl]
  simp only [lifted]
  split_ifs with l
  · have party : Seat.party (⟨j, l⟩ : Seat N) = j := Fin.ext (Nat.mod_eq_of_lt j.2)
    rw [Goes, serve_map, ask, serve_call, host, answer, serve_map, party]
    erw [serve_move]
    rw [via_map]
    refine may_bind (may_bind (may_bind (may_mono (may_down (Sim.may (moved_sim (x' := .late (.fall j)) (Rel := Eq) knows.twins
      (fun f => two_moves s rfl f _ _ nofun nofun nofun) fun _ _ _ e => e ▸ rfl) (may_under (may_and h law)))) ?_)))
    rintro ⟨_ | y, w⟩ ⟨⟨_, a⟩, ⟨rfl, tw⟩, p, still⟩
    · exact ⟨a, p, tw, still ▸ knows.known, knows.held⟩
    refine ⟨a, p, tw, fun i => ?_, knows.held⟩
    rw [show gone a = insert j (gone u) from still]
    by_cases e : i = j
    · subst e; simp
    · simpa [e] using knows.known i
  · rw [RoundsKeyed.inner_fall, Wire.answer, if_pos (not_lt.1 l)] at h
    exact ⟨u, h, knows⟩
theorem goes_pair {a i j x P} (pair : (i, j) = Keyed.pairOf x) (ne : x.1 ≠ x.2.1)
    (h : May (simple q) (RoundsKeyed.inner T J _ (fun _ => True) F n s (.late (.look (.inl ((a, i, j), x)))) u) P) :
    Goes d s q v (lifted T J F n κ ct z (.late (.look (.inl ((a, i, j), x)))) k) P := by
  have lt : ¬ j < i := by cases pair; exact not_lt.2 min_le_max
  simp only [lifted]
  rcases e : ((k i).map (·, j)).or ((k j).map (·, i)) with _ | y
  · rw [inner_hidden] at h
    · exact ⟨u, h, knows⟩
    simp only [Option.or_eq_none_iff, Option.map_eq_none_iff] at e
    rintro (l | l | l); exacts [lt l, by simpa [e.1] using (knows.known i).2 l, by simpa [e.2] using (knows.known j).2 l]
  · rw [inner_look] at h
    · refine may_serve (may_mono (P := fun r => r.2 = v) ?_ ?_)
      · simp only [formed, ask, serve_seq, serve_call, host_half]; exact rfl
      rintro ⟨key, w⟩ e
      obtain rfl : w = v := e
      rw [serve_map, ask, serve_call]
      erw [host_pair (J := J) key ne]
      exact ⟨u, h, knows⟩
    refine .inr ((Classical.em (i ∈ gone u)).imp_right fun l => (knows.known j).1 ?_)
    have := mt (knows.known i).1 l
    cases e₁ : k i <;> cases e₂ : k j <;> simp_all
theorem goes_own {y P} (h : May (simple q) (RoundsKeyed.inner T J _ (fun _ => True) F n s (.late (.look (.inr y))) u) P) :
    Goes d s q v (lifted T J F n κ ct z (.late (.look (.inr y))) k) P := by
  simp only [lifted]
  rcases e : k (RoundsKeyed.label J _ y).2.1 with _ | w
  · rw [inner_hidden] at h
    · exact ⟨u, h, knows⟩
    intro l
    have := (knows.known (RoundsKeyed.label J _ y).2.1).2 (by cases y <;> exact l)
    simp [e] at this
  · rw [inner_look s (RoundsKeyed.shown_own ((knows.known _).1 (by rw [e]; rfl)))] at h
    exact ⟨u, h, knows⟩
theorem step {x : Rounds.Move T (joint J (2 * n)) F} (plain : Plain x) {P}
    (h : May (simple q) (RoundsKeyed.inner T J _ (fun _ => True) F n s x u) P) : Goes d s q v (lifted T J F n κ ct z x k) P := by
  rcases x with (x | x | x | ⟨i, ⟨x, y, a, keys⟩ | _⟩ | j | (⟨⟨a, i, j⟩, x⟩ | y) | _) | _ | _ | ⟨j, i, r, x, t, names⟩ | ⟨j, i, t⟩ | _ | _ | _ | _
  case late.order.begin =>
    exact go knows h nofun (x' := .late (.order i (.begin x y a fun j => if (v.1.1.went i j).isRight then 1 else 0))) id (fun _ => v.1.1) rfl
      (moved_sim knows.twins (x := .late (.order i (.begin x y a keys)))
        (x' := .late (.order i (.begin x y a fun j => if (v.1.1.went i j).isRight then 1 else 0))) (Rel := Eq) (fun f => two_begin s rfl f _ i x y a keys x y a
        fun j => if (v.1.1.went i j).isRight then 1 else 0) fun _ _ _ _ => rfl)
  case late.fall => exact goes_fall knows h
  case late.look.inl => exact goes_pair knows plain.1 plain.2 h
  case late.look.inr => exact goes_own knows h
  case reply =>
    obtain ⟨rfl, rfl⟩ := plain
    obtain ⟨a, held, alike⟩ := knows.held j
    refine go knows h nofun (x' := .reply j 0 r x t a) id (fun y => if y.isSome ∧ v.1.1.named j 0 = none then
      { v.1.1 with named := update v.1.1.named j (update (v.1.1.named j) 0 a) } else v.1.1) ?_ (moved_sim knows.twins (Rel := Eq)
        (x := .reply j 0 r x t default) (x' := .reply j 0 r x t a) (fun f => two_reply s f _ j 0 r x t alike) fun _ _ _ _ => rfl)
    simp only [answer, named, held]; rfl
  case pass =>
    exact go knows h nofun (x' := .pass j i t) id _ rfl (moved_sim knows.twins (Rel := Eq)
      (fun f => two_moves s rfl f _ _ nofun nofun nofun) fun _ _ _ _ => rfl)
  case look => exact plain.elim
  all_goals exact go knows h nofun id (fun _ => v.1.1) rfl (moved_sim knows.twins (Rel := Eq)
    (fun f => two_moves s rfl f _ _ nofun nofun nofun) fun _ _ _ _ => rfl)
end
theorem transfer {ct} {p : Rounds.Control.Player T (joint J (2 * n)) F α} (plain : Fair Plain (fun _ => True) p) {k u v P}
    (knows : Knows k u v) (h : May (simple q) (p.serve (RoundsKeyed.inner T J _ (fun _ => True) F n s) u) P) :
    May (flat J n q) ((p.serve (lifted T J F n κ ct z) k).serve (host s d) v) fun r => ∃ u, P (r.1.1, u) ∧ Twins 0 0 u r.2.2 := by
  induction p generalizing k u v with
  | ret a => exact ⟨u, h, knows.twins⟩
  | draw l f ih => exact h.imp fun b e => ⟨e.1, ih b (plain b e.1) knows e.2⟩
  | ask x f ih =>
    refine may_serve (may_mono (step knows plain.1 (may_split h)) fun r ⟨_, e, e'⟩ => ?_)
    exact ih r.1.1 (plain.2 _) e' e

/-! ## The claims -/
variable (d) in
/-- The names after the true capsules, where all halves are 0. -/
def Held (k : ℕ) (v : State T J F n) : Prop := v.1.1 = .start _ ∧ v.2 = .start T J _ F ∧ ∀ j : Seat N,
  if j.val < k then ∃ a, v.1.2 j 0 = some a ∧ Alike 0 0 j.party default a else v.1.2 j 0 = none
theorem may_hand (zero : z.val = 0) (j : Seat N) (y) {v : State T J F n} (h : Held j v) :
    May (flat J n q) (host s d (.hand j z y) v) fun r => Held (j + 1) r.2 := by
  have none' : v.1.2 j z = none := by have := h.2.2 j; rwa [if_neg (lt_irrefl _), ← zero] at this
  rw [host, answer, if_neg (by simp [h.1, none', Book.start])]
  have names {k : ℕ} (f : Fin k → Seat N) : May (flat (κ := κ) J n q) (((each k fun p => if f p = j then pure (default : RoundsKeyed.Naming (2 * n)) else do
      let a : Key ← call (R := Two (Rounds.Move.Ans T (joint J (2 * n)) F) (Side.Ans κ)) (.inr (.inr (κ.decaps (d.1 j).2 (y (f p)), f p, j, y (f p),
        (d.2 (j, z, f p)).1)))
      let a' : Key ← call (R := Two (Rounds.Move.Ans T (joint J (2 * n)) F) (Side.Ans κ)) (.inr (.inr ((d.2 (j, z, f p)).2, j, f p,
        (d.2 (j, z, f p)).1, y (f p))))
      pure (.inr (a + a'))).serve (beside (fun _ => True) n s) v.2).via (down J n 0))
        fun r => r.2 = v.2 ∧ ∀ p, r.1 p = default ∨ r.1 p = .inr (0 + 0) := by
    induction k with
    | zero => exact ⟨rfl, fun p => p.elim0⟩
    | succ k ih =>
      rw [each, serve_seq, via_bind]
      refine may_bind (may_mono (P := fun r => r.2 = v.2 ∧ (r.1 = default ∨ r.1 = .inr (0 + 0))) ?_ ?_)
      · split_ifs; exacts [⟨rfl, .inl rfl⟩, ⟨rfl, .inr rfl⟩]
      rintro ⟨a, _⟩ ⟨rfl, e⟩
      rw [serve_seq, via_bind]
      exact may_bind (may_mono (ih fun p => f p.succ) fun r e' => ⟨e'.1, fun p => Fin.cases e e'.2 p⟩)
  rw [serve_seq, via_bind]
  refine may_bind (may_bind (may_mono (names id) fun r e => ⟨h.1, e.1.trans h.2.1, fun i => ?_⟩))
  have := h.2.2 i
  dsimp only
  by_cases c : i = j
  · subst c
    rw [if_pos (Nat.lt_succ_self _), update_self, zero, update_self]
    refine ⟨_, rfl, fun p => ?_⟩
    unfold spread
    split_ifs with l
    · rcases e.2 ⟨p, l⟩ with q | q <;> rw [q] <;> exact (add_zero (0 : Key)).symm
    · rfl
  · rw [update_of_ne c]
    have : i.val < j + 1 ↔ i.val < j := by have := Fin.val_ne_of_ne c; omega
    simpa only [this]
attribute [local irreducible] RoundsKeyed.inner Rounds.Control.forging host lifted each in
theorem may_run (zero : z.val = 0) {when ι msg ek ct} (h : May (simple q) ((Rounds.Control.forging T (joint J (2 * n)) F when ι msg s).serve
    (RoundsKeyed.inner T J _ (fun _ => True) F n s) (.start T J _ F)) fun r => May (simple q) (ending c r.1 r.2) id) :
    May (flat J n q) ((forging T J F n κ z when ι msg (s, ek, ct)).serve (host s d) ((.start _, fun _ _ => none), .start T J _ F))
      fun r => May (simple q) (ending c r.1 r.2.2) id := by
  rw [forging, serve_seq]
  refine may_bind (may_mono (Net.Control.may_each (I := fun k v => Held k v) (P := fun _ _ _ => True) (fun j v hv => ?_)
    ⟨rfl, rfl, fun _ => if_neg (Nat.not_lt_zero _) ▸ rfl⟩) fun r ⟨hv, _⟩ => ?_)
  · rw [ask, serve_call]; exact may_mono (may_hand zero j _ hv) fun _ e => ⟨e, trivial, fun _ _ _ _ => trivial⟩
  have knows : Knows (κ := κ) (fun _ => none) (.start T J _ F) r.2 := ⟨by
    rw [hv.2.1]; exact ⟨rfl, fun _ _ => ⟨rfl, rfl, rfl, fun _ => rfl⟩, fun _ => .none, rfl, rfl, ⟨rfl, fun _ => rfl⟩, ⟨rfl, fun _ _ => rfl⟩, rfl, rfl⟩,
    fun j => by rw [show gone (.start T J (2 * n) F) = ∅ from One.fallen_first]; simp, fun j => by have := hv.2.2 j; rwa [if_pos j.2] at this⟩
  have := transfer (d := d) (z := z) (ct := ct) (RoundsKeyed.Control.plain_forging when ι msg s) knows h
  rw [serve_map]
  refine may_bind (may_mono this fun y ⟨u, e, tw⟩ => ?_)
  have same : ending c y.1.1 y.2.2 = ending c y.1.1 u := by unfold ending; rw [← tw.seats.1, ← tw.signing]
  exact (congrArg (May (simple q) · id) same).mpr e
attribute [local irreducible] Moulin.Engine.crs Moulin.Engine.draws in
theorem forge_eq (A : Adversary T J F n κ) : forge T J (fun _ => True) F c n κ A =
    (Env.random (laws RoundsKeyed.Cell.law fun _ : K₀ × Label κ N => unif Key)).Pr (sample (drawn n κ) >>= fun d =>
      sample (unif (RoundsKeyed.Keys (2 * n))) >>= fun K => Moulin.Engine.draws Moulin.Engine.crs >>= fun s =>
        ((Prod.fst <$> (A (s, fun j => (d.1 j).1, fun x => (d.2 x).1)).serve (answer T J F n κ d K.2) (.start _, fun _ _ => none)).serve
          (beside (fun _ => True) n s) (.start T J _ F) >>= fun r => up J _ (ending c r.1 r.2)).via (down J n K)) := by
  unfold forge
  refine congrArg (fun f => (Env.random _).Pr (sample (drawn n κ) >>= f)) (funext fun d => ?_)
  refine congrArg (fun f => sample (unif (RoundsKeyed.Keys (2 * n))) >>= f) (funext fun K => ?_)
  refine (congrArg₂ Prog.via (show _ = down J n K from funext fun y => by rcases y with _ | _ | _ <;> rfl) (RoundsKeyed.played_eq _)).trans ?_
  rw [via_bind, RoundsKeyed.via_draws]
attribute [local irreducible] Moulin.Engine.crs Moulin.Engine.draws RoundsKeyed.inner ending forging in
theorem may_game (zero : z.val = 0) {when ι msg ek ct} (h : May (simple q) ((Rounds.Control.forging T (joint J (2 * n)) F when ι msg s).serve
    (RoundsKeyed.inner T J _ (fun _ => True) F n s) (.start T J _ F) >>= fun r => ending c r.1 r.2) id) :
    May (flat J n q) (((Prod.fst <$> (forging T J F n κ z when ι msg (s, ek, ct)).serve (answer T J F n κ d
      (0 : RoundsKeyed.Keys (2 * n)).2) (.start _, fun _ _ => none)).serve (beside (fun _ => True) n s) (.start T J _ F) >>= fun r => up J _ (ending c r.1 r.2)).via (down J n 0)) id := by
  have e : (fun x (u : State T J F n) => ((fun r => (r.1.1, r.1.2, r.2)) <$> (answer T J F n κ d (0 : RoundsKeyed.Keys (2 * n)).2 x u.1).serve
    (beside (fun _ => True) n s) u.2).via (down J n 0)) = host s d := funext₂ fun _ _ => via_map ..
  rw [serve_map, serve_serve_pair, Functor.map_map, bind_map_left, via_bind, via_serve, e]
  exact may_bind (may_mono (may_run zero (may_split h)) fun r e => may_down (may_under e))
theorem may_two {Z β γ : Type} {V : Z → Type} {g : (z : Z) → V z} {p : PMF α} {p' : PMF β} {f : α → β → Prog Z V γ} {P a b}
    (ha : a ∈ p.support) (hb : b ∈ p'.support) (h : May g (f a b) P) : May g (sample p >>= fun a => sample p' >>= f a) P := ⟨a, ha, b, hb, h⟩
attribute [local irreducible] Moulin.Engine.crs Moulin.Engine.draws RoundsKeyed.inner ending Rounds.Control.forging forging answer down May in
theorem won : Won := fun T N J E F c n K₀ κ z when ι msg two room most zero le skip few => by
  obtain ⟨q, h⟩ := Rounds.Control.path (J := joint J (2 * n)) (F := F) (c := c) (n := n) (msg := msg) two room most (Fin.pos z) le skip few
  rw [show (Rounds.Control.pot (J := joint J (2 * n))) = RoundsKeyed.pot from funext₂ fun x _ => by cases x <;> rfl, RoundsKeyed.opened_eq] at h
  obtain ⟨d, hd⟩ := (drawn n κ (N := N)).support_nonempty
  rw [forge_eq]
  refine chance_pos (g := flat J n q) _ ?_ (may_two hd (b := 0) (PMF.mem_support_uniformOfFintype _) ?_)
  swap
  · exact may_strings (fun s h => may_game zero h) h
  rintro ((y | x | (y | y) | y) | y)
  exacts [Rounds.Control.simple_mem (J := joint J (2 * n)) q (.inl (.inl y)), PMF.mem_support_uniformOfFintype _,
    PMF.mem_support_uniformOfFintype _, PMF.mem_support_uniformOfFintype _, PMF.mem_support_uniformOfFintype _, PMF.mem_support_uniformOfFintype _]
theorem claims : Claims := ⟨won, agrees, opens⟩
end Graupel.Adaptive.Keygen.Made.Control

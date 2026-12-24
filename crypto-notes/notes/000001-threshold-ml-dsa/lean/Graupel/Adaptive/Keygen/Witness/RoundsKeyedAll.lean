import Graupel.Adaptive.Keygen.Witness.RoundsKeyedSpec
import Graupel.Adaptive.Keygen.Witness.RoundsPath
import Graupel.Adaptive.Keygen.Witness.KeyedFair
import Graupel.Adaptive.Keygen.Proof.RoundsKeyed.Games
/-! # All rounds under keys: the path of the relay stays open -/
noncomputable section
namespace Graupel.Adaptive.Keygen.RoundsKeyed.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Control (May chance_pos)
open Graupel.Keygen.Links (Coins)
open Keyed.Control (Fair Bare fair_each fair_fold plain_order plain_falls plain_asks)
open Net.Control (may_mono may_bind)
open Rounds.Control (simple)
set_option exponentiation.threshold 512
variable {T N : ℕ} {J : Rounds.Joint N} {m : ℕ} {E : Evaluator} {F : Primitives E} {c : Count} {n : ℕ} {α : Type}

/-! ## Paths -/
section
variable {Z Z' β : Type} {V : Z → Type} {V' : Z' → Type} {g : (z : Z) → V z} {g' : (z : Z') → V' z} {p : Prog Z V α} {P P' : α → Prop}
theorem may_read {f : Z → Z'} {φ : (z : Z) → V' (f z) → V z} (e : ∀ z, φ z (g' (f z)) = g z) (h : May g p P) :
    May g' (p.via fun z => .ask (f z) fun v => .ret (φ z v)) P := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact h.imp fun b u => ⟨u.1, ih b u.2⟩
  | ask z k ih => exact ih _ (e z ▸ h)
theorem may_and {G} (h : May g p P) (h' : Stays G P' p) : May g p fun a => P a ∧ P' a := by
  induction p with
  | ret a => exact ⟨h, h'⟩
  | draw q k ih => exact h.imp fun b u => ⟨u.1, ih b u.2 (h' b u.1)⟩
  | ask z k ih => exact ih _ h (h'.2 _)
theorem may_split {f : α → Prog Z V β} {P} (h : May g (p >>= f) P) : May g p fun a => May g (f a) P := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact h.imp fun b u => ⟨u.1, ih b u.2⟩
  | ask z k ih => exact ih _ h
theorem may_strings {r : Moulin.Engine.M α} {f : α → Prog Z V β} {f' : α → Prog Z' V' β} {P} (e : ∀ a, May g (f a) P → May g' (f' a) P)
    (h : May g (Moulin.Engine.draws r >>= f) P) : May g' (Moulin.Engine.draws r >>= f') P := by
  induction r with
  | ret a => exact e a h
  | coin k l ih => exact h.imp fun b u => ⟨u.1, ih b u.2⟩
  | ask x l ih =>
    cases x with
    | hash y => exact ih _ h
    | _ => exact h.imp fun b u => ⟨u.1, ih b u.2⟩
end

/-! ## The moves of the relay -/
def Plain : Rounds.Move T (joint J m) F → Prop
  | .late x => Keyed.Control.Plain (.inl x) | .reply _ i _ _ _ names => names = default ∧ i = 0 | .look _ => False | _ => True
theorem fair_any {Q β : Type} {R : Q → Type} {G : Q → Prop} {P : β → Prop} {p : Prog Q R β} (h : Fair G P p) : Fair G (fun _ => True) p :=
  bind_pure p ▸ h.bind fun _ _ => trivial
attribute [local irreducible] each Wire.Control.turn List.range' in
theorem plain_closing {Λ : Keygen.Links.Tools} {when msg a d} {b : Wire.Control.Board Λ} (bare : ∀ i, Bare (b i)) :
    Fair Keyed.Control.Plain (fun _ => True) (Rounds.Control.closing T F Λ N when msg a d b) := by
  have turn (when ι) (y : Wire.Control.Stand Λ) (u : ∀ i, Bare (y.2.2 i)) : Fair Keyed.Control.Plain (fun y => ∀ i, Bare (y.2.2 i))
      (Wire.Control.turn Λ T N F when y ι) := by
    unfold Wire.Control.turn
    exact (plain_falls u).bind fun _ v => (fair_each fun i => plain_order (o := .reply _ _ _) (v i) trivial).map fun _ => id
  unfold Rounds.Control.closing
  refine Fair.bind (fair_each fun i => plain_order (o := .begin a d default 0) (bare i) ⟨rfl, rfl⟩) fun r u => ?_
  refine Fair.bind (P := fun y : Wire.Control.Stand Λ => ∀ i, Bare (y.2.2 i)) (turn (fun _ => 0) 23 ([], fun i => (r i).1, fun i => (r i).2) u) fun _ u => ?_
  refine Fair.bind (fair_fold (P := fun y : Wire.Control.Stand Λ => ∀ i, Bare (y.2.2 i)) (fun y ι => turn when ι y) _ u) fun _ u => ?_
  exact (plain_falls u).bind fun _ _ => (fair_fold (P := fun _ => True) (fun _ _ _ => plain_asks _) _ trivial).bind
    fun _ _ => (plain_asks _).map fun _ _ => trivial
theorem plain_forging (when ι msg s) : Fair Plain (fun _ => True) (Rounds.Control.forging T (joint J m) F when ι msg s) := by
  have all {β : Type} {f : Fin N → Rounds.Control.Player T (joint J m) F β} (h : ∀ i, Fair Plain (fun _ => True) (f i)) :
      Fair Plain (fun _ => True) (each N f) := fair_any (fair_each (P := fun _ _ => True) h)
  have reply (S z i) : Fair Plain (fun _ => True) (Rounds.Control.replying T (joint J m) F S z i) := by
    refine Fair.bind (P := fun _ => True) ?_ fun _ _ => Fair.bind (all fun j => ?_) fun _ _ => trivial
    · cases Net.Control.opens i
      exacts [trivial, Fair.bind (all fun _ => by exact ⟨trivial, fun _ => trivial⟩) fun _ _ => ⟨trivial, fun _ => trivial⟩]
    split_ifs
    · intro _ _; cases Net.Control.opens (i + 1); exacts [trivial, ⟨trivial, fun _ => trivial⟩]
    · exact ⟨⟨rfl, rfl⟩, fun _ => trivial⟩
  unfold Rounds.Control.forging Rounds.Control.starts Rounds.Control.falls
  refine Fair.bind (P := fun _ => True) (Fair.bind (all fun _ => by exact ⟨trivial, fun _ => trivial⟩) fun _ _ =>
    (all fun _ => by exact ⟨trivial, fun _ => trivial⟩).map fun _ _ => trivial) fun _ _ =>
    Fair.bind (fair_fold (P := fun _ => True) (fun _ _ _ => reply ..) _ trivial) fun _ _ => Fair.bind (P := fun _ => True)
      ((all fun _ => by split_ifs <;> first | trivial | exact ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩).map fun _ _ => trivial) fun _ _ =>
      Fair.bind (fair_fold (P := fun _ => True) (fun _ _ _ => reply ..) _ trivial) fun _ _ =>
      Fair.bind (all fun _ => by exact ⟨trivial, fun _ => trivial⟩) fun _ _ => (plain_closing fun i y l => ?_).via ?_
  · split_ifs at l <;> cases l; rfl
  rintro (x | x) e
  exacts [⟨e, fun _ => trivial⟩, trivial]

/-! ## One move under keys -/
variable {K : Keys m} {s : Moulin.Engine.Crs (Net.Base N)} {q : Coins}
/-- The answers on the path, with the coins q in the table of the reduction. -/
def both (q : Coins) : (z : Inner J m ⊕ Own) → Two (Inner.Ans J m) (fun _ => Coins) z | .inl z => simple q z | .inr _ => q
/-- The keys of the fallen parties are known, and all names are the first one. -/
def Knows (K : Keys m) (k : Known m) (u : Book (N := N) m × Stage T J m F) : Prop :=
  Tidy K u ∧ (∀ j, (k j).isSome ↔ j ∈ u.1.fallen) ∧ u.1.went = default ∧ ∀ j i, (u.1.named j i).getD default = default
theorem may_up {p : Prog (Inner J m) (Inner.Ans J m) α} {P} (h : May (simple q) p P) : May (both q) (up J m p) P :=
  may_read (f := Sum.inl) (φ := fun _ => id) (fun _ => rfl) h
theorem inner_hidden {z : Wire.Secret (joint J m).late} {u : Stage T J m F} {loads} (e : ¬ Wire.Shown (fallen T N F u.1.2.2.2.2.1) z) :
    inner T J m loads F n s (.late (.look z)) u = .ret (none, u) := by
  simp only [inner_eq, Rounds.tracked, Rounds.moves, Rounds.own, serve_map, serve_call, Rounds.below, cells_pot, Wire.answer, if_neg e]
  rfl
section
attribute [local irreducible] inner
variable {b : Book (N := N) m} {u : Stage T J m F} {k : Known m} (knows : Knows K k (b, u))
/-- The goal of one move. -/
abbrev Goes (s : Moulin.Engine.Crs (Net.Base N)) (q : Coins) (K : Keys m) (u : Book (N := N) m × Stage T J m F) {β : Type}
    (p : Prog (Call T J m F) (Call.Ans T J m F) (β × Known m)) (P : β × Stage T J m F → Prop) : Prop :=
  May (both q) (p.serve (layered (fun _ => True) n s (looks K)) u) fun r => P (r.1.1, r.2.2) ∧ Knows K r.1.2 r.2
include knows
theorem one {β : Type} (y : Call T J m F) {f : y.Ans → β × Known m} {P : β × Stage T J m F → Prop}
    (h : May (both q) (layered (fun _ => True) n s (looks K) y (b, u)) fun r => P ((f r.1).1, r.2.2) ∧
      (∀ j, ((f r.1).2 j).isSome ↔ j ∈ r.2.1.fallen) ∧ r.2.1.went = default ∧ ∀ j i, (r.2.1.named j i).getD default = default) :
    Goes (n := n) s q K (b, u) (f <$> ask T J m F y) P := by
  rw [Goes, serve_map, ask, serve_call]
  exact may_bind (may_mono (may_and h (stays_looks s y knows.1)) fun r e => ⟨e.1.1, e.2, e.1.2⟩)
theorem go {x : Rounds.Move T (joint J m) F} {P} (h : May (simple q) (inner T J m (fun _ => True) F n s x u) P)
    (f : x.Ans T _ F → Book (N := N) m) (e : looks K (.move x) b = (fun r => (r, f r)) <$> call (Sum.inl x))
    (keep : ∀ r, (f r).fallen = b.fallen ∧ (f r).went = default ∧ ∀ j i, ((f r).named j i).getD default = default) :
    Goes (n := n) s q K (b, u) ((·, k) <$> ask T J m F (.move x)) P := by
  refine one knows (.move x) ?_
  rw [layered, e, serve_map, serve_move]
  exact may_bind (may_bind (may_mono (may_up h) fun r p => ⟨p, (keep _).1 ▸ knows.2.1, (keep _).2⟩))
theorem goes_fall {j P} (h : May (simple q) (inner T J m (fun _ => True) F n s (.late (.fall j)) u) P) :
    Goes (n := n) s q K (b, u) (lifted T J m F (.late (.fall j)) k) P := by
  refine one knows (.fall j) ?_
  simp only [layered, looks, passing, serve_map]
  erw [serve_move]
  refine may_bind (may_bind (may_mono (may_up h) ?_))
  rintro ⟨_ | y, v⟩ p
  · exact ⟨p, knows.2⟩
  refine ⟨p, fun i => ?_, knows.2.2⟩
  by_cases e : i = j
  · subst e; simp
  · simpa [e] using knows.2.1 i
theorem goes_pair {a i j x P} (pair : (i, j) = Keyed.pairOf x) (ne : x.1 ≠ x.2.1)
    (h : May (simple q) (inner T J m (fun _ => True) F n s (.late (.look (.inl ((a, i, j), x)))) u) P) :
    Goes (n := n) s q K (b, u) (lifted T J m F (.late (.look (.inl ((a, i, j), x)))) k) P := by
  have fell : fallen T N F u.1.2.2.2.2.1 = b.fallen := knows.1.2.1.2.2.symm
  have known : ∀ j, (k j).isSome ↔ j ∈ b.fallen := knows.2.1
  have lt : ¬ j < i := by cases pair; exact not_lt.2 min_le_max
  simp only [lifted]
  rcases e : ((k i).map (·.1 j)).or ((k j).map (·.1 i)) with _ | y <;> erw [e]
  · rw [inner_hidden] at h
    · exact ⟨h, knows⟩
    rw [fell]; simp only [Option.or_eq_none_iff, Option.map_eq_none_iff] at e
    rintro (l | l | l); exacts [lt l, by simpa [e.1] using (known i).2 l, by simpa [e.2] using (known j).2 l]
  · rw [inner_look] at h
    · refine one knows (.pair _ x) ?_
      simp only [layered, looks, passing, serve_map, if_neg ne]
      erw [serve_map, serve_move, inner_look s (fell ▸ shown_pair ne)]
      exact ⟨h, knows.2⟩
    rw [fell]; refine .inr ((Classical.em (i ∈ b.fallen)).imp_right fun l => (known j).1 ?_)
    have := mt (known i).1 l
    cases e₁ : k i <;> cases e₂ : k j <;> simp_all
theorem goes_own {d P} (h : May (simple q) (inner T J m (fun _ => True) F n s (.late (.look (.inr d))) u) P) :
    Goes (n := n) s q K (b, u) (lifted T J m F (.late (.look (.inr d))) k) P := by
  have fell : fallen T N F u.1.2.2.2.2.1 = b.fallen := knows.1.2.1.2.2.symm
  have known : ∀ j, (k j).isSome ↔ j ∈ b.fallen := knows.2.1
  simp only [lifted]
  rcases e : k (label J m d).2.1 with _ | y
  · rw [inner_hidden] at h
    · exact ⟨h, knows⟩
    rw [fell]; intro l
    have := (known (label J m d).2.1).2 (by cases d <;> exact l)
    simp [e] at this
  · have l := (known (label J m d).2.1).1 (by rw [e]; rfl)
    rw [inner_look s (fell ▸ shown_own l)] at h
    refine one knows (.own _ d) ?_
    simp only [layered, looks, passing, serve_map, serve_ite]
    split_ifs
    · rw [serve_move, inner_look s (fell ▸ shown_own l)]; exact ⟨h, knows.2⟩
    · rw [serve_side]; exact ⟨h, knows.2⟩
theorem step {x : Rounds.Move T (joint J m) F} (plain : Plain x) {P} (h : May (simple q) (inner T J m (fun _ => True) F n s x u) P) :
    Goes (n := n) s q K (b, u) (lifted T J m F x k) P := by
  have went : b.went = default := knows.2.2.1
  have named : ∀ j i, (b.named j i).getD default = default := knows.2.2.2
  rcases x with (x | x | x | ⟨i, ⟨x, y, z, keys⟩ | _⟩ | j | (⟨⟨a, i, j⟩, x⟩ | d) | _) | _ | _ | ⟨j, i, r, x, t, names⟩ | ⟨j, i, t⟩ | _ | _ | _ | _
  case late.order.begin =>
    obtain ⟨-, rfl⟩ := plain
    refine go knows h (fun _ => b) ?_ fun _ => ⟨rfl, went, named⟩
    simp only [looks, passing, moving]; rw [went]; rfl
  case late.fall => exact goes_fall knows h
  case late.look.inl => exact goes_pair knows plain.1 plain.2 h
  case late.look.inr => exact goes_own knows h
  case reply =>
    obtain rfl : names = default := plain.1
    refine go knows h (fun y => if y.isSome ∧ b.named j i = none then { b with named := (update b.named j
      (update (b.named j) i (some default))) } else b) rfl fun y => ?_
    split_ifs
    swap; · exact ⟨rfl, went, named⟩
    refine ⟨rfl, went, fun j' i' => ?_⟩
    dsimp only
    by_cases e : j' = j
    · subst e; rw [update_self]
      by_cases e' : i' = i
      · subst e'; rw [update_self]; rfl
      · rw [update_of_ne e']; exact named ..
    · rw [update_of_ne e]; exact named ..
  case pass =>
    refine go knows h (fun y => if y then { b with went := update b.went j.party ((b.named j i).getD default) } else b) rfl fun y => ?_
    split_ifs
    exacts [⟨rfl, by rw [named, went]; exact update_eq_self .., named⟩, ⟨rfl, went, named⟩]
  case look => exact plain.elim
  all_goals exact go knows h (fun _ => b) rfl fun _ => ⟨rfl, went, named⟩
end
theorem transfer {p : Rounds.Control.Player T (joint J m) F α} (plain : Fair Plain (fun _ => True) p) {k u P} (knows : Knows K k u)
    (h : May (simple q) (p.serve (inner T J m (fun _ => True) F n s) u.2) P) :
    May (both q) ((p.serve (lifted T J m F) k).serve (layered (fun _ => True) n s (looks K)) u) fun r => P (r.1.1, r.2.2) := by
  induction p generalizing k u with
  | ret a => exact h
  | draw l f ih => exact h.imp fun b e => ⟨e.1, ih b (plain b e.1) knows e.2⟩
  | ask x f ih =>
    refine Net.Control.may_serve (may_mono (step (b := u.1) (u := u.2) knows plain.1 (may_split h)) fun r e => ?_)
    exact ih r.1.1 (plain.2 _) e.2 e.1

/-! ## The claim -/
/-- The answers of the oracles under keys on the path. -/
def shown (J : Rounds.Joint N) (m : ℕ) (q : Coins) : (z : Cell N) → z.Ans
  | .inl z => simple (J := joint J m) q (.inl (.inl z)) | .inr (.inl x) => simple (J := joint J m) q (.inl (.inr (.inl x)))
  | .inr (.inr (.inl (.inl _))) | .inr (.inr (.inr _)) => 0 | .inr (.inr (.inl (.inr _))) => q
attribute [local irreducible] Moulin.Engine.crs Moulin.Engine.draws body in
theorem forge_looks (A : Adversary T J m F) {loads} : forge T J m loads F c n A = (Env.random Cell.law).Pr (sample (unif (Keys m)) >>= fun K =>
    Moulin.Engine.draws Moulin.Engine.crs >>= fun s => (body loads c n s (looks K) A).via (reading K)) := by
  rw [forge_eq, ← ENNReal.ofReal_eq_ofReal_iff (Env.pr_nonneg ..) (Env.pr_nonneg ..), Env.ofReal_pr, Env.ofReal_pr, Env.law_true, Env.law_true]
  refine (mean_pure ..).trans (Eq.trans ?_ (mean_pure ..).symm)
  refine (mean_bind ..).trans (Eq.trans (mean_congr _ fun K _ => ?_) (mean_bind ..).symm)
  exact (Net.mean_draws ..).trans ((mean_congr _ fun s _ => congrArg (mean · _) (keyed_law s A _)).trans (Net.mean_draws ..).symm)
attribute [local irreducible] Moulin.Engine.crs Moulin.Engine.draws inner ending Rounds.Control.forging in
theorem won : Won := fun T N J m E F c n when ι msg two room most one le skip few => by
  obtain ⟨q, h⟩ := Rounds.Control.path (J := joint J m) (F := F) (c := c) (msg := msg) two room most one le skip few
  rw [show (Rounds.Control.pot (J := joint J m)) = pot from funext₂ fun x _ => by cases x <;> rfl, opened_eq] at h
  rw [forge_looks]
  refine chance_pos (g := shown J m q) _ ?_ ⟨0, PMF.mem_support_uniformOfFintype _, may_strings (fun s h => ?_) h⟩
  · rintro (z | x | (z | z) | z)
    exacts [Rounds.Control.simple_mem (J := joint J m) q (.inl (.inl z)), PMF.mem_support_uniformOfFintype _, PMF.mem_support_uniformOfFintype _,
      PMF.mem_support_uniformOfFintype _, PMF.mem_support_uniformOfFintype _]
  refine may_read (g := both q) (by rintro (((z | x | z | d) | z) | u) <;> rfl) ?_
  have := transfer (K := 0) (k := fun _ => none) (u := (Book.start m, Stage.start T J m F)) (plain_forging when ι msg s)
    ⟨tidy_start, fun _ => by simp [Book.start], rfl, fun _ _ => rfl⟩ (may_split h)
  rw [body, forging, serve_map, bind_map_left]
  exact may_bind (may_mono this fun r e => may_up e)
end Graupel.Adaptive.Keygen.RoundsKeyed.Control

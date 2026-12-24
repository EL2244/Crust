import RobustTables.Proof.PassesJoined.InsidePeeps
import RobustTables.Proof.PassesJoined.KeepsTools
import RobustTables.Proof.Blame.InsideCalls
import RobustTables.Proof.Joined.Game.OnPoint

/-! # One call that fits gets one reply from the simulator and from the cheaters of the ideal run -/
noncomputable section
namespace RobustTables.Passes.Onward
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Knit
open Firm.Joint (RunWire Stage lifted hand accountingOn accounting wider Record onRun Matter Board sourcesOf Ties flat Allowed Follows Net Dossier ending noted fails toll Adds Gathers Admitted)
open MoulinCores (Chal bits)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (Laws PairKeys Keys logged Told Holding)
open RobustTables.Knitting (Fns Under Links Hid Records Seats Note Log mid low more keysIn noting Clash summaryOf Asked lowered tower feignedActs falseOf Tracks Named)
open RobustTables.Blame (Count moveFee counting Safely Calm Sub Ideal Peeps peer peeping trim Placed apart)
open SeedEngine.Proof.Chain (Tb Leads)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {J : X.Knit} [Fintype X.R.Slot] [Fintype X.R.R₁] [J.Reader] {C : Finset p.Party}
set_option linter.unusedSectionVars false
open RobustTables.Knitting (tower_port tower_port_seq tower_port_map tower_keys tower_show tower_sign tower_answer statedOf)
open RobustTables.Blame.Peeping (told_calm holding_calm le_plus le_cost calm_trans peeping_gone)
open MoulinCores (coupled_maps coupled_binds)
namespace Peeping
variable (J C) in
/-- What the cheaters hold, the record of their calls, the counts and the holders. -/
abbrev Below := (J.Oath C × J.Board) × Log J C × Keys J.Y × (J.R.Track × Seats J C) × X.Asked × Ideal X
variable (U : Sets p.Party p.f) (w : Hid J C) (Q : ℕ) (key : Key) (g : Fns J C) (M : Set Item) (F : X.Front) (v : Name → Fin 256 → Short) (told : p.Party → Prop)
/-- The host of the code that the cheaters run. -/
def inHost : (x : Bytes ⊕ J.Deed C) → Below J C → PMF (Two (fun _ => Out) Knit.Deed.Reply x × Below J C) :=
  under (tower (fun z => pure ((extras g).2 z)) (onAsk U w Q key g M F v)) (inside U (extras g) told)
/-- A bound on the moves that a call costs. -/
def cost : Bytes ⊕ J.Deed C → Count | .inl _ => (1, 0, 0) | .inr x => if x.Tries then (0, 1, 0) else (0, 1, J.Y.most)
/-- Both sides hold one record of accounts, signatures and runs. -/
structure Holds (a : Right J C) (a' : Below J C) : Prop where
  oath : a.1.2 = a'.1.1
  board : a.1.1.1 = a'.1.2
  log : a.2.1 = a'.2.1
  book : a.2.2.1 = a'.2.2.1
  runs : (a.2.2.2.2.1.1.1.2.1, a.2.2.2.2.1.1.2) = a'.2.2.2.1
/-- The holders agree too, and the counts are at most `k`. -/
structure Same (s : X.State) (k : Count) (a : Right J C) (a' : Below J C) : Prop where
  holds : Holds a a'
  state : bare a.2.2.2.2.1.1.1.1 = bare a'.2.2.2.2.2.2
  count : a'.2.2.2.2.2.1 ≤ k
  calm : Calm s a.2.2.2.2.1.1.1.1
  front : a.1.1.1.front = F
variable {U w Q key g M F v told} {s t : X.State} {s₁ : Low J C} {ε : ℝ} {u : J.Board × Set Item × Prop} {O : J.Oath C} {L : Log J C} {b : Keys J.Y} {N : Note J C}
  {T : X.Asked} {n : Count} {D : Set Name}
theorem in_deed {x : J.Deed C} (hx : ∀ y, x ≠ .move y) (O : J.Oath C) (B : J.Board) (a) : inHost U w Q key g M F v told (.inr x) ((O, B), a) =
    (lawWith (tower (fun z => pure ((extras g).2 z)) (onAsk U w Q key g M F v)) (deed U (ports (extras g) told B) B O True x) a).map fun r => (r.1.1, (r.1.2, B), r.2) := by
  have e : inside U (extras g) told (.inr x) (O, B) = (fun r => (r.1, r.2, B)) <$> deed U (ports (extras g) told B) B O True x := by
    cases x with
    | move y => exact (hx y rfl).elim
    | _ => rfl
  rw [inHost, under, e, lawWith_map, PMF.map_comp]; rfl
/-- The claim for one call. -/
abbrev Twin (U : Sets p.Party p.f) (w : Hid J C) (Q : ℕ) (key : Key) (g : Fns J C) (M : Set Item) (v : Name → Fin 256 → Short) (told : p.Party → Prop) (s : X.State)
    (x : Bytes ⊕ J.Deed C) (u : J.Board × Set Item × Prop) (O : J.Oath C) (L : Log J C) (b : Keys J.Y) (N : Note J C) (s₁ : Low J C) (T : X.Asked) (n : Count) (t : X.State) : Prop :=
  Coupled (fun r r' => r.1 = r'.1 ∧ Same u.1.front s (n + cost x) r.2 r'.2) 1 0
    (right U w Q key g x ((u, O), L, b, N, s₁, ())) (inHost U w Q key g M u.1.front v told x ((O, u.1), L, b, (s₁.1.1.2.1, s₁.1.2), T, n, t))

/-- A step of a run. It makes no move, and only a list changes the holders. -/
theorem twin_turn (names : u.1.front.names = s₁.1.1.1.1.names) {x : J.R.Turn C} (able : Able s₁.1.1.1.1 x) (a : X.Asked × Ideal X) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Holds r.2 r'.2 ∧ r'.2.2.2.2.2 = a ∧ r.2.1.1.1.front = u.1.front ∧ ((∀ j n E, x ≠ .list j n E) → r.2.2.2.2.2.1.1.1.1 = s₁.1.1.1)) 1 0
      (right U w Q key g (.inr (.move (.inr x))) ((u, O), L, b, N, s₁, ()))
      (inHost U w Q key g M u.1.front (opened s₁.1.1.1) told (.inr (.move (.inr x))) ((O, u.1), L, b, (s₁.1.1.2.1, s₁.1.2), a)) := by
  simp only [right, inHost, under, inside, Knit.feigned, Knit.moving]
  rw [lawWith_map, tower_port, tower_port, lawWith_seq, lawWith_seq, lawWith_map, inner_play, below_turn, ask_turn, ← stepping_readied names able,
    show fixed (mid g).links (stepping U w s₁.1.1.1.1 (opened s₁.1.1.1) s₁.1.1.2.1 s₁.1.2 x) = (trailed U w s₁ (mid g).links x).map Prod.fst from (trailed_fst ..).symm]
  simp only [PMF.map_comp, PMF.bind_map, PMF.map_bind]
  refine coupled_binds _ fun y hy => ?_
  have pass (h : ∀ j n E, x ≠ .list j n E) : y.1.1.2.2 = none := by
    refine no_pass (U := U) (w := w) (F := s₁.1.1.1.1) (v := opened s₁.1.1.1) h (mid g).links s₁.1.1.2.1 s₁.1.2 y.1 ?_
    rw [show fixed (mid g).links (stepping U w s₁.1.1.1.1 (opened s₁.1.1.1) s₁.1.1.2.1 s₁.1.2 x) = (trailed U w s₁ (mid g).links x).map Prod.fst from (trailed_fst ..).symm]
    exact (PMF.mem_support_map_iff ..).2 ⟨y, hy, rfl⟩
  have track : (Knitting.passed s₁.1 y.1.1.2.1 y.1.1.2.2).2.1 = y.1.1.2.1 := by cases y.1.1.2.2 <;> rfl
  obtain ⟨K, z, e, e', k, rfl⟩ := recorded_both (H := inner U w Q key g) (H' := onAsk U w Q key g M u.1.front (opened s₁.1.1.1)) (E := falsePorts u.1)
    (E' := ports (extras g) told u.1) (u := (N, ((Knitting.passed s₁.1 y.1.1.2.1 y.1.1.2.2, y.1.2), y.2), ())) (u' := ((y.1.1.2.1, y.1.2), a))
    (P := fun z => ∃ k, z = (N, ((Knitting.passed s₁.1 y.1.1.2.1 y.1.1.2.2, y.1.2), k), ())) ⟨_, rfl⟩ (fun z => by
      obtain ⟨k, h⟩ := inner_chain (U := U) (w := w) (Q := Q) (key := key) (g := g) u.1 z N ((Knitting.passed s₁.1 y.1.1.2.1 y.1.1.2.2, y.1.2), y.2)
      exact ⟨_, _, h, (ask_chain _ z a).trans (by rw [track]), k, rfl⟩) u.1 x y.1.1.1
  simp only [comp_apply]
  rw [lawWith_seq, lawWith_seq, e, e']
  simp only [PMF.pure_bind, lawWith_pure, PMF.pure_map]
  refine .pure ⟨rfl, ⟨rfl, ?_, rfl, rfl, Prod.ext track rfl⟩, rfl, followed_front .., fun h => by rw [pass h]; rfl⟩
  cases x <;> rfl

section Calls
variable (calm : Calm s s₁.1.1.1) (eq : bare s₁.1.1.1 = bare t)
include calm eq
theorem still (x : Bytes ⊕ J.Deed C) {O' L' b' N' T'} {k : Count} (h : k ≤ n + cost x := by exact le_cost ..) :
    Same u.1.front s (n + cost x) (((u, O'), L', b', N', s₁, ()) : Right J C) ((O', u.1), L', b', (s₁.1.1.2.1, s₁.1.2), T', k, t) :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, eq, h, calm, rfl⟩
theorem twin_hash (z) : Twin U w Q key g M v told s (.inl z) u O L b N s₁ T n t := by
  simp only [Twin, right, inHost, under, inside, Knit.feigned]
  rw [tower_port_map _ _ _ _ _ (inner_hash U w Q key g N s₁ z), tower_port_map _ _ _ _ _ (ask_still (Blame.Peeping.peer_hash (g := asSworn g) z)), PMF.pure_map, PMF.pure_map]
  exact .pure ⟨rfl, still calm eq _ le_rfl⟩
theorem twin_move (ok : J.Ok C) {x : X.Move} (fit : Fitting (J := J) (C := C) M D s u.1.front told (.inr (.move (.inl x)))) :
    Twin U w Q key g M v told s (.inr (.move (.inl x))) u O L b N s₁ T n t := by
  have e' : ∀ y m k, x ≠ .name y m k := by rintro y m k rfl; exact fit
  have same : Knit.moving (falsePorts (C := C) u.1) u.1 (fun x => (fun r => (r, followed u x r)) <$> Knit.play x) u (.inl x) =
      if Ledger.Gone x then pure (none, u, u.1.records) else (fun r => (some r.1, r.2, u.1.records)) <$> (fun r => (r, followed (C := C) u (.inl x) r)) <$> Knit.play (.inl x) := by
    cases x <;> first | rfl | exact (e' _ _ _ rfl).elim
  by_cases hx : Ledger.Gone x
  · simp only [Twin, right, inHost, under, inside, Knit.feigned, same, if_pos hx, peeping_gone hx]
    rw [tower_port_map _ _ _ _ _ (lawWith_pure ..), tower_port_map (v := none) (t' := ((s₁.1.1.2.1, s₁.1.2), T, n, t)) _ _ _ _ _ rfl, PMF.pure_map, PMF.pure_map]
    exact .pure ⟨rfl, still calm eq _⟩
  obtain ⟨-, ⟨τ, law⟩, -⟩ := Blame.Peeping.law_peeping (C' := U.1) (Q := Q) (key := key) (g := asSworn g) (T := T) (n := n) (w := t) fit hx
  have rest := (Blame.Peeping.law_peeping (C' := U.1) (Q := Q) (key := key) (g := asSworn g) (T := T) (n := n) (w := s₁.1.1.1) fit hx).2.2
  have plain : Course.shownMoved J.R (Firm.move C U.1 Q key) x s₁.1.1.1 = Firm.move C U.1 Q key x s₁.1.1.1 ∧ ∀ r, (followed (C := C) u (.inl x) r).1 = u.1 := by
    cases x with
    | name => exact (e' _ _ _ rfl).elim
    | pass => exact fit.elim
    | late y =>
      cases y with
      | call y named => obtain ⟨⟨κ, l, i, rfl⟩, -⟩ := fit; exact ⟨rfl, fun _ => rfl⟩
      | _ => exact ⟨rfl, fun _ => rfl⟩
    | _ => exact ⟨rfl, fun _ => rfl⟩
  have left : lawWith (inner U w Q key g) (Knit.play (.inl x)) (N, s₁, ()) =
      (fixed (low g) (Firm.move C U.1 Q key x s₁.1.1.1)).map fun r => (r.1, N, (((r.2, s₁.1.1.2), s₁.1.2), s₁.2), ()) := by
    rw [inner_play, below_move, plain.1, PMF.map_comp]; rfl
  simp only [Twin, right, inHost, under, inside, Knit.feigned, same, if_neg hx, lawWith_map, tower_port, ask_lift, onPeep_eq, law]
  rw [left]
  simp only [PMF.map_comp]
  refine Coupled.map ((Blame.coupled_supp (Blame.move_coupled (low g) hx eq)).mono (fun r r' h => ⟨congrArg some h.1.1, ⟨rfl, ?_, rfl, rfl, rfl⟩, h.1.2, ?_,
    calm_trans calm (rest r h.2.1), ?_⟩) le_rfl le_rfl)
  · simp only [comp_apply, plain.2]
  · show n + moveFee (.inr x) ≤ n + cost (.inr (.move (.inl x)))
    by_cases c : x.Tries = true
    · simp only [moveFee, cost, Knit.Deed.Tries, Course.Calls.Tries, c, if_true, le_refl]
    · simp only [moveFee, cost, Knit.Deed.Tries, Course.Calls.Tries, c]
      exact le_plus n le_rfl zero_le_one ok.ledger.room.2.2.1
  · simp only [comp_apply, plain.2]
theorem twin_ask (z : J.More C) : Twin U w Q key g M v told s (.inr (.ask z)) u O L b N s₁ T n t := by
  rw [Twin, right_deed U w Q key g (fun _ e => by cases e), in_deed (fun _ e => by cases e)]
  simp only [deed]
  by_cases e : ∃ l e u, z = .pad l e u
  · obtain ⟨l, e, k, rfl⟩ := e
    by_cases c : Meets C e ∧ k = keysIn g e
    · have a : lawWith (inner U w Q key g) ((falsePorts u.1).extra (.inl (.pad l e k))) (N, s₁, ()) = .pure (latesOf (low g) (.inl (.known l)) e, N, s₁, ()) := by
        simp only [falsePorts]
        rw [lawWith_seq, inner_keys, PMF.pure_bind, if_pos c, lawWith_map]
        erw [false_late]; exact PMF.pure_map _ _
      have a' (R) : lawWith (onAsk U w Q key g M u.1.front v) ((ports (extras g) told u.1).extra (.inl (.pad l e k))) (R, T, n, t) =
          .pure (latesOf (low g) (.inl (.known l)) e, R, T, n + (0, 1, 0), t) := by
        simp only [ports]
        rw [if_pos (by exact c), lawWith_map]
        erw [ask_still (Blame.Peeping.peer_late (g := asSworn g) (z := .known l) trivial)]; exact PMF.pure_map _ _
      rw [tower_port_map _ _ _ _ _ a, tower_port_map _ _ _ _ _ (a' _), PMF.pure_map, PMF.pure_map]
      exact .pure ⟨rfl, still calm eq _ le_rfl⟩
    · have a : lawWith (inner U w Q key g) ((falsePorts u.1).extra (.inl (.pad l e k))) (N, s₁, ()) =
          .pure (more g (.pad l e k), ⟨.pad l e k, more g (.pad l e k)⟩ :: N, s₁, ()) := by
        simp only [falsePorts]
        rw [lawWith_seq, inner_keys, PMF.pure_bind, if_neg c]
        exact inner_more ..
      have a' (y) : lawWith (onAsk U w Q key g M u.1.front v) ((ports (extras g) told u.1).extra (.inl (.pad l e k))) y = .pure (more g (.pad l e k), y) := by
        simp only [ports]
        rw [if_neg (by exact c)]; rfl
      rw [tower_port_map _ _ _ _ _ a, tower_port_map _ _ _ _ _ (a' _), PMF.pure_map, PMF.pure_map]
      exact .pure ⟨rfl, still calm eq _⟩
  · have e' : ∀ l e u, z ≠ .pad l e u := fun l w u c => e ⟨l, w, u, c⟩
    rw [tower_port_map _ _ _ _ _ (false_more U w Q key g N s₁ u.1 e'), tower_port_map _ _ _ _ _ (port_more e' _), PMF.pure_map, PMF.pure_map]
    exact .pure ⟨rfl, still calm eq _⟩
theorem twin_small {x : J.Deed C} (hx : x = .pairs ∨ x = .keys ∨ (∃ j, x = .secret j) ∨ ∃ a k, x = .fix a k) :
    Twin U w Q key g M v told s (.inr x) u O L b N s₁ T n t := by
  rcases hx with rfl | rfl | ⟨j, rfl⟩ | ⟨a, k, rfl⟩ <;> rw [Twin, right_deed U w Q key g (fun _ e => by cases e), in_deed (fun _ e => by cases e)] <;> simp only [deed]
  · erw [tower_port_map _ _ _ _ _ (inner_keys U w Q key g N s₁), tower_port_map (v := keysIn g) (t' := ((s₁.1.1.2.1, s₁.1.2), T, n, t)) _ _ _ _ _ rfl, PMF.pure_map, PMF.pure_map]
    exact .pure ⟨rfl, still calm eq _⟩
  · rw [lawWith_map, lawWith_map, tower_keys, tower_keys]
    simp only [PMF.pure_map]
    exact .pure ⟨rfl, still calm eq _⟩
  · split_ifs with e
    · rw [lawWith_map, lawWith_map, tower_show, tower_show]
      simp only [PMF.pure_map]
      exact .pure ⟨rfl, still calm eq _⟩
    · simp only [lawWith_pure, PMF.pure_map]
      exact .pure ⟨rfl, still calm eq _⟩
  · simp only [lawWith_pure, PMF.pure_map]
    exact .pure ⟨trivial, still calm eq _⟩
end Calls
end Peeping

end RobustTables.Passes.Onward

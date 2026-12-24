import Common.OracleGames.Witness.Rule
import Common.Prog
import Common.Oracle
/-! # More controls for the rules

The rules for Search and Collide need the count of the adversary's calls of the oracle: a player that uses ask to choose
where it looks does better than its looks alone would allow. The premises on relays, sets and sizes each exclude a case. -/
noncomputable section
namespace Common
open Classical Function
open scoped ENNReal

/-- Two points with uniform bits, where the rare value is true. -/
def Search.pair : Game Unit (fun _ : Empty => Unit) fun _ : Bool => Bool :=
  ⟨.pure (), fun _ => .pure (), fun _ => unif Bool, fun _ _ => .ret {true}⟩
/-- It asks the first point, looks there if the value is rare, and else looks at the second point. -/
def Search.peeks : Player Unit (fun _ : Empty => Unit) fun _ : Bool => Bool := fun _ =>
  .ask (.ask false) fun y => .ask (.look (!y)) fun _ => .ret ()
/-- It asks three points with uniform bits and looks at two whose values are equal. -/
def Collide.picks : Player Unit fun _ : Option Bool => Bool := fun _ =>
  .ask (.ask none) fun a => .ask (.ask (some false)) fun b => .ask (.ask (some true)) fun c =>
    .ask (.look (if a = b ∨ a = c then none else some false)) fun _ => .ask (.look (some (a != b))) fun _ => .ret ()
/-- Each player breaks the bound that Counted gives for q = 0, and it makes 1 or 3 calls of ask. -/
def AskControls : Prop :=
  (Law.Calls (· matches .ask _) (Search.peeks ()) 1 ∧
    ¬ Search.Resists (· matches .ask _) (Search.peeks ()) 1 1 (1 / 2) (1 * (1 / 2))) ∧
  Law.Calls (· matches .ask _) (Collide.picks ()) 3 ∧
    ¬ Collide.Resists (· matches .ask _) (Collide.picks ()) 1 2 (1 / 2) (2 * (2 - 1) / 2 * (1 / 2))
/-- Relays that answer each call by look, in Search and in Collide. -/
def Search.looks : Relay (fun _ : Unit => Bool) (Call.Reply (fun _ : Empty => Unit) fun _ : Unit => Bool) :=
  ⟨Unit, Empty, fun _ => Unit, fun _ => .pure (), (), fun _ s => .ask (.inl (.look ())) fun r => .ret (r, s)⟩
def Collide.looks : Relay (fun _ : Unit => Bool) fun c : Probe Unit => (fun _ => Bool) c.point :=
  ⟨Unit, Empty, fun _ => Unit, fun _ => .pure (), (), fun _ s => .ask (.inl (.look ())) fun r => .ret (r, s)⟩
/-- A program that sends one message. -/
def oneMessage : Prog Unit (fun _ => Bool) Bool := .ask () .ret
/-- A relay that answers a call of an oracle by look does not fit. A relay that answers one message by one counted call
fits at n = 1 and not at n = 0. The premise on sets holds for probe at m = 1 and fails at m = 0. SmallRange's rule fails for
both at M = 2, and a type with one value does not meet that M. -/
def FitsControls : Prop :=
  (∀ (p : Prog Unit (fun _ => Bool) Unit) k n,
    ¬ Search.looks.Fits (fun _ => true) (fun c => !c matches .look _) (fun c => !c matches .other _) p k n ∧
    ¬ Collide.looks.Fits (fun _ => true) (· matches .ask _) (fun _ => true) p k n) ∧
  ((through _).Fits (fun _ => false) (fun _ => true) (fun _ => true) oneMessage 1 1 ∧
    ∀ k, ¬ (through _).Fits (fun _ => false) (fun _ => true) (fun _ => true) oneMessage k 0) ∧
  (Law.Calls (· matches .set _) ((through _).run Reprogram.probe) 1 ∧
    ¬ Law.Calls (· matches .set _) ((through _).run Reprogram.probe) 0) ∧
  ¬ SmallRange.Resists (· matches .ask _) SmallRange.both 1 0 2 0 0 ∧ ¬ 2 ≤ Fintype.card Unit

theorem Search.chance_peeks : (chance pair peeks).toReal = 3 / 4 := by
  have key (ν : (c : Empty ⊕ Bool) → PMF (Both (fun _ : Empty => Unit) (fun _ : Bool => Bool) c))
      (h : ∀ x, ν (.inr x) = unif Bool) :
      (lazy ν (.draw (.pure ()) fun _ => .ask (.inr false) fun y => .ask (.inr (!y)) fun y' => .ret y')
        (fun _ => none) true).toReal = 3 / 4 := by
    simp [lazy, tsum_fintype, h]
    rw [Bool.not_true, update_self]
    simp (disch := finiteness) only [PMF.pure_apply_self, mul_one, ENNReal.toReal_add, ENNReal.toReal_mul,
      ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    norm_num
  unfold chance
  refine (congrArg (fun p => (lazy _ p (fun _ => none) true).toReal) (?_ : _ = .draw (.pure ()) fun _ =>
    .ask (.inr false) fun y => .ask (.inr (!y)) fun y' => .ret y')).trans (key _ fun _ => rfl)
  refine congrArg (Prog.draw _) (funext fun _ => congrArg (Prog.ask _) (funext fun y =>
    congrArg (Prog.ask _) (funext fun y' => ?_)))
  cases y' <;> simp [pair, others, bind, Functor.map, Prog.bind, Prog.serve, List.anyM, pure]
theorem Collide.chance_picks :
    chance (.pure ()) (fun _ : Option Bool => unif Bool) (fun (_ : Unit) _ y => y) picks = 1 := by
  unfold chance
  refine (congrArg (fun p => (lazy (fun _ : Option Bool => unif Bool) p (fun _ => none) true).toReal)
    (?_ : _ = .draw (.pure ()) fun _ => .ask none fun a => .ask (some false) fun b => .ask (some true) fun c =>
      .ask (if a = b ∨ a = c then none else some false) fun y => .ask (some (a != b)) fun y' => .ret (y == y'))).trans ?_
  · refine congrArg (Prog.draw _) (funext fun _ => congrArg (Prog.ask none) (funext fun a =>
      congrArg (Prog.ask _) (funext fun b => congrArg (Prog.ask _) (funext fun c =>
        congrArg (Prog.ask _) (funext fun y => congrArg (Prog.ask _) (funext fun y' => congrArg Prog.ret ?_))))))
    cases a <;> cases b <;> cases c <;> cases y <;> cases y' <;> simp [Probe.point]
  · simp [lazy, tsum_fintype]
    simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    norm_num
theorem askControls : AskControls := by
  refine ⟨⟨by simp [Search.peeks, Law.Calls], fun h => ?_⟩, by simp [Collide.picks, Law.Calls], fun h => ?_⟩
  · have := h Unit Bool Empty (fun _ => Bool) (fun _ => Unit) Search.pair (fun _ => 2⁻¹) (fun _ => through _)
      (fun _ _ => ⟨trivial, (Search.one_value true).trans_le (by simp)⟩)
      (by simp [Search.pair, ENNReal.ofReal_inv_of_pos]) fun _ =>
        fits_through (by rintro (_ | _ | _) <;> simp) (by simp [Search.peeks, Law.Calls])
    simp only [run_through] at this
    have e := ENNReal.toReal_le_of_le_ofReal (by norm_num) (show Search.chance Search.pair Search.peeks ≤ _ from this)
    rw [Search.chance_peeks] at e
    norm_num at e
  · have := h Unit (Option Bool) Bool (fun _ => Bool) (.pure ()) (fun _ => unif Bool) (fun _ _ y => y) (fun _ => through _)
      (fun _ _ _ y' _ => by rw [Collide.one_bit, one_div, ENNReal.ofReal_inv_of_pos two_pos]; simp) fun _ =>
        fits_through (by rintro (_ | _) <;> simp) (by simp [Collide.picks, Law.Calls])
    simp only [run_through] at this
    have e := Collide.chance_picks ▸ (show Collide.chance _ _ _ Collide.picks ≤ _ from this)
    norm_num at e
theorem fitsControls : FitsControls := by
  refine ⟨fun p k n => ⟨fun h => ?_, fun h => ?_⟩, ⟨fits_through (fun _ _ => rfl) (by simp [oneMessage, Law.Calls]),
    fun k h => absurd h.2.1 (by decide)⟩, by simp [run_through, Reprogram.probe, Law.Calls], ruleControls.2.2.2.2.2, by simp⟩
  all_goals
    obtain ⟨f, pl, e⟩ := h.1 () () rfl
    cases f with
    | ret _ => cases e
    | draw _ _ => exact pl
    | ask x g =>
      obtain rfl := (Prog.ask.inj e).1
      exact absurd pl.1 (by decide)
end Common

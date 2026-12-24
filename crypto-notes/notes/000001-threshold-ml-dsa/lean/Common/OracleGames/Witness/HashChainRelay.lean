import Common.OracleGames.Witness.HashChain
import Common.OracleGames.Proof.Mean
import Common.Prog
import Common.Oracle
/-! # A witness and controls for the rule HashChain.Resists

The game is pair {0} {0} of Common.OracleGames.Witness.HashChain at the sizes small. The relay has no side oracle and no state. -/
noncomputable section
namespace Common.HashChain.Wit
open Classical Function Finset

/-- An adversary calls an oracle that k marks or one that k does not mark, or sends a message that names two points. -/
inductive Ask | marked (x : Option Val) | plain (x : Option Val) | send (x x' : Option Val)
/-- The marks o and k of Resists. -/
def o (x : Ask) : Bool := !(x matches .send ..)
def k (x : Ask) : Bool := x matches .marked _
/-- The relay passes a marked call on and looks at the two points of a message. It passes a plain call on if loud holds,
and else answers it with no call. -/
def relay (loud : Bool) : Relay (fun _ : Ask => Val) fun _ : Probe (Option Val) => Val :=
  ⟨Unit, Empty, fun _ => Unit, fun _ => .pure (), (), fun
    | .marked x, s => .ask (.inl (.ask x)) fun y => .ret (y, s)
    | .plain x, s => if loud then .ask (.inl (.ask x)) fun y => .ret (y, s) else .ret (0, s)
    | .send x x', s => .ask (.inl (.look x)) fun _ => .ask (.inl (.look x')) fun y => .ret (y, s)⟩
/-- The first two conditions of Resists in the game pair, and the chance of the relay's player there. -/
def Looks (loud : Bool) (p : Prog Ask (fun _ => Val) Unit) (n m : ℕ) : Prop :=
  (relay loud).Fits o (· matches .ask _) (fun _ => true) p 1 n ∧
    (relay loud).Fits o (· matches .ask _) (fun c => ((pair {0} {0}).part () c.point).isSome) p 1 m
def relayed (loud : Bool) (p : Prog Ask (fun _ => Val) Unit) : ℝ :=
  chance (pair {0} {0}) fun _ => (fun _ => ()) <$> (relay loud).run p
/-- One marked call, whose answer names the second point of the message, and one plain call. -/
def once : Prog Ask (fun _ => Val) Unit :=
  .ask (.marked none) fun y => .ask (.plain none) fun _ => .ask (.send none (some y)) fun _ => .ret ()
/-- The quiet relay meets the three conditions of Resists on once, with two looks and one of them in a part, and not with
fewer. Resists holds for once at the value 5/8 of Counted, and the relay's chance makes it fail at 1/32. -/
def Relays : Prop := Law.Calls (fun x => o x && k x) once 1 ∧ ¬ Law.Calls (fun x => o x && k x) once 0 ∧
  Looks false once 2 1 ∧ ¬ Looks false once 1 1 ∧ ¬ Looks false once 2 0 ∧
  (∀ x s, o x → ¬ k x → Law.Calls (fun _ => true) ((relay false).answer x s) 0) ∧ 1 / 32 < relayed false once ∧
  Resists o k once small 2 1 (5 / 8) ∧ ¬ Resists o k once small 2 1 (1 / 32)
/-- The third condition of Resists is needed. A program with plain calls alone meets the rule at the value 1/4 of Counted.
The loud relay meets the first two conditions on it, and wins each time, since the program finds two equal heads. -/
def NeedsQuiet : Prop := ∃ p : Prog Ask (fun _ => Val) Unit, Law.Calls (fun x => o x && k x) p 0 ∧
  Resists o k p small 2 0 (1 / 4) ∧ Looks true p 2 0 ∧ 1 ≤ relayed true p

/-- The program that chance runs. -/
def whole (P : Unit → Prog (Probe (Option Val)) (fun _ => Val) Unit) : Prog (Option Val) (fun _ => Val) Bool :=
  ((P ()).serve answer ∅).bind fun r => .ret (decide ((pair {0} {0}).Wins () r.2))
theorem chance_ge {p : Prog (Option Val) (fun _ => Val) Bool} {P} (h : ∀ g, fixed g p true ≤ fixed g (whole P) true) :
    (lazy (fun _ => unif Val) p (fun _ => none) true).toReal ≤ chance (pair {0} {0}) P := by
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  change _ ≤ ((PMF.pure ()).bind fun _ => lazy _ (whole P) fun _ => none) true
  simpa [tsum_fintype] using averaged _ _ _ (fun _ => Val) (fun _ => unif Val) p (whole P) (fun b => if b then 1 else 0)
    (fun b => if b then 1 else 0) fun g => by simpa [tsum_fintype] using h g
theorem points (loud : Bool) {a : Probe (Option Val) → Bool} (ha : ∀ x, a (.ask x)) :
    Law.Pointwise o (Sum.elim a fun _ => true) 1 (relay loud).answer := by
  rintro (x | x | x) s h
  · exact ⟨.ask (.inl (.ask x)) .ret, ⟨ha x, one_pos, fun _ => trivial⟩, rfl⟩
  · cases loud
    exacts [⟨.ret 0, trivial, rfl⟩, ⟨.ask (.inl (.ask x)) .ret, ⟨ha x, one_pos, fun _ => trivial⟩, rfl⟩]
  · cases h
theorem fits_of {loud a c n} {p : Prog Ask (fun _ => Val) Unit} (h : (relay loud).Mine o c p () (fun _ => none) n)
    (ha : ∀ x, a (.ask x) := by exact fun _ => rfl) : (relay loud).Fits o a c p 1 n :=
  ⟨points loud ha, (Relay.mine_iff _).2 h⟩
theorem mine_of {loud a c n} {p : Prog Ask (fun _ => Val) Unit} (h : (relay loud).Fits o a c p 1 n) :
    (relay loud).Mine o c p () (fun _ => none) n := (Relay.mine_iff _).1 h.2
theorem value {p : Prog Ask (fun _ => Val) Unit} {q m : ℕ} {e : ℝ} (h : Law.Calls (fun x => o x && k x) p q)
    (he : (q + m) * (1 / 32) + ((1 : ℕ) + 1) * (q + (2 : ℕ)) ^ 2 * (1 / 32) = e) : Resists o k p small 2 m e :=
  he ▸ counted.2 _ _ _ o k p small q 2 m (1 / 32) h (by norm_num [small]) (by norm_num) fun _ _ => le_rfl
theorem relays : Relays := by
  have quiet : ∀ x s, o x → ¬ k x → Law.Calls (fun _ => true) ((relay false).answer x s) 0 := by
    rintro (x | x | x) s h h'
    exacts [absurd rfl h', trivial, nomatch h]
  have looks : Looks false once 2 1 := ⟨fits_of (by simp [once, relay, Relay.Mine, down, Law.Spends, o]),
    fits_of (by simp [once, relay, Relay.Mine, down, Law.Spends, o, pair, Probe.point])⟩
  have gt : 1 / 32 < relayed false once := by
    refine follow_gt.trans_le (le_trans (le_of_eq ?_) (chance_ge (p := whole follow) fun g => le_of_eq ?_))
    · exact congrArg (fun p : PMF Bool => (p true).toReal) (PMF.pure_bind () fun _ => lazy _ (whole follow) fun _ => none)
    · rw [Relay.run_eq]; rfl
  have one : Law.Calls (fun x => o x && k x) once 1 := by simp [once, Law.Calls, o, k]
  refine ⟨one, by simp [once, Law.Calls, o, k], looks,
    fun h => by simpa [once, relay, Relay.Mine, down, Law.Spends, o] using mine_of h.1,
    fun h => by simpa [once, relay, Relay.Mine, down, Law.Spends, o, pair, Probe.point] using mine_of h.2,
    quiet, gt, value one (by norm_num), fun h => gt.not_ge ?_⟩
  exact h _ _ _ _ (pair {0} {0}) (fun _ => relay false) witness.1 fun _ =>
    ⟨⟨points _ fun _ => rfl, looks.1.2⟩, ⟨points _ fun _ => rfl, looks.2.2⟩, quiet⟩
/-- Plain calls at the points some y for y in l, then f on the answers. -/
def scan (f : (Val → Val) → Prog Ask (fun _ => Val) Unit) : List Val → (Val → Val) → Prog Ask (fun _ => Val) Unit
  | [], t => f t
  | y :: l, t => .ask (.plain (some y)) fun v => scan f l (update t y v)
theorem twins (t : Val → Val) : ∃ a : Val × Val, a.1 ≠ a.2 ∧ (t a.1).1 = (t a.2).1 :=
  have ⟨a, b, h⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun y => (t y).1) (by simp)
  ⟨(a, b), h⟩
/-- The message that names two points whose answers have one head. -/
def name (t : Val → Val) : Prog Ask (fun _ => Val) Unit :=
  .ask (.send (some (twins t).choose.1) (some (twins t).choose.2)) fun _ => .ret ()
theorem needsQuiet : NeedsQuiet := by
  have none' (l t) : Law.Calls (fun x => o x && k x) (scan name l t) 0 := by
    induction l generalizing t with
    | nil => exact ⟨le_rfl, fun _ => trivial⟩
    | cons y l ih => exact ⟨le_rfl, fun _ => ih _⟩
  have mine {c n} (h : ∀ t, (relay true).Mine o c (name t) () (fun _ => none) n) (l t) :
      (relay true).Mine o c (scan name l t) () (fun _ => none) n := by
    induction l generalizing t with
    | nil => exact h t
    | cons y l ih => simpa [scan, relay, Relay.Mine, down, Law.Spends, o] using fun v => ih (update t y v)
  have wins (g : Option Val → Val) (l t) (h : ∀ y, y ∈ l ∨ t y = g (some y)) :
      fixed g (whole fun _ => (fun _ => ()) <$> (relay true).go (scan name l t) () fun _ => none) true = 1 := by
    induction l generalizing t with
    | nil =>
      obtain rfl : t = fun y => g (some y) := funext fun y => (h y).resolve_left List.not_mem_nil
      obtain ⟨ne, e⟩ := (twins fun y => g (some y)).choose_spec
      generalize ha : (twins fun y => g (some y)).choose = a at ne e
      have won : (pair {0} {0}).Wins () (Count.noted (.look (some a.2)) (g (some a.2))
          (Count.noted (.look (some a.1)) (g (some a.1)) ∅)) :=
        .inl ⟨(some a.1, g (some a.1)), by simp [Count.noted, Probe.point], (some a.2, g (some a.2)),
          by simp [Count.noted, Probe.point], by simpa using ne, e⟩
      subst ha
      exact (PMF.pure_apply ..).trans (if_pos (decide_eq_true won).symm)
    | cons y l ih =>
      refine ih (update t y (g (some y))) fun z => ?_
      by_cases e : z = y
      · exact .inr (e ▸ update_self ..)
      · exact (h z).imp (List.mem_of_ne_of_mem e) (update_of_ne e _ t).trans
  refine ⟨scan name univ.toList 0, none' .., value (none' ..) (by norm_num),
    ⟨fits_of (mine (by simp [name, relay, Relay.Mine, down, Law.Spends, o]) ..),
      fits_of (mine (by simp [name, relay, Relay.Mine, down, Law.Spends, o, pair, Probe.point]) ..)⟩, ?_⟩
  refine le_trans (le_of_eq ?_) (chance_ge (p := .ret true) fun g => ?_)
  · simp [lazy]
  · rw [Relay.run_eq]
    exact (PMF.coe_le_one _ _).trans (wins g _ _ fun y => .inl (mem_toList.2 (mem_univ y))).ge
theorem all_hold : Witness ∧ NeedsNames ∧ NeedsShares ∧ NeedsParts ∧ Relays ∧ NeedsQuiet :=
  ⟨witness, needsNames, needsShares, needsParts, relays, needsQuiet⟩
end Common.HashChain.Wit

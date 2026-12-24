import Aggregate.Witness.Strength
import Aggregate.Witness.Threshold
/-! Controls that pin the moves and the budgets of the games: answers of the hash, of the table, of a corruption and of a signer
reach the adversary, and each count counts them. -/
noncomputable section
namespace Aggregate.Witness
open Classical Common Common.Threshold Form Silent
set_option linter.unusedSimpArgs false

/-- A check that accepts the value of the hash at its one input, on a statement with no witness. -/
abbrev echo : ProofSystem Unit := ⟨Unit, Bool, Unit, Bool, fun _ _ => False, fun _ π => .ask () fun v => .ret (π = v), fun _ _ _ => ()⟩
@[inherit_doc echo] abbrev echoed := single (noDigest Bool) echo (fun _ => false) id
/-- It calls the hash and hands in the value. -/
def hears : echoed.Adversary 1 := fun _ _ _ => .ask (.inr ()) fun v => .ret ((), v)
/-- A form whose check accepts the table's bit. -/
abbrev tabled : Form (toy True) (bit (unif Bool)) :=
  ⟨Bool, Unit, Empty, Unit, plain fun x (w : Bool) => w = x, fun _ => False, fun _ _ _ => True, fun T _ _ => T (),
    fun _ => [((), [])], fun _ _ => (), fun _ _ => {()}, fun _ _ _ => (), fun _ _ _ => ()⟩
/-- It reads the table, asks for a signature on another message, and hands in the bit. -/
def looks : Lazy.Reader tabled 1 := fun _ _ =>
  .ask (.inl (.inr ())) fun x => .ask (.inl (.inl (.sign 0 [0]))) fun _ => .ret ((), x)
/-- A scheme whose secret key is `true`, and a form whose check accepts `true`. -/
abbrev keyed : Scheme := ⟨Unit, Bool, Unit, pure ((), true), fun _ _ => pure none, fun _ _ _ => pure True⟩
@[inherit_doc keyed] abbrev opened : Form keyed (noDigest Unit) :=
  ⟨Unit, Unit, Empty, Unit, plain fun _ (w : Bool) => w = true, fun _ => False, fun _ _ _ => True, fun _ _ _ => (),
    fun _ => [((), [])], fun _ _ => (), fun _ _ => {()}, fun _ _ _ => (), fun _ _ s => s⟩
/-- It corrupts key 1 and hands in the secret key. -/
def seizes : opened.Adversary 2 := fun _ _ _ => .ask (.inl (.corrupt 1)) fun k => .ret ((), k)
/-- One call of the hash wins where none wins with chance 1/2, and it sets the errors of extraction and soundness at one call to 1.
A read of the table and a corruption win. The budgets hold at the counts of these moves and at no lower count. -/
def Pins : Prop := (advantage hears.machine = 1 ∧ Hashes hears 1 ∧ ¬ Hashes hears 0 ∧
    advantage (Adversary.machine (F := echoed) (U := 1) fun _ _ _ => .ret ((), true)) = 1 / 2 ∧
    ∀ ε, echo.Extracts ε ∨ echo.Sound ε → 1 ≤ ε 1) ∧
  (advantage looks.whole.machine = 1 ∧ looks.Reads (fun _ => [()]) 1 1 ∧ ¬ looks.Reads (fun _ => [()]) 0 1 ∧
    ¬ looks.Reads (fun _ => [()]) 1 0 ∧ looks.Signs 1 ∧ ¬ looks.Signs 0) ∧ advantage seizes.machine = 1
theorem pins : Pins := by
  have cheat : ∀ bad : Unit → Unit → Prop, bad () () → echo.cheats bad (.ask () fun v => .ret ((), v)) = 1 := fun bad h => by
    simp [ProofSystem.cheats, chance_eq, ProofSystem.oracle, keeps, ind, h, ENNReal.tsum_mul_right]
  have one : (Prog.ask () fun v => .ret ((), v) : Prog echo.In (fun _ => echo.Out) _).Calls (fun _ => true) 1 := ⟨le_rfl, fun _ => trivial⟩
  refine ⟨⟨?_, fun _ _ _ => ⟨le_rfl, fun _ => trivial⟩, fun h => absurd (h (fun _ => ()) (fun _ => ()) ()).1 (by decide), ?_,
    fun ε h => h.elim (fun h => (cheat _ id).ge.trans (h 1 _ one)) fun h => (cheat _ fun _ => id).ge.trans (h 1 _ one)⟩,
    ⟨?_, fun _ _ => ⟨⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, fun _ _ => le_rfl⟩,
      fun h => absurd (h (fun _ => ()) ()).1.1 (by decide), fun h => Nat.not_succ_le_zero 0 ((h (fun _ => ()) ()).2 true none),
      fun _ _ => ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩,
      fun h => absurd ((h (fun _ => ()) ()).2 true).1 (by decide)⟩, ?_⟩
  all_goals
    simp only [advantage_eq, onTables, play, hears, looks, seizes, Lazy.Reader.whole, Prog.via, Lazy.fromTable, Adversary.machine,
      bind_eq, pure_eq, ret_bind, serve_ret, wp_ret, Run.Forges, ask_bind, serve_ask, host, inside_closed, keeps, map_eq, call_bind,
      ProofSystem.oracle, sample_bind, draw_bind, serve_draw, wp_draw, each, wp_bind]
    simp [ind, wp_const, ENNReal.tsum_mul_right]

/-! ## The threshold game -/
/-- A form that asserts one message under the one key, and whose proof is the one valid signature. -/
abbrev stamped : Form stamp (noDigest Bool) :=
  ⟨Unit, Bytes, Empty, Unit, plain fun _ (w : Bool) => w = true, fun _ => False, fun _ _ _ => True, fun _ _ _ => (),
    fun m => [((), m)], fun _ _ => (), fun _ _ => {()}, fun _ w _ => w, fun _ _ s => s⟩
namespace Stamped
variable (encode : (ℕ × Finset Unit) × Finset Unit × Bytes → Bytes) (whole : Bool)
/-- One party with the threshold 1, and its request on another message. -/
abbrev holding : Holding (types stamped 1) := ⟨(1, {()}), 1, {()}, ()⟩
@[inherit_doc holding] abbrev request : Request (types stamped 1) := ⟨holding, {()}, [0], ()⟩
@[inherit_doc holding] abbrev model : Model (scheme stamped 1 encode whole) := .adaptive fun c => c.T - 1
/-- The party's signature on another message reaches the forger, which wins with it on the empty message. -/
def Passed : Prop := (model encode whole).adv (.random fun _ : Empty => unif Unit) ∅ ((model encode whole).unanswered (if whole then 4 else 1))
  (fun _ => .ask (.step 0 0 (.inl (.sign request))) fun y => pure ⟨holding, [],
    (text (Γ := stamp) encode whole (1, {()}) {()} [], ((y.map (·.1)).join).getD false)⟩) = 1
theorem line {w : Log (scheme stamped 1 encode whole)} (hw : ∀ i run h c a, ¬ w.Started i run (.reshare h c a)) {b h}
    (hl : (model encode whole).Reach w b holding h) (hh : (model encode whole).Honest w holding ()) : h = holding := by
  induction hl with
  | first => rfl
  | next _ ha ih =>
    subst ih
    obtain ⟨aux, ha⟩ := ha
    cases b
    · obtain ⟨c, -, i, -, run, hs⟩ := ha
      exact (hw _ _ _ _ _ hs).elim
    · simp [Model.Enough, Log.Party, hw, hh] at ha

theorem step_eq (g : Config (scheme stamped 1 encode whole)) (run x y log f) (h1 : ¬ g.log.Corrupt 0)
    (h2 : x.isLeft → ∀ t, ¬ g.log.Started 0 run t)
    (h3 : respond (Q := Empty ⊕ Empty) (R := Two (fun _ => Unit) fun _ => Unit) encode whole ()
      (fun _ => .ret (some true)) x = .ret y) :
    wp (((model encode whole).answer (.step 0 run x) g).serve stamped.proof.oracle log) f =
      f ((some y, ⟨g.log.add (.step 0 run x y.1 y.2), g.state, ()⟩), log) := by
  have one : ∀ f : Unit → ENNReal, ∑' b, (pure () : PMF Unit) b * f b = f () := fun f => by
    rw [show (pure () : PMF Unit) = .pure () from rfl]; simp
  simp only [Model.answer]
  rw [if_pos ⟨h1, trivial, h2⟩]
  simp only [bind_eq, sample_bind, serve_draw, wp_draw, one]
  erw [h3]
  exact congrArg f (by congr 3; exact Subsingleton.elim _ _)

theorem start_eq {α : Type} (win : Goal (scheme stamped 1 encode whole) α) (A c)
    (h : ∀ p st log, wp (((A (p, fun _ => none)).serve (model encode whole).answer ⟨⟨p, []⟩, st, ()⟩).serve
      stamped.proof.oracle log) (fun r => wp ((win r.1.1 r.1.2).serve stamped.proof.oracle r.2) fun r => ind r.1) = c) :
    (model encode whole).adv (.random fun _ : Empty => unif Unit) ∅ win A = c.toReal := by
  rw [Model.adv, Silent.Proof.random_eq stamped.proof]
  simp only [Model.game, Model.play, bind_eq, pure_eq, serve_bind, inside_closed, wp_bind,
    wp_ret, sample_bind, serve_draw, wp_draw, serve_ret, Finset.toList_empty, List.map_nil, Finset.notMem_empty, if_false,
    h, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, wp_const]

theorem passed : Passed encode whole := by
  have sign : respond (F := stamped) (U := 1) (Q := Empty ⊕ Empty) (R := Two (fun _ => Unit) fun _ => Unit) encode whole ()
      (fun _ => .ret (some true)) (.inl (.sign request)) = .ret (some true, [.release ()]) := by
    simp [respond, Given]
  rw [Passed, start_eq encode whole _ _ 1 fun p st log => ?_]
  · simp
  simp only [serve_ask, serve_bind, wp_bind]
  rw [step_eq encode whole _ _ _ _ _ _ (by simp [Log.Corrupt]) (by simp [Log.Started]) sign]
  simp only [pure_eq, serve_ret, wp_ret, Model.unanswered, Model.forged, Model.valid, bind_eq, ret_bind]
  generalize hw : Log.add (S := scheme stamped 1 encode whole) ⟨p, []⟩ _ = w
  have still : ∀ i run h c a, ¬ w.Started i run (.reshare h c a) := by subst hw; simp [Log.Started, Log.add]
  have honest : (model encode whole).Honest w holding () := by subst hw; simp [Model.Honest, Log.Party, Log.Corrupt, Log.add]
  have only : ∀ r, w.Answered () r → r.msg = [0] := by
    rintro r ⟨_, i, -, run, ⟨o, n, hs⟩, -⟩
    subst hw
    cases List.mem_singleton.1 hs
    rfl
  have few : ∀ P : Unit → Prop, ¬ P () → ¬ (model encode whole).Enough w holding P := fun P h => by
    simp [Model.Enough, honest, Finset.filter_singleton, h]
  refine ind_true ⟨⟨by simp [signers, Meets], .inl rfl, fun h hh => ?_⟩, fun h hl => ?_⟩
  · cases line encode whole still hh honest
    simp only [Model.Fit, Finset.filter_singleton, honest, not_true, if_false]
    exact ⟨Nat.one_pos, le_rfl⟩
  · cases hl with
    | first =>
      cases whole
      · exact few _ fun ⟨r, a, h⟩ => nomatch (only r h).symm.trans a.2
      · exact fun ⟨r, a, h, _⟩ => few _ (fun h => nomatch (only r h).symm.trans a.2) h
    | next _ _ _ hp => subst hw; simp [Log.Party, Log.Started, Log.add] at hp
end Stamped
end Aggregate.Witness

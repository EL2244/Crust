import Glaze.Game.Quantum.Proof.Tosses.Plan
/-! # The games on tosses can be played, they differ if secrets are few, and the classical hosts change their state at `G` -/
noncomputable section
namespace Glaze.Game.Quantum.Witness.Tossed
open Common Common.Hop Classical Function Finset Tossing
open MoulinUnaided.EngineWire
open MoulinUnaided.EngineWire.Tosses (Plan Call Call.Ans Hash State)
open Common.Hop.Moment (rest chance_box rest_ask)
open scoped ENNReal
variable {P : Plan}
/-- The holder `j` commits, opens on the view that lists its commitment, and a reader is given the opening. The caller wins if the reader gets a value. -/
def honestRun (s : P.S) (j : P.Id) (view : P.Fp × P.W → P.κ) : Caller (Call.Ans P) := fun _ =>
  .ask (.commit s j) fun c => .ask (.reveal s j (view c)) fun r => .ask (.read s (view c) fun _ => r) fun o => .ret o.isSome
/-- The caller asks for a commitment, calls `G` at a guess of its secret, and wins if the fingerprints agree. -/
def guessing (s : P.S) (j : P.Id) : Caller (Call.Ans P) := fun _ =>
  .ask (.commit s j) fun c => .ask (.G (.commit s j default)) fun y => .ret (decide (y.1 = c.1))
/-- With one holder, who is late, an honest run ends with a value for certain in both games. -/
def Runs : Prop := ∀ (P : Plan) s j (view : P.Fp × P.W → P.κ), P.who s = {j} → P.late s = {j} → (∀ c, P.list s (view c) j = c) →
  (realGame P).chance (honestRun s j view) = 1 ∧ (idealGame P).chance (honestRun s j view) = 1
/-- A control. If there is one secret alone, a caller with one step and one classical call wins the real game for certain and the ideal one by chance. `Witness/TossesPlayed` shows that `Nearby` needs its plain term for secrets. -/
def Guessed : Prop := ∀ (P : Plan) [Subsingleton P.Rnd] s j, j ∈ P.late s → let B := guessing s j
  Law.Calls isG (B ()) 1 ∧ Sends isG B 1 ∧ (realGame P).chance B = 1 ∧ (idealGame P).chance B = 1 / Fintype.card P.Fp
/-- A control. The hosts of the classical statement change their state at a first call of `G`, so they are not of the form that `Steady` asks. -/
def Writes : Prop := ∀ (P : Plan) real x, ∀ r ∈ (Tosses.host real (.G x) (.init P)).support, r.2 ≠ .init P

section
variable {Z : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)}
/-- The program returns true on each path. -/
def Sure : Prog Z V Bool → Prop
  | .ret b => b = true
  | .draw _ k => ∀ b, Sure (k b)
  | .ask _ k => ∀ v, Sure (k v)
theorem one_of {β : Type} (p : PMF β) {f : β → PMF Bool} (h : ∀ b, f b true = 1) : p.bind f true = 1 := by
  simp only [PMF.bind_apply, h, mul_one, PMF.tsum_coe]
theorem Sure.one {p : Prog Z V Bool} (h : Sure p) (T : Tab V) : lazy ν p T true = 1 := by
  induction p generalizing T with
  | ret b => cases h; exact PMF.pure_apply_self _
  | draw q k ih => exact one_of _ fun b => ih b (h b) T
  | ask z k ih =>
    cases e : T z with
    | some v => rw [lazy_ask_some k e]; exact ih v (h v) T
    | none => rw [lazy_ask_none k e]; exact one_of _ fun v => ih v (h v) _
theorem sure_bind {β : Type} (p : Prog Z V β) {f : β → Prog Z V Bool} (h : ∀ b, Sure (f b)) : Sure (p >>= f) := by
  induction p with
  | ret a => exact h a
  | draw q k ih => exact ih
  | ask z k ih => exact ih
theorem sure_rest {Q σ : Type} {R : Q → Type} (h : (x : Q) → σ → Prog Z V (R x × σ)) {b : Bool} (e : b = true) (s : σ) :
    Sure (rest h (fun _ => True) (.ret b) s) := by simp [rest, Prog.serve, Sure, e]; rfl
theorem rest_ret {Q σ : Type} {R : Q → Type} (h : (x : Q) → σ → Prog Z V (R x × σ)) (b : Bool) (s : σ) :
    rest h (fun _ => True) (.ret b) s = .ret b := by simp [rest, Prog.serve]; rfl
variable {σ : Source P V} {s : P.S} {j : P.Id}
theorem real_commit : host σ true (.commit s j) (.init P) = vow σ s j (.init P) := by simp only [host, State.init, true_or, if_true]
theorem late_commit (h : j ∈ P.late s) : host σ false (.commit s j) (.init P) = .draw (Common.unif _) fun c =>
    .ret (c, { State.init P with vowed := update (State.init P).vowed (s, j) (some (c, none)) }) := by
  simp only [host, State.init, Bool.false_eq_true, h, not_true, or_self, if_false]; rfl
theorem open_again {b k c r} {z : State P} (h : z.vowed (s, j) = some (c, some r)) : host σ b (.reveal s j k) z = pure (r, z) := by simp only [host, h]
theorem open_late {k c} {z : State P} (h : z.vowed (s, j) = some (c, none)) :
    host σ false (.reveal s j k) z = .draw P.μ fun v => .draw P.ν fun u => Tossing.opening σ s j k c v u z := by simp only [host, h]; rfl
end
theorem runs : Runs := by
  intro P s j view w l e
  have late : j ∈ P.late s := l ▸ mem_singleton_self j
  constructor
  · rw [realGame, chance_box, honestRun, rest_ask, real_commit]
    refine (congrArg ENNReal.toReal (one_of _ fun x => one_of _ fun r => ?_)).trans ENNReal.toReal_one
    refine (congrArg (· true) (lazy_ask_none (z := Hash.commit s j r) (T := fun _ => none) _ rfl)).trans (one_of _ fun y => ?_)
    dsimp only [Prog.bind, Prog.pure_eq]
    rw [rest_ask, open_again (update_self ..), pure_bind, rest_ask]
    simp only [host, w, sort_singleton, Tossing.total, e]
    refine (congrArg (· true) (lazy_ask_some (z := Hash.commit s j r) (v := y) _ (update_self ..))).trans (Sure.one ?_ _)
    dsimp only [Prog.bind]
    rw [if_pos rfl]
    show Sure ((_ <$> (some <$> expand _ _ _ _)) >>= _)
    rw [bind_map_left, bind_map_left]
    exact sure_bind _ fun _ => sure_rest _ rfl _
  · rw [idealGame, chance_box, honestRun, rest_ask, late_commit late]
    refine (congrArg ENNReal.toReal (Sure.one (fun c => ?_) _)).trans ENNReal.toReal_one
    dsimp only [Prog.bind]
    rw [rest_ask, open_late (update_self ..)]
    intro v u r pad
    show Sure ((if _ then _ else _) >>= _)
    rw [if_pos (by simp [Settles, Tossing.shown, l, e])]
    simp only [w, sort_singleton, pieces, piece, Tossing.shown, update_self, Option.bind_some, Option.elim_some, map_pure, pure_bind, rest_ask, host, Tossing.total, answer, e,
      if_true]
    exact sure_rest _ rfl _
theorem guessed : Guessed := by
  intro P _ s j late B
  refine ⟨⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, ?_, ?_⟩
  · simp only [B]
    rw [realGame, chance_box, guessing, rest_ask, real_commit]
    refine (congrArg ENNReal.toReal (one_of _ fun x => one_of _ fun r => ?_)).trans ENNReal.toReal_one
    cases Subsingleton.elim r default
    refine (congrArg (· true) (lazy_ask_none (z := Hash.commit s j default) (T := fun _ => none) _ rfl)).trans (one_of _ fun y => ?_)
    refine (congrArg (· true) (lazy_ask_some (z := Hash.commit s j default) (v := y) _ (update_self ..))).trans (Sure.one ?_ _)
    exact sure_rest (host (direct P) true) (decide_eq_true rfl) _
  · simp only [B]
    rw [idealGame, chance_box, guessing, rest_ask, late_commit late]
    have inner (c : P.Fp × P.W) : lazy (Point.law P) (.ask (Point.print (s, j) default) fun f => .ask (Point.pad (s, j) f) fun _ =>
        .ret (decide (f = c.1))) (fun _ => none) true = (Fintype.card P.Fp : ℝ≥0∞)⁻¹ := by
      rw [lazy_ask_none _ rfl, PMF.bind_apply, tsum_eq_single c.1 fun f hf => ?_]
      · rw [(Sure.one (by intro _; simp [Sure]) _), mul_one]; exact unif_apply _
      · rw [lazy_ask_none _ (update_of_ne (by simp) ..)]; simp [lazy_ret, hf]
    have code (c : P.Fp × P.W) (z : State P) (hz : z.com (s, j, default) = none) : rest (host (points P) false) (fun _ => True)
        (.ask (.G (.commit s j default)) fun y => .ret (decide (y.1 = c.1))) z =
        .ask (Point.print (s, j) default) fun f => .ask (Point.pad (s, j) f) fun _ => .ret (decide (f = c.1)) := by
      rw [rest_ask]
      simp only [host, answer, hz, rest_ret]
      rfl
    have all : lazy (Point.law P) (.draw (Common.unif (P.Fp × P.W)) fun c => rest (host (points P) false) (fun _ => True)
        (.ask (.G (.commit s j default)) fun y => .ret (decide (y.1 = c.1)))
        { State.init P with vowed := update (State.init P).vowed (s, j) (some (c, none)) }) (fun _ => none) true = (Fintype.card P.Fp : ℝ≥0∞)⁻¹ := by
      rw [lazy_draw, PMF.bind_apply]
      simp only [code _ { State.init P with vowed := _ } rfl, inner, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    refine (congrArg ENNReal.toReal all).trans ?_
    simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]
theorem writes : Writes := by
  rintro P real (⟨s, j, r⟩ | ⟨s, m⟩ | m) y hy e <;> obtain ⟨⟨a, T⟩, h, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy <;>
    obtain ⟨b, -, h⟩ := (PMF.mem_support_map_iff ..).1 h <;> cases h
  · simpa [State.init] using congrFun (congrArg State.com e) (s, j, r)
  · simpa [State.init] using congrFun (congrArg State.toss e) (s, m)
  · simpa [State.init] using congrFun (congrArg State.crs e) m
end Glaze.Game.Quantum.Witness.Tossed

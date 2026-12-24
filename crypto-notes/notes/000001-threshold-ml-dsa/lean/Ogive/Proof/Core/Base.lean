import Ogive.Proof.Plan.CoreParts
/-! # A game on the table as one recursion on the caller -/
noncomputable section
namespace Ogive.Core
open Classical Function Common Common.Hop
open scoped ENNReal
variable {ρ : Row} {M : Model ρ} {σ τ : Type}

abbrev ro : Bytes → PMF Out := fun _ => unif Out
section
variable (Even : Table → Prop) (guard : Bool) (dealt : σ → Bool) (host : Start → (c : Call M) → σ → P (c.Reply × σ))
  (last : Start → Bytes × Sig → σ → P Bool) (w : Start)
/-- The run of a caller from a state. It stops with false at a call that is not fair. -/
def run : Prog (Call M) Call.Reply (Bytes × Sig) → σ → P Bool
  | .ret o, s => last w o s
  | .draw q k, s => .draw q fun b => run (k b) s
  | .ask c k, s => if guard → Fair Even w (dealt s) c then host w c s >>= fun y => run (k y.1) y.2 else pure false
/-- The host and the last step of onTable. -/
def tableHost (c : Call M) (s : Start × Option σ) : P (c.Reply × Start × Option σ) :=
  (s.2.filter fun t => guard → Fair Even s.1 (dealt t) c).elim (pure (c.stuck, s.1, none)) fun t => (fun y => (y.1, s.1, some y.2)) <$> host s.1 c t
def tableLast (o : Bytes × Sig) (s : Start × Option σ) : P Bool := s.2.elim (pure false) (last s.1 o)
theorem lost_zero (p : Prog (Call M) Call.Reply (Bytes × Sig)) (T : Tab fun _ : Bytes => Out) :
    lazy ro (p.serve (tableHost Even guard dealt host) (w, none) >>= fun r => tableLast last r.1 r.2) T true = 0 := by
  induction p with
  | ret a => show (PMF.pure false) true = 0; simp
  | draw q k ih => exact (bind_true _ _).trans (by simp only [avg]; exact ENNReal.tsum_eq_zero.2 fun b => mul_eq_zero_of_right _ (ih b))
  | ask c k ih => exact ih c.stuck
theorem serve_run (p : Prog (Call M) Call.Reply (Bytes × Sig)) (s : σ) (T : Tab fun _ : Bytes => Out) :
    lazy ro (p.serve (tableHost Even guard dealt host) (w, some s) >>= fun r => tableLast last r.1 r.2) T true =
      lazy ro (run Even guard dealt host last w p s) T true := by
  induction p generalizing s T with
  | ret a => rfl
  | draw q k ih => exact (bind_true _ _).trans ((congrArg _ (funext fun b => ih b s T)).trans (bind_true _ _).symm)
  | ask c k ih =>
    refine (congrArg (fun t => lazy ro t T true) (Law.bind_assoc (tableHost Even guard dealt host c (w, some s)) _ _)).trans ?_
    by_cases h : guard → Fair Even w (dealt s) c
    · have e : tableHost Even guard dealt host c (w, some s) = (fun y => (y.1, w, some y.2)) <$> host w c s := by
        simp only [tableHost, Option.filter, decide_eq_true h, if_true, Option.elim]
      rw [e, run, if_pos h]
      refine (congrArg (fun t => lazy ro t T true) (bind_map_left ..)).trans ?_
      rw [lazy_bind, lazy_bind, bind_true, bind_true]
      exact congrArg _ (funext fun y => ih y.1.1 y.1.2 y.2)
    · have e : tableHost Even guard dealt host c (w, some s) = pure (c.stuck, w, none) := by
        simp only [tableHost, Option.filter, decide_eq_false h, Option.elim]; rfl
      rw [e, run, if_neg h]
      exact (lost_zero Even guard dealt host last w (k c.stuck) T).trans (by show 0 = (PMF.pure false) true; simp)
end
variable (Even : Table → Prop) (χ : PMF Pair) (guard : Bool) (first : σ) (dealt : σ → Bool)
  (host : Start → (c : Call M) → σ → P (c.Reply × σ)) (last : Start → Bytes × Sig → σ → P Bool) (B : Caller M)
/-- The whole game as one program on the hash. -/
def whole : P Bool := sample (start χ) >>= fun w => run Even guard dealt host last w (B w.a) first
theorem onTable_whole : (onTable Even χ guard first dealt host last).chance B =
    (lazy ro (whole Even χ guard first dealt host last B) (fun _ => none) true).toReal := by
  rw [onTable, chance_on]
  refine congrArg _ ((bind_true _ _).trans (Eq.trans ?_ (bind_true _ _).symm))
  exact congrArg _ (funext fun w => serve_run Even guard dealt host last w (B w.a) first _)
theorem onTable_mean : ENNReal.ofReal ((onTable Even χ guard first dealt host last).chance B) =
    avg (start χ) fun w => lazy ro (run Even guard dealt host last w (B w.a) first) (fun _ => none) true := by
  rw [onTable_whole, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]; exact bind_true _ _
/-- A bound at each fixed function holds for the games. -/
theorem onTable_le_fixed {Even' : Table → Prop} {χ' : PMF Pair} {guard' : Bool} {first' : τ} {dealt' : τ → Bool}
    {host' : Start → (c : Call M) → τ → P (c.Reply × τ)} {last' : Start → Bytes × Sig → τ → P Bool} {c d : ℝ} (c0 : 0 ≤ c) (d0 : 0 ≤ d)
    (h : ∀ G : Bytes → Out, (avg (start χ) fun w => fixed G (run Even guard dealt host last w (B w.a) first) true) ≤
      .ofReal c * (avg (start χ') fun w => fixed G (run Even' guard' dealt' host' last' w (B w.a) first') true) + .ofReal d) :
    (onTable Even χ guard first dealt host last).chance B ≤ c * (onTable Even' χ' guard' first' dealt' host' last').chance B + d := by
  have := lazy_le ro (whole Even χ guard first dealt host last B) (whole Even' χ' guard' first' dealt' host' last' B) (pure false)
    (.ofReal c) (.ofReal d) fun G => by
      have z : fixed G (pure false : P Bool) true = 0 := by show (PMF.pure false) true = 0; simp
      rw [z, add_zero]
      exact (bind_true _ _).trans_le ((h G).trans_eq (congrArg (fun t => _ * t + _) (bind_true _ _).symm))
  have z : lazy ro (pure false : P Bool) (fun _ => none) true = 0 := by show (PMF.pure false) true = 0; simp
  rw [z, add_zero] at this
  rw [onTable_whole, onTable_whole]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (this.trans_eq ?_)
  rw [ENNReal.ofReal_add (by positivity) d0, ENNReal.ofReal_mul c0, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
end Ogive.Core

import GyreHelped.Engine.Proof.Luck.Armed
import Common.Tools.Law
/-! # The bound on luck, in parts

`Lucky` says that an honest helper read a coin in the bad set of its batch, at a view whose lists are true. Such a coin is armed
(`Armed`): every honest helper made the echo before its opening, and its input is fixed from there. So the coin's value was
drawn either after the coin was armed, when its bad set was already fixed, or before, by a call of the adversary at an input
that the honest helpers' points had not yet fixed.

* **Mass** (`SignMass`, `KeyMass`): the armed coins of one batch are the coins along one path of its plan, so their bad sets hold
  at most `2^24 + 256` values in all for a signing batch, and `2 (2^24 + 256) + N ℓ d` for a key generation (two batches and the
  test of form).
* **Early calls** (`EarlyBound`): the chance that some call of the adversary at a coin's input comes before the coin is armed,
  while the coin is armed at the end, is at most `Q_c/q^16`, since the opening of the coin leaves at least sixteen values of
  `ℤ/q` in its input that nothing before the echo shows.

The run of the game is read here through its host on the engine's state and the table of private oracles (`host`), and with a
record of the adversary's calls at coin inputs that were not armed (`hostG`). -/
noncomputable section
namespace GyreHelped.Engine.Luck
open Classical Finset Function Common Polynomial
open scoped ENNReal

variable {p : Setup} {L : Layer.LockField}

section Batches
variable (expandA : Rho → Mat) (sl : Key.Slots L) (ω : Table p L) (s : State p L)

/-- A signing batch as the bound reads it: its honest members' plans, and the echoes that every honest helper made. -/
def signBatch (rid : Rid p) : Batch p p.κ :=
  ⟨fun b => (s.member rid b).map fun y V => (y.signAt expandA ω V).map id fun _ => (),
    fun W => ∀ b, b ∉ p.Ch → (b, Said.echo rid W) ∈ s.said⟩
/-- A run's key generation as the bound reads it. -/
def keyBatch (r : Run p) : Batch p 1 :=
  ⟨fun b => (s.keyProc (.inl b) r).map fun y V => (y.keyAt expandA sl ω V).map id fun _ => (),
    fun W => ∀ b, b ∉ p.Ch → (b, Said.keyEcho r W) ∈ s.said⟩

/-- The bad coins of a signing batch at the view `V` for a coin of the tag `t`, for a member with the key `pk`: as in `Lucky`. -/
def signBad (rid : Rid p) (pk : Rho × Vec 6 Fq) (V : List (Input p.κ)) (t : Tag) : Finset (Ext Fq) :=
  let τ := fun b => signTapes ω s rid b
  let τφ := laneTape (κ := p.κ) fun b => (τ b).1
  let τφ' := laneTape (κ := p.κ) fun b => (τ b).2
  let n := rid.task.val
  soundBad p.toGeometry (n * Circuit.size p.κ) (n * Circuit.shows p.κ) τφ τφ'
      (Circuit.groups LinearMap.id n (expandA pk.1) τφ) V ∪
    if t = .degree then degreeBad p.D₀ (n * Circuit.size p.κ) (fun b => (τ b).1)
      (sentAfter (fun b V' => ((s.member rid b).map fun y => (y.signAt expandA ω V').map id fun _ => ()).getD .stop) V)
    else ∅

/-- The coin inputs armed in the state, with their bad values: at a signing batch's input, those of every armed view with these
inputs and of every honest member's key; at a key generation's, `keyBad` at every armed view with these inputs. -/
def BadAt : CoinIn p → Set (Ext Fq)
  | (.inl (rid, H), t) => {r | ∃ V a y, (signBatch expandA ω s rid).Armed V t ∧ Input.hashed V = H ∧ a ∉ p.Ch ∧
      s.member rid a = some y ∧ r ∈ signBad expandA ω s rid y.pk V t}
  | (.inr (r, H), t) => {c | ∃ V, (keyBatch expandA sl ω s r).Armed V t ∧ Input.hashed V = H ∧ c ∈ keyBad expandA sl ω s r V t}
/-- The coin input is armed in the state. -/
def ArmedIn : CoinIn p → Prop
  | (.inl (rid, H), t) => ∃ V, (signBatch expandA ω s rid).Armed V t ∧ Input.hashed V = H
  | (.inr (r, H), t) => ∃ V, (keyBatch expandA sl ω s r).Armed V t ∧ Input.hashed V = H
end Batches

/-! ## Mass -/

/-- **Mass of a signing batch.** In a reached state, the bad values of the armed coin inputs of one signing batch number at most
`2^24 + 256` in all. -/
def SignMass : Prop := Check.Sound → Check.Combination → ∀ (p : Setup) (L : Layer.LockField) (sl : Key.Slots L)
    (H : Bytes → Out) (expandA : Rho → Mat) (ω : Table p L) (s : State p L) (rid : Rid p), p.Ok → Reached H expandA sl ω s →
  ∑' x : {x : List (Input p.κ) × Tag // ArmedIn expandA sl ω s (.inl (rid, x.1), x.2)},
    ((BadAt expandA sl ω s (.inl (rid, x.1.1), x.1.2)).ncard : ℝ≥0∞) ≤ 2 ^ 24 + 256
/-- **Mass of a key generation.** The same for one run's key generation: at most `2 (2^24 + 256) + N ℓ d`. -/
def KeyMass : Prop := Check.Sound → Check.Combination → Key.FormSound → ∀ (p : Setup) (L : Layer.LockField)
    (sl : Key.Slots L) (H : Bytes → Out) (expandA : Rho → Mat) (ω : Table p L) (s : State p L) (r : Run p), p.Ok →
    Reached H expandA sl ω s →
  ∑' x : {x : List (Input 1) × Tag // ArmedIn expandA sl ω s (.inr (r, x.1), x.2)},
    ((BadAt expandA sl ω s (.inr (r, x.1.1), x.1.2)).ncard : ℝ≥0∞) ≤ 2 * (2 ^ 24 + 256) + p.N * L.ℓ * sl.d

/-! ## The run through its host -/

section Host
variable (H : Bytes → Out) (expandA : Rho → Mat) (sl : Key.Slots L)
/-- The table of the private oracles. -/
abbrev Tab (p : Setup) (L : Layer.LockField) := (z : Oracle p L) → Option z.Reply
/-- The private oracles, drawn at first use into the table. -/
def tabHost : (c : Empty ⊕ Oracle p L) → Tab p L → PMF (Two (fun _ : Empty => Unit) Oracle.Reply c × Tab p L)
  | .inl e, _ => e.elim
  | .inr z, T => match T z with
    | some v => .pure (v, T)
    | none => (Oracle.law z).map fun v => (v, update T z (some v))
/-- The game's host on the engine's state and the table. -/
def host (ω : Table p L) (mv : Move p L) (st : State p L × Tab p L) : PMF (mv.Reply × (State p L × Tab p L)) :=
  (lawWith tabHost (answer (Q := Empty) (R := fun _ => Unit) H expandA sl ω mv st.1) st.2).map
    fun r => (r.1.1, r.1.2, r.2)
/-- The same host, which also records each call of the adversary at a coin input that is not armed. -/
def hostG (ω : Table p L) (mv : Move p L) (st : State p L × Tab p L × Set (CoinIn p)) :
    PMF (mv.Reply × (State p L × Tab p L × Set (CoinIn p))) :=
  (host H expandA sl ω mv (st.1, st.2.1)).map fun r => (r.1, r.2.1, r.2.2, match mv with
    | .coin x => if ArmedIn expandA sl ω st.1 x then st.2.2 else insert x st.2.2
    | _ => st.2.2)

/-- **Early calls.** The chance that the adversary called the hash at a coin input before it was armed, while it is armed at the
end, is at most `Q_c/q^16`. -/
def EarlyBound : Prop := ∀ (p : Setup) (L : Layer.LockField) (sl : Key.Slots L) (H : Bytes → Out) (expandA : Rho → Mat)
    (𝒜 : Adversary p L) (Qc QG Qb Rk : ℕ), p.Ok → Bounded 𝒜 Qc QG Qb Rk →
  mean (unif (Table p L)) (fun ω => mean (lawWith (hostG H expandA sl ω) 𝒜 (State.empty, fun _ => none, ∅))
    fun r => ind (∃ x ∈ r.2.2.2, ArmedIn expandA sl ω r.2.1 x)) ≤ Qc / (q : ℝ≥0∞) ^ 16
end Host
end GyreHelped.Engine.Luck

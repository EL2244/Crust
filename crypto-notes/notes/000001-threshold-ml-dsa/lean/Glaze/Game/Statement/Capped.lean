import Glaze.Game.Statement.Closed

/-! # Glaze: a cap on the number of heavy draws

The key-only forger draws `tilted` at each toss, and this draw is heavy with the chance `1 - 1/Z`. So a run can make up to `Qa` heavy draws, while their number
has the mean `(Z - 1) Qa` or less. Here the forger keeps a count. It makes a heavy draw only while the count is under `K`, and a plain draw after that.

The forger is written in three steps. `asking` is the forger of the core with a *request* in the place of each draw from `tilted` (`Opens`). `capped` tosses
the coin of `tilted`, makes the plain draws and passes at most `K` requests on. `drawn` answers these by the sampler of the setting. So the heavy draws of a run
are the requests of `counted`, and `AtMost` counts them. That no other part of the reductions reads the sampler is read off the definitions and is no claim, so the count has
its content through the text of `counted`. The claims hold for each setting and each sampler. Time is not counted here.

`K` is free, and at `2⁷²` attempts the bound in print passes 1 at `K = 0`, while 3.001 times the price is above `2⁻¹⁸³` at the `K = 32` of proofs/glaze.md and above the floor
`2⁻¹⁹²` at 33, so that 34 is the first cap under the floor. `AtMost` bounds no entry of a request, and `Met` is on the game on attempts and not on Glaze's solver.
The bounds are those for `OnEngine.solver`. `OnForger` serves other solvers on the same forger, as in `Statement/Parted`. No bound with the cap is stated for them, for key
generation or for quantum adversaries. -/
noncomputable section
namespace Glaze.Game.Capped
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest OnEngine Classical
open Finset hiding image
open scoped Nat

/-! ## Requests and the cap -/
section
variable {Q W V α : Type} {R : Q → Type}
/-- A program that makes calls `Q`, and requests `W` for a draw of a value in `V`. -/
abbrev Asks (R : Q → Type) (W V : Type) := Prog (Q ⊕ W) (Two R fun _ => V)
/-- A program with no request. -/
def lift (p : Prog Q R α) : Asks R W V α := p.via fun x => call (R := Two R fun _ => V) (.inl x)
def request (w : W) : Asks R W V V := call (R := Two R fun _ => V) (.inr w)
/-- Each request is answered by a draw from `d`. -/
def drawn (d : W → PMF V) (p : Asks R W V α) : Prog Q R α := p.via fun | .inl x => call x | .inr w => sample (d w)
/-- The coin of `tilted`, true with the chance `1/Z`. -/
def coin (Z : ℝ) : PMF Bool := PMF.bernoulli (min (1 / Z).toNNReal 1) (min_le_right ..)
/-- The state counts the requests that were passed on. A request gets a plain draw if the coin is true or the count has reached `K`. -/
def capping (Z : ℝ) (plain : W → PMF V) (K : ℕ) : (x : Q ⊕ W) → ℕ → Asks R W V (Two R (fun _ => V) x × ℕ)
  | .inl x, c => (·, c) <$> lift (call x)
  | .inr w, c => do if (← sample (coin Z)) ∨ K ≤ c then (·, c) <$> sample (plain w) else (·, c + 1) <$> request w
def capped (Z : ℝ) (plain : W → PMF V) (K : ℕ) (p : Asks R W V α) : Asks R W V α := Prod.fst <$> p.serve (capping Z plain K) 0
/-- The runs of two programs lie within the statistical distance `δ` under every host, with its last state. -/
def Within (δ : ℝ) (p p' : Prog Q R α) : Prop :=
  ∀ (σ : Type) (h : (x : Q) → σ → PMF (R x × σ)) s, statDist (lawWith h p s) (lawWith h p' s) ≤ δ
end

/-! ## The forger of the core, with requests -/
section
variable {T : JointTest.Test}
/-- Calls of the hash, and requests for toss and `v` that name team, entries and challenge. -/
abbrev Asking (T : JointTest.Test) := Asks (fun _ : Bytes => Out) (T.Team × T.Entries × Chal) (T.Toss × ℤ)
def onBall {α : Type} (p : JointTest.Test.OnBall α) : Asking T α := lift (p.via fun ct => call (List.ofFn ct))
/-- `Test.fake`, with a request in the one place where it draws from `tilted`. Only the toss is written anew. -/
def fake (o : T.Open) (L : ℕ) (k : Public) : (x : T.Act) → T.Plan → Asking T ((x.Reply × Writes) × T.Plan)
  | .toss e, z => if z.shown ≠ none then do
        let ω ← sample (T.toss z.team); pure ((some ω, []), { z with tossed := some (e, ω) })
      else do
        let (p, y) ← onBall (T.picking k)
        let (ω, v) ← p.elim (sample do pure (← T.toss z.team, (← T.total z.team).1)) fun p => request (z.team, e, p.2)
        pure ((some ω, []), { z with tossed := some (e, ω), ahead := some ⟨p, y, v⟩ })
  | x, z => onBall (T.fake o L k x z)
/-- `simHost` of the simulator, on `fake`. -/
def host (o : T.Open) (N : JointTest.Test.Counts) (k : Public) : (x : Bytes ⊕ T.Call) → (T.bare o N).Sim × List Bytes × Table →
    Asking T (Two (fun _ => Out) T.Reply x × (T.bare o N).Sim × List Bytes × Table)
  | .inr (.inr (a, x)), s => do
      let r ← T.route (F := (· × Writes)) N (·.toSeen) (fun A => { team := A }) (fun x => (x.refuse, [])) (fake o N.L k) a x s.1
      pure (r.1.1, r.2, ← lift (record k.pk r.1.2 s.2))
  | x, s => lift (simHost (T.bare o N) k x s)
def asking (N : JointTest.Test.Counts) (A : T.Player (Bytes × Sig)) (o : T.Open) (k : Public) : Asking T (Bytes × Sig) :=
  Prod.fst <$> (A o).serve (host o N k) ((fun _ => none, 0), [], fun _ => none)
end

/-! ## Glaze's forger and solver -/
section
variable {Γ : Setting} (K : ℕ) (n : Numbers) (C : Finset (Party Γ.ρ)) (U : PieceSet Γ.ρ) (j : Party Γ.ρ)
/-- The forger with the cap. Its requests are the heavy draws. -/
def counted (A : Adversary (scheme Γ) (Forgery (types Γ))) (o : Deal Γ.ρ) (k : Public) : Asking (Γ.test U n.Z) (Bytes × Sig) :=
  capped n.Z (fun w => plain Γ.ρ Γ.R #(w.1.1.1 \ U.1)) K
    (asking n.counts (simulate U n.Z j n.Qa n.Qs (fill (model Γ n.Qa n.Qs) C A)) o k)
/-- The same, with the sampler of the setting. -/
def forger (A : Adversary (scheme Γ) (Forgery (types Γ))) (o : Deal Γ.ρ) (k : Public) : P (Bytes × Sig) :=
  drawn (fun w => Γ.heavy (w.1.1.1 ∩ U.1) w.2.1 w.2.2 #(w.1.1.1 \ U.1)) (counted K n C U j A o k)
end
/-- `OnEngine.solver`, on the forger with the cap. -/
def solver {Γ : Setting} (K : ℕ) (C : Finset (Party Γ.ρ)) (n : Numbers) (Qr : ℕ) (U : PieceSet Γ.ρ) (j) (A : Adversary (scheme₃ Γ) (Forgery (types Γ))) :=
  forger K n.extracted.realized C U j (realize C n.Qa n.Qs Qr (extracting C n.Qa n.Qs Qr A))
/-- The price of the cap, a bound on the chance of more than `K` heavy draws. -/
def loss (n : Numbers) (K : ℕ) : ℝ := ((n.Z - 1) * n.Qa) ^ (K + 1) / (K + 1)!

/-! ## The claims -/
/-- **With draws from `tilted` for its requests, `asking` is the forger of the core.** It makes at most one request for each attempt. -/
def Opens : Prop := ∀ (T : JointTest.Test) (N : JointTest.Test.Counts) (A : T.Player _) o k,
  drawn (fun w => T.tilted w.1 w.2.1 w.2.2) (asking N A o k) = T.forger N A o k ∧ Law.Calls Sum.isRight (asking N A o k) N.a
/-- **The cap costs the chance of `K + 1` heavy draws**, for each program with at most `m` requests. -/
def Costs : Prop := ∀ (Q W V α : Type) (R : Q → Type) Z (plain heavy : W → PMF V) K (p : Asks R W V α) m, 1 ≤ Z → Law.Calls Sum.isRight p m →
  Within (m.choose (K + 1) * (1 - 1 / Z) ^ (K + 1)) (drawn heavy (capped Z plain K p))
    (drawn (fun w => do if ← coin Z then plain w else heavy w) p)
/-- **A run makes at most `K` heavy draws**, on every path, and each on an input that `Covers` names. -/
def AtMost : Prop := ∀ (Γ : Setting) K n C (U : PieceSet Γ.ρ) j A o k, (counted K n C U j A o k).Calls Sum.isRight K ∧
  (Γ.ρ ∈ rows → Only (fun x => ∀ w, x = .inr w → let h := #(w.1.1.1 \ U.1)
    1 ≤ h ∧ h ≤ Γ.ρ.m ∧ h + #(w.1.1.1 ∩ U.1) = Γ.ρ.T ∧ Fit w.2.2) (counted K n C U j A o k))
/-- **The forgers lie within the price under every host**, and each bound on the calls of the hash carries over. -/
def OnForger : Prop := ∀ (Γ : Setting) K (n : Numbers) C (U : PieceSet Γ.ρ) j A o k, 1 ≤ n.Z →
  Within (loss n K) (forger K n C U j A o k) (Game.forger n C U j A o k) ∧
  ∀ q, Law.Calls (fun _ => true) (Game.forger n C U j A o k) q → Law.Calls (fun _ => true) (forger K n C U j A o k) q
/-- A claim on the solvers with and without the cap, for all settings, caps, numbers and adversaries. -/
def Both (claim : ∀ (Γ : Setting) (_ : PieceSet Γ.ρ) (_loss : ℝ) (_capped _free : Deal Γ.ρ → Public → P (Bytes × Sig)), Prop) : Prop :=
  ∀ (Γ : Setting) K C (n : Numbers) Qr (U : PieceSet Γ.ρ) j A, 1 ≤ n.Z →
    claim Γ U (loss n K) (solver K C n Qr U j A) (OnEngine.solver C n Qr U j A)
/-- **The runs lie within the price under every host.** -/
def Near : Prop := Both fun _ _ δ B B' => ∀ o k, Within δ (B o k) (B' o k)
/-- **The advantages at both ends move by at most 3.001 times the price.** -/
def Advantages : Prop := Both fun _ U δ B B' =>
  |hardness U B - hardness U B'| ≤ 3.001 * δ ∧ |hardnessContinuous U B - hardnessContinuous U B'| ≤ 3.001 * δ
/-- **Each bound on the calls of the hash carries over.** -/
def SameCalls : Prop := Both fun _ _ _ B B' => ∀ o k q, Law.Calls (fun _ => true) (B' o k) q → Law.Calls (fun _ => true) (B o k) q
/-- **The price** at `2⁷²` attempts is under `2⁻¹⁸⁴` for 32 heavy draws and under `2⁻²¹²` for 36. -/
def Figures : Prop := ∀ n : Numbers, n.Z = 1 + 0.274 / 2 ^ 72 → n.Qa ≤ 2 ^ 72 → loss n 32 ≤ 2⁻¹ ^ 184 ∧ loss n 36 ≤ 2⁻¹ ^ 212
/-- **The bound in print over ideal coins, with the cap**, at both ends. -/
def Printed : Prop := ∀ (Γ : Setting) K (C : Finset (Party Γ.ρ)) (n : Numbers) Qr (U : PieceSet Γ.ρ) j A,
  Γ.Specified n → C ⊆ U.1 → Counted₃ n A → n.total ≤ 2 ^ 180 → let B := solver K C n Qr U j A
  advantage₃ C n Qr A ≤ n.inPrint Qr (hardness U B + 3.001 * loss n K) ∧
  (Γ.ρ.T < Γ.ρ.N → advantage₃ C n Qr A ≤ n.inPrint Qr (hardnessContinuous U B + 3.001 * loss n K)) ∧
  ∀ o k, Law.Calls (fun _ => true) (B o k) (n.extracted.realized.calls + (64 * (n.L + 1) + 2) * n.Qa)
/-- **The same on the engine, with seeds and samplers** (`All.Secure` and `All.Continuous`). -/
def Secure : Prop := All.Joining fun Γ C n Qr A Bound => ∀ K (U : PieceSet Γ.ρ) j, Γ.Specified n → C ⊆ U.1 → n.total ≤ 2 ^ 180 →
  let B := solver K C n Qr U j A
  Bound (n.inPrint Qr (hardness U B + 3.001 * loss n K)) ∧
  (Γ.ρ.T < Γ.ρ.N → Bound (n.inPrint Qr (hardnessContinuous U B + 3.001 * loss n K))) ∧
  ∀ o k, Law.Calls (fun _ => true) (B o k) (n.extracted.realized.calls + (64 * (n.L + 1) + 2) * n.Qa)

/-! ## Controls -/
/-- Starts the attempts below a number, asks for their tosses, and outputs `f`. -/
def tossing {T : JointTest.Test} (B : T.Team) (e : T.Entries) (f : Bytes × Sig) : ℕ → Prog (Bytes ⊕ T.Call) (Two (fun _ => Out) T.Reply) (Bytes × Sig)
  | 0 => pure f
  | m + 1 => do
    let _ ← call (R := Two (fun _ => Out) T.Reply) (.inr (.inr (m, .start B)))
    let _ ← call (R := Two (fun _ => Out) T.Reply) (.inr (.inr (m, .toss e)))
    tossing B e f m
/-- **The count is met.** Against `K` tosses in the game on attempts, some path makes `K` heavy draws. -/
def Met : Prop := ∀ (T : JointTest.Test) (N : JointTest.Test.Counts) B e f o k Z plain, 1 < Z → ∀ K ≤ N.a, ∀ m < K,
  ¬ Law.Calls Sum.isRight (capped Z plain K (asking (T := T) N (fun _ => tossing B e f K) o k)) m
/-- Makes a number of requests, and tells whether all answers are true. -/
def allTrue : ℕ → Asks (fun _ : Empty => Unit) Unit Bool Prop
  | 0 => pure True
  | m + 1 => do let b ← request (); (b ∧ ·) <$> allTrue m
/-- **The cap matters, and `Costs` is sharp** at `K + 1` requests: if heavy draws are true and plain ones false, the cap removes just that chance. -/
def Sharp : Prop := ∀ Z K, 1 ≤ Z → Law.Calls Sum.isRight (allTrue (K + 1)) (K + 1) ∧
  Env.closed.Pr (drawn (fun _ => pure true) (capped Z (fun _ => pure false) K (allTrue (K + 1)))) = 0 ∧
  Env.closed.Pr (drawn (fun _ => do if ← coin Z then pure false else pure true) (allTrue (K + 1))) = (1 - 1 / Z) ^ (K + 1)

end Glaze.Game.Capped

import Common.Threshold.Statement.Rounds.Obedience
import Common.Threshold.Statement.Mldsa
/-! # The list of votes meets the goals of a session, with a signer that may give up

The scheme is the list of votes of `Statement/Votes`. Its coordinator asks each party of the pool for a vote, checks the
votes that come back, and asks again those that gave no valid vote, for at most `L` rounds. It stops when it holds `T` valid
votes. Else it names each party with no valid vote as silent.

An honest signer that gives up in all `L` rounds is named though it was on time. This is the only way to stall the session,
to frame a party or to leave a failure with no true finding. If a fresh key is bad with chance `ε`, and one signature
under a good key fails with chance `δ`, each goal is won with chance at most `N (ε + δ ^ L)` in a given session. The bound
holds for adaptive corruption. Replies need not be authentic: a false or stale vote gives only a finding of silence, which
may name the honest party whose vote the network replaced. Requests are authentic: nobody else starts a run under the
coordinator's name, and the bound rests on that.

*Limits.* All keys come from an honest set-up, those of corrupt parties too. The bound is for the last of `n` sessions, so
a bound for all `n` sessions costs a factor `n`. A second round helps only a signer that draws its own randomness
(`NoDrawNoMiddle`). All findings are of silence, so no party is called a cheater. ML-DSA-65 is taken on ideal draws, with a
uniform matrix and fresh nonces, and against classical queries. -/
noncomputable section
namespace Common.Threshold.Rounds.Votes
open Classical Finset Function Common Common.Threshold.Witness

variable {Q : Type} {R : Q → Type} {N : ℕ} {Γ : SigScheme Q R} (code : Ballot N → Bytes) (π : Policy N Γ)
/-- The votes reach the threshold. -/
def Enough (r : Request (VoteTypes N Γ)) (got : Fin N → Option Γ.Sig) : Prop := r.share.key.1 ≤ #{c ∈ r.signers | (got c).isSome}
/-- At most `L` more rounds, from the run with the number `k` on. `got` holds the valid votes so far. -/
def collect (pub : Fin N → Γ.PK) (s : ℕ) (r : Request (VoteTypes N Γ)) :
    ℕ → ℕ → (Fin N → Option Γ.Sig) → Prog (Act (votes code π)) Act.Reply (Fin N → Option Γ.Sig)
  | 0, _, got => pure got
  | L + 1, k, got => if Enough r got then pure got else do
    let o ← call (Act.round (S := votes code π) fun c : Fin N =>
      if c ∈ r.signers ∧ got c = none then some (Nat.pair s k, .inl (.sign r)) else none)
    let vote c := (o c).join.map (·.2.2.2)
    let ok ← (each N fun c => (vote c).elim (pure False) (Γ.verify (pub c) (code (ballotOf r)))).via fun x => call (Act.oracle x)
    collect pub s r L (k + 1) fun c => (got c).or (if ok c then vote c else none)
def silent (P : Finset (Fin N)) : List (Finding (VoteTypes N Γ)) := P.toList.map fun c => ⟨{c}, true⟩
/-- The coordinator. Its memory is the number of its next run, and `a` fills the rest of each request. If the holding does not
name the committee of its key, nobody holds it, and the whole pool is silent. -/
abbrev coordinator (a : Fin N × ℕ) (L : ℕ) : Coordinator (votes code π) where
  Mem := ℕ
  fresh := 0
  authentic := False
  lead pub s t k := (·, k + L) <$> match t with
    | .sign h P m => let r : Request (VoteTypes N Γ) := ⟨h, P ∩ h.key.2, m, a⟩
      if Sound r then (fun got => if Enough r got then { sig := some got } else { found := silent {c ∈ r.signers | got c = none} }) <$>
        collect code π pub s r L k fun _ => none
      else pure { found := silent P }
    | _ => pure {}
variable {code π}
/-- The rule allows each step in a run of the coordinator with the name `s`, and a committee with threshold 0 is never fit. -/
def Open {τ : Types} {S : Scheme τ Q R} (M : Model S) (s : ℕ) : Prop :=
  (∀ w i run x, run.unpair.1 = s → M.allows w i run x) ∧ ∀ c B, M.tolerates c B → 0 < c.T
/-- The cheaters stall the session, frame a party or leave a failure unexplained with chance at most `e` each. -/
def Within (K : Coordinator (votes code π)) (B : Cheaters (votes code π)) (M : Model (votes code π)) (E : Env Q R)
    (C : Finset (Fin N)) (n : ℕ) (e : ℝ) : Prop :=
  K.adv B M E C n (K.stalled M {}) ≤ e ∧ K.adv B M E C n (K.framed M 1) ≤ e ∧ K.adv B M E C n (K.unexplained M {} 1) ≤ e
/-- Coordinator and cheaters together make at most `s` steps and `h` oracle calls. -/
def Spends {τ : Types} {S : Scheme τ Q R} {α : Type} (A : Adversary S α) (s h : ℕ) : Prop :=
  ∀ x, (A x).Calls Move.isStep s ∧ (A x).Calls Move.isOracle h

/-- **The votes meet the goals at fixed oracles**, beside all cheaters. -/
def Meet : Prop := ∀ (Q : Type) (R : Q → Type) (N : ℕ) (Γ : SigScheme Q R) (code : Ballot N → Bytes) (π : Policy N Γ) (a L)
  (g : (x : Q) → R x) (G : Γ.PK × Γ.SK → Prop) (ε δ : ℝ), DetVerifier Γ → 0 ≤ δ → RareOutside Γ (.fixed g) G ε →
  SignsUnder Γ g G δ → ∀ B M C n, Open M B.name → Within (coordinator code π a L) B M (.fixed g) C n (N * (ε + δ ^ L))
/-- **The same in the random oracle model.** The premise on the signer is asked for tables with `h + c (N + 2 s)` values. -/
def MeetRandom : Prop := ∀ (Q : Type) (R : Q → Type) [∀ x, Countable (R x)] (N : ℕ) (Γ : SigScheme Q R)
  (code : Ballot N → Bytes) (π : Policy N Γ) (a L) (ν : (x : Q) → PMF (R x)) (G : Γ.PK × Γ.SK → Prop) (ε δ : ℝ) (s h c : ℕ),
  DetVerifier Γ → Costs Γ c → 0 ≤ δ → RareOutside Γ (.random ν) G ε → SignsUnderRandom Γ ν G (h + c * (N + 2 * s)) δ →
  ∀ B M C n, Open M B.name → Spends ((coordinator code π a L).beside B n) s h →
    Within (coordinator code π a L) B M (.random ν) C n (N * (ε + δ ^ L))
/-- **The same in the form of a claim**, under adaptive corruption of `T - 1` members and no rule on steps. So the committees
can meet the need, no request is refused and no key is announced. In the random oracle model the bound is for cheaters
within the counts. -/
def InForm : Prop := ∀ (Q : Type) (R : Q → Type) (N : ℕ) (Γ : SigScheme Q R) (code : Ballot N → Bytes) (π : Policy N Γ) (a L)
  (G : Γ.PK × Γ.SK → Prop) (ε δ : ℝ) keep, DetVerifier Γ → 0 ≤ δ →
  let K := coordinator code π a L; let M : Model (votes code π) := .adaptive fun c => c.T - 1
  let aims := [.stalled {}, .framed 1, .unexplained {} 1]
  (∀ g, RareOutside Γ (.fixed g) G ε → SignsUnder Γ g G δ → K.Claims M keep (.fixed g) aims fun _ _ _ => N * (ε + δ ^ L)) ∧
  ∀ [∀ x, Countable (R x)] ν s h c, Costs Γ c → RareOutside Γ (.random ν) G ε → SignsUnderRandom Γ ν G (h + c * (N + 2 * s)) δ →
    K.Claims M keep (.random ν) aims fun B _ n => if Spends (K.beside B n) s h then N * (ε + δ ^ L) else 1
/-- **Rounds.** A session takes at most `L` rounds. -/
def FewRounds : Prop := ∀ (Q : Type) (R : Q → Type) (N : ℕ) (Γ : SigScheme Q R) (code : Ballot N → Bytes) (π : Policy N Γ) (a L)
  pub s t k, ((coordinator code π a L).lead pub s t k).Calls Act.isRound L
/-- The rule picks tasks to sign by a whole committee that bears `C` and has at least `T` members outside `D`. -/
def Picks (C D : Finset (Fin N)) (next : (Fin N → Γ.PK) → List (Record (votes code π)) → Task (VoteTypes N Γ)) : Prop :=
  ∀ pub l, ∃ (k : ℕ × Finset (Fin N)) (m : Bytes),
    next pub l = .sign ⟨k, k.1, k.2, ()⟩ k.2 m ∧ #(k.2 ∩ C) < k.1 ∧ k.1 ≤ #(k.2 \ D)
/-- **The votes sign beside obedient cheaters**, under static corruption of `T - 1` members. If the signer always signs, `n`
sessions are served for certain, also where corrupt parties must vote. If it may give up, they are served except with
chance `n N (ε + δ ^ L)`, where each committee has `T` honest members or the rule reads only what the coordinator saw. -/
def Serve : Prop := ∀ (Q : Type) (R : Q → Type) (N : ℕ) (Γ : SigScheme Q R) (code : Ballot N → Bytes) (π : Policy N Γ) (a L)
  C name next n, DetVerifier Γ → 0 < L → 0 < n →
  let K := coordinator code π a L; let M := ruled fun _ _ _ _ => True; let B := obedient name next
  (∀ g, Signs Γ g → Picks C ∅ next → K.adv B M (.fixed g) C n (K.served M {}) = 1) ∧
  ∀ G ε δ, 0 ≤ δ → Picks C C next ∨ Outward next ∧ Picks C ∅ next →
    (∀ g, RareOutside Γ (.fixed g) G ε → SignsUnder Γ g G δ → 1 - n * (N * (ε + δ ^ L)) ≤ K.adv B M (.fixed g) C n (K.served M {})) ∧
    ∀ [∀ x, Countable (R x)] ν s h c, Costs Γ c → RareOutside Γ (.random ν) G ε →
      SignsUnderRandom Γ ν G (h + c * (N + 2 * s)) δ → Spends (K.beside B n) s h →
      1 - n * (N * (ε + δ ^ L)) ≤ K.adv B M (.random ν) C n (K.served M {})
/-- **The counts of obedient cheaters.** In `n` sessions they and the coordinator make at most `n N L` steps and `2 c n N L`
oracle calls. -/
def ObedientSpends : Prop := ∀ (Q : Type) (R : Q → Type) (N : ℕ) (Γ : SigScheme Q R) (code : Ballot N → Bytes) (π : Policy N Γ)
  (a L name next n c), Costs Γ c →
  Spends ((coordinator code π a L).beside (obedient name next) n) (n * (N * L)) (n * (2 * c * N * L))
/-- **The votes over ML-DSA-65** on ideal draws. In the random oracle model, with at most `p` passes of the signer's loop and `L` rounds, each
of `stalled`, `framed` and `unexplained` is won with chance at most `N (2^-204 + 0.98^(p L))`, if `h + (2 p + 4) (N + 2 s + 1) ≤ 2^80`. At the standard's 814
passes and 100 parties this is below `2^-17` for one round and below `2^-135` for six. -/
def Mldsa : Prop := (∀ (full : Bool) (p N : ℕ) (code : Ballot N → Bytes) (π a L B M C n s h),
    let K := coordinator (Γ := World.rom.mldsa full Stock.key p 55) code π a L
    h + (2 * p + 4) * (N + 2 * s + 1) ≤ 2 ^ 80 → Open M B.name → Spends (K.beside B n) s h →
    Within K B M World.rom.env C n (N * (1 / 2 ^ 204 + 0.98 ^ (p * L)))) ∧
  (100 * (1 / 2 ^ 204 + 0.98 ^ (814 * 1)) : ℝ) < 1 / 2 ^ 17 ∧ (100 * (1 / 2 ^ 204 + 0.98 ^ (814 * 6)) : ℝ) < 1 / 2 ^ 135
/-- **A control.** Further rounds do not help under a bad key. The toy `moody` meets the premises with `ε = 1/4` and
`δ = 1/2`. With one honest party, each of the three goals is won with chance at least `1/4`, however many rounds there are. -/
def BadKeyLoses : Prop := ∀ (code : Ballot 1 → Bytes) (π L name) (m : Bytes),
  let K := coordinator (Γ := moody) code π (0, 0) L; let M := ruled fun _ _ _ _ => True
  let B := obedient name fun _ _ => .sign (soloRequest m).share univ m
  Open M name ∧ 1 / 4 ≤ K.adv B M .closed ∅ 1 (K.stalled M {}) ∧ 1 / 4 ≤ K.adv B M .closed ∅ 1 (K.framed M 1) ∧
    1 / 4 ≤ K.adv B M .closed ∅ 1 (K.unexplained M {} 1)
end Common.Threshold.Rounds.Votes

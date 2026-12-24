import Common.Threshold.Rounds
import Common.Threshold.Statement.Votes
import Common.Threshold.Statement.Adaptive
/-! # A signer in the shape of FROST meets the goals of a session

A dealer shares a Schnorr key by Shamir's scheme and publishes the public shares. A party answers each command with a
fresh *token*, a pair of nonce commitments, and answers a request to sign that echoes its last token with a share of the
signature, as in FROST with a binding factor for each party (Komlo and Goldberg, ePrint 2020/852). A token serves only the
next run on the link that asked for it. The coordinator gathers the tokens that it lacks, asks for shares and checks each
share. So it signs in two rounds, and in one if it holds tokens from an earlier session.

**Claims.** Beside any cheaters, under adaptive corruption of `T - 1` parties and any rule that allows the coordinator's own
requests, the coordinator frames nobody and explains each failure by a name (`Blames`, and `BlamesInForm` in the form of a
claim). It signs in one round after a timely preparation (`OneOnlineRound`), and it signs beside obedient corrupt parties,
also after the same code has led sessions under another name (`Serves`, `ServesBesideTwin`). On signed
replies a judge convicts a corrupt party after each failure, if no reply was ever held back (`Proves`). It convicts an honest
party with chance at most `q μ`, for `q` steps and tokens of mass at most `μ` (`Slander`). That term is needed: a
corrupt coordinator may guess a token, be refused, and ask for the token afterwards (`GuessSlanders`).

**Controls.** A party that keeps its nonces at one place for all links is framed with nobody corrupt, since another
coordinator can replace its token between the rounds, and the judge convicts it for the same reason. A coordinator
that names no guilty party leaves a false share unexplained. One lost reply stalls this coordinator, since it does not
try again with other signers.

**Limits.** Unforgeability is not shown here. The group may be any module over a field, and nothing is assumed of it. The
dealer is honest, and cards are indices. The judge's ground for a refusal rests on the game's rule that a run starts once,
so it does not carry over to machines that are restored. The command is the approval here, so a party never declines a
message. A real party that declines must stay silent, since the judge convicts a signed reply with no share. A party that
is named as silent may be honest and late. -/
noncomputable section
namespace Common.Threshold.Rounds.Frost
open Classical Finset Function Common Common.Threshold.Witness

/-- The group with its generator, the points of the parties, the threshold, and how a dealer and a party draw. -/
structure Setting (F G : Type) [Field F] [AddCommGroup G] [Module F G] (N : ℕ) where
  (b : G) (point : Fin N ↪ F) (T : ℕ) (deal : PMF (Polynomial F)) (nonces : PMF (F × F))
  low : ∀ p ∈ deal.support, p.degree < T
variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] {N : ℕ}
/-- The public output of the set-up is the key with the public shares. A request lists a token for each party. -/
abbrev types (F G : Type) (N : ℕ) : Types :=
  { Id := Fin N, Card := Fin N, Pub := G × (Fin N → G), Key := G, Msg := ℕ, Sig := G × F, Label := Unit,
    Aux := Fin N → G × G, Token := G × G }
/-- The hash for binding factors, and the hash for the challenge. -/
abbrev Hash (F G : Type) (N : ℕ) := (Fin N × Request (types F G N)) ⊕ (G × G × ℕ)
abbrev Code (F G : Type) (N : ℕ) := Prog (Hash F G N) fun _ => F
variable (Φ : Setting F G N)
def Setting.holding (X : G) : Holding (types F G N) := ⟨X, Φ.T, univ, ()⟩
def Setting.token (n : F × F) : G × G := (n.1 • Φ.b, n.2 • Φ.b)
/-- The binding factors, the commitment of the group and the challenge. -/
def challenge (r : Request (types F G N)) : Code F G N ((Fin N → F) × G × F) := do
  let ρ ← each N fun j => call (Sum.inl (j, r))
  let R := ∑ j ∈ r.signers, ((r.aux j).1 + ρ j • (r.aux j).2)
  pure (ρ, R, ← call (Sum.inr (R, r.share.key, r.msg)))
/-- The Lagrange coefficient of party `j` among the signers. -/
def Setting.weight (r : Request (types F G N)) (j : Fin N) : F := (Lagrange.basis r.signers Φ.point j).eval 0
/-- The check of one share against the public share `Y`. -/
def Setting.Passes (r : Request (types F G N)) (x : (Fin N → F) × G × F) (j : Fin N) (Y : G) (z : F) : Prop :=
  z • Φ.b = (r.aux j).1 + x.1 j • (r.aux j).2 + (Φ.weight r j * x.2.2) • Y
/-- The run that may spend the token of a run: the next one on its link. -/
def next (run : ℕ) : ℕ := Nat.pair run.unpair.1 (run.unpair.2 + 1)
/-- A party's key, its share, and its nonces by the place at which it keeps them. -/
structure Store (F G : Type) where (key : G) (share : F) (nonce : ℕ → Option (F × F))

/-- The scheme. Each command makes a token, and a command to sign also spends one. `place` says where a party keeps the
nonces that a run may spend. -/
abbrev scheme (place : ℕ → ℕ := id) : Scheme (types F G N) (Hash F G N) fun _ => F where
  In := Empty
  Out := Option F × (G × G)
  State := Store F G
  Coins := F × F
  setup := (fun p => ((p.eval 0 • Φ.b, fun j => p.eval (Φ.point j) • Φ.b),
    fun j => ⟨p.eval 0 • Φ.b, p.eval (Φ.point j), fun _ => none⟩, ())) <$> sample Φ.deal
  card _ i := i
  given pub h := h = Φ.holding pub.1
  coins := Φ.nonces
  step i run x n s :=
    let ends (z : Option F) := (((z, Φ.token n), .token (Φ.token n) :: (z.map fun _ => .release ()).toList),
      { s with nonce := update (update s.nonce (place run) none) (place (next run)) (some n) })
    match x, s.nonce (place run) with
    | .inl (.sign r), some d => if r.share = Φ.holding s.key ∧ i ∈ r.signers ∧ r.aux i = Φ.token d then
        (fun y => ends (some (d.1 + y.1 i * d.2 + Φ.weight r i * y.2.2 * s.share))) <$> onOracles (challenge r)
      else pure (ends none)
    | _, _ => pure (ends none)
  ideal _ _ x _ := x.elim
  verify _ X m s := (fun c => s.2 • Φ.b = s.1 + c • X) <$> call (Sum.inr (s.1, X, m))
  echo aux c := some (aux c)

variable {Φ} {place : ℕ → ℕ}
/-- The coordinator's memory: for each party the number of its next run, and a token for that run if it has one. -/
structure Book (G : Type) (N : ℕ) where (count : Fin N → ℕ) (token : Fin N → Option (G × G))
/-- Code of a coordinator. -/
abbrev Lead (Φ : Setting F G N) (place : ℕ → ℕ) := Prog (Act (scheme Φ place)) Act.Reply
def hashing {α : Type} (p : Code F G N α) : Lead Φ place α := p.via fun x => call (Act.oracle x)
/-- One round: the command `y` goes to each party of `P` in its next run. The book keeps the tokens that come back. -/
def round (s : ℕ) (P : Finset (Fin N)) (y : Command (types F G N)) (k : Book G N) :
    Lead Φ place ((Fin N → Option (Option F × (G × G))) × Book G N) := do
  let o ← call (Act.round (S := scheme Φ place) fun c : Fin N => if c ∈ P then some (Nat.pair s (k.count c), .inl y) else none)
  pure (o, ⟨fun c => if c ∈ P then k.count c + 1 else k.count c, fun c => if c ∈ P then (o c).map (·.2) else k.token c⟩)
/-- A round that gathers the tokens that the book lacks, if it lacks any. -/
def gather (s : ℕ) (P : Finset (Fin N)) (k : Book G N) : Lead Φ place (Book G N) :=
  let Q := {c ∈ P | k.token c = none}
  if Q = ∅ then pure k else (·.2) <$> round s Q (.other 0) k
def silent (P : Finset (Fin N)) : List (Finding (types F G N)) := P.toList.map fun c => ⟨{c}, true⟩
def guilty (P : Finset (Fin N)) : List (Finding (types F G N)) := P.toList.map fun c => ⟨{c}, false⟩
/-- The coordinator. It names a party with no token or no share as silent, and one whose share fails the check as guilty.
On a holding other than the dealt one, which nobody holds, it names the pool as silent. -/
abbrev coordinator (Φ : Setting F G N) (place : ℕ → ℕ := id) : Coordinator (scheme Φ place) where
  Mem := Book G N
  fresh := ⟨0, fun _ => none⟩
  lead pub s t k := match t with
    | .prepare _ P => (fun k => ({ found := silent {c ∈ P | k.token c = none} }, k)) <$> gather s P k
    | .sign h P m => if h ≠ Φ.holding pub.1 then pure ({ found := silent P }, k) else if #P < Φ.T then pure ({}, k) else do
      let k ← gather s P k
      if ∃ c ∈ P, k.token c = none then return ({ found := silent {c ∈ P | k.token c = none} }, k)
      let r : Request (types F G N) := ⟨h, P, m, fun c => (k.token c).getD 0⟩
      let (o, k) ← round s P (.sign r) k
      let x ← hashing (challenge r)
      let z c := (o c).bind (·.1)
      let bad := {c ∈ P | ∃ v ∈ z c, ¬ Φ.Passes r x c (pub.2 c) v}
      pure ({ sig := some (x.2.1, ∑ c ∈ P, (z c).getD 0), found := silent {c ∈ P | z c = none} ++ guilty bad }, k)
    | _ => pure ({}, k)
/-- The judge convicts a party of the task whose share fails the check, or that gave no share for a request that echoed its
token in the run of that token. The second ground is sound because each run starts once and a token serves one run. -/
def court (Φ : Setting F G N) (place : ℕ → ℕ := id) : Court (scheme Φ place) where
  convicts pub t es := List.reduceOption <$> es.mapM fun (c, (run, x), o) => match x with
    | .inl (.sign r) => (fun x => if c ∈ t.parties ∧ r.share = Φ.holding pub.1 ∧ c ∈ r.signers ∧ o.1.elim
        (∃ e ∈ es, e.1 = c ∧ next e.2.1.1 = run ∧ e.2.2.2 = r.aux c) (¬ Φ.Passes r x c (pub.2 c) ·) then some {c} else none) <$>
        challenge r
    | _ => pure none

/-! ## Claims -/
/-- Adaptive corruption of `T - 1` parties, with the rule `rule` on steps. -/
def model (Φ : Setting F G N) (place : ℕ → ℕ := id)
    (rule : Log (scheme Φ place) → Fin N → ℕ → Command (types F G N) ⊕ Empty → Prop := fun _ _ _ _ => True) :
    Model (scheme Φ place) := { Model.adaptive (fun c => c.T - 1) with allows := rule }
/-- No token has a mass above `μ`. -/
def Setting.Spread (Φ : Setting F G N) (μ : ℝ) : Prop := ∀ x, ((Φ.nonces.map Φ.token) x).toReal ≤ μ
/-- `P` holds for each field, module, number of parties and setting. -/
def Always (P : ∀ {F G : Type} [Field F] [AddCommGroup G] [Module F G] {N : ℕ}, Setting F G N → Prop) : Prop :=
  ∀ (F G : Type) [Field F] [AddCommGroup G] [Module F G] (N : ℕ) (Φ : Setting F G N), P Φ

/-- The rule allows each step in the runs of the coordinator with the name `s`. -/
def Free (s : ℕ) (rule : Log (scheme Φ place) → Fin N → ℕ → Command (types F G N) ⊕ Empty → Prop) : Prop :=
  ∀ w i run x, run.unpair.1 = s → rule w i run x

/-- **Local blame.** Under a rule that allows the coordinator's steps, no cheaters make it frame a party or leave a failure with
no name. -/
def Blames : Prop := Always fun Φ => ∀ rule (B : Cheaters (scheme Φ)) C n, Free B.name rule →
  let K := coordinator Φ; let M := model Φ id rule
  FixedAndRandom fun E => K.adv B M E C n (K.framed M 1) = 0 ∧ K.adv B M E C n (K.unexplained M {} 1) = 0
/-- **The same in the form of a claim**, with error 0, where the rule allows each step. The form also covers refusals by the
rule and announced keys, of which there are none. -/
def BlamesInForm : Prop := Always fun Φ => ∀ keep, let K := coordinator Φ; let M := model Φ
  FixedAndRandom fun E => K.Claims M keep E [.framed 1, .unexplained {} 1] fun _ _ _ => 0
/-- **Rounds.** A session takes two rounds at most, and one if the book holds a token for each party of the task. -/
def TwoRounds : Prop := Always fun Φ => ∀ pub s t k, let p := (coordinator Φ).lead pub s t k
  p.Calls Act.isRound 2 ∧ ((∀ c ∈ t.parties, (k.token c).isSome) → p.Calls Act.isRound 1)
/-- Preparation does not pay: the session before prepared the same pool, all parties were on time in both and able, and
this session is not done or took more than `R` rounds. -/
def slow {τ O RO} {S : Scheme τ O RO} (K : Coordinator S) (M : Model S) (R s : ℕ) := K.goal s M fun w r l done =>
  pure (K.Due w.pub r.task ∧ r.task.Has {} ∧ (∀ c ∈ r.task.parties, K.Ready s w r l c) ∧
    (∃ q ∈ l.head?, ∃ x ∈ r.task.old, q.task = .prepare x.1 x.2 ∧ ∀ c ∈ x.2, ¬ q.Missed c) ∧ (¬ done ∨ R < r.rounds.length))
/-- **One round after preparation**, if no party of the pool is ever corrupted, whatever else the cheaters do between the two
sessions. -/
def OneOnlineRound : Prop := Always fun Φ => ∀ rule (B : Cheaters (scheme Φ)) C n, Free B.name rule →
  let K := coordinator Φ; let M := model Φ id rule
  FixedAndRandom fun E => K.adv B M E C n (slow K M 1) = 0
/-- **The goal can be won.** Beside an obedient network, a signing session after a preparation on the same pool is not
done within zero rounds, with chance 1. -/
def SigningTakesARound : Prop := Always fun Φ => ∀ P s, 0 < Φ.T → Φ.T ≤ #P → let K := coordinator Φ; let M := model Φ
  let B := obedient s fun pub l => if l = [] then .prepare (Φ.holding pub.1) P else .sign (Φ.holding pub.1) P 0
  FixedAndRandom fun E => K.adv B M E ∅ 2 (slow K M 0) = 1
/-- **The positive claim.** Beside fewer than `T` corrupt parties that follow the protocol, the whole committee signs with no
finding, after any `n` sessions on the dealt key. -/
def Serves : Prop := Always fun {_ _ _ _ _ N} Φ => ∀ rule C s next n, Free s rule → #C < Φ.T → Φ.T ≤ N →
  (∀ pub l, ∃ P m, next pub l = .sign (Φ.holding pub.1) P m ∧ (l.length = n → P = univ) ∨
    next pub l = .prepare (Φ.holding pub.1) P ∧ l.length ≠ n) →
  let K := coordinator Φ; let M := model Φ id rule
  FixedAndRandom fun E => K.adv (obedient s next) M E C (n + 1) (K.served M {}) = 1
/-- **Another coordinator does no harm.** The same code first leads `n₀` sessions on the dealt key under the name `o`. Then
this coordinator serves as before. Its rule for tasks reads the records of both. -/
def ServesBesideTwin : Prop := Always fun {_ _ _ _ _ N} Φ => ∀ rule C s o first next n₀ n, o ≠ s → Free s rule → Free o rule →
  #C < Φ.T → Φ.T ≤ N → (∀ pub l, ∃ P m, first pub l = .sign (Φ.holding pub.1) P m ∨ first pub l = .prepare (Φ.holding pub.1) P) →
  (∀ pub l, ∃ P m, next pub l = .sign (Φ.holding pub.1) P m ∧ (l.length = n + n₀ → P = univ) ∨
    next pub l = .prepare (Φ.holding pub.1) P ∧ l.length ≠ n + n₀) →
  let K := coordinator Φ; let M := model Φ id rule
  FixedAndRandom fun E => K.adv (K.twin s o n₀ first next) M E C (n + 1) (K.served M {}) = 1
/-- **Public blame is complete.** If no reply was ever held back and the session failed, the judge convicts a corrupt party of
the pool. -/
def Proves : Prop := Always fun Φ => ∀ rule (B : Cheaters (scheme Φ)) C n, Free B.name rule →
  let K := coordinator Φ; let M := model Φ id rule
  FixedAndRandom fun E => K.adv B M E C n (K.unproved M {} 1 (court Φ)) = 0
/-- **Public blame is sound.** An adversary of `q` steps, which may play a corrupt coordinator, gets an honest party
convicted with chance at most `q μ`. -/
def Slander : Prop := Always fun Φ => ∀ C A (q : ℕ) μ, Φ.Spread μ → (∀ x, (A x).Calls Move.isStep q) →
  FixedAndRandom fun E => (court Φ).slandered (model Φ) 1 E C A ≤ q * μ

/-- A step of party `j`, as an exhibit. -/
def exhibit (Φ : Setting F G N) (place : ℕ → ℕ) (j : Fin N) (run : ℕ) (y : Command (types F G N)) :
    Prog (Move (scheme Φ place)) Move.Reply (List (Exhibit (scheme Φ place))) :=
  (fun o => (o.map fun o => (j, (run, .inl y), o.1)).toList) <$> call (R := Move.Reply) (Move.step (S := scheme Φ place) j run (.inl y))
/-- The adversary that guesses the token `x` of party `j`. It asks for a share first, then for the token, and shows both
replies. -/
def guess (Φ : Setting F G N) (j : Fin N) (x : G × G) : Adversary (scheme Φ) (Task (types F G N) × List (Exhibit (scheme Φ))) :=
  fun y => do
    let h := Φ.holding y.1.1
    let e ← exhibit Φ id j (next 0) (.sign ⟨h, univ, 0, fun _ => x⟩)
    let e' ← exhibit Φ id j 0 (.other 0)
    pure (.sign h univ 0, e ++ e')
/-- **The term for guessed tokens is needed.** With nobody corrupt, the guess convicts an honest party at least as often as
a token takes the guessed value. -/
def GuessSlanders : Prop := Always fun Φ => ∀ j x, 0 < Φ.T →
  FixedAndRandom fun E => ((Φ.nonces.map Φ.token) x).toReal ≤ (court Φ).slandered (model Φ) 1 E ∅ (guess Φ j x)
/-- The adversary that gets a token of party `j`, replaces it in a run that it does not show, and then asks for a share. -/
def hide (Φ : Setting F G N) (j : Fin N) :
    Adversary (scheme Φ fun _ => 0) (Task (types F G N) × List (Exhibit (scheme Φ fun _ => 0))) := fun y => do
  let h := Φ.holding y.1.1
  let e ← exhibit Φ _ j 0 (.other 0)
  let _ ← exhibit Φ _ j (Nat.pair 1 0) (.other 0)
  let e' ← exhibit Φ _ j (next 0) (.sign ⟨h, univ, 0, fun _ => (e.head?.map (·.2.2.2)).getD 0⟩)
  pure (.sign h univ 0, e' ++ e)
/-- **A control on the judge.** If a second run can spend a token, the judge convicts an honest party with chance at least
`1 - μ`, with nobody corrupt. -/
def LooseTokensSlander : Prop := Always fun Φ => ∀ j μ, Φ.Spread μ → 0 < Φ.T →
  FixedAndRandom fun E => 1 - μ ≤ (court Φ fun _ => 0).slandered (model Φ fun _ => 0) 1 E ∅ (hide Φ j)

/-- Cheaters that ask for one signature of the pool `P`. In each round they first make the moves `before`, then carry all
requests and run the code of the corrupt parties, and then change the replies by `after`. -/
def meddling (Φ : Setting F G N) (place : ℕ → ℕ) (P : Finset (Fin N))
    (before : (Fin N → Option (Input (scheme Φ place))) → Prog (Move (scheme Φ place)) Move.Reply Unit)
    (after : (Fin N → Option (Option F × (G × G))) → Fin N → Option (Option F × (G × G))) : Cheaters (scheme Φ place) :=
  let B := obedient (S := scheme Φ place) 0 fun pub _ => .sign (Φ.holding pub.1) P 0
  { B with answer := fun ask b => do before ask; (fun y => (after y.1, y.2)) <$> B.answer ask b }
/-- Before the request to sign reaches party `j`, another coordinator asks it for a token. -/
def thief (Φ : Setting F G N) (P : Finset (Fin N)) (j : Fin N) : Cheaters (scheme Φ fun _ => 0) :=
  meddling Φ _ P (fun ask => if ∃ run r, ask j = some (run, .inl (.sign r)) then
    (fun _ => ()) <$> call (R := Move.Reply) (Move.step (S := scheme Φ fun _ => 0) j (Nat.pair 1 0) (.inl (.other 0)))
    else pure ()) id
/-- **A control on tokens.** If a party keeps its nonces at one place for all links, an honest party is framed with chance
at least `1 - μ`, with nobody corrupt. -/
def LooseTokensFrame : Prop := Always fun Φ => ∀ P j k μ, Φ.Spread μ → 0 < Φ.T → Φ.T ≤ #P → j ∈ P →
  let K := coordinator Φ fun _ => 0; let M := model Φ fun _ => 0
  FixedAndRandom fun E => 1 - μ ≤ K.adv (thief Φ P j) M E ∅ 1 (K.framed M k)
/-- The coordinator that names no guilty party. -/
abbrev trusting (Φ : Setting F G N) : Coordinator (scheme Φ) := { coordinator Φ with
  lead := fun pub s t k => (fun y => ({ y.1 with found := y.1.found.filter (·.silence) }, y.2)) <$> (coordinator Φ).lead pub s t k }
/-- **A control on the check of shares.** A corrupt signer adds 1 to its share. The trusting coordinator then gives no valid
signature and no finding, with chance 1. -/
def TrustingLoses : Prop := Always fun Φ => ∀ P j k, Φ.b ≠ 0 → 1 < Φ.T → Φ.T ≤ #P → j ∈ P →
  let K := trusting Φ; let M := model Φ
  let B := meddling Φ id P (fun _ => pure ()) fun o => update o j ((o j).map fun y => (y.1.map (· + 1), y.2))
  FixedAndRandom fun E => K.adv B M E {j} 1 (K.unexplained M {} k) = 1
/-- **Blame is not robustness.** With nobody corrupt and more than `T` parties in the pool, the loss of one party's reply
stalls the coordinator with chance 1. -/
def OneSilentStalls : Prop := Always fun Φ => ∀ P j, 0 < Φ.T → Φ.T < #P → j ∈ P →
  let K := coordinator Φ; let M := model Φ
  let B := meddling Φ id P (fun _ => pure ()) fun o => update o j none
  FixedAndRandom fun E => K.adv B M E ∅ 1 (K.stalled M {}) = 1
/-- The premises can be met at 2 of 3 over the field of seven elements, with points other than 0, a key of each value and
tokens of mass 1/49. -/
def PremisesMet : Prop := ∃ (_ : Fact (Nat.Prime 7)) (Φ : Setting (ZMod 7) (ZMod 7) 3), Φ.T = 2 ∧ Φ.b ≠ 0 ∧ (∀ j, Φ.point j ≠ 0) ∧
  (∀ x, ∃ p ∈ Φ.deal.support, p.eval 0 = x) ∧ Φ.Spread (1 / 49)
end Common.Threshold.Rounds.Frost

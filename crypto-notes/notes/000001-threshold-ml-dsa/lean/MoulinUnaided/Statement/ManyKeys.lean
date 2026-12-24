import MoulinUnaided.Statement.Composed
/-! # Unaided Moulin with many key generations

The parties run the machines of `Scheme`, over the same board. The resource now names up to `G` key generations (`G` is `Q_kg`),
and each of them gets a key of its own. One machine holds the shares of all keys, and the caps on resharings, batches and
attempts count over all keys.

Keys share no secret. So a reduction guesses the number `g` of the attacked key generation, passes the sessions on that key to
the game with one key, and runs all other sessions itself. The claims cost a sum of `G` terms. What is ideal and what is left
out is listed in `Scheme` and `Prep`. Long-term keys are left out, and they are what real machines share between keys. -/
noncomputable section
namespace MoulinUnaided
open Common Common.Threshold Common.Channels Moulin Finset Classical Function
open IdealSigner (Oracle)

/-! ## The scheme -/
/-- The keys that the resource holds from the start, and the number of the key on which each session works. -/
structure Keys where (key : List Pair) (number : ℕ → ℕ)
/-- `Prep.name` with the cap `G` on key generations. -/
def Prep.nameUpTo (b : Prep) (G : ℕ) (Q : Caps) (bad : ℕ → Prop) (sid : ℕ) (t : Task) (N : Named) : Prep :=
  let n := b.count + match t with | .keygen _ => (1, 0, 0) | .reshare .. => (0, 1, 0) | .batch .. => (0, 0, 1)
  if b.named sid = none ∧ t.Fit bad ∧ n ≤ (G, Q.resharings, Q.batches) then
    { b with named := update b.named sid (t, N), count := n } else b
/-- A key generation works on the key with its own number, and any other session on the key of the session that it reads. -/
def Keys.draw (bad : ℕ → Prop) (sid : ℕ) (t : Task) (N : Named) (k : Keys) : Prog Oracle Oracle.Answer ((ℕ → Fetched) × Keys) := do
  let j := k.number (t.old.getD sid)
  pure (deliver bad t N (← sample (totals (k.key.getD j 0) t)) (← sample (Extra.law t.size)), ⟨k.key, update k.number sid j⟩)
/-- The protocol with `G` keys. Key generations are numbered from 0 in the order in which the adversary names them. -/
@[reducible] def manyProtocol (G : ℕ) (Q : Caps) : Protocol τ Oracle Oracle.Answer rounds where
  In := In
  Out := (protocol Q).Out
  State := Machine
  Shared := Prep × Keys
  Ask := Ask
  Ans := Ask.Ans
  setup := do pure ((), fun _ => .init, .empty, ⟨.ofFn (← sample (each G fun _ => Stock.key)), 0⟩)
  card _ i := i
  coins := .pure ()
  step := (protocol Q).step
  ideal bad
    | _, .name sid t N, (b, k) => pure ((), b.nameUpTo G Q bad sid t N,
        if b.named sid = none then ⟨k.key, update k.number sid b.count.1⟩ else k)
    | c, x, z => Prep.answer Q bad (Keys.draw bad) c x z
  verify := (protocol Q).verify
abbrev many (G : ℕ) (Q : Caps) : Scheme τ Oracle Oracle.Answer := (manyProtocol G Q).onBoard
/-- The chance of a forgery under any of the keys, in the model and at the level of `forgery`. -/
def forgeryMany (G : ℕ) (Q : Caps) (C : Finset ℕ) (A : Adversary (many G Q) (Forgery τ)) : ℝ :=
  (capped _ Q).adv (.random Oracle.law) C ((capped _ Q).unanswered 4) A

/-! ## The reduction to one key -/
variable {G : ℕ} {Q : Caps} (g : ℕ)
/-- The session is key generation number `g`, or it reads the shares of such a session. -/
inductive Ours (z : Prep × Keys) : ℕ → Prop
  | born {sid c N} : z.1.named sid = some (.keygen c, N) → z.2.number sid = g → Ours z sid
  | next {sid t N o} : z.1.named sid = some (t, N) → t.old = some o → Ours z o → Ours z sid
/-- The session in which a command starts a run. A coordinator's run reads public values alone. -/
def session : Command τ → Option ℕ
  | .keygen _ (.keygen sid) | .reshare _ _ (.reshare sid ..) | .other (.batch sid ..) | .sign ⟨_, _, _, .attempt sid _⟩ => sid
  | _ => none
/-- The command starts the run of a new party of a resharing. -/
def Joins (x : Command τ ⊕ In) : Prop := ∃ h c sid old S, x = .inl (.reshare h c (.reshare sid old S true))
/-- The game with many keys lets the step run, and its run belongs to a session on key `g`. -/
def Passed (u : Config (many G Q)) (i n : ℕ) (x : Command τ ⊕ In) : Prop :=
  (¬ u.log.Corrupt i ∧ (capped _ Q).allows u.log i n x ∧ (x.isLeft → ∀ c, ¬ u.log.Started i n c)) ∧
    ∃ c, (x = .inl c ∨ u.log.Started i n c) ∧ ∃ sid ∈ session c, Ours g u.shared.1 sid
abbrev Outer (Q : Caps) := Prog (Move (scheme Q)) Move.Reply
/-- A move in the game with one key. -/
def pass (x : Move (scheme Q)) : Outer Q x.Reply := call x
/-- The reduction answers the move on its own copy `u` of the game with many keys. -/
def here (x : Move (many G Q)) (u : Config (many G Q)) : Outer Q (x.Reply × Config (many G Q)) :=
  ((capped _ Q).answer x u).via fun z => pass (.oracle z)
/-- How the reduction answers. The copy keeps the whole log, all names and the order of all honest acts. -/
def keyHost : (x : Move (many G Q)) → Config (many G Q) → Outer Q (x.Reply × Config (many G Q))
  | .step i n x, u =>
    if Joins x then do
      let r ← here (.step i n x) u
      if r.1.isSome then let _ ← pass (.step i n x)
      pure r
    else if Passed g u i n x then do
      let y ← pass (.step i n x); let l ← pass (.ideal none (.inr (.inr .heads)))
      pure (y, ⟨y.elim u.log fun y => u.log.add (.step i n x y.1 y.2), u.state, u.shared.1,
        { u.shared.2 with heads := u.shared.2.heads ++ l.getD [] }⟩)
    else here (.step i n x) u
  | .ideal c (.inl (.name sid t N)), u => do
    let r ← here (.ideal c (.inl (.name sid t N))) u; let b := u.shared.1.1
    if b.named sid = none ∧ (r.2.shared.1.1.named sid).isSome ∧ (t.old = none → b.count.1 = g) then
      let _ ← pass (.ideal c (.inl (.name sid t N)))
    pure r
  | .ideal c (.inr (.inr (.sum a))), u => if Ours g u.shared.1 a.1.sid then (·, u) <$> pass (.ideal c (.inr (.inr (.sum a))))
    else here (.ideal c (.inr (.inr (.sum a)))) u
  | .ideal c (.inr (.inr (.check a))), u => if Ours g u.shared.1 a.1.sid then (·, u) <$> pass (.ideal c (.inr (.inr (.check a))))
    else here (.ideal c (.inr (.inr (.check a)))) u
  | .ideal c (.inr (.inr (.offer i σ p))), u => do
    let _ ← pass (.ideal c (.inr (.inr (.offer i σ p)))); here (.ideal c (.inr (.inr (.offer i σ p)))) u
  | x, u => here x u
/-- The adversary against the scheme with one key that bets on key generation number `g`. -/
def atKey {α : Type} (C : Finset ℕ) (A : Adversary (many G Q) α) : Adversary (scheme Q) α := fun _ => do
  let (_, state, shared) ← (many G Q).setup.via fun z => pass (.oracle z)
  Prod.fst <$> (A ((), fun i => if i ∈ C then some (state i) else none)).serve (keyHost g) ⟨⟨(), C.toList.map .corrupt⟩, state, shared⟩

/-! ## Claims -/
/-- **Many keys from one.** A forger against `G` key generations wins no more often than the `G` reductions win together. -/
def ManyKeys : Prop := ∀ G Q C (A : Adversary (many G Q) (Forgery τ)),
  forgeryMany G Q C A ≤ ∑ g ∈ range G, forgery Q C (atKey g C A)
/-- A move against the scheme with one key, as the same move against the scheme with many. -/
def toMany : (x : Move (scheme Q)) → Prog (Move (many G Q)) Move.Reply x.Reply
  | .oracle z => call (Move.oracle (S := many G Q) z)
  | .step i n x => call (Move.step (S := many G Q) i n x)
  | .corrupt i => call (Move.corrupt (S := many G Q) i)
  | .ideal c x => call (Move.ideal (S := many G Q) c x)
/-- **With one key generation this is the scheme of `Scheme`.** -/
def OneKey : Prop := ∀ Q C (A : Adversary (scheme Q) (Forgery τ)), forgeryMany 1 Q C (fun x => (A x).via toMany) = forgery Q C A
/-- **The reduction is cheap.** It forwards each oracle call once, and makes at most 39 oracle calls and 2 other moves for each
other move. -/
def CheapKeys : Prop := ∀ G Q g, Light Move.isOracle Move.isOracle (keyHost (G := G) (Q := Q) g) 39 2
/-- **A forger under any of `G` keys** gives, for each guess, solvers for MLWE and SelfTargetMSIS at the parameters of ML-DSA-65,
and also a key-only forger against ML-DSA-65 with `t` in full or a finder of its key. The adversary makes `n` oracle calls and `M`
other moves. -/
def ManySecure : Prop := ∀ G Q C (A : Adversary (many G Q) (Forgery τ)) α n M, Q.names = 1 → IdealSigner.Range Q.signer α →
  (∀ i, Law.Calls Move.isOracle (A i) n) → Sends Move.isOracle A M → n + 1155 * M ≤ 2 ^ 256 →
  let B g := reduction Q C (atKey g C A); let bound := IdealSigner.bound Q.resharings Q.attempts α
  forgeryMany G Q C A ≤ ∑ g ∈ range G, bound (IdealSigner.toLattices Q.signer (B g)) + G * Q.extra (n + 39 * M) (2 * M) ∧
  forgeryMany G Q C A ≤ ∑ g ∈ range G, bound (IdealSigner.toForgery Q.signer (B g) + hashed (n + 39 * M) (2 * M) / 2 ^ 512) +
    G * Q.extra (n + 39 * M) (2 * M)
/-- The same, given the bound on the ideal signer. -/
def ManyComposes : Prop := IdealSigner.Classical → ManySecure
/-- **In numbers.** At the caps of `Small` the added terms stay below `G/2^71`. Each guess pays for all checks of the game, although
each check belongs to one key, so this term is loose by up to the factor `G`. -/
def ManySmall : Prop := ∀ (G : ℕ) (Q : Caps) n M, Q.names = 1 → Q.resharings ≤ 2 ^ 22 → Q.batches ≤ 2 ^ 55 → Q.attempts ≤ 2 ^ 60 →
  n + 41 * M ≤ 2 ^ 180 → G * Q.extra (n + 39 * M) (2 * M) ≤ G / 2 ^ 71
end MoulinUnaided

import Common.Threshold.Rounds
import Common.Threshold.Resources
import Common.Threshold.Statement.Votes
/-! # Key generation, resharing, adoption and signing meet the goals of blame

One toy over a group does all four tasks. Dealers send shares over ideal private channels, and Feldman commitments through
the coordinator. The takers check their shares, echo the commitments to each other, take the key, and send receipts to the
dealers. An old holder erases its share on receipts from a threshold of takers. A complaint gives a finding of two parties,
and a false commitment or a false share of a signature names one. Signing is Schnorr's scheme in two rounds.

*Limits.* The toy is a witness for the goals of a session and for nothing else.
* Unforgeability is not claimed. Dealers prove no knowledge of their secrets, so beside fewer than `T` honest takers a dealer
  that speaks last can choose the key and know its secret, with no complaint. Two rounds with one nonce fall to concurrent
  sessions.
* The error 0 rests on forced delivery. The coordinator has all private messages delivered between rounds. If the network
  could hold one share back, an honest taker would complain of an honest dealer, and the pair would be named.
* The findings are true under the excuse `movedAway`. Another coordinator can end a move at `T` takers, all but one of them
  corrupt. The old holders then erase, one honest party is left with a share, and honest parties that are named as silent
  count as rightly named.
* The whole new committee takes part, a session ends at its first finding, and one honest holder of a new key is promised.
  So the toy is not robust.
* A party keeps its private messages, so its erasure stops its use of a share and gives no forward secrecy. It relies on
  the game to start each run once. Commitments are sequences with no bound on their length.
* The positive claims show the adoption of a key that the same code made, under the same name or under another one. -/
noncomputable section
namespace Common.Threshold.Rounds.Keys
open Classical Finset Function Common Common.Threshold.Witness

/-- The generator of the group, the points of the parties, and how a party draws the coefficients of a polynomial. -/
structure Setting (F G : Type) (N : ℕ) where (b : G) (point : Fin N ↪ F) (coins : PMF (ℕ → F))
/-- A fault of the parties' code, for the controls: erase the old share while dealing or with no receipts, keep no share,
note no key, or show and use a share only on the link that made it. -/
inductive Flaw | none | eager | trusting | forgetful | mute | bound deriving DecidableEq
variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] {N : ℕ}
/-- A sharing is named by the run that made it. The rest of a command names the sharing in use, and the dealers of a move. -/
abbrev types (F G : Type) (N : ℕ) : Types :=
  { Id := Fin N, Card := Fin N, Pub := Unit, Key := G, Msg := ℕ, Sig := G × F, Aux := ℕ × Finset (Fin N), Token := ℕ }
/-- The value at `x` of the polynomial with the first `T` coefficients, in the field or in the group. -/
def valueAt {V : Type} [AddCommMonoid V] [Module F V] (T : ℕ) (a : ℕ → V) (x : F) : V := ∑ k ∈ range T, x ^ k • a k
/-- A private message: a share in a run, the commitments that the sender accepted in a run, or its receipt for the key that
a command gave it. -/
inductive Letter (F G : Type) (N : ℕ) | share (run : ℕ) (v : F) | echo (run : ℕ) (C : ℕ → G) | receipt (y : Command (types F G N))
inductive In (G : Type) (N : ℕ) | deals (C : Fin N → ℕ → G) | finish | erase | challenge (R : Fin N → G)
inductive Out (F G : Type) (N : ℕ)
  | quiet | ok | deal (C : ℕ → G) | complain (d : Fin N) | commit (R : G) | share (z : F)
  | view (h : Holding (types F G N)) (C : ℕ → G)
/-- What a party keeps: its private messages and, for each run, the command, the commitments that it accepted, its share,
the holding that the share serves, and a nonce. -/
structure Store (F G : Type) (N : ℕ) where
  inbox : List (Fin N × Letter F G N) := []
  job : ℕ → Option (Command (types F G N)) := fun _ => none
  view : ℕ → Option (ℕ → G) := fun _ => none
  value : ℕ → Option F := fun _ => none
  held : ℕ → Option (Holding (types F G N)) := fun _ => none
  nonce : ℕ → Option F := fun _ => none
/-- The dealers and the committee of a key generation or resharing, and the key that a resharing must keep. -/
def plan : Command (types F G N) → Option (Finset (Fin N) × Committee (types F G N) × Option G)
  | .keygen c _ => some (c.parties, c, none)
  | .reshare h c a => some (a.2, c, some h.key)
  | _ => none
variable (Φ : Setting F G N) (φ : Flaw)
/-- The Lagrange coefficient of party `j` in the set `P`. -/
def Setting.weight (P : Finset (Fin N)) (j : Fin N) : F := (Lagrange.basis P Φ.point j).eval 0
def Store.erase (s : Store F G N) (run : ℕ) : Store F G N :=
  { s with value := update s.value run none, held := update s.held run none }
/-- A reply with its notes, the new store, and the private messages to send. -/
abbrev Result (F G : Type) (N : ℕ) := (Out F G N × List (Note (types F G N))) × Store F G N × List (Fin N × Letter F G N)
def say (o : Out F G N) (s : Store F G N) : Result F G N := ((o, []), s, [])
/-- Deal the polynomial `a` to the committee: shares in private, commitments to the coordinator. -/
def dealing (run : ℕ) (c : Committee (types F G N)) (a : ℕ → F) (n : List (Note (types F G N))) (s : Store F G N) : Result F G N :=
  ((.deal fun k => a k • Φ.b, n), s, c.parties.toList.map fun j => (j, .share run (valueAt c.T a (Φ.point j))))
/-- What party `i` does in a run, with the coins `a` and the challenge `e`. -/
def react (i : Fin N) (run : ℕ) (x : Command (types F G N) ⊕ In G N) (a : ℕ → F) (e : F) (s : Store F G N) : Result F G N :=
  match x, s.job run with
  | .inl (.keygen c v), _ => dealing Φ run c a [] { s with job := update s.job run (some (.keygen c v)) }
  | .inl (.reshare h c v), _ => let s' := { s with job := update s.job run (some (.reshare h c v)) }
    if i ∉ v.2 then say .ok s' else match s.value v.1 with
      | some z => if s.held v.1 ≠ some h then say .quiet s' else
          let a := update a 0 (Φ.weight v.2 i * z)
          if φ = .eager then dealing Φ run c a [.erased h] (s'.erase v.1) else dealing Φ run c a [] s'
      | none => say .quiet s'
  | .inl (.sign r), _ => if s.held r.aux.1 = some r.share ∧ i ∈ r.signers ∧ (φ = .bound → r.aux.1.unpair.1 = run.unpair.1) then
      say (.commit (a 0 • Φ.b))
      { s with job := update s.job run (some (.sign r)), nonce := update s.nonce run (some (a 0)) } else say .quiet s
  | .inl (.other v), _ => match s.held v.1, s.view v.1 with
    | some h, some C => say (if φ = .bound ∧ v.1.unpair.1 ≠ run.unpair.1 then .quiet else .view h C) s
    | _, _ => say .quiet s
  | .inr (.deals C), some y => match plan y with
    | some (D, c, k) =>
      let Good (d : Fin N) (v : F) := (d, .share run v) ∈ s.inbox ∧ v • Φ.b = valueAt c.T (C d) (Φ.point i)
      if i ∉ c.parties ∨ (s.view run).isSome ∨ ∃ X ∈ k, (∑ d ∈ D, C d) 0 ≠ X then say .quiet s
      else if h : ∃ d ∈ D, ∀ v, ¬ Good d v then say (.complain h.choose) s
      else ((.ok, []), { s with view := update s.view run (some (∑ d ∈ D, C d)),
                                value := update s.value run (some (∑ d ∈ D, epsilon (Good d))) },
        c.parties.toList.map fun j => (j, .echo run (∑ d ∈ D, C d)))
    | none => say .quiet s
  | .inr .finish, some y => match plan y, s.view run, s.value run with
    | some (D, c, _), some C, some _ =>
      if h : ∃ d ∈ c.parties, (d, .echo run C) ∉ s.inbox then say (.complain h.choose) s
      else ((.ok, if φ = .mute then [] else [.key (C 0), .token run]),
        if φ = .forgetful then s.erase run else { s with held := update s.held run (some ⟨C 0, c⟩) },
        D.toList.map fun j => (j, .receipt y))
    | _, _, _ => say .quiet s
  | .inr .erase, some (.reshare h c v) =>
    let Has (d : Fin N) := (d, .receipt (.reshare h c v)) ∈ s.inbox
    if s.held v.1 ≠ some h then say .ok s
    else if 0 < c.T ∧ c.T ≤ #{d ∈ c.parties | Has d} ∨ φ = .trusting then ((.ok, [.erased h]), s.erase v.1, [])
    else if e : ∃ d ∈ c.parties, ¬ Has d then say (.complain e.choose) s else say .quiet s
  | .inr (.challenge R), some (.sign r) => match s.nonce run, s.value r.aux.1 with
    | some d, some z => if s.held r.aux.1 = some r.share ∧ R i = d • Φ.b then
        ((.share (d + Φ.weight r.signers i * e * z), [.release ()]), { s with nonce := update s.nonce run none }, [])
      else say .quiet s
    | _, _ => say .quiet s
  | _, _ => say .quiet s
/-- The input of the hash: the commitment of the group, the key and the message. -/
abbrev Hash (G : Type) := G × G × ℕ
def query (r : Request (types F G N)) (R : Fin N → G) : Hash G := (∑ j ∈ r.signers, R j, r.share.key, r.msg)
abbrev Queue (F G : Type) (N : ℕ) := List (Fin N × Fin N × Letter F G N)
abbrev Acts (F G : Type) (N : ℕ) := Prog (Hash G ⊕ Channel (Fin N) (Letter F G N)) (Two (fun _ => F) Channel.Ans)
def post (x : Channel (Fin N) (Letter F G N)) : Acts F G N x.Ans := .ask (.inr x) .ret
def sendAll : List (Fin N × Letter F G N) → Acts F G N Unit
  | [] => pure ()
  | m :: l => post (.send m.1 m.2) >>= fun _ => sendAll l
/-- The challenge, if the step answers one. -/
def hashing (x : Command (types F G N) ⊕ In G N) (y : Option (Command (types F G N))) : Acts F G N F := match x, y with
  | .inr (.challenge R), some (.sign r) => .ask (.inl (query r R)) .ret
  | _, _ => pure 0

/-- The scheme. A step reads the party's private messages, hashes for a challenge, reacts, and sends. -/
abbrev scheme : Scheme (types F G N) (Hash G) fun _ => F where
  In := In G N
  Out := Out F G N
  State := Store F G N
  Coins := ℕ → F
  Shared := Queue F G N × Queue F G N
  Ask := Channel (Fin N) (Letter F G N)
  Ans := Channel.Ans
  setup := pure ((), fun _ => {}, [], [])
  card _ i := i
  coins := Φ.coins
  step i run x a s := do
    let got ← post .recv
    let y := react Φ φ i run x a (← hashing x (s.job run)) { s with inbox := s.inbox ++ got }
    sendAll y.2.2
    pure (y.1, y.2.1)
  ideal := (Resource.channels true).serve
  verify _ X m s := (fun e => s.2 • Φ.b = s.1 + e • X) <$> call (s.1, X, m)

/-! ## The coordinator -/
/-- The number of sessions so far and, for each holding in use, the run that made it, its commitments and its holders. -/
structure Book (F G : Type) (N : ℕ) where
  (count : ℕ) (entry : Holding (types F G N) → Option (ℕ × (ℕ → G) × Finset (Fin N)))
variable {Φ φ}
abbrev Code (Φ : Setting F G N) (φ : Flaw) := Prog (Act (scheme Φ φ)) Act.Reply
abbrev Found (F G : Type) (N : ℕ) := List (Finding (types F G N))
/-- One round, in which each party of `P` gets `x`. -/
def ask (P : Finset (Fin N)) (run : ℕ) (x : Command (types F G N) ⊕ In G N) : Code Φ φ (Fin N → Option (Out F G N)) :=
  call (Act.round (S := scheme Φ φ) fun c : Fin N => if c ∈ P then some (run, x) else none)
/-- The network delivers the private messages, if `timely` holds. -/
def flush (timely : Bool) : Code Φ φ Unit := if timely then (fun _ => ()) <$> call (Act.net (S := scheme Φ φ) .flush) else pure ()
def silent (P : Finset (Fin N)) : Found F G N := P.toList.map fun c => ⟨{c}, true⟩
def guilty (P : Finset (Fin N)) : Found F G N := P.toList.map fun c => ⟨{c}, false⟩
/-- Each party of `P` owes `ok`. A complaint about a party of `D` gives a pair, and any other reply counts as silence. -/
def faults (P D : Finset (Fin N)) (o : Fin N → Option (Out F G N)) : Found F G N :=
  silent {c ∈ P | o c ≠ some .ok ∧ ∀ d ∈ D, o c ≠ some (.complain d)} ++
    ({x ∈ P ×ˢ D | o x.1 = some (.complain x.2)} : Finset _).toList.map fun x => ⟨{x.1, x.2}, false⟩
def dealt : Option (Out F G N) → Option (ℕ → G) | some (.deal C) => some C | _ => none
/-- The dealers `D` deal to the committee `c` on the command `y`, where each first commitment must pass `check`. The three
rounds give findings, or none and the commitments of the new sharing. -/
def move (timely : Bool) (run : ℕ) (y : Command (types F G N)) (D : Finset (Fin N)) (c : Committee (types F G N))
    (check : Fin N → G → Prop) : Code Φ φ (Found F G N × (ℕ → G)) := do
  let o ← ask (D ∪ c.parties) run (.inl y)
  let C d := (dealt (o d)).getD 0
  let f := silent {j ∈ D ∪ c.parties | if j ∈ D then dealt (o j) = none else o j ≠ some .ok} ++
    guilty {d ∈ D | dealt (o d) ≠ none ∧ ¬ check d (C d 0)}
  if f ≠ [] then return (f, 0)
  flush timely
  let f := faults c.parties D (← ask c.parties run (.inr (.deals C)))
  if f ≠ [] then return (f, 0)
  flush timely
  pure (faults c.parties c.parties (← ask c.parties run (.inr .finish)), ∑ d ∈ D, C d)
/-- Runs `p` on the book's entry for `h`, if the pool holds the key and reaches the threshold. -/
def using' (k : Book F G N) (h : Holding (types F G N)) (P : Finset (Fin N))
    (p : ℕ → (ℕ → G) → Code Φ φ (Verdict (types F G N) × Book F G N)) : Code Φ φ (Verdict (types F G N) × Book F G N) :=
  let x := (k.entry h).getD (0, 0, ∅)
  if P ⊆ x.2.2 ∧ h.com.T ≤ #P then p x.1 x.2.1 else pure ({ found := silent (P \ x.2.2) }, k)
/-- The session on a task, in the run `run`. The whole new committee takes part, or nothing is done. -/
def session (timely : Bool) (run : ℕ) (k : Book F G N) : Task (types F G N) → Code Φ φ (Verdict (types F G N) × Book F G N)
  | .keygen c Q => if Q ≠ c.parties ∨ #Q < c.T then pure ({}, k) else do
    let (f, C) ← move timely run (.keygen c (0, ∅)) Q c fun _ _ => True
    if f ≠ [] then pure ({ found := f }, k) else
      pure ({ key := some (C 0, Q) }, { k with entry := update k.entry ⟨C 0, c⟩ (some (run, C, Q)) })
  | .reshare h P c Q => using' k h P fun old C₀ => if Q ≠ c.parties ∨ #Q < c.T then pure ({}, k) else do
    let (f, C) ← move timely run (.reshare h c (old, P)) P c fun d X => X = Φ.weight P d • valueAt h.com.T C₀ (Φ.point d)
    if f ≠ [] ∨ C 0 ≠ h.key then pure ({ found := f }, k) else do
      flush timely
      pure ({ key := some (h.key, Q), found := faults P Q (← ask P run (.inr .erase)) },
        { k with entry := update (update k.entry h none) ⟨h.key, c⟩ (some (run, C, Q)) })
  | .adopt h P x => if ¬ P ⊆ h.com.parties ∨ #P < h.com.T ∨ P = ∅ then pure ({}, k) else do
    let o ← ask P run (.inl (.other (x, ∅)))
    let Shows c C := o c = some (.view h C) ∧ C 0 = h.key
    let f : Found F G N := silent {c ∈ P | ∀ C, ¬ Shows c C} ++
      ({y ∈ P ×ˢ P | ∃ C C', Shows y.1 C ∧ Shows y.2 C' ∧ C ≠ C'} : Finset _).toList.map fun y => ⟨{y.1, y.2}, false⟩
    if f ≠ [] then pure ({ found := f }, k) else pure ({ key := some (h.key, P) },
      { k with entry := update k.entry h (some (x, epsilon fun C => ∀ c ∈ P, Shows c C, P)) })
  | .prepare .. => pure ({}, k)
  | .sign h P m => using' k h P fun old C => do
    let r : Request (types F G N) := ⟨h, P, m, old, ∅⟩
    let o ← ask P run (.inl (.sign r))
    let Q := {c ∈ P | ∀ R, o c ≠ some (.commit R)}
    if Q ≠ ∅ then return ({ found := silent Q }, k)
    let R c := epsilon fun R => o c = some (.commit R)
    let o ← ask P run (.inr (.challenge R))
    let e : F ← call (Act.oracle (S := scheme Φ φ) (query r R))
    let z c := epsilon fun z => o c = some (.share z)
    pure ({ sig := some (∑ c ∈ P, R c, ∑ c ∈ P, z c)
            found := silent {c ∈ P | ∀ z, o c ≠ some (.share z)} ++ guilty {c ∈ P | o c = some (.share (z c)) ∧
              z c • Φ.b ≠ R c + (Φ.weight P c * e) • valueAt h.com.T C (Φ.point c)} }, k)
variable (Φ φ)
/-- The coordinator. It makes keys for, and moves keys to, each committee with a threshold above 0 that it can reach. -/
abbrev coordinator (timely : Bool := true) : Coordinator (scheme Φ φ) where
  Mem := Book F G N
  fresh := ⟨0, fun _ => none⟩
  lead _ s t k := session timely (Nat.pair s k.count) { k with count := k.count + 1 } t
  makes _ c := 0 < c.T ∧ c.T ≤ #c.parties
  moves _ c := 0 < c.T ∧ c.T ≤ #c.parties
  adopts := True
  excuses := movedAway fun run => run.unpair.1
/-- Adaptive or mobile corruption of `T - 1` parties of each committee, under a rule on steps. -/
def model (mobile : Prop := False) (rule : Log (scheme Φ φ) → Fin N → ℕ → Command (types F G N) ⊕ In G N → Prop := fun _ _ _ _ => True) :
    Model (scheme Φ φ) := { Model.adaptive (fun c => c.T - 1) with mobile := mobile, allows := rule }

/-! ## Claims -/
/-- The goal counts only if the last task is to sign. -/
def signing {S : Scheme (types F G N) (Hash G) fun _ => F} (win : ℕ → Goal S (List (Record S))) (s : ℕ) :
    Goal S (List (Record S)) := fun l g => do pure ((∃ r ∈ l.head?, ∃ h P m, r.task = .sign h P m) ∧ (← win s l g))
/-- **Blame in all tasks.** Let the rule allow the steps in the coordinator's runs. For all cheaters and all orders of tasks,
under adaptive and under mobile corruption, each finding names at most two parties and is true, and a task that fails
has such a finding. In signing, each finding names one party. A key that the coordinator announces was made for all
takers that were ready, and lists a clean holder. A finding of silence may name an honest party that was late, or whose
key another coordinator moved away. -/
def Blames : Prop := ∀ (F G : Type) [Field F] [AddCommGroup G] [Module F G] (N : ℕ) (Φ : Setting F G N) mobile rule
  (B : Cheaters (scheme Φ .none)) C n, (∀ w i run x, run.unpair.1 = B.name → rule w i run x) →
  let K := coordinator Φ .none; let M := model Φ .none mobile rule
  FixedAndRandom fun E => K.adv B M E C n (K.framed M 2) = 0 ∧ K.adv B M E C n (K.unexplained M {} 2) = 0 ∧
    K.adv B M E C n (signing (K.framed M 1)) = 0 ∧ K.adv B M E C n (signing (K.unexplained M {} 1)) = 0 ∧
    K.adv B M E C n (K.misled M fun _ => 1) = 0
/-- **The same in the form of a claim**, with no rule on steps and error 0. -/
def BlamesInForm : Prop := ∀ (F G : Type) [Field F] [AddCommGroup G] [Module F G] (N : ℕ) (Φ : Setting F G N) mobile,
  let K := coordinator Φ .none; let M := model Φ .none mobile
  FixedAndRandom fun E => K.Claims M (fun _ => 1) E [.framed 2, .unexplained {} 2] fun _ _ _ => 0
/-- A call that has the private messages delivered. -/
def delivers : Act (scheme Φ φ) → Bool | .net _ => true | _ => false
/-- **Rounds.** Key generation takes three rounds, resharing four, adoption one and signing two. Key generation also has the
private messages delivered twice, and resharing three times. -/
def Counts : Prop := ∀ (F G : Type) [Field F] [AddCommGroup G] [Module F G] (N : ℕ) (Φ : Setting F G N) φ s t k,
  let p := (coordinator Φ φ).lead () s t k
  p.Calls Act.isRound (match t with | .keygen .. => 3 | .reshare .. => 4 | .adopt .. => 1 | .prepare .. => 0 | .sign .. => 2) ∧
    p.Calls (delivers Φ φ) (match t with | .keygen .. => 2 | .reshare .. => 3 | _ => 0)

/-- The tasks so far with their verdicts, newest first. -/
abbrev History (F G : Type) (N : ℕ) := List (Task (types F G N) × Verdict (types F G N))
/-- The name of the sharing of `h` and its holders, as the verdicts of the coordinator `s` announce them. -/
def listed (s : ℕ) : History F G N → Holding (types F G N) → Option (ℕ × Finset (Fin N))
  | [], _ => none
  | (t, v) :: l, h => match v.key, t with
    | some (_, D), .adopt h' _ x => if h' = h then some (x, D) else listed s l h
    | some (X, D), t => if ∃ x ∈ t.new, h = ⟨X, x.1⟩ then some (Nat.pair s l.length, D)
        else if ∃ x ∈ t.old, x.1 = h then none else listed s l h
    | none, _ => listed s l h
/-- The task gives a key to a whole committee that bears its members of `C`, and uses a pool of announced holders. It adopts
a sharing by its name, and only of a holding that was never moved. -/
def InOrder (s : ℕ) (C : Finset (Fin N)) (l : History F G N) (t : Task (types F G N)) : Prop :=
  (∀ x ∈ t.new, x.2 = x.1.parties ∧ x.1.T ≤ #x.2 ∧ #(x.2 ∩ C) < x.1.T) ∧
    ∀ x ∈ t.old, ∃ e ∈ listed s l x.1, x.2 ⊆ e.2 ∧ x.1.com.T ≤ #x.2 ∧
      ∀ h P y, t = .adopt h P y → y = e.1 ∧ ∀ q ∈ l, ∀ P' c Q, q.1 ≠ .reshare h P' c Q
/-- The tasks follow the rule, and each task that makes, moves or adopts a key announced it for all who took part. -/
inductive Told (rule : History F G N → Task (types F G N)) : History F G N → Prop
  | nil : Told rule []
  | cons {l v} : Told rule l → (match rule l with
      | .keygen _ Q => ∃ X, v.key = some (X, Q) | .reshare h _ _ Q | .adopt h Q _ => v.key = some (h.key, Q)
      | _ => v.key = none) → Told rule ((rule l, v) :: l)
/-- Obedient cheaters that pick tasks by a rule on the history. -/
def following (name : ℕ) (rule : History F G N → Task (types F G N)) : Cheaters (scheme Φ φ) :=
  obedient name fun _ l => rule (l.map fun r => (r.task, r.verdict))
/-- The rule keeps the order, and after `n` tasks it asks a whole committee to sign. -/
def Orderly (s : ℕ) (C : Finset (Fin N)) (rule : History F G N → Task (types F G N)) (n : ℕ) : Prop := ∀ l, Told rule l →
  InOrder s C l (rule l) ∧ (l.length = n → ∃ h m, rule l = .sign h h.com.parties m)
/-- **The positive claim.** Beside obedient corrupt parties, a life that keeps the order has no finding and ends in a
signature. -/
def Serves : Prop := ∀ (F G : Type) [Field F] [AddCommGroup G] [Module F G] (N : ℕ) (Φ : Setting F G N) mobile C name rule n,
  Orderly name C rule n → let K := coordinator Φ .none; let M := model Φ .none mobile
  FixedAndRandom fun E => K.adv (following Φ .none name rule) M E C (n + 1) (K.served M {}) = 1
/-- Two key generations for `c`, a signature under the first key, its move to `c'`, its adoption there, and signatures. -/
def story (s : ℕ) (c c' : Committee (types F G N)) (m : ℕ) (l : History F G N) : Task (types F G N) :=
  let X := (l.getLast?.bind (·.2.key)).elim 0 (·.1)
  match l.length with
  | 0 | 1 => .keygen c c.parties
  | 2 => .sign ⟨X, c⟩ c.parties m
  | 3 => .reshare ⟨X, c⟩ c.parties c' c'.parties
  | 4 => .adopt ⟨X, c'⟩ c'.parties (Nat.pair s 3)
  | _ => .sign ⟨X, c'⟩ c'.parties m
/-- **The premise can be met.** The story keeps the order, so two key generations for one committee are no fault. -/
def StoryInOrder : Prop := ∀ (F G : Type) [Field F] [AddCommGroup G] [Module F G] (N s : ℕ) (C : Finset (Fin N))
  (c c' : Committee (types F G N)) m, c ≠ c' → (∀ x ∈ [c, c'], x.T ≤ #x.parties ∧ #(x.parties ∩ C) < x.T) →
  ∀ n, n = 2 ∨ 5 ≤ n → Orderly s C (story s c c' m) n
/-- **An instance.** Over the field of seven elements, with a generator and points that are not 0, a key goes from 2 of the
parties 0, 1, 2 to 3 of the parties 1, 2, 3 beside the corrupt party 1, and the whole story is served. -/
def StoryServed : Prop := ∃ Φ : Setting (ZMod 7) (ZMod 7) 4, Φ.b ≠ 0 ∧ (∀ j, Φ.point j ≠ 0) ∧ ∀ [Fact (Nat.Prime 7)] mobile,
  let K := coordinator Φ .none; let M := model Φ .none mobile
  FixedAndRandom fun E => K.adv (following Φ .none 0 (story 0 ⟨2, {0, 1, 2}, 0⟩ ⟨3, {1, 2, 3}, 0⟩ 0)) M E {1} 6 (K.served M {}) = 1
/-- The three kinds of task that make a key. -/
def making (t : Task (types F G N)) : Prop := ∃ c Q, t = .keygen c Q
def moving (t : Task (types F G N)) : Prop := ∃ h P c Q, t = .reshare h P c Q
def adopting (t : Task (types F G N)) : Prop := ∃ h P x, t = .adopt h P x
/-- **Each kind of task gives a key that signs.** In the story, the third session signs under a key that a key generation
made, and each session from the sixth on signs under a holding that a move made and an adoption made again. -/
def StoryServedAfter : Prop := ∀ (F G : Type) [Field F] [AddCommGroup G] [Module F G] (N : ℕ) (Φ : Setting F G N) mobile s
  (C : Finset (Fin N)) (c c' : Committee (types F G N)) m, c ≠ c' → (∀ x ∈ [c, c'], x.T ≤ #x.parties ∧ #(x.parties ∩ C) < x.T) →
  let K := coordinator Φ .none; let M := model Φ .none mobile; let B := following Φ .none s (story s c c' m)
  (FixedAndRandom fun E => K.adv B M E C 3 (K.servedAfter M {} making) = 1) ∧ ∀ n, ∀ kind ∈ [moving, adopting],
    FixedAndRandom fun E => K.adv B M E C (n + 6) (K.servedAfter M {} kind) = 1

/-- The holding that the first session made for `c`. -/
def eldest (c : Committee (types F G N)) (l : History F G N) : Holding (types F G N) := ⟨(l.getLast?.bind (·.2.key)).elim 0 (·.1), c⟩
/-- The tasks under the other name: a key generation, then signatures. -/
def abroad (c : Committee (types F G N)) (m : ℕ) (l : History F G N) : Task (types F G N) :=
  if l = [] then .keygen c c.parties else .sign (eldest c l) c.parties m
/-- The tasks at home, after `n` sessions under the name `other`: the adoption of that key, then signatures. -/
def home (other n : ℕ) (c : Committee (types F G N)) (m : ℕ) (l : History F G N) : Task (types F G N) :=
  if l.length = n then .adopt (eldest c l) c.parties (Nat.pair other 0) else .sign (eldest c l) c.parties m
/-- Obedient cheaters that let the same code lead `n` sessions under the name `other` first. -/
def handover (name other n : ℕ) (c : Committee (types F G N)) (m : ℕ) : Cheaters (scheme Φ φ) :=
  (coordinator Φ φ).twin name other n (fun _ l => abroad c m (l.map fun r => (r.task, r.verdict)))
    fun _ l => home other n c m (l.map fun r => (r.task, r.verdict))
/-- **A key passes to another coordinator.** The same code makes a key and signs under another name. This coordinator then
adopts the key and signs under the holding that it adopted, with no finding, beside obedient corrupt parties. -/
def ServesAfterHandover : Prop := ∀ (F G : Type) [Field F] [AddCommGroup G] [Module F G] (N : ℕ) (Φ : Setting F G N) mobile C
  name other n j (c : Committee (types F G N)) m, name ≠ other → c.T ≤ #c.parties → #(c.parties ∩ C) < c.T →
  let K := coordinator Φ .none; let M := model Φ .none mobile
  FixedAndRandom fun E => K.adv (handover Φ .none name other (n + 2) c m) M E C (j + 2) (K.servedAfter M {} adopting) = 1

/-! ## Controls -/
/-- **A key generation that notes no key, or whose private messages are not delivered, fails.** Nobody is corrupt or late. -/
def NoKeyFails : Prop := ∀ (F G : Type) [Field F] [AddCommGroup G] [Module F G] (N : ℕ) (Φ : Setting F G N) name
  (c : Committee (types F G N)), 0 < c.T → c.T ≤ #c.parties → ∀ x ∈ [(Flaw.mute, true), (.none, false)],
  let K := coordinator Φ x.1 x.2; let M := model Φ x.1
  FixedAndRandom fun E => K.adv (following Φ x.1 name fun _ => .keygen c c.parties) M E ∅ 1 (K.failed M {}) = 1
/-- The committee of one party, with a label. -/
def alone (label : ℕ) : Committee (types F G 1) := ⟨1, univ, label⟩
/-- The holding that the first session made. -/
def firstKey (l : History F G 1) : Holding (types F G 1) := ⟨(l.getLast?.bind (·.2.key)).elim 0 (·.1), alone 0⟩
/-- A network for one honest party. It carries each request and brings the reply, apart from the requests that `drop`
marks. Before a task it takes the steps `aside` as another coordinator. -/
def carrier {Φ : Setting F G 1} (drop : Input (scheme Φ φ) → Prop) (aside : History F G 1 → List (Input (scheme Φ φ)))
    (rule : History F G 1 → Task (types F G 1)) : Cheaters (scheme Φ φ) where
  σ := Unit
  name := 0
  first _ := ()
  pick l _ := let h := l.map fun r => (r.task, r.verdict)
    (fun _ => (rule h, ())) <$> (aside h).mapM fun x => call (Move.step (S := scheme Φ φ) 0 x.1 x.2)
  answer ask _ := match ask 0 with
    | some x => if drop x then pure (fun _ => none, ()) else (fun o => (fun _ => o.map (·.1), ())) <$> call (Move.step 0 x.1 x.2)
    | none => pure (fun _ => none, ())
/-- A key generation, then `n` resharings, then a signature under the first holding. -/
def thenSign (n : ℕ) (l : History F G 1) : Task (types F G 1) :=
  if l = [] then .keygen (alone 0) univ else if l.length ≤ n then .reshare (firstKey l) univ (alone 1) univ
  else .sign (firstKey l) univ 0
/-- The last session fails with nobody corrupt or late in it, has no true finding, and frames the party. -/
def Loses {Φ : Setting F G 1} (B : Cheaters (scheme Φ φ)) (n : ℕ) : Prop := let K := coordinator Φ φ; let M := model Φ φ
  FixedAndRandom fun E => K.adv B M E ∅ n (K.failed M {}) = 1 ∧ K.adv B M E ∅ n (K.unexplained M {} 2) = 1 ∧
    K.adv B M E ∅ n (K.framed M 2) = 1
/-- **A party that notes a key and keeps no share fails to sign.** -/
def ForgetfulLoses : Prop := ∀ (F G : Type) [Field F] [AddCommGroup G] [Module F G] (Φ : Setting F G 1),
  Loses .forgetful (carrier (Φ := Φ) .forgetful (fun _ => False) (fun _ => []) (thenSign 0)) 2
/-- **A party that erases as it deals loses the key in a resharing that fails.** The network drops the second round. -/
def EagerLoses : Prop := ∀ (F G : Type) [Field F] [AddCommGroup G] [Module F G] (Φ : Setting F G 1),
  Loses .eager (carrier (Φ := Φ) .eager (fun x => x.1 = Nat.pair 0 1 ∧ x.2.isRight) (fun _ => []) (thenSign 1)) 3
/-- **A party that erases on a coordinator's word loses the key.** Another coordinator starts a move, and tells the party to
erase at once. -/
def TrustingLoses : Prop := ∀ (F G : Type) [Field F] [AddCommGroup G] [Module F G] (Φ : Setting F G 1),
  Loses .trusting (carrier (Φ := Φ) .trusting (fun _ => False) (fun l => if l = [] then [] else
    [(Nat.pair 1 0, .inl (.reshare (firstKey l) (alone 1) (Nat.pair 0 0, univ))), (Nat.pair 1 0, .inr .erase)])
    (thenSign 0)) 2
/-- **A share that is bound to one link does not pass on.** Such a party acts as in the toy on each input that names no sharing
of another link. Yet after a key generation under another name the adoption fails, with nobody corrupt or late. -/
def BoundLoses : Prop := ∀ (F G : Type) [Field F] [AddCommGroup G] [Module F G] (Φ : Setting F G 1),
  (∀ i run x a e s, (∀ r, x = .inl (.sign r) → r.aux.1.unpair.1 = run.unpair.1) →
    (∀ v, x = .inl (.other v) → v.1.unpair.1 = run.unpair.1) → react Φ .bound i run x a e s = react Φ .none i run x a e s) ∧
  let K := coordinator Φ .bound; let M := model Φ .bound
  FixedAndRandom fun E => K.adv (handover Φ .bound 1 0 1 (alone 0) 0) M E ∅ 1 (K.failed M {}) = 1
end Common.Threshold.Rounds.Keys

import Refine.Nunatak.Statement.KeygenLinked
import Nunatak.Engine.Keygen.Statement.Bind
/-!
# The game of key generation on the public calls, with broadcasts bound by bind and checked

The honest parties are values of the crate's Listed, Bound and Keygen, and play new, round, bind, checked and finish under three
fixed and distinct identity keys. Round 0 has no authentication: the input of round 1 is any bytes. At round 2 the adversary gives the
corrupt party's reply, and names the run whose reply of round 1 by the other honest party is delivered, since the caller's
authentication binds that reply to its sender and not to a run. From round 3 on the input is any bytes, as in
Statement.KeygenGame, whose outside calls, tables and limits hold here too. The adversary may open an instance, which shows its
fresh string and its coins of ML-KEM. toBind runs it once as an adversary of the model's game Keygen.Bind, and each event of its
result and of the notes has the same chance there.

**The notes** are read off the bytes of the calls, and no party reads them. **Ideal:** the caller's authentication of a reply
of round 1, the digest that forms a party's own seed (starts and Listed are those of Statement.KeygenLinked), and that the parties hold the same identity keys and numbers in all runs. The hash of the digest is any fixed
function, and its collisions stay a term: the chance that two instances hash different bytes to one digest (Clash).
Statement.Collision takes it to a written finder of collisions, and no claim gives it a number. Each start draws new fresh strings and coins, so a seed that is used twice and a restored copy are outside,
and round 2 takes replies of these runs alone. The note of a passed check is also set where checked refuses a label or a length.
Gated says that keys come after the check. The second clause of Secure bounds nothing alone, since a win there is the adversary's
own guess, and the terms of the third are for F, with no step to KMAC. The import is left out, and Statement.JoinedBound puts
batches and signing on a key of this game.
-/
noncomputable section
namespace Refine.Nunatak.Keygen.Bound
open Classical Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol _root_.Nunatak.Engine.Keygen
open Function MeasureTheory
open Wire (world)
open Game (Tables Points Seen padLength broadcast senders Coded code padName linkMac mean Takes)
open Linked (Outside Identity Keyed called)
open Engine.Keygen.Bind (Note helloOf byFunction)

variable (B : Hashes)
/-- The digest of a run as a function of the roles and the broadcasts of round 0. -/
def digest (keys : Identity) (ρ : Roles) (hs : Party → Hello (kem B)) : Str64 :=
  read64 (B.sha (runInput (roleByte ρ) (identityKeys keys) (helloBytes B <| hs ·)))

/-! ## The game -/

/-- The adversary's moves. A delivery names the run src whose reply of round 1 goes with it. -/
inductive Move (B : Hashes) (Yb : Type)
  | start (roles : Roles)
  | deliver (k : ℕ) (i : Party) (z : Bytes) (src : Option ℕ)
  | share (k : ℕ) (i : Party)
  | batch (k : ℕ) (i p : Party) (x : Str64)
  | opens (k : ℕ) (i : Party)
  | oracle (z : Call field (kem B))
variable {B} {Yb : Type}
abbrev Move.Reply : Move B Yb → Type
  | .start _ => Unit
  | .deliver .. => Option Bytes
  | .share .. => Option Seen
  | .batch .. => Option Yb
  | .opens .. => Option (Str32 × (Party → (kem B).Coins))
  | .oracle z => z.Reply
variable (B) in
/-- A run: the table of Statement.KeygenLinked, and the note. -/
structure Table extends toLinked : Linked.Table B where (note : Note (kem B))
variable (B) in
/-- The runs, and whether a call did not return. -/
structure World where (runs : List (Table B)) (broke : Bool)
variable (c : Party)
variable (B) in
/-- What the input z of round 1 gives party i from the corrupt party and in the other honest party's place. -/
def heardIn (ρ : Roles) (i : Party) (z : Bytes) : Option (Msg field (kem B)) × Option (Hello (kem B)) :=
  let part (j : Party) := (senders ρ 0 i z j).getD []
  (some (broadcast B c ρ 0 i (part c)), helloOf (some (broadcast B (third i c) ρ 0 i (part (third i c)))))
variable (B) in
/-- What the corrupt party's reply z of round 1 gives: its ciphertexts, or a message of the other round if its head or length
is wrong, and its digest. -/
def boundIn (ρ : Roles) (i : Party) (z : Bytes) : Msg field (kem B) × Str64 :=
  (if 85 ≤ z.length ∧ z.take 21 = ascii "nunatak/keygen-bound" ++ [.ofNat 256 c] then broadcast B c ρ 1 i (z.drop 85)
    else .hello default, read64 (z.drop 21))
/-- The note after party i took z at step s and answered o. N gives the notes of all runs. -/
def noted (N : List (Note (kem B))) (n : Note (kem B)) (i : Party) (s : ℕ) (z : Bytes) (src : Option ℕ) (o : Option Bytes) :
    Note (kem B) :=
  if s = 0 then { n with own := update n.own i (o.map fun y => (read32 y, blocksAt y 32 (2 - i.val))) }
  else if s = 1 then
    let (bad, peer) := heardIn B c n.roles i z
    { n with
      peer := update n.peer i peer, digest := update n.digest i (o.map fun y => read64 (y.drop 21))
      heard := update n.heard i fun j => (if j = i then n.own i else if j = c then helloOf bad else peer).getD default }
  else if s = 2 ∧ n.digest i = some (read64 (z.drop 21)) ∧
      ((src.bind (N[·]?)).bind fun m => m.digest (third i c)) = some (read64 (z.drop 21)) then
    { n with passed := update n.passed i src }
  else n
variable (C : Outside B) (T : Tables B) (F : Str32 → Name → (Yb × Engine.Keygen.Wire.Link padLength) × KRec field) (keys : Identity)
/-- The runs without their digests and notes. -/
def World.plain (w : World B) : Game.World B := ⟨w.runs.map (·.toTable), w.broke⟩
/-- The honest parties. -/
def host : (m : Move B Yb) → World B → world.Prog (m.Reply × World B)
  | .start ρ, w => (fun r => ((), ⟨w.runs ++ r.2.runs.map fun t => ⟨⟨t, fun _ => none⟩, ρ, fun _ => none, fun _ => none,
      fun _ _ => default, fun _ => none, fun _ => none, fun _ => false⟩, w.broke || r.2.broke⟩)) <$>
      Linked.start C T keys ρ
  | .deliver k i z src, w => pure (match w.runs[k]? with
      | none => (none, w)
      | some t => match t.phase i with
        | .live x => if i = c ∨ 2 ^ 30 ≤ z.length then (none, w) else
          match called c C T keys t.toLinked i x z (((src.bind (w.runs[·]?)).bind fun u => u.sent 1 (third i c)).getD []) with
          | none => (none, { w with broke := true })
          | some (o, u) => (o, { w with runs := w.runs.set k ⟨u, noted c (w.runs.map (·.note)) t.note i x.step.val z src o⟩ })
        | _ => (none, w))
  | .share k i, w => (·.1, w) <$> Game.host C.toOutside T F c (.share k i) w.plain
  | .batch k i p x, w => (·.1, w) <$> Game.host C.toOutside T F c (.batch k i p x) w.plain
  | .opens k i, w => pure (match w.runs[k]? with
      | none => (none, w)
      | some t => if i = c then (none, w) else (some (t.fresh i, t.coins i),
        { w with runs := w.runs.set k { t with note := { t.note with opened := update t.note.opened i true } } }))
  | .oracle z, w => pure (T z, w)
abbrev Adversary (B : Hashes) (Yb α : Type) := Prog (Move B Yb) Move.Reply α
/-- A run of the game. -/
def play {α : Type} (A : Adversary B Yb α) : world.Prog (α × World B) := A.serve (host c C T F keys) ⟨[], false⟩
/-- The chance on the code of an event of the result and the notes. -/
def chance {α : Type} (E : α → List (Note (kem B)) → Prop) (A : Adversary B Yb α) : ℝ :=
  mean fun T => world.Pr ((fun r => E r.1 (r.2.runs.map (·.note))) <$> play c C T F keys A)

/-! ## The reduction to the model's game -/

abbrev Above (B : Hashes) (Yb : Type) :=
  Prog (Call field (kem B) ⊕ Engine.Keygen.Bind.Ask field (kem B) Yb) (Two Call.Reply Engine.Keygen.Bind.Ask.Reply)
def askModel (x : Engine.Keygen.Bind.Ask field (kem B) Yb) : Above B Yb x.Reply :=
  call (R := Two Call.Reply Engine.Keygen.Bind.Ask.Reply) (.inr x)
/-- One move, as an ask of the model's game. The relay reads bytes into values and writes the replies and their heads. -/
def relay : (m : Move B Yb) → List Game.Note → Above B Yb (m.Reply × List Game.Note)
  | .start ρ, N => do askModel (.start ρ); pure ((), N ++ [⟨ρ, fun _ => 0⟩])
  | .deliver k i z src, N => match N[k]? with
    | none => pure (none, N)
    | some n => if 2 ^ 30 ≤ z.length then pure (none, N) else do
      let s := n.stage i
      let (one, two) := (heardIn B c n.roles i z, boundIn B c n.roles i z)
      match ← askModel (.deliver k i (if s = 1 then one.1 else some two.1) one.2 two.2 src (senders n.roles (s - 1) i z)) with
      | none => pure (none, N)
      | some (out, d) => pure (some (d.elim [] (headOf i <| str64 ·) ++
          if s < 2 then (out (i + 1)).elim [] (·.elim (msgBytes B) id)
          else (List.finRange 3).flatMap fun j => (out j).elim [] (·.elim (msgBytes B) id)),
          N.set k { n with stage := update n.stage i (s + 1) })
  | .share k i, N => (fun o => (o.map fun sh => ((PK.of sh.key.1 sh.key.2).encode, .ofFn fun j => (modq (low sh.key.2) j).val,
      fun p => if p = i then ([], []) else (.ofFn fun j => ((sh.pieces p).1 j).val, .ofFn fun j => ((sh.pieces p).2 j).val)), N)) <$>
      askModel (.share k i)
  | .batch k i p x, N => (·, N) <$> askModel (.batch k i p x)
  | .opens k i, N => (fun o => (o.map fun y => (y.1.fresh, y.2), N)) <$> askModel (.opens k i)
  | .oracle z, N => (·, N) <$> call (R := Two Call.Reply Engine.Keygen.Bind.Ask.Reply) (.inl z)
/-- The adversary of the model's game. It runs the adversary on the code once, through relay. -/
def toBind {α : Type} (A : Adversary B Yb α) : Engine.Keygen.Bind.Adversary field (kem B) Yb α :=
  (Prod.fst <$> A.serve (relay c) [] : Above B Yb α)

/-! ## The claims -/

variable (B) in
/-- The bytes that party i hashed for its digest, by the note n. -/
def hashed (n : Note (kem B)) (i : Party) : Bytes := runInput (roleByte n.roles) (identityKeys keys) (helloBytes B <| n.heard i ·)
variable (B) in
/-- Two instances hashed different bytes to one digest. -/
def Clash (N : List (Note (kem B))) : Prop := ∃ n ∈ N, ∃ n' ∈ N, ∃ i i', (n.digest i).isSome ∧ (n'.digest i').isSome ∧
  hashed B keys n i ≠ hashed B keys n' i' ∧ B.sha (hashed B keys n i) = B.sha (hashed B keys n' i')
/-- **Every call returns.** -/
def Returns : Prop := Words64 → ∀ (B : Hashes) (C : Outside B) (T : Tables B) (Yb α : Type)
  (F : Str32 → Name → (Yb × Engine.Keygen.Wire.Link padLength) × KRec field) (c : Party) (keys : Identity) (A : Adversary B Yb α),
  Points B T → Keyed keys → world.Pr ((·.2.broke = true) <$> play c C T F keys A) = 0
/-- **Keys come after checked.** An honest party that has answered round 2 or keeps a share was given its own digest by both
other parties. -/
def Gated : Prop := Words64 → ∀ (B : Hashes) (C : Outside B) (T : Tables B) (Yb α : Type) [Fintype Yb] [Nonempty Yb]
  (F : Str32 → Name → (Yb × Engine.Keygen.Wire.Link padLength) × KRec field) (c : Party) (keys : Identity) (A : Adversary B Yb α),
  Points B T → Takes B → Game.Expands B F → Keyed keys →
  world.Pr ((fun r => ∃ t ∈ r.2.runs, ∃ i ≠ c, t.note.passed i = none ∧ match t.phase i with
    | .live x => 3 ≤ x.step.val | .kept _ => True | .stopped => False) <$> play c C T F keys A) = 0
/-- **The code is the model's game**, for each event. -/
def Carried : Prop := Words64 → ∀ (h : Coded) (B : Hashes) (C : Outside B) (Yb α : Type) [Fintype Yb] [Nonempty Yb]
  (F : Str32 → Name → (Yb × Engine.Keygen.Wire.Link padLength) × KRec field) (c : Party) (keys : Identity)
  (E : α → List (Note (kem B)) → Prop) (A : Adversary B Yb α), Takes B → Game.Expands B F → Keyed keys →
  chance c C F keys E A = Engine.Keygen.Bind.chance c (code h) (padName B) (linkMac B) F expandA (byFunction (digest B keys)) E (toBind c A)
/-- The reduction starts as many runs, and makes as many deliveries and calls of the oracles. -/
def Counted : Prop := ∀ (B : Hashes) (Yb α : Type) (c : Party) (A : Adversary B Yb α) (n d q : ℕ),
  A.Calls (· matches .start _) n → A.Calls (· matches .deliver ..) d → A.Calls (· matches .oracle _) q →
  (toBind c A).Calls (· matches .inr (.start _)) n ∧ (toBind c A).Calls (· matches .inr (.deliver ..)) d ∧
    (toBind c A).Calls Sum.isLeft q
open Engine.Keygen.Bind (Unbound Clean Wins onePair pair within loss) in
/-- **The check binds a run, and a clean pair realizes the ideal key generation.** An instance is given its own digest by the
corrupt party and by another instance than its one pair at most as often as two digests clash, plus n² / 2^255. A win on a named instance costs the
n² pairs. On a clean pair the code is the ideal key generation up to the terms of one run. -/
def Secure : Prop := Words64 → ∀ (h : Coded) (B : Hashes) (C : Outside B) (Yr Yb : Type) [Fintype Yr] [Nonempty Yr] [Fintype Yb]
  [Nonempty Yb] (rd : Yr → Yb) (F : Str32 → Name → (Yr × Engine.Keygen.Wire.Link padLength) × KRec field) (c : Party)
  (keys : Identity) (n d q : ℕ), Takes B → Game.Expands B F → Keyed keys →
  let (K, nm, Mac, F', dg) := (code h, padName B, linkMac B, Engine.Keygen.Wire.readBy rd F, byFunction (digest B keys))
  (∀ (α : Type) (A : Adversary B Yb α), A.Calls (· matches .start _) n → chance c C F' keys (fun _ => Unbound c) A ≤
    chance c C F' keys (fun _ => Clash B keys) A + n ^ 2 / 2 ^ 255) ∧
  (∀ A : Adversary B Yb ((ℕ × Party) × Prop), A.Calls (· matches .start _) n → chance c C F' keys (Wins c) A ≤
    ∑ k₁ ∈ Finset.range n, ∑ k₂ ∈ Finset.range n, Engine.Keygen.Wire.realPr K nm Mac F' c expandA
      (onePair c K nm Mac F' expandA dg (pair c k₁ k₂) (within (pair c k₁ k₂) (toBind c A))) +
    chance c C F' keys (fun _ => Clash B keys) A + n ^ 2 / 2 ^ 255) ∧
  ∀ (A : Adversary B Yb Prop) (J : Party → ℕ), A.Calls (· matches .deliver ..) d → A.Calls (· matches .oracle _) q →
    let A' := Engine.Keygen.Wire.through rd (onePair c K nm Mac F' expandA dg J (toBind c A))
    |chance c C F' keys (fun g N => g ∧ Clean c N J) A - idealPr F c expandA (Engine.Keygen.Wire.toLink K nm Mac F c A')| ≤
      loss c K nm Mac F expandA A' (d + 2) (q + 301 * d)

end Refine.Nunatak.Keygen.Bound

import Rime.Mldsa87.Model.Game
/-! # Rime at ML-DSA-87: the forgery game under adaptive corruption

Every party starts honest, and the adversary may corrupt parties between two steps. It wins only with fewer than c
corrupt parties, and the claims take c = T. The corrupt set of the world is not read. Nothing is erased: a corruption
shows the party's seed, every byte string that its code has drawn, its runs and its processes with what each keeps.
From then on the game refuses that party's moves.

The win is read with the parties that are corrupt at the end. The weak win asks that fewer than c parties are corrupt
or bound a session on the forged message, so some honest parties may have bound one. The released win is that of the
static game, on the notes of the parties honest at the end. The counts cover all parties' work, before corruption too.
Q_g bounds the runs of one party that is honest at the end and, for the weak win, bound no session on the message.
Unless least holds this party is the fixed h, so an adversary that corrupts h, or for the weak win has h bind the message,
does not win. The claims hold for both readings.

The reduction guess plays the static game with a guessed corrupt set. It runs the adversary once, and runs honest code
for the guessed parties until the adversary corrupts them. -/
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Model
open Classical Finset Function Shared.Games Common
variable {ρ : Row} {W : World ρ.n} {α : Type}

/-- The world W with another corrupt set and another party h. -/
abbrev recast (W : World ρ.n) (cs : Finset (Fin ρ.n) × Fin ρ.n) : World ρ.n := { W with C := cs.1, h := cs.2 }

namespace Adaptive
/-- The bytes of a drawn value, or the empty string if the value is no byte string. In Rime.Mldsa87.Witness.Adaptive.Spec,
Bytewise shows that honest code under drawn draws byte strings alone, and Coins that coin gives their bytes. -/
def coin {β : Type} (b : β) : Bytes := if h : ∃ n, β = B n then B.bytes (cast h.choose_spec b) else []
/-- The program p, which also returns the bytes of its draws. -/
def drawn {Q : Type} {R : Q → Type} : Prog Q R α → Prog Q R (α × List Bytes)
  | .ret a => .ret (a, [])
  | .draw p k => .draw p fun b => (fun r => (r.1, coin b :: r.2)) <$> drawn (k b)
  | .ask y k => .ask y fun r => drawn (k r)
/-- What a corruption shows: the party's seed, the bytes that it drew, its runs with their numbers, and its processes with
their numbers and what each keeps. -/
structure Secret (ρ : Row) (W : World ρ.n) where
  (seed : Key) (coins : List Bytes) (runs : List (ℕ × Option (Run (setting ρ W))))
  (procs : List (ℕ × Group (setting ρ W) × Held (setting ρ W) × Store ρ W))
/-- The moves of the static game, and the corruption of a party. -/
inductive Act (ρ : Row) (W : World ρ.n) | move (y : Move ρ W) | corrupt (i : Fin ρ.n)
/-- A move has its reply of the static game, and a corruption replies with the party's secret. -/
abbrev Act.Reply : Act ρ W → Type | move y => y.Reply | corrupt _ => Secret ρ W
/-- The parties corrupted so far, and the bytes that each party has drawn. -/
structure Side (ρ : Row) where (bad : Finset (Fin ρ.n)) (past : Fin ρ.n → List Bytes)
/-- It notes that the party j drew the bytes c. -/
def Side.note (B : Side ρ) (j : Fin ρ.n) (c : List Bytes) : Side ρ := { B with past := update B.past j (c ++ B.past j) }
/-- The state of the static game, with the corrupt parties and the drawn bytes. -/
abbrev State (ρ : Row) (W : World ρ.n) := Model.State ρ W × Side ρ
/-- The secret of the party i, which drew the bytes c. -/
def secret (s : Model.State ρ W) (c : List Bytes) (i : Fin ρ.n) : Secret ρ W :=
  ⟨s.seed i, c, ((List.range s.runs.length).zip s.runs).filterMap fun y => if y.2.1 = i then some (y.1, y.2.2) else none,
    ((List.range s.processes.length).zip s.processes).filterMap fun y =>
      if y.2.2.i = i then some (y.1, y.2.1, y.2.2, s.kept y.1) else none⟩
/-- The first step: it draws a seed for every party and shows all identity keys, since all parties start honest. -/
def opening : X (signer ρ W) (Keys ρ W × State ρ W) := do
  let seed ← sample (unif (Fin ρ.n → Key))
  let xi : Fin ρ.n → Option Key ← each ρ.n fun j => (H (T := signer ρ W) (.identity (seed j))).run
  let vk := fun j => (xi j).map fun y => (W.identity.gen y).1
  pure (vk, ⟨seed, vk, none, [], [], fun _ => ⟨fun _ => false, fun _ => none, fun _ => none⟩, []⟩, ⟨∅, fun _ => []⟩)
/-- The answers of the static game, with the parties corrupted so far in place of the world's corrupt set and with each
draw noted. Moves to the runs and processes of a corrupted party are refused too. A corruption shows the party's
secret and adds it to the corrupt set. -/
def answer (x : Tests) : (y : Act ρ W) → State ρ W → X (signer ρ W) (y.Reply × State ρ W)
  | .move (.name p), (s, B) => pure ((), if s.description = none ∧ p.name.length < 256 ∧ Injective p.keys ∧
      ∀ j ∉ B.bad, s.vk j = some (p.keys j) then ({ s with description := p }, B) else (s, B))
  | .move (.start j), (s, B) => match s.description with
    | some p => if j ∉ B.bad then
        (fun o => (o.1.map (·.1), ({ s with runs := s.runs ++ [(j, o.1.map (·.2))] }, B.note j o.2))) <$>
          drawn (round1 p (s.seed j) j).run
      else pure (none, (s, B))
    | none => pure (none, (s, B))
  | .move (.deliver m r), (s, B) => match s.description, s.runs[m]? with
    | some p, some (j, some a) => if j ∉ B.bad then
        (fun o => (o.1.map (·.1), ({ s with runs := s.runs.set m (j, o.1.bind (·.2)) }, B.note j o.2))) <$>
          drawn (round x p (s.seed j) j a r).run
      else pure (none, (s, B))
    | _, _ => pure (none, (s, B))
  | .move (.recover j r), (s, B) => match s.description with
    | some p => if j ∉ B.bad then
        (fun o => (o.1.isSome, ({ s with processes := s.processes ++ o.1.toList }, B.note j o.2))) <$> drawn (recover p (s.seed j) j r).run
      else pure (false, (s, B))
    | none => pure (false, (s, B))
  | .move (.ack j gid), (s, B) => if j ∉ B.bad then
      (fun o => (o.1, (s, B.note j o.2))) <$> drawn (sample (unif Key) >>= fun rnd => (identitySign (s.seed j) "ack" gid rnd).run)
    else pure (none, (s, B))
  | .move (.request m y), (s, B) => match s.processes[m]? with
    | some (g, a) => if a.i ∉ B.bad then
        (fun r => (r.1.1, ({ s with kept := update s.kept m r.1.2.1, log := r.1.2.2.map (g.gid, a.i, ·) ++ s.log },
          B.note a.i r.2))) <$> drawn ((session g a.toShare y (s.kept m)).via (a.answer (T := signer ρ W)))
      else pure (none, (s, B))
    | none => pure (none, (s, B))
  | .corrupt i, (s, B) => pure (secret s (B.past i) i, (s, { B with bad := insert i B.bad }))
/-- The counts hold on all runs and records. qG bounds the runs of a party outside D, which is h unless least holds. -/
def Within (k : Counts) (least : Prop) (D : Finset (Fin ρ.n)) (s : Model.State ρ W) : Prop :=
  s.runs.length ≤ k.qRun ∧ (∃ j ∉ D, (least ∨ j = W.h) ∧ s.runs.countP (·.1 = j) ≤ k.qG) ∧
  s.log.countP (·.2.2 matches .offer) ≤ k.qOff ∧ ∀ gid,
    (under (G := setting ρ W) s.log gid).countP (·.2 matches .commit) ≤ k.qC ∧ #(sessionIds (under (G := setting ρ W) s.log gid)) ≤ k.qS
/-- The input y is the pick of a released attempt: a party bound its session, and each signer outside B answered that
attempt with this pick. -/
def Released (B : Finset (Fin ρ.n)) (l : List (Fin ρ.n × Note (setting ρ W))) (y : Bytes) : Prop :=
  ∃ (S : SignerSet (setting ρ W)) (con : Dig) (k : ℕ),
    (∃ j msg, (j, .bind S con msg) ∈ l) ∧ ∀ j ∈ S.1, j ∉ B → ∃ pts, (j, .answer con pts) ∈ l ∧ (k, y) ∈ pts
/-- The parties that are corrupt or bound a session on msg under gid. -/
def spent (s : State ρ W) (gid : Dig) (msg : Bytes) : Finset (Fin ρ.n) :=
  s.2.bad ∪ univ.filter fun j => ∃ S con, (j, Note.bind S con msg) ∈ under (G := setting ρ W) s.1.log gid
/-- The condition of the win under gid, on the formatted message msg and the challenge input y. The weak win asks that
fewer than c parties are spent. The released win asks that fewer than c parties are corrupt and that y is not released
on the notes of the others. Both ask for the counts of Within, with the spent or the corrupt parties as D. -/
def Wins (c : ℕ) (k : Counts) (least : Prop) (weak : Bool) (s : State ρ W) (gid : Dig) (msg y : Bytes) : Prop :=
  if weak then #(spent s gid msg) < c ∧ Within k least (spent s gid msg) s.1
  else #s.2.bad < c ∧ ¬ Released s.2.bad (under (G := setting ρ W) (s.1.log.filter (·.2.1 ∉ s.2.bad)) gid) y ∧ Within k least s.2.bad s.1
/-- Check accepts the recovery data for the named description, the context has under 256 bytes, the signature verifies
with a challenge input y, and E holds of the group identifier, the message and y. -/
def judge (E : Dig → Bytes → Bytes → Prop) (f : Output ρ W) (s : Model.State ρ W) : X (signer ρ W) Bool :=
  s.description.elim (pure false) fun p => do
    (← (check p f.recoveryData).run).elim (pure false) fun g => do
      let msg := format f.ctx f.msg
      let a ← pointOf (fun y => call (Ora.f y)) g.pk msg f.sig
      pure (decide (f.ctx.length < 256 ∧ ∃ y ∈ a, E g.gid msg y))
/-- The verdict, with fewer than c parties corrupt. -/
def final (c : ℕ) (k : Counts) (least : Prop) (weak : Bool) (f : Output ρ W) (s : State ρ W) : X (signer ρ W) Bool :=
  judge (Wins c k least weak s) f s.1

variable (Φ : Face (signer ρ W))
/-- The replies to oracle calls, moves and corruptions. -/
abbrev Replies := Two Φ.Rep (Act.Reply (ρ := ρ) (W := W))
/-- An adversary that may corrupt parties. -/
abbrev Player (α : Type) := Keys ρ W → Prog (Φ.O ⊕ Act ρ W) (Replies Φ) α
/-- How the game answers a call: an oracle call through the face, and a move or corruption through answer. -/
def host (x : Tests) : (y : Φ.O ⊕ Act ρ W) → State ρ W → Prog Φ.Z Φ.V (Replies Φ y × State ρ W)
  | .inl o, s => (·, s) <$> Φ.shown o
  | .inr y, s => (answer x y s).via Φ.text
/-- The adaptive game on a face. -/
def game (x : Tests) (c : ℕ) (k : Counts) (least : Prop) (weak : Bool) : Game (Keys ρ W) (Replies Φ) (Output ρ W) :=
  .on Φ.ν (opening.via Φ.text) (host Φ x) fun f s => (final c k least weak f s).via Φ.text
/-- The chance of a win with fewer than c corruptions, with no cap on the adversary's calls. -/
def chance (x : Tests) (c : ℕ) (k : Counts) (least : Prop) (weak : Bool) (A : Player Φ (Output ρ W)) : ℝ :=
  (game Φ x c k least weak).chance A

/-- What the reduction keeps: seeds and identity keys, the description as the adversary sees it, each run and process with
its party and, for a guessed party, its state (none marks one of the game below), what the processes of guessed
parties keep, the parties that the adversary has corrupted, and the bytes that guessed parties drew. -/
structure Kept (ρ : Row) (W : World ρ.n) where
  (seed : Fin ρ.n → Key) (vk : Keys ρ W) (params : Option (Description (setting ρ W)))
  (runs : List (Fin ρ.n × Option (Option (Run (setting ρ W)))))
  (procs : List (Fin ρ.n × Option (Group (setting ρ W) × Held (setting ρ W)))) (kept : ℕ → Store ρ W) (gone : Finset (Fin ρ.n))
  (past : Fin ρ.n → List Bytes)
/-- It notes that the party j drew the bytes c. -/
def Kept.note (k : Kept ρ W) (j : Fin ρ.n) (c : List Bytes) : Kept ρ W := { k with past := update k.past j (c ++ k.past j) }
variable {Φ} (tr : (z : Ora (signer ρ W)) → Prog Φ.O Φ.Rep z.Ans)
/-- Honest code, run by the reduction on the oracles of the game below. -/
def here {β : Type} (p : X (signer ρ W) β) : Prog (Φ.O ⊕ Move ρ W) (Model.Replies Φ) β :=
  p.via fun z => (tr z).via fun o => call (Sum.inl o)
/-- A move passed to the game below. -/
def below (y : Move ρ W) : Prog (Φ.O ⊕ Move ρ W) (Model.Replies Φ) y.Reply := call (Sum.inr y)
/-- The number below of run or process m, if it is one of the game below. -/
def there {γ : Type} (l : List (Fin ρ.n × Option γ)) (m : ℕ) : ℕ := (l.take m).countP (·.2.isNone)
/-- The secret of a guessed party, from what the reduction keeps. -/
def Kept.secret (k : Kept ρ W) (i : Fin ρ.n) : Secret ρ W :=
  ⟨k.seed i, k.past i, ((List.range k.runs.length).zip k.runs).filterMap fun y => if y.2.1 = i then y.2.2.map (y.1, ·) else none,
    ((List.range k.procs.length).zip k.procs).filterMap fun y =>
      if y.2.1 = i then y.2.2.map fun v => (y.1, v.1, v.2, k.kept y.1) else none⟩
/-- How the reduction answers the adversary. It runs honest code for the guessed parties (the corrupt set of its world),
passes oracle calls and the moves of other parties down, and answers a corruption from what it keeps. It refuses the
moves of corrupted parties, except moves to the runs and processes of the game below, which it still passes down. -/
def reach (x : Tests) : (y : Φ.O ⊕ Act ρ W) → Kept ρ W → Prog (Φ.O ⊕ Move ρ W) (Model.Replies Φ) (Replies Φ y × Kept ρ W)
  | .inl o, k => (·, k) <$> call (Sum.inl o)
  | .inr (.corrupt i), k => pure (k.secret i, { k with gone := insert i k.gone })
  | .inr (.move (.name p)), k => if k.params = none ∧ p.name.length < 256 ∧ Injective p.keys ∧
      ∀ j ∉ k.gone, k.vk j = some (p.keys j) then (fun _ => ((), { k with params := p })) <$> below (.name p) else pure ((), k)
  | .inr (.move (.start j)), k => match k.params with
    | some p => if j ∈ k.gone then pure (none, k) else if j ∈ W.C then
        (fun o => (o.1.map (·.1), { k.note j o.2 with runs := k.runs ++ [(j, some (o.1.map (·.2)))] })) <$>
          here tr (drawn (round1 p (k.seed j) j).run)
      else (fun r => (r, { k with runs := k.runs ++ [(j, none)] })) <$> below (.start j)
    | none => pure (none, k)
  | .inr (.move (.deliver m r)), k => match k.params, k.runs[m]? with
    | some p, some (j, some (some a)) => if j ∈ k.gone then pure (none, k) else
        (fun o => (o.1.map (·.1), { k.note j o.2 with runs := k.runs.set m (j, some (o.1.bind (·.2))) })) <$>
          here tr (drawn (round x p (k.seed j) j a r).run)
    | some _, some (_, none) => (·, k) <$> below (.deliver (there k.runs m) r)
    | _, _ => pure (none, k)
  | .inr (.move (.recover j r)), k => match k.params with
    | some p => if j ∈ k.gone then pure (false, k) else if j ∈ W.C then
        (fun o => (o.1.isSome, { k.note j o.2 with procs := k.procs ++ o.1.toList.map fun v => (j, some v) })) <$>
          here tr (drawn (recover p (k.seed j) j r).run)
      else (fun b => (b, if b then { k with procs := k.procs ++ [(j, none)] } else k)) <$> below (.recover j r)
    | none => pure (false, k)
  | .inr (.move (.ack j gid)), k => if j ∈ k.gone then pure (none, k) else if j ∈ W.C then
      (fun o => (o.1, k.note j o.2)) <$> here tr (drawn (sample (unif Key) >>= fun rnd => (identitySign (k.seed j) "ack" gid rnd).run))
    else (·, k) <$> below (.ack j gid)
  | .inr (.move (.request m y)), k => match k.procs[m]? with
    | some (j, some (g, a)) => if j ∈ k.gone then pure (none, k) else
        (fun r => (r.1.1, { k.note j r.2 with kept := update k.kept m r.1.2.1 })) <$>
          here tr (drawn ((session g a.toShare y (k.kept m)).via (a.answer (T := signer ρ W))))
    | some (_, none) => (·, k) <$> below (.request (there k.procs m) y)
    | none => pure (none, k)
/-- The reduction's start: it draws a seed for every party, computes the identity keys of the guessed parties from theirs,
and shows the adversary all identity keys. -/
def start (vk : Keys ρ W) : Prog (Φ.O ⊕ Move ρ W) (Model.Replies Φ) (Keys ρ W × Kept ρ W) := do
  let seed ← sample (unif (Fin ρ.n → Key))
  let xi : Fin ρ.n → Option Key ← each ρ.n fun j => if j ∈ W.C then here tr (H (T := signer ρ W) (.identity (seed j))).run else pure none
  let vk' : Keys ρ W := fun j => if j ∈ W.C then (xi j).map fun y => (W.identity.gen y).1 else vk j
  pure (vk', ⟨seed, vk', none, [], [], fun _ => ⟨fun _ => false, fun _ => none, fun _ => none⟩, ∅, fun _ => []⟩)
/-- The reduction: it starts, runs the adversary once and answers it by reach. -/
def guess (x : Tests) (A : Player Φ (Output ρ W)) : Model.Player Φ (Output ρ W) := fun vk =>
  start tr vk >>= fun z => Prod.fst <$> (A z.1).serve (reach tr x) z.2
/-- The sets that the reduction may guess: those of c - 1 parties for the weak win, and those of fewer than c parties for
the released win. -/
def guesses (n c : ℕ) (weak : Bool) : Finset (Finset (Fin n)) :=
  if weak then univ.powersetCard (c - 1) else univ.filter (#· < c)
end Adaptive
end Rime.Mldsa87.MaskedForm.Model

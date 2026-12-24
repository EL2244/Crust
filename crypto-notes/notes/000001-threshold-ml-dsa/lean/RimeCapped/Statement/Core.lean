import RimeCapped.Statement.Game
/-! # One attempt at a time, and the front that leads there

Commitments and pads only put values in order. The *core* is the signer with that order built in. Its caller names the sum of the other
parties' pads before it sees the indices of a nonce modulo L, and names μ and both sums before it sees the top bits. The piece is one draw, and
a win needs it to pass the check. The *front* turns an adversary of the game into a caller of the core (Games 1, 3 and 5 of proofs/rime-capped.md). It
sends uniform strings at Commit and Refine, reads the other parties' seeds from its table of the hash, and writes its own pads at Open and at
Reveal. -/
noncomputable section
namespace RimeCapped
open Classical Finset Function Common Row
variable {ρ : Row}

namespace Core
/-- μ, and what the other parties add to the indices and to the refinement of an attempt. -/
structure Aim (ρ : Row) where (mu : Bytes) (up : ρ.Index) (fine : ρ.Fine)
/-- draw makes the attempt with the number att on the slot ℓ. Its base is what the others add to the indices modulo L, or none if it is not
known, and then the attempt is never refined. -/
inductive Call (ρ : Row)
  | hash (y : Bytes) | deal (rest : Vec 6 Fq) | books | slot | draw (ℓ : ℕ) (base : Option ρ.Low) | refine (j : ℕ) (e : Fin ρ.J)
  | reveal (j : ℕ) (aim : Option (Aim ρ)) | flag (j : ℕ) | release (j : ℕ) | close (ℓ : ℕ)
abbrev Call.Reply : Call ρ → Type
  | hash _ => Out | deal _ => Option (Vec 6 Fq) | books => Books ρ | slot | close _ => Unit | draw .. => Option (ρ.Low × ρ.Keys)
  | refine .. | flag _ => Bool | reveal .. => Option (ρ.Index × Option ρ.Fine) | release _ => Option (Vec 5 ℤ)
def Call.isHash : Call ρ → Bool | hash _ => true | _ => false
abbrev Player (ρ : Row) := Prog (Call ρ) Call.Reply Forgery
abbrev Caller (ρ : Row) := (Rho × Mat) × ρ.Samples → Player ρ
/-- The stages of an attempt. r is the refinement, and x.y the refined nonce. -/
inductive Stage (ρ : Row)
  | drawn | dropped | kept (e : Fin ρ.J) (I : Places ρ.m) (r : Vec 6 ℤ) | aimed (x : Ready ρ) | flagged (x : Ready ρ) | done
structure Attempt (ρ : Row) where (slot : ℕ) (base : Option ρ.Low) (keys : ρ.Keys) (y : Pair) (stage : Stage ρ)
/-- The vector t, the books, the attempts, each μ that an attempt was aimed at, and the inputs whose flag was sent set. -/
structure State (ρ : Row) where
  (key : Option (Vec 6 Fq)) (books : Books ρ) (attempts : ℕ → Option (Attempt ρ)) (aimed flagged : List Bytes)
def State.stage (s : State ρ) (j : ℕ) (u : Attempt ρ) (g : Stage ρ) : State ρ :=
  { s with attempts := update s.attempts j (some { u with stage := g }) }
variable (Λ : Laws ρ) (A : Mat) (x : Pair)
def answer : (c : Call ρ) → State ρ → P (c.Reply × State ρ)
  | .hash y, s => (·, s) <$> call y
  | .deal rest, s => let t := image A (whole x)
    pure (if s.key.isSome then (none, s) else (some t, { s with key := some (t + rest) }))
  | .books, s => pure (s.books, s)
  | .slot, s => pure ((), if s.books.MayOpen then { s with books := s.books.opened 1 } else s)
  | .close ℓ, s => pure ((), { s with books := s.books.closed {ℓ} })
  | .draw ℓ base, s => if s.key.isSome ∧ s.books.MayDraw ℓ then do
      let y ← sample (Λ.nonce A); let keys ← sample (unif ρ.Keys)
      pure (some (low (index (image A y)), keys), { s with
        books := s.books.drawn 1, attempts := update s.attempts s.books.att (some ⟨ℓ, base, keys, y, .drawn⟩) })
    else pure (none, s)
  | .refine j e, s => match s.attempts j with
    | some u@⟨_, some base, keys, y, .drawn⟩ => (places A (low (index (image A y)) + base) keys e).elim (pure (false, s.stage j u .dropped))
      fun I => (fun r => (r.isSome, s.stage j u (r.elim .dropped (.kept e I)))) <$> sample (Λ.finer A y I)
    | _ => pure (false, s)
  | .reveal j aim, s => match s.attempts j with
    | some u@⟨_, _, _, y, .drawn⟩ | some u@⟨_, _, _, y, .dropped⟩ => pure (some (index (image A y), none), s.stage j u .done)
    | some u@⟨_, _, _, y, .kept e I r⟩ => let k := index (image A y); let shown := some (k, some (steps I r))
      (aim.filter (·.mu.length = 64)).elim (pure (shown, s.stage j u .done)) fun aim => do
        let w := highs A e I (k + aim.up) (steps I r + aim.fine); let (_, c) ← challengeOf call aim.mu w
        pure (shown, { s.stage j u (.aimed ⟨I, (y.1, y.2 + r), aim.mu ++ w1Encode w, c⟩) with aimed := aim.mu :: s.aimed })
    | _ => pure (none, s)
  | .flag j, s => match s.attempts j with
    | some u@⟨_, _, _, _, .aimed v⟩ => do
      let b ← sample (if ρ.admits v.I v.c then Λ.accept (theta v.I v.c (real x) v.y) else pure false)
      pure (b, if b then { s.stage j u (.flagged v) with flagged := v.input :: s.flagged } else s.stage j u .done)
    | _ => pure (false, s)
  | .release j, s => match s.attempts j with
    | some u@⟨ℓ, _, _, _, .flagged v⟩ => pure (if s.books.MayAnswer ℓ then
        (some (v.y.1 + scale v.c (whole x).1), { s.stage j u .done with books := s.books.answered ℓ v.I v.c }) else (none, s))
    | _ => pure (none, s)
/-- In an approval win the forged μ is that of no aimed attempt. -/
def New (w : Win) (aimed flagged : List Bytes) (mu input : Bytes) : Prop := if w = .approval then mu ∉ aimed else input ∉ flagged
/-- The run on a given matrix and piece. -/
def run (w : Win) (a : Rho × Mat) (x : Pair) (B : Player ρ) : P Prop := do
  let (o, s) ← B.serve (answer Λ a.2 x) ⟨none, .empty, fun _ => none, [], []⟩
  s.key.elim (pure False) fun t => forged call (.of a t) o (New w s.aimed s.flagged)
/-- The chance of a win on one draw of the piece that passes the check, with the samples of D. -/
def chance (D : Draws ρ) (Λ : Laws ρ) (w : Win) (B : Caller ρ) : ℝ := Pr do
  let a ← sample (unif (Rho × Mat)); let x ← sample Λ.piece; let s ← sample D.samples
  pure (ρ.check x s ∧ (← run Λ w a x (B (a, s))))
end Core

namespace Front
variable (D : Draws ρ)
/-- What the front keeps of a session. stage is the number of the last step that passed, start is the number of its first attempt, and seeds
and seeds' are all seeds, if the table held them at Open and at Reveal. -/
structure Shadow (ρ : Row) where
  (stage : ℕ) (cm cm' : Dig) (sent : Fin ρ.K → ρ.Index) (first start : ℕ) (list : Fin ρ.T → Dig × Dig) (S : Fin ρ.K → ρ.Index)
  (seeds seeds' : Option (Fin ρ.T → Seed)) (lows : Fin ρ.T → LowPads ρ) (kept live : Fin ρ.K → Option ρ.Fine) (flags : Fin ρ.K → Bool)
structure State where
  (table : (c : Cell ρ) → Option (c.Ans D)) (key : Option (Vec 6 Fq)) (gid : Option Dig) (sessions : List (Option (Shadow ρ)))
abbrev Below (ρ : Row) := Prog (Core.Call ρ) Core.Call.Reply
abbrev Code := StateT (State D) (Below ρ)
def core (c : Core.Call ρ) : Code D c.Reply := (call c : Below ρ _)
def draw {β : Type} (p : PMF β) : Code D β := (sample p : Below ρ _)
/-- A draw inside a step that may fail. -/
def fresh {β : Type} (p : PMF β) : OptionT (Code D) β := OptionT.lift (draw D p)
def write (c : Cell ρ) (v : c.Ans D) : Code D Unit := modify fun s => { s with table := update s.table c (some v) }
/-- The table's value, which is drawn at the first call. -/
def look (c : Cell ρ) : Code D (c.Ans D) := do ((← get).table c).elim (do let v ← draw D (c.law D); write D c v; pure v) pure
/-- A seed and pads for each party: those of a call that returned its digest, and for the party i its seed sd with no pads. -/
def found {α : Type} [Zero α] (i : Fin ρ.T) (sd : Seed) (gave : Fin ρ.T → Seed → α → Prop) : Option (Fin ρ.T → Seed × α) :=
  if h : ∀ l, l ≠ i → ∃ x : Seed × α, gave l x.1 x.2 then some fun l => if hl : l = i then (sd, 0) else (h l hl).choose else none
/-- The session is taken if its last step has the number n. If the step fails, the session is gone and its slots close. -/
def take {β : Type} (h n : ℕ) (step : Shadow ρ → Dig → OptionT (Code D) (β × Shadow ρ)) : Code D (Option β) := do
  let s ← get; let u := (s.sessions.getD h none)
  let r ← OptionT.run do let u ← need u; test (u.stage = n); step u (← need s.gid)
  modify fun s => { s with sessions := s.sessions.set h (r.map (·.2)) }
  if r.isNone then
    discard (each ρ.ns fun ℓ => (u.filter (2 ≤ ·.stage)).elim (pure ()) fun u => core D (.close (u.first + ℓ)))
  pure (r.map (·.1))
variable (i : Fin ρ.T) (a : Rho × Mat)
def answer : (m : Move ρ) → Code D (m.Reply D)
  | .hash y => core D (.hash y)
  | .ask c => look D c
  | .deal rest => do
    let t ← core D (.deal rest); modify fun s => { s with key := s.key <|> t.map (· + rest) }; pure t
  | .name gid => modify fun s => if s.key.isSome ∧ s.gid = none then { s with gid := gid } else s
  | .commit => OptionT.run do
    let _ ← need (← get).gid
    let _ ← need (every (← (each ρ.K fun _ => draw D (D.nonce a.2 <$> D.coins) : Code D _)))
    test (¬ (← fresh D D.short) ∧ ¬ (← fresh D D.short'))
    let r ← fresh D (unif (Dig × Dig × (Fin ρ.K → ρ.Index)))
    modify fun s => { s with
      sessions := s.sessions ++ [some ⟨1, r.1, r.2.1, r.2.2, 0, 0, 0, 0, none, none, 0, fun _ => none, fun _ => none, fun _ => false⟩] }
    pure r
  | .open h list S => take D h 1 fun u gid => do
    let b ← core D .books
    test (list i = (u.cm, u.cm') ∧ b.att + ρ.K ≤ ρ.Qa ∧ b.Holds ρ.ns)
    let vw ← look D (.view gid list S); let sd ← fresh D (unif Seed); let T := (← get).table
    let others := found i sd fun l x p => T (.low gid l x) = some ((list l).1, some p)
    discard (each ρ.ns fun _ => core D .slot : Code D _)
    let r ← need (every (← (each ρ.K fun j => core D (.draw (b.next + j % ρ.ns)
      (others.map fun o => low (S j) - low (u.sent j) - ∑ l, (o l).2 j)) : Code D _)))
    write D (.low gid i sd) (u.cm, some fun j => low (u.sent j) - (r j).1)
    let seeds := others.map fun o l => (o l).1
    discard (each ρ.K fun j => seeds.elim (pure ()) fun sds => write D (.order vw sds j) (r j).2 : Code D _)
    pure (sd, { u with stage := 2, first := b.next, start := b.att, list := list, S := S, seeds := seeds })
  | .refine h sds es => take D h 2 fun u gid => do
    let lows ← each _ fun l => do let x ← look D (.low gid l (sds l)); test (x.1 = (u.list l).1); need x.2
    test (u.seeds = some sds)
    let kept ← (each _ fun j => OptionT.run do
      test (← core D (.refine (u.start + j) (← need (es j)))); fresh D (unif ρ.Fine) : Code D _)
    pure (kept, { u with stage := 3, lows := lows, kept := kept })
  | .reveal h msg live => take D h 3 fun u gid => do
    test (∀ j, (live j).isSome → (u.kept j).isSome)
    let mu ← (digest (fun y => core D (.hash y)) (.of a (← need (← get).key)) msg : Code D _)
    let sd ← fresh D (unif Seed); let T := (← get).table
    let others := found i sd fun l x p => T (.high gid l x) = some ((u.list l).2, some p)
    let r ← need (every (← (each ρ.K fun j => core D (.reveal (u.start + j) (do
      let o ← others; let S' ← live j
      pure ⟨mu, u.S j - u.sent j - ∑ l ∈ univ.erase i, pad (u.lows l j) ((o l).2 j).1, S' - (← u.kept j) - ∑ l, ((o l).2 j).2⟩)) : Code D _)))
    let spare ← fresh D (unif (Fin ρ.K → ρ.Fine))
    write D (.high gid i sd) (u.cm', some fun j => (fun p => (((u.sent j - (r j).1) p).val / ρ.L : ℕ),
      (do pure ((← u.kept j) - (← (r j).2))).getD (spare j)))
    pure (sd, { u with stage := 4, seeds' := others.map fun o l => (o l).1, live := live })
  | .sign h sds => take D h 4 fun u gid => do
    discard (each _ fun l => do let x ← look D (.high gid l (sds l)); test (x.1 = (u.list l).2); need x.2)
    test (u.seeds' = some sds)
    let flags ← (each _ fun j => if (u.live j).isSome then core D (.flag (u.start + j)) else pure false : Code D _)
    pure (flags, { u with stage := 5, flags := flags })
  | .respond h j => take D h 5 fun u _ => do test (u.flags j); pure (← OptionT.mk (core D (.release (u.start + j))), u)
  | .expire h => discard (take (β := Unit) D h 0 fun _ _ => failure)
end Front
/-- **The front.** It gets the samples of the one draw, and makes those of the earlier, failed draws by a search of its own. -/
def front (D : Draws ρ) (i : Fin ρ.T) (𝒜 : Adversary D) : Core.Caller ρ := fun (a, s) => do
  (← sample (D.search 64)).elim (pure ([], ⟨[], 0, fun _ => false⟩)) fun (_, checks) =>
    Prod.fst <$> (𝒜 (a, checks.dropLast ++ [s])).serve (Front.answer D i a) ⟨fun _ => none, none, none, []⟩
end RimeCapped

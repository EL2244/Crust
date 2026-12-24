import Common.Channels.Statement.Wire
import Common.Hardness
/-! # Pads, echoes and hash commitments realize the board

Take any protocol over the ideal board, any static set of corrupt parties and any goal that reads the log of the game.
An adversary against the protocol on real messages gives one against the protocol over the board, which reaches the goal
as often, up to the advantage of one solver against the PRF under many keys, of one against the digest, and three
terms for guessed tags, guessed openings and colliding commitments. The simulator and both solvers run the adversary once. The solvers also run the protocol,
with its set-up and resources, and the model's test of steps, and the one against the PRF decides the goal, so their terms have content only where these are
cheap.

*Left out:* how the pairs get their keys (`Statement/Keys`), the first round of nonces that makes the names of sessions
unique, corruption during the game, goals that read the parties' states (key secrecy among them), and running time. The
simulator reads a corrupt party's committed value from the table of `G`, so quantum calls to `G` are left out too. Faults
of machines are left out as well. A party that is restored from a backup keeps its keys and forgets what it sent, so it
may use a pad twice, which shows the difference of two values.

*Losses.* The term for the PRF is the sum over the keys in use (`Statement/Prf`), up to one for each pair and key name, and
`Budget` bounds their number by `(2 b + 1) N n`. Searches that are written by choice run over tables that the solver itself keeps. -/
noncomputable section
namespace Common.Channels
open Classical Finset Function Common.Threshold Suite
variable {τ : Types} [LinearOrder τ.Id] {O O' α : Type} {RO : O → Type} {RO' : O' → Type} {ρ : Rounds τ.Id}
  {P : Protocol τ O RO ρ} {Γ : Suite ρ} {ora : (x : O) → Prog O' RO' (RO x)} {src : Γ.Source O' RO'}

/-! ## The two games -/
/-- The log without the channels' part of each message. -/
def plain (w : Log (P.onWire Γ ora src)) : Log P.onBoard := ⟨w.pub, w.events.map fun
  | .step i n x out notes => .step i n (x.map id (·.1)) out.1 notes | .corrupt i => .corrupt i⟩
/-- The model on real messages has the rules of `M` on that log, and no corruption during the game, whatever `M` allows. -/
def wired (M : Model P.onBoard) : Model (P.onWire Γ ora src) :=
  { tolerates := M.tolerates, mobile := M.mobile, allows := fun w i n x => M.allows (plain w) i n (x.map id (·.1)) }
/-- A goal that reads the log alone. -/
abbrev LogGoal (P : Protocol τ O RO ρ) (α : Type) := α → Log P.onBoard → Prog O RO Prop
def LogGoal.onBoard (win : LogGoal P α) : Goal P.onBoard α := fun a g => win a g.log
def LogGoal.onWire (win : LogGoal P α) : Goal (P.onWire Γ ora src) α := fun a g => (win a (plain g.log)).via ora
/-- The real protocol: the oracles themselves, and the PRF under a uniform key for each handle. -/
abbrev Real (P : Protocol τ O RO ρ) (Γ : Suite ρ) := P.onWire Γ (fun x => call x) Γ.keyed

/-! ## The simulator -/
/-- It keeps each honest party's channel state, the table of `G` with the named keys, a random function for tags, the
honest parts of the messages shown at each view, and each party's pad with its corrupt peers in a check. -/
structure Sim (Γ : Suite ρ) where
  (loc : τ.Id → Γ.Local) (net : Γ.Net) (tags : Γ.Handle × Γ.Input → Option Γ.Stream)
  (shown : Γ.View → τ.Id → Option ρ.V) (opened : Γ.View → τ.Id → Option ρ.D) (side : ρ.At → τ.Id → ρ.D)
def Sim.init : Sim Γ := ⟨fun _ => .init Γ, .init Γ, fun _ => none, fun _ _ => none, fun _ _ => none, fun _ _ => 0⟩
/-- A random function of the handle and the input, with the view not hashed. -/
def Suite.random (Γ : Suite ρ) : Γ.Source O' RO' :=
  ⟨Γ.Handle × Γ.Input → Option Γ.Stream, fun _ => none, fun h x T => lookup T (h, x)⟩
variable (bad : τ.Id → Prop)
/-- Programs that look at the board. -/
abbrev Looks (ρ : Rounds τ.Id) := Prog (Look ρ) (Look.Ans ρ)
/-- Runs channel code of party `i` on the simulator's tables. -/
def Sim.run {β : Type} (s : Sim Γ) (c : Option τ.Id) (p : Γ.Code β) : Looks ρ (β × Sim Γ) :=
  (fun r => (r.1, { s with net := r.2.1, tags := r.2.2 })) <$> p.serve (serve Γ.random bad c) (s.net, s.tags)
def look (x : Look ρ) : Looks ρ x.Ans := .ask x .ret
/-- The honest part of a padded message. It is uniform, but for the last honest party to show one at the view, whose part
makes up the honest sum that the board shows. -/
def part {M : Type} [AddCommGroup M] [Fintype M] (i : τ.Id) (S : Finset τ.Id) (shown : τ.Id → Option M)
    (sum : Looks ρ (Option M)) : Looks ρ M :=
  let others := (honest bad S).erase i
  if ∀ j ∈ others, (shown j).isSome then (fun t => t.getD 0 - ∑ j ∈ others, (shown j).getD 0) <$> sum
  else sample (unif M)
/-- What the table of `G` opens the commitment `c` of party `j` to, or 0. -/
def extract (G : ρ.Cx × τ.Id × Γ.Rnd → Option (Γ.Fp × Γ.W)) (a : ρ.At) (j : τ.Id) (c : Γ.Com) : ρ.D :=
  if h : ∃ y, (∃ r, G (ρ.ctx a.1, j, r) = some y) ∧ y.1 = c.1 then (Γ.dec (c.2 - h.choose.2)).getD 0 else 0
/-- The corrupt parties' part of a check: what they committed to, and the honest parties' pads with them. -/
def Sim.offer (s : Sim Γ) : Γ.Proof → Option (ρ.At × ρ.D)
  | .commitments a L _ => some (a, ∑ j ∈ a.2.filter bad, extract s.net.G a j (L j) + ∑ j ∈ honest bad a.2, s.side a j)
  | _ => none
/-- The message for an honest act, from its head. A commitment is uniform, and `G` is set to fit it at the opening. -/
def Sim.emit (i : τ.Id) (n : ℕ) (e : Γ.Proof) (s : Sim Γ) (x : Act ρ Unit Unit) : Looks ρ (Γ.Msg × Sim Γ) :=
  let l := s.loc i; let set (l : Γ.Local) (s : Sim Γ) : Sim Γ := { s with loc := update s.loc i l }
  match x with
  | .send a _ => if ρ.Member i a ∧ ¬ l.sent a then do
      let v := (a, l.hist n)
      let (z, s) ← s.run bad i (zeroShare i (·.1) .pad v (a.2.filter bad))
      let m ← part bad i a.2 (s.shown v) (look (.sum a))
      pure (.padded (m + z), set (l.after i n e x) { s with shown := put s.shown v i m })
    else pure (.none, s)
  | .commit a _ => if ρ.Member i a ∧ ¬ l.used (ρ.ctx a.1) then do
      let (z, s) ← s.run bad i (zeroShare i (·.2.1) .check (a, l.hist n) (a.2.filter bad))
      let c ← sample (unif Γ.Com)
      let (ts, s) ← s.run bad i (tagsTo i (.commitment c) (a, l.hist n) a.2)
      pure (.commitment c ts, set (l.vow n a c default) { s with side := update s.side a (update (s.side a) i z) })
    else pure (.none, s)
  | .release a => match l.own a with
    | some (h, c, _) => do
      let m ← part bad i a.2 (s.opened (a, h)) (look (.check a))
      let r ← sample (unif Γ.Rnd)
      let s := { s with opened := put s.opened (a, h) i m
                        net.G := update s.net.G (ρ.ctx a.1, i, r) (some (c.1, c.2 - Γ.enc (m + s.side a i))) }
      let l := { l.after i n e x with own := update l.own a (some (h, c, r)) }
      let (ts, s) ← s.run bad i (tagsTo i (.opening r) (a, l.hist n) a.2)
      pure (.opening r ts, set l s)
    | none => pure (.none, s)
  | .passes a => let l := l.after i n e x
    if i ∈ a.2 then (fun r => (.passed r.1, set l r.2)) <$> s.run bad i (tagsTo i .passed (a, l.hist n) (ρ.watchers a.1))
    else pure (.none, set l s)
  | x => pure (.none, set (l.after i n e x) s)
/-- Tests a reply as party `i` would, and makes the offer to the board. -/
def Sim.hear (i : τ.Id) (e : Γ.Proof) (s : Sim Γ) : Looks ρ (Prop × Sim Γ) := do
  let ((ok, l), s) ← s.run bad i (Suite.hear i (s.loc i) e)
  look (.offer i (if ok then s.offer bad e else none) (if ok then e.passes else none))
  pure (ok, { s with loc := update s.loc i l })
abbrev Moves (P : Protocol τ O RO ρ) := Prog (Move P.onBoard) Move.Reply
/-- The adversary looks in its own name, which the game never refuses. -/
def looking {β : Type} (p : Looks ρ β) : Moves P β := p.via fun x =>
  .ask (.ideal none (.inr (.inr x))) fun r => .ret (r.getD (Board.look (fun _ => False) x (.init ρ)).1)
/-- How the simulator answers a move of the real game. It tests the reply before a step, and makes the messages after it.
A refused step leaves its own state as it was, and the next step makes a new offer. -/
def Sim.answer (b : ℕ) : (x : Move (Real P Γ)) → Sim Γ → Moves P (x.Reply × Sim Γ)
  | .oracle x, s => .ask (.oracle x) fun r => .ret (r, s)
  | .corrupt _, s => pure (none, s)
  | .ideal c (.inl y), s => .ask (.ideal c (.inl y)) fun r => .ret (r, s)
  | .ideal c (.inr y), s =>
    if ∀ i ∈ c, bad i then (fun r => (some r.1, r.2)) <$> looking (s.run bad c (.ask y .ret)) else pure (none, s)
  | .step i n x, s => do
    let e := x.elim (fun _ => .none) (·.2)
    let (_, s') ← looking (s.hear bad i e)
    let some (out, notes) ← (.ask (.step i n (x.map id (·.1))) .ret : Moves P _) | pure (none, s)
    let (msgs, s') ← looking do emitAll (Sim.emit bad i n e) ((← look .heads).take b) s'
    pure (some ((out, msgs), notes), s')
/-- The simulator, for steps of `b` acts at most. -/
def simulator (b : ℕ) (A : Adversary (Real P Γ) α) : Adversary P.onBoard α := fun w =>
  Prod.fst <$> (A (w.1, fun i => (w.2 i).map (·, .init Γ))).serve (Sim.answer (fun i => (w.2 i).isSome) b) .init

/-! ## The solvers -/
/-- The same move in the game where the oracles and the streams are reached in another way. -/
def carry : (x : Move (Real P Γ)) → Prog (Move (P.onWire Γ ora src)) Move.Reply x.Reply
  | .oracle x => (ora x).via fun y => .ask (.oracle y) .ret
  | .step i n x => .ask (.step i n x) .ret
  | .corrupt _ => pure none
  | .ideal c x => .ask (.ideal c x) .ret
/-- The real game, with the streams of honest pairs left open as calls. -/
def openGame (M : Model P.onBoard) (C : Finset τ.Id) (win : LogGoal P α) (A : Adversary (Real P Γ) α) :
    Prog (O ⊕ Γ.Handle × Γ.Input) (Two RO fun _ => Γ.Stream) Prop :=
  (wired (ora := fun x => .ask (.inl x) .ret) (src := ⟨Unit, (), fun h x _ => .ask (.inr (h, x)) fun y => .ret (y, ())⟩) M).game
    C win.onWire fun w => (A w).via carry
/-- Answers by `F` under a uniform key for each handle. -/
def underKeys {H K X Y : Type} [Fintype K] [Nonempty K] (F : K → X → Y) :
    (c : O ⊕ H × X) → (H → Option K) → Prog O RO (Two RO (fun _ => Y) c × (H → Option K))
  | .inl y, T => (·, T) <$> call y
  | .inr y, T => (fun r => (F r.1 y.2, r.2)) <$> lookup T y.1
/-- A PRF under many keys: tell `F` under a uniform key for each handle from a random function of handle and input. -/
def prfMany {H K X Y : Type} [Fintype K] [Nonempty K] [Fintype Y] [Nonempty Y] (E : Env O RO) (F : K → X → Y)
    (D : Prog (O ⊕ H × X) (Two RO fun _ => Y) Prop) : ℝ :=
  E.Pr (Prod.fst <$> D.serve (underKeys F) fun _ => none) - E.Pr (aside (fun _ => unif Y) D)
section
variable (D : Prog (O ⊕ Γ.Handle × Γ.Input) (Two RO fun _ => Γ.Stream) Prop)
/-- Hashes the view of each input and asks the challenge. -/
def toPrf : Prog (O ⊕ Γ.Handle × Label Γ.Fp Γ.W Γ.Rnd × τ.Id × τ.Id × Γ.Dig) (Two RO fun _ => Γ.Stream) Prop :=
  D.via fun | .inl y => .ask (.inl y) .ret | .inr y => .ask (.inr (y.1, Γ.hashed y.2)) .ret
/-- Answers by a random function of the unhashed input, and returns two views that it met with one digest. -/
def toCollision (v₀ : Γ.View) : Prog O RO (Γ.View × Γ.View) := do
  let (_, T) ← D.serve (keeps fun _ => unif Γ.Stream) fun _ => none
  let Met (v : Γ.View) := ∃ x, T x ≠ none ∧ x.2.2.2.2 = v
  pure (if h : ∃ p : Γ.View × Γ.View, Met p.1 ∧ Met p.2 ∧ p.1 ≠ p.2 ∧ Γ.digest p.1 = Γ.digest p.2 then h.choose else (v₀, v₀))
end

/-! ## The claim -/
/-- The adversary makes `n` steps and `q` calls of `G` at most, and a step makes `b` acts at most. -/
structure Budget (P : Protocol τ O RO ρ) (Γ : Suite ρ) (A : Adversary (Real P Γ) α) (n q b : ℕ) : Prop where
  steps : ∀ w, (A w).Calls (· matches .step ..) n
  hashes : ∀ w, (A w).Calls (· matches .ideal _ (.inr (.G ..))) q
  acts : ∀ i k x c s, (P.step i k x c s).Calls Sum.isRight b
/-- Guessed tags, guessed openings and colliding commitments, for `t` calls of `G` in all. `Figure` in `Statement/Digest`
gives the number at real sizes. -/
def guesses (Γ : Suite ρ) (n q b : ℕ) : ℝ := let t : ℝ := q + n * (b + ρ.N)
  n * ρ.N / Fintype.card Γ.Tag + 2 * t ^ 2 / Fintype.card Γ.Rnd + 2 * t ^ 2 / Fintype.card Γ.Fp
/-- **Real channels realize the board.** -/
def Realizes : Prop := ∀ (τ : Types) [LinearOrder τ.Id] (O α : Type) (RO : O → Type) (ρ : Rounds τ.Id)
  (P : Protocol τ O RO ρ) (Γ : Suite ρ) (M : Model P.onBoard) (E : Env O RO) (C : Finset τ.Id) (win : LogGoal P α)
  (A : Adversary (Real P Γ) α) (n q b : ℕ) (v₀ : Γ.View), Budget P Γ A n q b → let D := openGame M C win A
  (wired M).adv E C win.onWire A ≤ M.adv E C win.onBoard (simulator b A) + prfMany E Γ.F (toPrf D) +
    collision E (fun v => pure (Γ.digest v)) (toCollision D v₀) + guesses Γ n q b
end Common.Channels

import RimeCapped.Levers.Statement.Any.Rows
import RimeCapped.Levers.Witness.Claims
/-! # Any T of N, witnesses: watching a run, and a caller that plays the coordinator and the corrupt signers -/
noncomputable section
namespace RimeCapped.Levers.Any.Wit
open Classical Finset Function Common Levers.Row
open RimeCapped.Any (nearest Tag Masked)
open RimeCapped.Wit (combine reached nothing)
variable {G : Sharing} {α β : Type} (D : Draws G)

/-! ## Watching a run -/
abbrev Lead := Prog (Move G) (Move.Reply D)
abbrev Host := Rho × Mat → Key G → (m : Move G) → State G → Code D (m.Reply D × State G)
/-- The end of a run: the matrix, the key, the samples of the checks, the caller's result, and the state of the holders. -/
structure View (G : Sharing) (α : Type) where (a : Rho × Mat) (key : Key G) (checks : Checks G) (out : α) (state : State G)
/-- The chance of the event E in the game of Levers/Statement/Any/Game with the host h in the place of the holders. -/
def odds (h : Host D) (𝒜 : Input G → Lead D α) (E : View G α → Code D Prop) : ℝ :=
  Pr <| aside (V' := Two (Cell.Ans D) Keyed.Ans) (fun | .inl c => c.law D | .inr c => c.law) <| show Code D Prop from do
    let a ← sample (unif (Rho × Mat)); let key ← sample D.key; let checks ← sample D.checks
    let (o, s) ← (𝒜 (a, key.shown, checks)).serve (h a key) ⟨none, none, [], fun _ => .empty, [], []⟩
    E ⟨a, key, checks, o, s⟩
/-- The verifier accepts the result, and new holds of the challenge input. -/
def Verified (new : View G Forgery → (input : Bytes) → Prop) (v : View G Forgery) : Code D Prop :=
  v.state.key.elim (pure False) fun t => forged (Code.hash D) (.of v.a t) v.out fun _ input => new v input
/-- With the holders' own code as host, this is the chance of the game. -/
def Tied : Prop := ∀ (G : Sharing) (D : Draws G) w (𝒜 : Adversary D), chance D w 𝒜 = odds D (answer D) 𝒜 (Verified D fun v input =>
  v.key.Passes v.checks ∧ if w = .approval then v.out.1 ∉ v.state.approved else ¬ Released v.state.flags input)

/-! ## The caller as coordinator and as the corrupt signers -/
def ask (c : Cell G) : Lead D (c.Ans D) := call (Move.ask c)
def hash (y : Bytes) : Lead D Out := call (Move.hash y)
/-- The code of a corrupt party, run by the caller. Its tags and masks are left out, so they read as 0. -/
def byCode (p : Code D α) : Lead D α := p.via fun
  | .inl y => hash D y | .inr (.inl c) => ask D c | .inr (.inr (.own ..)) => sample (unif Dig) | .inr (.inr (.tag ..)) | .inr (.inr (.mask ..)) => pure 0
/-- The code of the game, with Commit open to each party. -/
def inside (a : Rho × Mat) (key : Key G) : (m : Move G) → State G → Code D (m.Reply D × State G)
  | .commit i, s => s.gid.elim (pure (none, s)) fun gid =>
    (fun r => (r.map (·.1), { s with sessions := s.sessions ++ (r.map fun r => (i, .committed r.2)).toList })) <$> (commit D i a.2 gid).run
  | m, s => answer D a key m s
/-- What the caller knows when a session begins. first is the number of sessions that the holders have so far. -/
structure Plan (G : Sharing) where (a : Rho × Mat) (shown : Key G) (t : Vec 6 Fq) (gid : Dig) (file : Bytes) (S : Signers G) (first : ℕ)
/-- The caller keeps one state for all corrupt signers. -/
abbrev Crew := StateT (State G) (Lead D)
/-- The number of the state of the signer at the place n, among those of the holders or among those of the corrupt signers. -/
def number (S : Signers G) (first : ℕ) (n : Fin G.ρ.T) : ℕ := (if S.at n ∈ G.C.1 then 0 else first) + #{m | m < n ∧ (S.at m ∈ G.C.1 ↔ S.at n ∈ G.C.1)}
variable (P : Plan G)
abbrev Plan.number : Fin G.ρ.T → ℕ := Wit.number P.S P.first
/-- A request to the signer at the place n. -/
def send (n : Fin G.ρ.T) (m : Move G) : Crew D (m.Reply D) := fun s =>
  if P.S.at n ∈ G.C.1 then byCode D (inside D P.a P.shown m s) else (·, s) <$> call m
/-- A round whose replies must all come. -/
def all [Inhabited β] (f : Fin G.ρ.T → Crew D (Option β)) : OptionT (Crew D) (Fin G.ρ.T → β) := do need (every (← (each _ f : Crew D _)))
/-- The requests of a session. -/
structure Asked (G : Sharing) where
  (list : Fin G.ρ.T → Dig × Dig) (sums : Fin G.ρ.K → G.ρ.Index) (sds sds' : Fin G.ρ.T → Seed) (es : Fin G.ρ.K → Option (Fin G.ρ.J))
  (live : Fin G.ρ.K → Option G.ρ.Fine) (tags : Fin G.ρ.T → Party G → Tag)
def viewed (r : Asked G) : Lead D Dig := do let fd : Dig ← ask D (.file P.gid P.file); ask D (.view P.gid fd P.S r.list r.sums)
/-- The sum less all pads and the keys of the attempt j, from public values. -/
def placed (r : Asked G) (j : Fin G.ρ.K) : OptionT (Lead D) (G.ρ.Low × G.ρ.Keys) := do
  let lows ← each _ fun n => do need (← ask D (.low P.gid (P.S.at n) (r.sds n))).2
  let vw ← viewed D P r
  pure (low (r.sums j) - ∑ n, lows n j, ← ask D (.order vw r.sds j))
/-- The offset u and the high bits of the pick of the attempt j, from public values. -/
def aimed (r : Asked G) (mu : Bytes) (j : Fin G.ρ.K) : OptionT (Lead D) (Vec 5 ℤ × Top) := do
  let e ← need (r.es j); let x ← placed D P r j; let v ← need (offer (G.ρ.offsets (P.a, P.t) P.file) x.1 x.2 e); let S' ← need (r.live j)
  let lows ← each _ fun n => do need (← ask D (.low P.gid (P.S.at n) (r.sds n))).2
  let pads ← each _ fun n => do need (← ask D (.high P.gid (P.S.at n) (r.sds' n))).2
  let a := position v.1 v.2 (r.sums j - ∑ n, pad (lows n j) (pads n j).1) (S' - ∑ n, (pads n j).2)
  let cs ← (challenges (hash D) mu v.2 a : Lead D _)
  let vw : Dig ← viewed D P r; let vw : Dig ← ask D (.view2 vw r.sds r.es); let vw : Dig ← ask D (.view3 vw mu r.live)
  let n ← need (pick cs (G.ρ.rate (P.a, P.t) v.2 a cs) (← ask D (.rank vw r.sds' j)))
  pure (G.ρ.off (P.a, P.t) P.file e (beta x.1), candidate v.2 a n)
/-- Commit to Reveal on msg. The coordinator names an index that passes and calls live the attempts that all kept. -/
def reveals (msg : Bytes) : OptionT (Crew D) (Asked G) := do
  let c ← all D fun n => send D P n (.commit (P.S.at n))
  let r : Asked G := ⟨fun n => ((c n).1, (c n).2.1), ∑ n, (c n).2.2, 0, 0, fun _ => none, fun _ => none, 0⟩
  let r := { r with sds := ← all D fun n => send D P n (.open (P.number n) P.file P.S r.list r.sums) }
  let sets ← (each _ fun j => (placed D P r j).run : Lead D _)
  let r := { r with es := fun j => (sets j).bind fun v =>
    if h : ∃ e, (offer (G.ρ.offsets (P.a, P.t) P.file) v.1 v.2 e).isSome then some h.choose else none }
  let kept ← all D fun n => send D P n (.refine (P.number n) r.sds r.es)
  let r := { r with live := fun j => (every fun n => kept n j).map fun v : Fin G.ρ.T → G.ρ.Fine => ∑ n, v n }
  let x ← all D fun n => send D P n (.reveal (P.number n) msg r.live)
  pure { r with sds' := fun n => (x n).1, tags := fun n => (x n).2 }
/-- Sign. Each party gets the tags that were sent to it. -/
def signs (r : Asked G) : Crew D (Fin G.ρ.T → Option (Fin G.ρ.K → Bool)) := each _ fun n =>
  send D P n (.sign (P.number n) r.sds' fun l => ∑ m with P.S.at m = l, r.tags m (P.S.at n))
/-- All steps up to the responses, on the attempt that is chosen from the flags. -/
def gather (msg : Bytes) (chosen : (Fin G.ρ.T → Fin G.ρ.K → Bool) → Option (Fin G.ρ.K)) :
    OptionT (Crew D) (Asked G × Fin G.ρ.K × (Fin G.ρ.T → Masked)) := do
  let r ← reveals D P msg
  let j ← need (chosen (← need (every (← signs D P r))))
  pure (r, j, ← all D fun n => send D P n (.respond (P.number n) j))
/-- An attempt that all flagged. -/
def flaggedByAll (flags : Fin G.ρ.T → Fin G.ρ.K → Bool) : Option (Fin G.ρ.K) := if h : ∃ j, ∀ n, flags n j then some h.choose else none
/-- One session. The coordinator adds the responses modulo 2^20, centres the sum and adds the offset. It gives out a signature on the pick if z is short, the hints lead
to its high bits, and at most ω are set. -/
def session (ω : ℕ) (msg : Bytes) : OptionT (Crew D) Forgery := do
  let (r, j, z) ← gather D P msg flaggedByAll
  let k := PK.of P.a P.t; let mu ← (digest (hash D) k msg : Lead D _)
  let (u, w) ← need (← ((aimed D P r mu j).run : Lead D _))
  let z := u + fun p => ((∑ n, z n) p).valMinAbs
  let (ct, c) ← (challengeOf (hash D) mu w : Lead D _)
  let σ := combine k ct c w z
  test (size z < 524288 - 196 ∧ (∀ p, useHint (σ.h p) (reached k c z p) = w p) ∧ weight σ.h ≤ ω)
  pure (msg, σ)
/-- The caller deals rest and names the identifier. It gets the vector t. -/
def dealt (rest : Vec 6 Fq) (gid : Dig) : Lead D (Vec 6 Fq) := do
  let t := (← call (Move.deal rest)).getD 0 + rest
  call (Move.name gid); pure t
/-- The sum of the images of all shown pieces. -/
def others (x : Input G) : Vec 6 Fq := ∑ U, image x.1.2 (nearest (x.2.1.piece U))
/-- The code p on the plan P, from a new state of the corrupt signers. It also gives their last state. -/
def crewed (p : Crew D α) : Lead D (α × State G) := p ⟨some P.t, some P.gid, [], fun _ => .empty, [], []⟩
/-- The true key, then the code p for the file F and the signers S. -/
def run (gid : Dig) (F : Bytes) (S : Signers G) (p : Plan G → Crew D α) (x : Input G) : Lead D (α × State G) := do
  let P : Plan G := ⟨x.1, x.2.1, ← dealt D (others x) gid, gid, F, S, 0⟩
  crewed D P (p P)
def honest (ω : ℕ) (gid : Dig) (F : Bytes) (S : Signers G) (msg : Bytes) : Adversary D := fun x =>
  (·.1.getD nothing) <$> run D gid F S (fun P => (session D P ω msg).run) x
end RimeCapped.Levers.Any.Wit

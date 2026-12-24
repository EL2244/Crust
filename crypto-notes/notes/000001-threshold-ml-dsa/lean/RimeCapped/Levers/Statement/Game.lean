import RimeCapped.Levers.Statement.Laws
import RimeCapped.Statement.Game
/-! # The forgery game at one honest party, with levers

The model is that of RimeCapped/Statement/Game: all T parties sign, the win is read at one honest party i, the key is ideal, the hashes are typed random
oracles, calls are classical, and the counts are the true ones. The levers change three steps. The request of Open holds a file, any string of the adversary's
choice, and the party computes its name, as (C1′) asks. Refine reads offsets from this file. Sign hashes all candidates, reads the rank u from a hash of the view
and all second seeds, and tests the pick. Cues, echoes and the further inputs of a token in the specification are public values and are left out. -/
noncomputable section
namespace RimeCapped.Levers
open Classical Finset Function Common Levers.Row
variable {ρ : Row}

/-! ## Oracles -/
inductive Cell (ρ : Row)
  | token (gid : Dig) (l : Fin ρ.T) (fresh : Seed) | seeds (tk : Dig) | low (gid : Dig) (l : Fin ρ.T) (sd : Seed)
  | high (gid : Dig) (l : Fin ρ.T) (sd : Seed) | view (gid fd : Dig) (list : Fin ρ.T → Dig × Dig) (S : Fin ρ.K → ρ.Index)
  | order (vw : Dig) (sds : Fin ρ.T → Seed) (j : Fin ρ.K) | draw (tk : Dig) (use : Fin 3) (j : Fin ρ.K)
  | file (gid : Dig) (F : Bytes) | rank (vw : Dig) (sds : Fin ρ.T → Seed) (j : Fin ρ.K)
abbrev LowPads (ρ : Row) := Fin ρ.K → ρ.Low
abbrev HighPads (ρ : Row) := Fin ρ.K → Top × ρ.Fine
variable (D : Draws ρ)
abbrev Cell.Ans : Cell ρ → Type
  | token .. | view .. | file .. => Dig | seeds _ => Seed × Seed | low .. => Dig × Option (LowPads ρ) | high .. => Dig × Option (HighPads ρ)
  | order .. => ρ.Keys | draw .. => D.Coins | rank .. => Fin ρ.k
def Cell.law : (c : Cell ρ) → PMF (c.Ans D)
  | token .. | view .. | file .. | seeds _ | order .. => unif _ | low .. => padded D.short _ | high .. => padded D.short' _ | draw .. => D.coins
  | rank .. => residue ρ.k

/-! ## The steps of the party -/
structure Committed (ρ : Row) where (tk : Dig) (sd sd' : Seed) (cm cm' : Dig) (fine : Fin ρ.K → ρ.Fine) (y : Fin ρ.K → Pair)
/-- The state keeps the key that programs read, and the file. -/
structure Opened (ρ : Row) extends Committed ρ where
  (first : ℕ) (list : Fin ρ.T → Dig × Dig) (S : Fin ρ.K → ρ.Index) (vw : Dig) (pk : Public) (file : Bytes)
/-- A kept attempt: the image of its offset, its places and its refined nonce. -/
structure Kept (ρ : Row) where (o : Vec 6 Fq) (I : ρ.Places) (y : Pair)
structure Refined (ρ : Row) extends Opened ρ where (lows : Fin ρ.T → LowPads ρ) (kept : Fin ρ.K → Option (Kept ρ))
structure Revealed (ρ : Row) extends Refined ρ where (mu : Bytes) (live : Fin ρ.K → Option ρ.Fine)
/-- An attempt whose flag is set, with the challenge input and the vector c' of its pick. -/
structure Ready (ρ : Row) where (I : ρ.Places) (y : Pair) (input : Bytes) (c : Challenge)
inductive Session (ρ : Row)
  | committed (s : Committed ρ) | opened (s : Opened ρ) | refined (s : Refined ρ) | revealed (s : Revealed ρ)
  | flagged (first : ℕ) (ready : Fin ρ.K → Option (Ready ρ)) | gone
def Session.slots : Session ρ → Finset ℕ
  | opened s => Ico s.first (s.first + ρ.ns) | refined s => Ico s.first (s.first + ρ.ns) | revealed s => Ico s.first (s.first + ρ.ns)
  | flagged f _ => Ico f (f + ρ.ns) | _ => ∅

abbrev Code := Prog (Bytes ⊕ Cell ρ ⊕ Dig) (Two (fun _ => Out) (Two (Cell.Ans D) fun _ => Dig))
abbrev Step := OptionT (Code D)
def Code.hash (y : Bytes) : Code D Out := call (Sum.inl y)
def Code.ask (c : Cell ρ) : Code D (c.Ans D) := call (R := Two (fun _ => Out) (Two (Cell.Ans D) fun _ => Dig)) (.inr (.inl c))
def Code.own (label : Dig) : Code D Dig := call (R := Two (fun _ => Out) (Two (Cell.Ans D) fun _ => Dig)) (.inr (.inr label))
section Steps
variable (i : Fin ρ.T) (A : Mat) (gid : Dig)

def commit : Step D ((Dig × Dig × (Fin ρ.K → ρ.Index)) × Committed ρ) := do
  let tk ← Code.own D (← Code.ask D (.token gid i (← (sample (unif Seed) : Code D _))))
  let y ← need (every (← (each _ fun j => D.nonce A <$> Code.ask D (.draw tk 0 j) : Code D _)))
  let (sd, sd') ← Code.ask D (.seeds tk)
  let (cm, p) ← Code.ask D (.low gid i sd); let (cm', p') ← Code.ask D (.high gid i sd')
  let p ← need p; let p' ← need p'
  pure ((cm, cm', fun j => index (image A (y j)) + pad (p j) (p' j).1), ⟨tk, sd, sd', cm, cm', fun j => (p' j).2, y⟩)
/-- (C1), (C1′) and (C2). The view hashes the name of the file. -/
def «open» (pk : Public) (b : Books ρ) (s : Committed ρ) (F : Bytes) (list : Fin ρ.T → Dig × Dig) (S : Fin ρ.K → ρ.Index) : Step D (Opened ρ) := do
  test (list i = (s.cm, s.cm') ∧ b.att + ρ.K ≤ ρ.Qa ∧ b.Holds ρ.ns)
  let fd : Dig ← Code.ask D (.file gid F)
  pure ⟨s, b.next, list, S, ← Code.ask D (.view gid fd list S), pk, F⟩
/-- (C3) and (C4). -/
def refine (s : Opened ρ) (sds : Fin ρ.T → Seed) (es : Fin ρ.K → Option (Fin ρ.J)) :
    Step D ((Fin ρ.K → Option ρ.Fine) × Refined ρ) := do
  let lows ← each _ fun l => do let x ← Code.ask D (.low gid l (sds l)); test (x.1 = (s.list l).1); need x.2
  let r ← (each _ fun j => OptionT.run do
    let e ← need (es j)
    let v ← need (offer (ρ.offsets s.pk s.file) (low (s.S j) - ∑ l, lows l j) (← Code.ask D (.order s.vw sds j)) e)
    let r ← need (D.finer A (s.y j) v.2 (← Code.ask D (.draw s.tk 1 j)))
    pure (steps v.2 r + s.fine j, (⟨v.1, v.2, (s.y j).1, (s.y j).2 + r⟩ : Kept ρ)) : Code D _)
  pure (fun j => (r j).map (·.1), ⟨s, lows, fun j => (r j).map (·.2)⟩)
/-- (C5). The request is the approval (C6). -/
def reveal (k : PK) (s : Refined ρ) (msg : Bytes) (live : Fin ρ.K → Option ρ.Fine) : Step D (Revealed ρ) := do
  test (∀ j, (live j).isSome → (s.kept j).isSome)
  pure ⟨s, ← (digest (Code.hash D) k msg : Code D _), live⟩
/-- (C7), the candidates, the pick and the flags, for the piece x. -/
def sign (x : Pair) (s : Revealed ρ) (sds : Fin ρ.T → Seed) : Step D (Fin ρ.K → Option (Ready ρ)) := do
  let pads ← each _ fun l => do let x ← Code.ask D (.high gid l (sds l)); test (x.1 = (s.list l).2); need x.2
  (each _ fun j => OptionT.run do
    let S' ← need (s.live j); let b ← need (s.kept j)
    let a := position b.o b.I (s.S j - ∑ l, pad (s.lows l j) (pads l j).1) (S' - ∑ l, (pads l j).2)
    let cs ← (challenges (Code.hash D) s.mu b.I a : Code D _)
    let v ← need (picked (ρ.rate s.pk) s.mu b.I a cs (← Code.ask D (.rank s.vw sds j)))
    test (ρ.admits b.I v.2 ∧ D.accept (theta b.I v.2 (real x) b.y) (← Code.ask D (.draw s.tk 2 j)))
    pure (⟨b.I, b.y, v.1, v.2⟩ : Ready ρ) : Code D _)
end Steps

/-! ## The game -/
inductive Move (ρ : Row)
  | hash (y : Bytes) | ask (c : Cell ρ) | deal (rest : Vec 6 Fq) | name (gid : Dig) | commit
  | «open» (h : ℕ) (F : Bytes) (list : Fin ρ.T → Dig × Dig) (S : Fin ρ.K → ρ.Index)
  | refine (h : ℕ) (sds : Fin ρ.T → Seed) (es : Fin ρ.K → Option (Fin ρ.J))
  | reveal (h : ℕ) (msg : Bytes) (live : Fin ρ.K → Option ρ.Fine) | sign (h : ℕ) (sds : Fin ρ.T → Seed)
  | respond (h : ℕ) (j : Fin ρ.K) | expire (h : ℕ)
abbrev Move.Reply : Move ρ → Type
  | hash _ => Out | ask c => c.Ans D | deal _ => Option (Vec 6 Fq) | name _ | expire _ => Unit
  | commit => Option (Dig × Dig × (Fin ρ.K → ρ.Index)) | «open» .. | reveal .. => Option Seed
  | refine .. => Option (Fin ρ.K → Option ρ.Fine) | sign .. => Option (Fin ρ.K → Bool) | respond .. => Option (Vec 5 ℤ)
def Move.isOracle : Move ρ → Bool | hash _ | ask _ => true | _ => false
abbrev Adversary := (Rho × Mat) × List ρ.Samples → Prog (Move ρ) (Move.Reply D) Forgery
structure State (ρ : Row) where
  (key : Option (Vec 6 Fq)) (gid : Option Dig) (sessions : List (Session ρ)) (books : Books ρ) (approved flagged : List Bytes)
def State.take {β : Type} (s : State ρ) (h : ℕ) (step : Session ρ → Step D (β × State ρ)) : Code D (Option β × State ρ) :=
  let u := s.sessions.getD h .gone
  (fun r => r.elim (none, { s with sessions := s.sessions.set h .gone, books := s.books.closed u.slots }) fun r => (some r.1, r.2)) <$>
    (step u).run
variable (i : Fin ρ.T) (a : Rho × Mat) (x : Pair)
def answer : (m : Move ρ) → State ρ → Code D (m.Reply D × State ρ)
  | .hash y, s => (·, s) <$> Code.hash D y
  | .ask c, s => (·, s) <$> Code.ask D c
  | .deal rest, s => let t := image a.2 (whole x)
    pure (if s.key.isSome then (none, s) else (some t, { s with key := some (t + rest) }))
  | .name gid, s => pure ((), if s.key.isSome ∧ s.gid = none then { s with gid := gid } else s)
  | .commit, s => s.gid.elim (pure (none, s)) fun gid =>
    (fun r => (r.map (·.1), { s with sessions := s.sessions ++ (r.map (.committed ·.2)).toList })) <$> (commit D i a.2 gid).run
  | .open h F list S, s => s.take D h fun
    | .committed u => do
      let v ← «open» D i (← need s.gid) (a, ← need s.key) s.books u F list S
      pure (u.sd, { s with sessions := s.sessions.set h (.opened v), books := (s.books.opened ρ.ns).drawn ρ.K })
    | _ => failure
  | .refine h sds es, s => s.take D h fun
    | .opened u => do let r ← refine D a.2 (← need s.gid) u sds es; pure (r.1, { s with sessions := s.sessions.set h (.refined r.2) })
    | _ => failure
  | .reveal h msg live, s => s.take D h fun
    | .refined u => do
      let v ← reveal D (.of a (← need s.key)) u msg live
      pure (u.sd', { s with sessions := s.sessions.set h (.revealed v), approved := msg :: s.approved })
    | _ => failure
  | .sign h sds, s => s.take D h fun
    | .revealed u => do
      let r ← sign D (← need s.gid) x u sds
      pure (fun j => (r j).isSome, { s with
        sessions := s.sessions.set h (.flagged u.first r), flagged := (List.ofFn r).filterMap (·.map (·.input)) ++ s.flagged })
    | _ => failure
  | .respond h j, s => s.take D h fun
    | .flagged first ready => do
      let r ← need (ready j); test (s.books.MayAnswer (first + j % ρ.ns))
      pure (r.y.1 + scale r.c (whole x).1, { s with books := s.books.answered (first + j % ρ.ns) r.I r.c })
    | _ => failure
  | .expire h, s => (fun r => ((), r.2)) <$> s.take (β := Unit) D h fun _ => failure

/-- In an approval win the party passed Reveal on no session for the forged message. In a released win the forged challenge input is that of no pick whose flag
it sent set. -/
def play (w : Win) (𝒜 : Adversary D) : Code D Prop := do
  let a ← sample (unif (Rho × Mat))
  (← sample (D.search 64)).elim (pure False) fun (x, checks) => do
    let (o, s) ← (𝒜 (a, checks)).serve (answer D i a x) ⟨none, none, [], .empty, [], []⟩
    s.key.elim (pure False) fun t => forged (Code.hash D) (.of a t) o fun _ input =>
      if w = .approval then o.1 ∉ s.approved else input ∉ s.flagged
/-- The chance of a win at the party i. -/
def chance (w : Win) (𝒜 : Adversary D) : ℝ :=
  Pr (aside (V' := Two (Cell.Ans D) fun _ => Dig) (fun | .inl c => c.law D | .inr _ => unif Dig) (play D i w 𝒜))
end RimeCapped.Levers

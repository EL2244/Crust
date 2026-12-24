import RimeCapped.Levers.Statement.Any.Game
import RimeCapped.Levers.Statement.Core
/-! # Any T of N: the core and the front

An attempt of a holder has the name (i, j). The last holder to open a view *joins* the attempts of all honest signers into a *team*, which bears the name of its own
attempt. It names what all others add to its indices modulo the cells before it sees them. The last holder to reveal a view *aims* the team at μ and both sums. Flags show on
aimed teams alone, and of the responses only the last one shows a value, the sum over the team. The front plays views, tags and masks. With levers, the joining holder also
names a table of offsets, the aiming holder names a score, and the core draws the rank of the pick at Reveal. A team with no pick stays without an aim. -/
noncomputable section
namespace RimeCapped.Levers.Any
open Classical Finset Function Common Levers.Row
open RimeCapped.Any (nearest Tag Masked)
variable {G : Sharing}

abbrev Name (G : Sharing) := Party G × ℕ
/-- The signers, the number of the attempt of each honest signer, what the others add to the indices modulo the cells, and the offsets. -/
structure Join (G : Sharing) where (S : Signers G) (num : Party G → ℕ) (base : G.ρ.Low) (offsets : G.ρ.Offsets)
namespace Core
open RimeCapped.Core (New)
open Levers.Core (Aim)
/-- An attempt of a team is refined on an offset, and any other attempt on a set that the caller names. -/
inductive Call (G : Sharing)
  | hash (y : Bytes) | deal (rest : Vec 6 Fq) | books (i : Party G) | slot (i : Party G) | close (i : Party G) (ℓ : ℕ)
  | draw (i : Party G) (ℓ : ℕ) (join : Option (Join G)) | refine (n : Name G) (how : Fin G.ρ.J ⊕ G.ρ.Places)
  | reveal (n : Name G) (aim : Option (Aim G.ρ)) | flag (n : Name G) | respond (n : Name G)
abbrev Call.Reply : Call G → Type
  | hash _ => Out | deal _ => Option (Vec 6 Fq) | books _ => Books G.ρ | slot _ | close .. => Unit | draw .. => Option (G.ρ.Low × G.ρ.Keys)
  | refine .. | flag _ => Bool | reveal .. => Option (G.ρ.Index × Option G.ρ.Fine × Fin G.ρ.k) | respond _ => Option (Option (Vec 5 ℤ))
def Call.isHash : Call G → Bool | hash _ => true | _ => false
abbrev Player (G : Sharing) := Prog (Call G) Call.Reply Forgery
abbrev Caller (G : Sharing) := Input G → Player G
/-- What a kept attempt holds: its offset if it has a team, its set and its refinement. -/
structure Kept (G : Sharing) where (e : Option (Fin G.ρ.J)) (I : G.ρ.Places) (r : Vec 6 ℤ)
inductive Stage | drawn | dropped | kept | shown | flagged | answered | done deriving DecidableEq
/-- The record of an attempt, with a value β that the host keeps beside it. The refinement in kept does not show before Reveal. -/
structure Attempt (G : Sharing) (β : Type) where (slot : ℕ) (team : Option (Name G)) (stage : Stage) (kept : Option (Kept G)) (val : β)
/-- x is the sum of all indices modulo the cells (L₀ on a centred row 0, L elsewhere), and aim holds the set and the challenge input. -/
structure Team (G : Sharing) (γ : Type) where
  (S : Signers G) (num : Party G → ℕ) (x : G.ρ.Low) (offsets : G.ρ.Offsets) (keys : G.ρ.Keys) (aim : Option (G.ρ.Places × Bytes)) (val : γ)
/-- The records that the core and the simulator share. -/
structure Record (G : Sharing) (β γ : Type) where
  (attempts : Name G → Option (Attempt G β)) (teams : Name G → Option (Team G γ)) (aimed flagged : List Bytes)
namespace Record
variable {β γ : Type} (s : Record G β γ)
def empty : Record G β γ := ⟨fun _ => none, fun _ => none, [], []⟩
def put (n : Name G) (u : Attempt G β) : Record G β γ := { s with attempts := update s.attempts n (some u) }
/-- Each member of the team but i meets P. -/
def Others (S : Signers G) (num : Party G → ℕ) (i : Party G) (P : Attempt G β → Prop) : Prop :=
  ∀ l ∈ S.honest.erase i, ∃ u ∈ s.attempts (l, num l), P u
/-- The attempt n may join: it is a member, and the others are drawn and free. -/
def MayJoin (n : Name G) (x : Join G) : Prop :=
  n.1 ∈ x.S.honest ∧ x.num n.1 = n.2 ∧ s.Others x.S x.num n.1 fun u => u.stage = .drawn ∧ u.team = none
/-- A new attempt, whose index modulo the cells is k, with its team if it joins. -/
def drawn (n : Name G) (ℓ : ℕ) (join : Option (Join G)) (k : G.ρ.Low) (keys : G.ρ.Keys) (v : β) (w : γ) : Record G β γ :=
  let s' := s.put n ⟨ℓ, none, .drawn, none, v⟩
  join.elim s' fun x => { s' with
    attempts := fun m => (s'.attempts m).map fun u => if m.1 ∈ x.S.honest ∧ m.2 = x.num m.1 then { u with team := some n } else u
    teams := update s.teams n (some ⟨x.S, x.num, k + x.base, x.offsets, keys, none, w⟩) }
/-- The offset and the set on which a drawn attempt is refined. The outer none refuses, and the inner none drops the attempt. -/
def choose (u : Attempt G β) : Fin G.ρ.J ⊕ G.ρ.Places → Option (Option (Option (Fin G.ρ.J) × G.ρ.Places))
  | .inl e => (u.team.bind s.teams).map fun t => (offer t.offsets t.x t.keys e).map fun v => (some e, v.2)
  | .inr I => if u.team = none then some (some (none, I)) else none
/-- The team that the kept attempt n aims: it is not yet aimed, and all other members were shown on the same offset and set. -/
def aims (n : Name G) (u : Attempt G β) (aim : Option (Aim G.ρ)) : Option (Name G × Team G γ × Aim G.ρ × Fin G.ρ.J) := do
  let m ← u.team; let t ← s.teams m; let x ← aim; let k ← u.kept; let e ← k.e
  if x.mu.length = 64 ∧ t.aim = none ∧ s.Others t.S t.num n.1 fun v => v.stage = .shown ∧ ∃ k' ∈ v.kept, k'.e = k.e ∧ k'.I = k.I
  then some (m, t, x, e) else none
/-- The attempt n at the stage g, with its team, the aim of the team and what it kept. -/
def member (n : Name G) (g : Stage) : Option (Attempt G β × Team G γ × (G.ρ.Places × Bytes) × Kept G) := do
  let u ← (s.attempts n).filter (·.stage = g); let t ← u.team.bind s.teams; pure (u, t, ← t.aim, ← u.kept)
/-- The flag b of the attempt n. The input is recorded once all flags of the team are set. -/
def flag (n : Name G) (u : Attempt G β) (t : Team G γ) (input : Bytes) (b : Bool) : Record G β γ :=
  { s.put n { u with stage := if b then .flagged else .done } with
    flagged := if b ∧ s.Others t.S t.num n.1 (·.stage ∈ [.flagged, .answered]) then input :: s.flagged else s.flagged }
end Record
/-- The core keeps the nonce of each attempt and the vector c' of each aimed team. -/
structure State (G : Sharing) where (key : Option (Vec 6 Fq)) (books : Party G → Books G.ρ) (log : Record G Pair Challenge)
variable (Λ : Laws G.ρ) (A : Mat) (key : Key G)
def answer : (c : Call G) → State G → P (c.Reply × State G)
  | .hash y, s => (·, s) <$> call y
  | .deal rest, s => let t := image A (nearest (key.piece G.C))
    pure (if s.key.isSome then (none, s) else (some t, { s with key := some (t + rest) }))
  | .books i, s => pure (s.books i, s)
  | .slot i, s => pure ((), if i ∉ G.C.1 ∧ (s.books i).MayOpen then { s with books := update s.books i ((s.books i).opened 1) } else s)
  | .close i ℓ, s => pure ((), { s with books := update s.books i ((s.books i).closed {ℓ}) })
  | .draw i ℓ join, s => let n := (i, (s.books i).att)
    if s.key.isSome ∧ (s.books i).MayDraw ℓ ∧ ∀ x ∈ join, s.log.MayJoin n x then do
      let y ← sample (Λ.nonce A); let keys ← sample (unif G.ρ.Keys); let k := low (index (image A y))
      pure (some (k, keys), { s with books := update s.books i ((s.books i).drawn 1), log := s.log.drawn n ℓ join k keys y 0 })
    else pure (none, s)
  | .refine n how, s => ((s.log.attempts n).filter (·.stage = .drawn)).elim (pure (false, s)) fun u =>
    (s.log.choose u how).elim (pure (false, s)) fun x => do
      let r ← x.elim (pure none) fun (e, I) => Option.map (Kept.mk e I) <$> sample (Λ.finer A u.val I)
      pure (r.isSome, { s with log := s.log.put n { u with stage := if r.isSome then .kept else .dropped, kept := r } })
  | .reveal n aim, s => ((s.log.attempts n).filter (·.stage ∈ [.drawn, .dropped, .kept])).elim (pure (none, s)) fun u => do
    let k := index (image A u.val); let ν ← sample Λ.rank
    u.kept.elim (pure (some (k, none, ν), { s with log := s.log.put n { u with stage := .done } })) fun v => do
      let s' := s.log.put n { u with stage := .shown }
      let s' ← (s.log.aims n u aim).elim (pure s') fun (m, t, x, e) => do
        let a := position (t.offsets e (beta t.x)) v.I (k + x.up) (steps v.I v.r + x.fine); let cs ← challenges call x.mu v.I a
        pure { s' with
          teams := (picked x.rate x.mu v.I a cs ν).elim s'.teams fun p => update s'.teams m (some { t with aim := some (v.I, p.1), val := p.2 })
          aimed := x.mu :: s'.aimed }
      pure (some (k, some (steps v.I v.r), ν), { s with log := s' })
  | .flag n, s => (s.log.member n .shown).elim (pure (false, s)) fun (u, t, (I, input), v) =>
    (fun b => (b, { s with log := s.log.flag n u t input b })) <$>
      sample (if G.ρ.admits I t.val then Λ.accept (theta I t.val (key.rest n.1 t.S) (u.val.1, u.val.2 + v.r)) else pure false)
  | .respond n, s => pure <| ((s.log.member n .flagged).filter fun x => (s.books n.1).MayAnswer x.1.slot).elim (none, s)
    fun (u, t, (I, _), _) =>
      (some (if s.log.Others t.S t.num n.1 (·.stage = .answered) then some (∑ l ∈ t.S.honest,
          (((s.log.attempts (l, t.num l)).map (·.val.1)).getD 0 + scale t.val (key.answering l t.S))) else none),
        { s with books := update s.books n.1 ((s.books n.1).answered u.slot I t.val), log := s.log.put n { u with stage := .answered } })
def run (w : Win) (a : Rho × Mat) (key : Key G) (B : Player G) : P Prop := do
  let (o, s) ← B.serve (answer Λ a.2 key) ⟨none, fun _ => .empty, .empty⟩
  s.key.elim (pure False) fun t => forged call (.of a t) o (New w s.log.aimed s.log.flagged)
/-- The chance of a win on a key that passes all checks. -/
def chance (D : Draws G) (w : Win) (B : Caller G) : ℝ := Pr do
  let a ← sample (unif (Rho × Mat)); let key ← sample D.key; let s ← sample D.checks
  pure (key.Passes s ∧ (← run D.laws w a key (B (a, key.shown, s))))
end Core

namespace Front
open Levers.Front (found)
variable (D : Draws G)
/-- What the front keeps of a session, also after it has ended (stage 0). passed is the last step up to Sign that it passed, vw is its first view and last its newest. seeds
holds all seeds if the view was joined, and seeds' if it was aimed. -/
structure Shadow (G : Sharing) where
  (i : Party G) (stage passed : ℕ) (cm cm' : Dig) (sent : Fin G.ρ.K → G.ρ.Index) (first start : ℕ) (S : Option (Signers G))
  (list : Fin G.ρ.T → Dig × Dig) (sums : Fin G.ρ.K → G.ρ.Index) (vw last : Dig) (pk : Public) (file : Bytes) (seeds seeds' : Option (Fin G.ρ.T → Seed))
  (lows : Fin G.ρ.T → LowPads G.ρ) (kept live : Fin G.ρ.K → Option G.ρ.Fine) (flags : Fin G.ρ.K → Bool)
/-- tags holds the tags that were sent, and given the sum of the responses so far for a view and an attempt. -/
structure State where
  (table : (c : Cell G) → Option (c.Ans D)) (key : Option (Vec 6 Fq)) (gid : Option Dig) (sessions : List (Shadow G))
  (tags : Dig × Party G × Party G → Option Tag) (given : Dig × Fin G.ρ.K → Masked)
abbrev Below (G : Sharing) := Prog (Core.Call G) Core.Call.Reply
abbrev Code := StateT (State D) (Below G)
def core (c : Core.Call G) : Code D c.Reply := (call c : Below G _)
def draw {β : Type} (p : PMF β) : Code D β := (sample p : Below G _)
def fresh {β : Type} (p : PMF β) : OptionT (Code D) β := OptionT.lift (draw D p)
def write (c : Cell G) (v : c.Ans D) : Code D Unit := modify fun s => { s with table := update s.table c (some v) }
def look (c : Cell G) : Code D (c.Ans D) := do ((← get).table c).elim (do let v ← draw D (c.law D); write D c v; pure v) pure
def take {β : Type} (h n : ℕ) (step : Shadow G → Dig → OptionT (Code D) (β × Shadow G)) : Code D (Option β) := do
  let s ← get
  s.sessions[h]?.elim (pure none) fun u => do
    let r ← OptionT.run do test (u.stage = n ∧ n ≠ 0); step u (← need s.gid)
    modify fun s => { s with sessions := s.sessions.set h (r.elim { u with stage := 0 } fun r => { r.2 with stage := r.2.passed }) }
    if r.isNone ∧ 2 ≤ u.stage then discard (each G.ρ.ns fun ℓ => core D (.close u.i (u.first + ℓ)))
    pure (r.map (·.1))
/-- For each other honest signer, the first attempt of a session of it that meets P. -/
def mates (l : List (Shadow G)) (S : Signers G) (i : Party G) (P : Shadow G → Prop) : Option (Party G → ℕ) :=
  if ∀ x ∈ S.honest.erase i, ∃ u ∈ l, u.i = x ∧ P u then some fun x => ((l.find? fun u => u.i = x ∧ P u).map (·.start)).getD 0 else none
/-- Changes all sessions that meet P. -/
def mark (P : Shadow G → Prop) (f : Shadow G → Shadow G) : Code D Unit :=
  modify fun s => { s with sessions := s.sessions.map fun u => if P u then f u else u }
variable (a : Rho × Mat)
def answer : (m : Move G) → Code D (m.Reply D)
  | .hash y => core D (.hash y)
  | .ask c => look D c
  | .deal rest => do
    let t ← core D (.deal rest); modify fun s => { s with key := s.key <|> t.map (· + rest) }; pure t
  | .name gid => modify fun s => if s.key.isSome ∧ s.gid = none then { s with gid := gid } else s
  | .commit i => OptionT.run do
    let _ ← need (← get).gid; test (i ∉ G.C.1)
    let _ ← need (every (← (each G.ρ.K fun _ => draw D (D.nonce a.2 <$> D.coins) : Code D _)))
    test (¬ (← fresh D D.short) ∧ ¬ (← fresh D D.short'))
    let r ← fresh D (unif (Dig × Dig × (Fin G.ρ.K → G.ρ.Index)))
    modify fun s => { s with sessions := s.sessions ++
      [⟨i, 1, 1, r.1, r.2.1, r.2.2, 0, 0, none, 0, 0, 0, 0, 0, [], none, none, 0, fun _ => none, fun _ => none, fun _ => false⟩] }
    pure r
  | .open h F S list sums => take D h 1 fun u gid => do
    let t ← need (← get).key
    let b ← core D (.books u.i)
    let n ← need ((List.finRange _).find? (S.at · = u.i))
    test (list n = (u.cm, u.cm') ∧ b.att + G.ρ.K ≤ G.ρ.Qa ∧ b.Holds G.ρ.ns)
    let fd : Dig ← look D (.file gid F)
    let vw ← look D (.view gid fd S list sums); let sd ← fresh D (unif Seed); let s ← get
    let same (v : Shadow G) := v.stage = 2 ∧ v.vw = vw
    let join := do pure (← mates s.sessions S u.i same, ← found n sd fun m x p => s.table (.low gid (S.at m) x) = some ((list m).1, some p))
    discard (each G.ρ.ns fun _ => core D (.slot u.i) : Code D _)
    let r ← need (every (← (each G.ρ.K fun j => core D (.draw u.i (b.next + j % G.ρ.ns) (join.map fun (num, o) =>
      ⟨S, update (num · + j) u.i (b.att + j), low (sums j) - low (u.sent j) - ∑ m, (o m).2 j, G.ρ.offsets (a, t) F⟩)) : Code D _)))
    write D (.low gid u.i sd) (u.cm, some fun j => low (u.sent j) - (r j).1)
    let seeds := join.map fun x m => (x.2 m).1
    discard (each G.ρ.K fun j => seeds.elim (pure ()) fun sds => write D (.order vw sds j) (r j).2 : Code D _)
    mark D same ({ · with seeds := seeds })
    pure (sd, { u with
      passed := 2, first := b.next, start := b.att, S := S, list := list, sums := sums, vw := vw, last := vw, pk := (a, t), file := F, seeds := seeds })
  | .refine h sds es => take D h 2 fun u gid => do
    let S ← need u.S
    let lows ← each _ fun m => do let x ← look D (.low gid (S.at m) (sds m)); test (x.1 = (u.list m).1); need x.2
    test (∀ x ∈ u.seeds, x = sds)
    let kept ← (each _ fun j => OptionT.run do
      let e ← need (es j)
      let how ← if u.seeds.isSome then pure (.inl e) else
        (Sum.inr ·.2) <$> need (offer (G.ρ.offsets u.pk u.file) (low (u.sums j) - ∑ m, lows m j) (← look D (.order u.vw sds j)) e)
      test (← core D (.refine (u.i, u.start + j) how)); fresh D (unif G.ρ.Fine) : Code D _)
    pure (kept, { u with passed := 3, lows := lows, kept := kept, last := ← look D (.view2 u.vw sds es) })
  | .reveal h msg live => take D h 3 fun u gid => do
    let S ← need u.S; let n ← need ((List.finRange _).find? (S.at · = u.i))
    test (∀ j, (live j).isSome → (u.kept j).isSome)
    let mu ← (digest (fun y => core D (.hash y)) (.of a (← need (← get).key)) msg : Code D _)
    let vw ← look D (.view3 u.last mu live); let sd ← fresh D (unif Seed); let s ← get
    let same (v : Shadow G) := 4 ≤ v.passed ∧ v.last = vw
    let others := do
      let _ ← u.seeds; let _ ← mates s.sessions S u.i same
      found n sd fun m x p => s.table (.high gid (S.at m) x) = some ((u.list m).2, some p)
    let r ← need (every (← (each G.ρ.K fun j => core D (.reveal (u.i, u.start + j) (do
      let o ← others; let S' ← live j
      pure ⟨mu, u.sums j - u.sent j - ∑ m ∈ univ.erase n, pad (u.lows m j) ((o m).2 j).1, S' - (← u.kept j) - ∑ m, ((o m).2 j).2,
        G.ρ.rate u.pk⟩)) : Code D _)))
    let spare ← fresh D (unif (Fin G.ρ.K → G.ρ.Fine))
    write D (.high gid u.i sd) (u.cm', some fun j => (fun p => (((u.sent j - (r j).1) p).val / G.ρ.Ls p : ℕ),
      (do pure ((← u.kept j) - (← (r j).2.1))).getD (spare j)))
    let tags := (fun (x : Party G → Tag) l => if l ∈ S.honest.erase u.i then x l else 0) (← fresh D (unif _))
    modify fun s => { s with tags := fun z => if z.1 = vw ∧ z.2.1 = u.i then some (tags z.2.2) else s.tags z }
    let seeds := others.map fun o m => (o m).1
    discard (each G.ρ.K fun j => seeds.elim (pure ()) fun sds => write D (.rank vw sds j) (r j).2.2 : Code D _)
    mark D same ({ · with seeds' := seeds })
    pure ((sd, tags), { u with passed := 4, last := vw, seeds' := seeds, live := live })
  | .sign h sds tags => take D h 4 fun u gid => do
    let S ← need u.S
    discard (each _ fun m => do let x ← look D (.high gid (S.at m) (sds m)); test (x.1 = (u.list m).2); need x.2)
    test ((∀ l ∈ S.honest.erase u.i, (← get).tags (u.last, l, u.i) = some (tags l)) ∧ u.seeds' = some sds)
    let flags ← (each _ fun j => if (u.live j).isSome then core D (.flag (u.i, u.start + j)) else pure false : Code D _)
    pure (flags, { u with passed := 5, flags := flags })
  | .respond h j => take D h 5 fun u _ => do
    test (u.flags j)
    let z ← OptionT.mk (core D (.respond (u.i, u.start + j))); let old := (← get).given (u.last, j)
    let out ← z.elim (fresh D (unif Masked)) fun z => pure ((fun p => Int.cast (z p)) - old)
    modify fun s => { s with given := update s.given (u.last, j) (old + out) }
    pure (out, u)
  | .expire h => discard (take (β := Unit) D h 0 fun _ _ => failure)
end Front
/-- **The front.** -/
def front (D : Draws G) (𝒜 : Adversary D) : Core.Caller G := fun x =>
  Prod.fst <$> (𝒜 x).serve (Front.answer D x.1) ⟨fun _ => none, none, none, [], fun _ => none, 0⟩
end RimeCapped.Levers.Any

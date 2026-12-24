import Seed.Statement.SessionHashed
import Seed.Statement.KeysOpen
/-! # An epoch from end to end, with real signatures, a real KEM and real digests

The game joins the session of Seed.Statement.SessionHashed on expanded secrets, the keys phase of KeysOpen with real
signatures, and the sender of Seed.Statement.Timelock. Step 9 opens any list that the premise Keyish admits, the
specification's among them (Seed.Statement.KeyLayout). A join lists the process's phase key beside its session key. The
adversary plays the session, with its tests of seeds. It starts the phase for a run in which more than f parties got
tails, as a final table ensures outside the session's event Few (no clause here), and names a keyed view, whose row then
counts as a tested tail. The tails of the other keyed views count as shown. In the phase a post counts if its signature
verifies under the listed key, and a root of keys is final on T signatures under long-term keys, which sign other
epochs' roots too. Corruption acts on session and phase at once. A party that is listed with foreign keys, or corrupted
before its second erasure, is read in the phase, and the rule for tails allows f of these. The second erasure takes
tails, batch seeds and phase key together, at the end of step 9, so a party that is read between the two rounds of this
step counts as read. Once the phase goes on, the adversary may ask for a challenge and for verdicts under the named
view's true key. If more than f parties are left out or read at that time, no further round runs and no key is served.

The message and tested seeds stay hidden, and a root of keys that becomes final beside at most f corrupt or left-out
parties is that of the list that the true values give, up to the terms of the layers, each for a written-out reduction.
This list holds the keys in the layouts of Seed.Statement.KeyLayout. The world's maps are parameters, which parties and
reductions run at no counted cost: the maps that give the list, the simulator's solver and cover, checks, orders, places
of extraction, the session's layout, decoders, the root, the expansion of the matrix, the schemes and the digests of
signed posts. So the bounds have content only where these maps are cheap. That file writes out the list, a solver and a
cover, and Seed.Statement.EpochPrinted states the claim on them. The bound is looser than Theorem 3's. Beside
Split, it pays the session's terms four times (eight for seeds) and the phase's terms once for the message (twice for
seeds and for roots). At N = 128, 2^64 calls, 2^43 rounds, 16 keyed views and 2^39 processes that do not restart, the
message pays 2^49 IND-CCA terms, 2^41 EUF-CMA terms for session keys, 2^39 for phase keys and four for each long-term
key. Beside these advantages FIPS 203's failure rate leads: near 2^-125.7, and 2^-124.7 for seeds. With 2^10 restarts
the message pays 2^58 IND-CCA terms and near 2^-116.7 beside them, and from some thousand keyed views on guesses lead. A
reduction to EUF-CMA asks for one signature at most for each round and each call for a signature.

Limits. Message and seeds are covered while the named row stays closed, so the rule refuses an (f + 1)-th corruption
before the second erasure, and seeds are not covered once the named view opens. The game allows T - 1 corrupt parties,
and nothing is claimed of roots that become final beside more than f. No clause derives that few parties are left out:
Seed.Statement.PhaseDigests bounds blame, and it is not carried here. Who holds tails is fixed at the start. Opening and
progress are not claimed. The root is any function, so no leaf is bound (Seed.Statement.EpochLate reads the key under a
final root), and its signature names the attempt, where the protocol names the table's root. Digests of signed posts are
fixed functions, and the bound holds the chance that the game meets a collision, with no figure. Spread is a premise, which ML-KEM meets at 2^-249 for all but
2^-211 of the functions G (proofs/varve-padding.md, Lemma 5), and EUF-CMA is the game with coins given by the caller. The session's EUF-CMA terms are means over
the phase
keys, for keys with a label. Labels and Shaped of Seed.Statement.Sig lead from such terms to plain keys and fresh coins,
and no clause here joins them. The reductions draw their tables whole and replay the session's calls, and
Seed.Statement.LazyEpochReal shows that their answers read few cells. What stays ideal: the chain of the session, the
draw of process seeds, and the draw of phase keys and batch seeds, which Seed.Statement.EpochSeeded hashes from the
process's seed. The phase's oracles are its own and are offered from its start on. One run, one phase, one view named at
its start, one message: other epochs give sessions and roots, and no phase. The limits of the three files hold here too,
and adversaries are classical. -/
noncomputable section
namespace Seed.EpochReal
open Classical Finset Common Seed.Keys Seed.KeysSim
open Session.Real (XCall XDraws xAnswer sState expand)

/-- The types of Seed.Statement.SessionHashed and KeysOpen. The session's joins list a session key and a phase key. sig
true is the scheme of long-term keys and sig false that of session keys, on digests and on outside messages. hash gives
the digests of posts, and of roots of keys with attempt and sender. core is the scheme of phase keys, on the digests
of the phase's posts, and blank labels keys that have no phase key. mine holds the attempts of this epoch. -/
structure World where
  (S U V P Pr K G Col Y R G' Col' I Root C Lb Bs Sd Cn EK DK Ct VK Ss SK O Rn Sg Dp Dg Gs Lg : Type) (k k' f : ℕ)
  [fS : Fintype S] [fU : Fintype U] [fV : Fintype V] [fP : Fintype P] [fPr : Fintype Pr] [fK : Fintype K]
  [fG : Fintype G] [fCol : Fintype Col] [fY : Fintype Y] [fR : Fintype R] [fG2 : Fintype G'] [fCol2 : Fintype Col']
  [fI : Fintype I] [fC : Fintype C] [fLb : Fintype Lb] [fBs : Fintype Bs] [fSd : Fintype Sd] [fCn : Fintype Cn]
  [fEK : Fintype EK] [fCt : Fintype Ct] [fVK : Fintype VK] [fSs : Fintype Ss] [fDg : Fintype Dg] [fGs : Fintype Gs]
  [fLg : Fintype Lg] [nK : Nonempty K] [nG : Nonempty G] [nY : Nonempty Y] [nG2 : Nonempty G'] [nBs : Nonempty Bs]
  [nSd : Nonempty Sd] [nCn : Nonempty Cn] [nSs : Nonempty Ss] [nDg : Nonempty Dg] [nGs : Nonempty Gs]
  [nLg : Nonempty Lg]
  p : Setup Zp S U V P
  seed : Session.Frame p Pr (Session.Real.kinds (VK × VK) Sd Cn EK Ct) K G Col k
  keys : KeysSim.Frame (Phase.Real.kinds Zp Bs EK Ct f) K G' Col' I Root R k' f C
  row : R → V
  kem : Kem Sd Cn EK DK Ct K
  sig : Bool → Sig Ss VK SK (Dp ⊕ O) Rn Sg
  hash : Session.Real.Signable seed Dg ⊕ S × Zp × Root → Dp
  core : Sig Ss VK SK Dp Rn Sg
  digest : Zp × Phase.Ctx (Phase.Real.τ keys.keys Dg) × Phase.Body Zp (Phase.Real.τ keys.keys Dg) → Dp
  blank : VK
  mine : S → Prop
attribute [instance]
  World.fS World.fU World.fV World.fP World.fPr World.fK World.fG World.fCol World.fY World.fR World.fG2 World.fCol2
  World.fI World.fC World.fLb World.fBs World.fSd World.fCn World.fEK World.fCt World.fVK World.fSs World.fDg
  World.fGs World.fLg World.nK World.nG World.nY World.nG2 World.nBs World.nSd World.nCn World.nSs World.nDg World.nGs
  World.nLg

namespace World
variable (w : World) {α β : Type}
abbrev τ := Phase.Real.τ w.keys.keys w.Dg
abbrev Run := w.seed.τ.Run
abbrev Signable := Zp × Phase.Ctx w.τ × Phase.Body Zp w.τ
/-- A phase key signs the digest of sender, context and body. -/
abbrev key : Sig w.Ss w.VK w.SK w.Signable w.Rn w.Sg := w.core.hashed w.digest
abbrev SeedCall := XCall w.seed w.Dg (w.S × Zp × w.Root ⊕ w.O) w.Rn w.Sg w.Gs w.Lg
abbrev KeysCall := Phase.Real.DCall w.keys.keys w.Dg
/-- The adversary's calls. -/
inductive Call
  | seed (x : w.SeedCall) | start (r : w.Run) (u : w.R)
  | round (j : Zp) (x : Phase.Inbox Zp w.τ) (s : Bool → Phase.Step → Zp → w.Sg) (coins : w.Rn)
  | fix (t : w.Root) (s : Zp → w.Sg) | look (x : w.KeysCall) | phaseSeed (π : w.Pr) | seal (x : Timelock.Call w.Lb w.C)
variable {w} in
abbrev Call.Reply : w.Call → Type
  | .seed x => Option (x.Reply w.Y w.Ss) | .start .. => Bool
  | .round .. => Option (Option (Phase.Post Zp w.τ)) × Option w.Sg | .fix .. => Unit
  | .look x => Option (x.Reply w.Sd w.Cn) | .phaseSeed _ => Option w.Ss | .seal x => x.Reply
abbrev Adversary := Prog w.Call Call.Reply Bool
/-- The calls behind the parties' outer layer. -/
inductive Inner
  | seed (x : w.SeedCall) | begin (r : w.Run) (u : w.R) (holds : Finset Zp) | keys (x : w.KeysCall)
  | seal (x : Timelock.Call w.Lb w.C) | sign (π : w.Pr) (m : w.Signable) (coins : w.Rn) | secret (π : w.Pr)
variable {w} in
abbrev Inner.Reply : w.Inner → Type
  | .seed x => x.Reply w.Y w.Ss | .begin .. => Unit | .keys x => Option (x.Reply w.Sd w.Cn) | .seal x => x.Reply
  | .sign .. => w.Sg | .secret _ => w.Ss
abbrev Back := Prog w.Inner Inner.Reply

/-! ## The parties' outer layer: signatures, corruption and erasure -/
variable {w}
abbrev onGame (x : Session.Real.Call w.seed w.Dg) : w.SeedCall := .signed (.kem (.game x))
def ask (x : w.Inner) : w.Back x.Reply := call x
/-- The values of g on a set, and d elsewhere. -/
def gather {Q : Type} {A : Q → Type} (T : Finset Zp) (d : β) (g : Zp → Prog Q A β) : Prog Q A (Zp → β) :=
  (fun l j => ((l.find? (·.1 = j)).map (·.2)).getD d) <$> T.toList.mapM fun j => (j, ·) <$> g j
variable (r : w.Run)
abbrev parties := w.p.committee r.1
/-- For each party: exposed for tails, second erasure made, corrupt, keeps tails. -/
def standing : w.Back (Zp → Bool × Bool × Bool × Bool) :=
  gather (parties r) default fun j => (fun a : Option _ => a.getD default) <$> ask (.seed (onGame (.standing r j)))
/-- The phase follows the session. It reads the parties that are exposed for tails, among them those listed with keys
that are not their own, wipes those that made their second erasure, and takes over those that are corrupt. -/
def follow : w.Back Unit := do
  let a ← standing r
  ({j ∈ parties r | (a j).1}.toList.map Phase.Act.corrupt ++ {j ∈ parties r | (a j).2.1}.toList.map Phase.Act.erase ++
    {j ∈ parties r | (a j).2.2.1}.toList.map Phase.Act.corrupt).forM fun x => (fun _ => ()) <$> ask (.keys (.act x))
/-- The phase keys on the join list. -/
def listed : w.Back (Zp → Option w.VK) := gather (parties r) none fun j => match r.2 j with
  | some (_, .inl π) => (fun v : w.VK × w.VK => some v.2) <$> ask (.seed (.signed (.verifyKey (.inl π))))
  | some (_, .inr v) => pure (some v.2) | none => pure none
/-- The posts whose signatures verify. -/
def verified (vk : Zp → Option w.VK) (x : Phase.Inbox Zp w.τ) (s : Bool → Phase.Step → Zp → w.Sg) :
    Phase.Inbox Zp w.τ :=
  (fun t i => (x.1 t i).filter fun y => ∃ v ∈ vk i, w.key.verify v (i, y.1, y.2.1) (s false t i),
    fun t i => (x.2 t i).filter fun y => ∃ v ∈ vk i, w.key.verify v (i, y.1, y.2) (s true t i))
/-- A root of keys is signed under the long-term key, and other posts under the phase key. -/
def signPost (j : Zp) (y : Phase.Post Zp w.τ) (c : w.Rn) : w.Back (Option w.Sg) :=
  match y.2.1, (r.2 j).bind (·.2.getLeft?) with
  | .show t, _ => ask (.seed (.signed (.sign (w.p.party r.1 j) (.inl (r.1, j, t)) c)))
  | _, some π => some <$> ask (.sign π (j, y.1, y.2.1) c) | _, none => pure none
/-- Tests of tails and signatures on this epoch's roots of keys are not the adversary's calls. -/
def Barred : w.SeedCall → Prop
  | .signed (.kem (.game (.testTail ..))) | .signed (.vouch ..) => True
  | .signed (.sign _ (.inl y) _) => w.mine y.1 | _ => False
/-- One call. The state holds the named run, and a note of a forged signature on a root, which no answer reads. -/
def front : (x : w.Call) → Option w.Run × Bool → w.Back (x.Reply × Option w.Run × Bool)
  | .seed x, s => if Barred x then pure (none, s) else do
      let a ← ask (.seed x)
      (s.1.map follow).getD (pure ())
      pure (some a, s)
  | .start r u, s =>
    if s.1 ≠ none ∨ parties r ≠ w.keys.keys.base.committee ∨ w.p.f r.1 ≠ w.f ∨ ¬ w.mine r.1 then pure (false, s) else do
      let a ← standing r
      if #{j ∈ parties r | (a j).2.2.2} ≤ w.f then pure (false, s) else do
        let o : Option (Option (w.p.Tail (w.row u))) ← ask (.seed (onGame (.testTail r (w.row u))))
        if o.join = none then pure (false, s) else do
          (univ.erase u).toList.forM fun v => (fun _ => ()) <$> ask (.seed (onGame (.tail r (w.row v))))
          ask (.begin r u {j ∈ parties r | (a j).2.2.2})
          follow r
          pure (true, some r, s.2)
  | .round j x sg c, (some r, n) => do
      let vk ← listed r
      let o : Option (Option (Option (Phase.Post Zp w.τ))) ← ask (.keys (.act (.round j (verified vk x sg))))
      let g ← (o.join.join.map fun y => signPost r j y c).getD (pure none)
      pure ((o.join, g), some r, n)
  | .fix t sg, (some r, n) => do
      let vk ← gather (parties r) (w.blank, w.blank) fun j =>
        ask (.seed (.signed (.verifyKey (.inr (w.p.party r.1 j)))))
      let new ← gather (parties r) false fun j =>
        ask (.seed (.signed (.vouch (w.p.party r.1 j) (.inl (r.1, j, t)) (sg j))))
      if w.keys.keys.base.T ≤ #{j ∈ parties r | (w.sig true).verify (vk j).1 (.inl (w.hash (.inr (r.1, j, t)))) (sg j)}
      then (fun _ => ()) <$> ask (.keys (.act (.fix t))) else pure ()
      pure ((), some r, n || ∃ j ∈ parties r, new j)
  | .round .., s => pure ((none, none), s)
  | .fix .., s => pure ((), s)
  | .look x, s => if x matches .act _ then pure (none, s) else (·, s) <$> ask (.keys x)
  | .phaseSeed π, s => do
      let o : Option Bool ← ask (.seed (onGame (.bared π)))
      if o = some true then (fun v : w.Ss => (some v, s)) <$> ask (.secret π) else pure (none, s)
  | .seal x, s => (·, s) <$> ask (.seal x)
/-- The adversary behind the outer layer: its guess and the note. -/
def inner (𝒜 : w.Adversary) : w.Back (Bool × Bool) := (fun o => (o.1, o.2.2)) <$> 𝒜.serve front (none, false)

/-! ## The game -/
/-- The session's schemes, with the phase key pk π as the label of the process's key. -/
def schemes (pk : w.Pr → w.VK) : Option (w.Pr ⊕ w.P) → Sig w.Ss (w.VK × w.VK) w.SK (w.Dp ⊕ w.O) w.Rn w.Sg
  | some (.inl π) => (w.sig false).labelled (pk π) | some (.inr _) => (w.sig true).labelled w.blank
  | none => (w.sig false).labelled w.blank
abbrev signing (pk : w.Pr → w.VK) := Session.Real.hashing (schemes pk) w.hash
def phaseKeys (ψ : w.Pr → w.Ss) (π : w.Pr) : w.VK := (w.key.keygen (ψ π)).1
variable (w) in
abbrev SeedDraws := XDraws w.seed w.Dg w.Y w.Ss w.Gs w.Lg
def tails (y : (v : w.V) → w.p.Tail v) (q : w.R × Fin 205) : Zp := Setup.tail205 w.p (y (w.row q.1)) q.2
/-- What the session has left after the calls xs. Parties read the tail points that their processes keep, and the true
points stand in where no step reads. -/
def left (pk : w.Pr → w.VK) (d : w.SeedDraws) (xs : List w.SeedCall) : Left w.R :=
  let σ := sState (signing pk) w.kem (expand d) (xs.filterMap XCall.signed?)
  let kept := Session.Real.kept ((expand d).1.2.to _) σ r
  (parties r \ Session.dom (p := w.p) r.1 r.2, fun j => ((kept j).map tails).getD
    (((σ.record r).map fun D => tails fun v => (Session.Real.column σ r D 0 j v).1.2).getD 0),
    {j ∈ parties r | (kept j).isSome})
/-- An act of the phase on posts and roots whose signatures were checked: each of them counts. -/
def act (g : Phase.Host Zp w.τ) (σ : Phase.Scene Zp w.τ) : (a : Phase.Act Zp w.τ) → a.Reply × Phase.Scene Zp w.τ
  | .round j x => match if σ.secret = some none then none else g.out { σ with exposed := univ } j x with
    | none => (none, σ)
    | some (m, y) => (some y, { σ with
        mem := Function.update σ.mem j m, log := (y.map fun y => (j, y.1, y.2.1)).toList ++ σ.log
        secret := if m.went ∧ σ.secret = none then
          some (if w.f < #(m.out ∪ σ.exposed) then none else some (g.family σ m 0)) else σ.secret })
  | .fix t => ((), { σ with fixed :=
      (t, ∀ j, #((σ.mem j).out ∪ {i ∈ g.plan.committee | i ∈ σ.corrupt}) ≤ w.f) :: σ.fixed })
  | a => (g.reply σ a, g.step σ a)
variable (w) in
/-- The phase's draws e.1 and the sender's e.2: its message for Encaps, its bit e.2.2.1 and its tables. -/
abbrev KeysDraws := KeysOpen.Tables w.Sd w.Cn w.keys w.Dg × Sealed w.Lb w.C
variable (w) in
/-- The session's calls so far, and the state of the phase and the sender. -/
abbrev State := List w.SeedCall × KeysOpen.State w.Lb w.keys w.Dg
/-- The answers behind the outer layer, with the phase keys pk and their seeds ψ. Tests of seeds get true seeds or fresh
ones. -/
def host (seeds : Bool) (pk : w.Pr → w.VK) (ψ : w.Pr → w.Ss) (d : w.SeedDraws) (e : w.KeysDraws) :
    (x : w.Inner) → w.State → x.Reply × w.State
  | .seed x, σ => (xAnswer (signing pk) seeds w.kem d σ.1 x, x :: σ.1, σ.2)
  | .begin r u _, σ => ((), σ.1, (KeysOpen.serve w.kem e (.begin (left r pk d σ.1) u) σ.2).2)
  | .keys (.act a), σ => match σ.2.named with
    | some n => let o := act (KeysOpen.hostAt w.kem e.1 n.1) σ.2.keys a; (some o.1, σ.1, { σ.2 with keys := o.2 })
    | none => (none, σ)
  | .keys x, σ => ((KeysOpen.serve w.kem e (.play x) σ.2).1, σ)
  | .seal x, σ => let o := KeysOpen.serve w.kem e (.seal x) σ.2; (o.1, σ.1, o.2)
  | .sign π m c, σ => (w.key.sign (w.key.keygen (ψ π)).2 m c, σ)
  | .secret π, σ => (ψ π, σ)
variable (w) in
/-- The seeds of phase keys and the session's draws. -/
abbrev Seeds := (w.Pr → w.Ss) × w.SeedDraws
instance : Fintype w.Seeds := .ofFinite _
instance : Fintype (w.Seeds × w.KeysDraws) := .ofFinite _
/-- The chance of an event on the guess, the phase's and the sender's draws and the last state. -/
def play (seeds : Bool) (𝒜 : w.Adversary) (E : Bool → w.KeysDraws → w.State → Prop) : ℝ :=
  chance (fun y : w.Seeds × w.KeysDraws => host seeds (phaseKeys y.1.1) y.1.1 y.1.2 y.2) ([], {}) (inner 𝒜)
    fun a y σ => E a.1 y.2 σ

/-! ## The reduction to EUF-CMA security for the phase key of a process -/
/-- The signed posts that a call hands in under the phase key of π. -/
def offered (π : w.Pr) : w.Call → List (w.Signable × w.Sg)
  | .round _ x s _ => {i ∈ parties r | (r.2 i).bind (·.2.getLeft?) = some π}.toList.flatMap fun i =>
      [Phase.Step.join, .deal, .state, .spread, .gather, .decide, .reveal, .digits, .spreadKeys, .gatherKeys,
        .show].flatMap fun t => ((x.1 t i).map fun y => ((i, y.1, y.2.1), s false t i)).toList ++
          ((x.2 t i).map fun y => ((i, y.1, y.2), s true t i)).toList
  | _ => []
/-- It plays the game with the challenge's key as π's, notes the first signature on a message that it did not send to
the signer, and then asks the signer no more. -/
def toEuf (seeds : Bool) (π : w.Pr) (𝒜 : w.Adversary) :
    Prog (Option (w.Signable × w.Rn)) (Sig.Reply w.VK w.Sg) (Option (w.Signable × w.Sg)) := do
  let key : w.VK ← call (R := Sig.Reply w.VK w.Sg) none
  let y ← sample (unif (w.Seeds × w.KeysDraws))
  let h := host seeds (Function.update (phaseKeys y.1.1) π key) y.1.1 y.1.2 y.2
  let o ← 𝒜.serve (fun x (s : (Option w.Run × Bool) × (w.State × List w.Signable) × Option (w.Signable × w.Sg)) =>
    let found := s.2.2 <|> (s.1.1.map (offered · π x)).bind (·.find? fun o => w.key.verify key o.1 o.2 ∧ o.1 ∉ s.2.1.2)
    (fun a => (a.1.1, a.1.2, a.2, found)) <$> (front x s.1).serve (fun u (t : w.State × List w.Signable) => match u with
      | .sign ρ m c => if ρ = π ∧ found = none then
          (fun g : w.Sg => (g, t.1, m :: t.2)) <$> call (R := Sig.Reply w.VK w.Sg) (some (m, c))
        else pure ((h (.sign ρ m c) t.1).1, t)
      | u => pure ((h u t.1).1, (h u t.1).2, t.2)) s.2.1) ((none, false), (([], {}), []), none)
  pure o.2.2.2

/-! ## The adversary of the phase's game, which plays the session itself -/
def toOpen (seeds : Bool) (𝒜 : w.Adversary) : KeysOpen.Adversary w.keys w.Dg w.Sd w.Cn w.Lb (Bool × Bool) := do
  let y ← sample (unif w.Seeds)
  Prod.fst <$> (inner 𝒜).serve (fun u (xs : List w.SeedCall) => match u with
    | .seed x => pure (xAnswer (signing (phaseKeys y.1)) seeds w.kem y.2 xs x, x :: xs)
    | .begin r v _ => (·, xs) <$> call (KeysOpen.Call.begin (left r (phaseKeys y.1) y.2 xs) v)
    | .keys x => (·, xs) <$> call (KeysOpen.Call.play x)
    | .seal x => (·, xs) <$> call (KeysOpen.Call.seal x)
    | .sign π m c => pure (w.key.sign (w.key.keygen (y.1 π)).2 m c, xs)
    | .secret π => pure (y.1 π, xs)) []

/-! ## The simulated phase, on tails that the session shows -/
variable (w) in
abbrev Fixed := Phase.Real.Secrets Zp w.Bs w.Sd w.Cn w.EK w.f × Phase.Real.Hashes w.keys.keys w.Dg
abbrev sim (x : w.Fixed) := KeysOpen.fixed w.keys w.kem x.1
variable (c : Phase.Real.Code w.keys.keys w.Dg) (x : w.Fixed) (ψ : w.Pr → w.Ss)
abbrev Both := Prog (w.SeedCall ⊕ (sim x).Call w.Lb) (Two (XCall.Reply w.Y w.Ss) Frame.Call.Reply)
def askSeed (y : w.SeedCall) : Both x (y.Reply w.Y w.Ss) := call (Sum.inl y)
def onSim (q : (sim x).Adversary w.Lb β) : Both x β := q.via fun y => call (Sum.inr y)
/-- The tail of the view v at 0: tested for the named view u, and else shown. -/
def tailAt (u v : w.R) : Both x (Fin 205 → Zp) :=
  (fun a : Option (Option (w.p.Tail (w.row v))) => (a.join.map (Setup.tail205 w.p)).getD 0) <$>
    if v = u then askSeed x (onGame (.testTail r (w.row v))) else askSeed x (onGame (.tail r (w.row v)))
def pointAt (T : Tails w.R) : w.KeysCall → Both x (Tails w.R)
  | .act (.corrupt j) => (fun a : Option (Option _) => (a.join.map fun t => Function.update T j (tails t)).getD T) <$>
      askSeed x (onGame (.tailPoint r j))
  | _ => pure T
/-- One inner call. The tails are read at 0 when the phase begins, and at a party when it is taken over. -/
def middle : (u : w.Inner) → Option (w.Run × Tails w.R) × Finset (Phase.Real.In w.keys.keys w.Dg) →
    Both x (u.Reply × Option (w.Run × Tails w.R) × Finset (Phase.Real.In w.keys.keys w.Dg))
  | .seed y, s => (·, s) <$> askSeed x y
  | .begin r u a, s => do
      let l : List (w.R × (Fin 205 → Zp)) ← (univ : Finset w.R).toList.mapM fun v => (v, ·) <$> tailAt r x u v
      onSim x (call (Frame.Call.begin (parties r \ Session.dom (p := w.p) r.1 r.2) a u))
      let T : Tails w.R := fun j q => if j = 0 then ((l.find? (·.1 = q.1)).map (·.2 q.2)).getD 0 else 0
      pure ((), s.1 <|> some (r, T), s.2)
  | .keys y, (some (r, T), L) => do
      let T ← pointAt r x T y
      (fun a => (a.1, some (r, T), a.2)) <$> onSim x (KeysOpen.downAt w.Lb w.kem x.1 c x.2 T y L)
  | .keys _, s => pure (none, s)
  | .seal y, s => (·, s) <$> onSim x (call (Frame.Call.seal y))
  | .sign π m g, s => pure (w.key.sign (w.key.keygen (ψ π)).2 m g, s)
  | .secret π, s => pure (ψ π, s)
def both (𝒜 : w.Adversary) : Both x (Bool × Bool) :=
  Prod.fst <$> (inner 𝒜).serve (middle c x ψ) (none, {.part none, .slice none})
instance : Fintype w.Fixed := .ofFinite _
instance : Fintype (w.Run → w.U → w.Y) := .ofFinite _
/-- With a table of its own, the reduction answers tests of seeds from it. -/
def relay (g : Option (w.Run → w.U → w.Y)) : (y : w.SeedCall) → y.Reply w.Y w.Ss → y.Reply w.Y w.Ss
  | .signed (.kem (.game (.testSeed r u))), a => a.map (·.map fun y => (g.map (· r u)).getD y)
  | _, a => a
/-- The adversary of the session's game. It gives the guess, the note and the sender's bit. -/
def toSession (own : Bool) (𝒜 : w.Adversary) :
    Prog w.SeedCall (XCall.Reply w.Y w.Ss) ((Bool × Bool) × Bool) := do
  let x ← sample (unif w.Fixed)
  let z ← sample (unif ((sim x).Draws w.Lb))
  let g ← sample (unif (w.Run → w.U → w.Y))
  (fun o => (o.1, z.2.1.2.1)) <$> (both c x ψ 𝒜).serve (fun u (σ : (sim x).State w.Lb) => match u with
    | .inl y => (fun a => (relay (if own then some g else none) y a, σ)) <$> call y
    | .inr y => pure (Frame.host false z y σ)) {}
instance : Fintype (w.Pr → w.Ss) := .ofFinite _
/-- The same in the session's game with ideal signatures and drawn secrets. -/
def toKem (own : Bool) (𝒜 : w.Adversary) :
    Prog (Session.Real.KCall w.seed w.Dg) (Session.Real.KCall.Reply w.Y) ((Bool × Bool) × Bool) := do
  let ψ ← sample (unif (w.Pr → w.Ss))
  Session.Real.unsign (signing (phaseKeys ψ)) (Session.Real.toSigned (toSession c ψ own 𝒜))
/-- The adversary of one key's game plays the session with fresh seeds and tails. -/
def toKey (𝒜 : w.Adversary) : Prog (Timelock.Call w.Lb w.C) Timelock.Call.Reply Bool := do
  let y ← sample (unif w.Seeds)
  let x ← sample (unif w.Fixed)
  Frame.toKey ((·.1.1) <$> (both c x y.1 𝒜).serve (fun u (xs : List w.SeedCall) => match u with
    | .inl z => pure (xAnswer (signing (phaseKeys y.1)) false w.kem y.2 xs z, z :: xs)
    | .inr z => (·, xs) <$> call z) [])

/-! ## The claims -/
variable (N q : ℕ) (γ : ℝ) (𝒜 : w.Adversary)
/-- Forge, Collide, Hit, Fail and Guess for the phase, with n rounds among q calls. -/
def keysTerm (n : ℕ) (seeds : Bool) : ℝ :=
  ∑ π, (w.core.euf (Sig.onDigests w.digest (toEuf seeds π 𝒜)) + w.core.clash w.digest (toEuf seeds π 𝒜)) +
    KeysOpen.added w.kem c N ((3 * N + 1) * q) n γ (toOpen seeds 𝒜)
/-- The same for the session, where a party has L processes in one attempt at most. -/
def seedTerm (L n : ℕ) (real own : Bool) : ℝ :=
  let Q := (4 * N + 2 * Fintype.card w.R + 1) * q
  Session.Real.collide w.Dg N (6 * Q) n + Session.Real.added real w.kem N (6 * Q) n γ (toKem c own 𝒜) +
    (∑ ψ, Session.Real.hforge (schemes (phaseKeys ψ)) w.hash real w.kem (Session.Real.toSigned (toSession c ψ own 𝒜))) /
      Fintype.card (w.Pr → w.Ss) + Session.Real.guess w.P w.Pr w.Gs w.Lg L Q
/-- Counts of calls. q bounds all calls, a and a' the rounds of session and phase, g these rounds together with the
calls for a signature under a long-term key, n, l and m the session's calls of H(pad; ·), H(weigh; ·) and H(seed; ·),
l' the phase's calls of H(weigh; ·), v the verdicts, and h the hashes of sealing with the verdicts. -/
structure Tally where (q a a' g n l m l' h v : ℕ)
/-- A program keeps the counts k, where game reads some of its calls as calls of this game. -/
def Tallied {Q : Type} {A : Q → Type} (game : Q → Option w.Call) (𝒜 : Prog Q A Bool) (k : Tally) : Prop :=
  let C (o : w.Call → Bool) := 𝒜.Calls fun x => (game x).any o
  𝒜.Calls (fun _ => true) k.q ∧ C (· matches .seed (.signed (.round ..))) k.a ∧ C (· matches .round ..) k.a' ∧
  C (· matches .seed (.signed (.round ..)) | .round .. | .seed (.signed (.sign ..))) k.g ∧
  C (· matches .seed (.signed (.kem (.game (.hashPad ..))))) k.n ∧
  C (· matches .seed (.signed (.kem (.game (.hashWeigh ..))))) k.l ∧
  C (· matches .seed (.signed (.kem (.game (.hashSeed ..))))) k.m ∧ C (· matches .look (.hashWeigh ..)) k.l' ∧
  C (· matches .seal (.tag _) | .seal (.mask _) | .seal (.reject _) | .seal (.verdict ..)) k.h ∧
  C (· matches .seal (.verdict ..)) k.v
structure Bounds where (message seeds root : ℝ)
/-- The bounds for the message, for tested seeds and for a false root of keys. -/
def bounds (B B' L : ℕ) (η η' : ℝ) (k : Tally) : Bounds :=
  let split := Session.Frame.split (Pr := w.Pr) N B η k.l; let split' := Phase.Game.split N B' η' k.l' k.a'
  let keys seeds := split' + keysTerm c N k.q γ 𝒜 k.a' seeds
  let seed real own := seedTerm c N k.q γ 𝒜 L k.a real own
  let hop seeds := keys seeds + 3 * (split + seed true (!seeds)) + seed false (!seeds) + k.n / Fintype.card w.K +
    k.m / Fintype.card Zp ^ w.p.a
  let ℬ := toKey c 𝒜; let m := w.keys.kem
  { message := hop true + split' + (1 / 2 ^ 261 +
      |Timelock.cca m (Timelock.toCca m ℬ) true - Timelock.cca m (Timelock.toCca m ℬ) false| +
      |Timelock.cca m (Timelock.toFind m ℬ) true - Timelock.cca m (Timelock.toFind m ℬ) false| +
      Timelock.advG m ℬ + Timelock.advPrf m ℬ + Timelock.fails m + Timelock.failsStock m +
      2 * (k.v + k.h) / 2 ^ 256) / (1 - 0.9 / 2 ^ 83)
    seeds := hop true + hop false
    root := 2 * keys true + 3 * split + 4 * seed true false }
variable (w)
structure Ok (N B B' L : ℕ) (ε η η' γ : ℝ) : Prop where
  seed : w.seed.Ok N B ε η
  keys : w.keys.Ok N B' η'
  restarts : Session.Real.Restarts w.seed L
  spread : Session.Real.Spread w.kem γ
  sizes : 2 * N < 3329 ∧ Fintype.card w.Dg ≤ Fintype.card (Session.Point w.p w.seed.τ) ∧
    Fintype.card w.Dg ≤ Fintype.card (w.Col → Zp)
  row : w.row.Injective ∧ ∀ u, 205 ≤ w.p.t (w.row u)
/-- What the reductions ask, secrecy of the message and of tested seeds, and true final roots of keys. -/
def Claim : Prop := ∀ N B B' L ε η η' γ c, w.Ok N B B' L ε η η' γ → ∀ (𝒜 : w.Adversary) k, Tallied some 𝒜 k →
  let t := bounds c N γ 𝒜 B B' L η η' k
  ((∀ s π, (toEuf s π 𝒜).Calls (fun _ => true) (k.a' + 1)) ∧
    (∀ s j ek y, (KeysOpen.toCca w.kem c j (toOpen s 𝒜) ek y).Calls (fun _ => true) (N * k.a')) ∧
    (∀ own, (toKem c own 𝒜).Calls (· matches .game (.round ..)) k.a ∧
      (toKem c own 𝒜).Calls (fun _ => true) (6 * ((4 * N + 2 * Fintype.card w.R + 1) * k.q))) ∧
    (∀ ψ real own i, (Session.Real.toEufAt (schemes (phaseKeys ψ)) w.hash real w.kem i (Session.Real.toSigned
      (toSession c ψ own 𝒜))).Calls (fun _ => true) (k.g + 1)) ∧
    (toKey c 𝒜).Calls (· matches .verdict ..) k.v) ∧
  |play true 𝒜 (fun b e _ => b = e.2.2.1) - 1 / 2| ≤ t.message ∧
  |play true 𝒜 (fun b _ _ => b) - play false 𝒜 fun b _ _ => b| ≤ t.seeds ∧
  play true 𝒜 (fun _ e σ => KeysOpen.FalseKeys w.kem e.1 σ.2) ≤ t.root
end World
end Seed.EpochReal

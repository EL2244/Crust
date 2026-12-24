import Rime.Estimates.Repair.Model.Protocol
/-! # Suites 7 and 11: the game below repair

The inner game with two calls in place of those of repair. spare shows the seeds that a signer shares with a corrupt
party, or the difference of two signers' seeds, and adopt makes a signer for a party from offered seeds. -/
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Still
open Classical Finset Function Shared.Games Common
variable {G : Setting} {T : Signer G}
/-- The end of adopt: it tests the offered seeds and runs Load. -/
def install (q : Party G) (P : Public G) (l : List (PieceSet G × Key)) : X T (Option (Held G) × List Bool × List Key) := do
  let ok := (← (tested P l).run).getD []
  match found q (passed l ok) with
  | some x => (fun a => (a, ok, if a.isSome then [] else x)) <$> (load P q x).run
  | none => pure (none, ok, [])
/-- An offer for adopt: a set with a seed in the clear, or with the number of a signer and an offset to the seed that this
signer holds for the set. -/
abbrev Offer (G : Setting) := PieceSet G × (Key ⊕ ℕ × Key)
/-- The calls of key generation and signing, with spare and adopt. -/
inductive Call (T : Signer G)
  | ora (z : Ora T) | name (p : Description G) | start (i : Party G) | step (m : ℕ) (r : Reply G) | recover (i : Party G) (r : RecoveryData G)
  | request (s link : ℕ) (x : T.Req) | away (i : Party G) (x : Away G)
  | spare (s : ℕ) (o : Option ℕ) (q : Party G) | adopt (r : RecoveryData G) (q : Party G) (l : List (Offer G))
/-- The type of the reply to each call. -/
abbrev Call.Reply : Call T → Type
  | ora z => z.Ans | name _ => Unit | start _ | step .. => Option (Message G) | recover .. => Bool × Bytes
  | request _ _ x => Option (T.Rep x) | away _ x => Option x.Reply | spare .. => Option (List Key) | adopt .. => Bool × List Bool × List Key
/-- The calls of an oracle. All other calls are messages. -/
def Call.isOra : Call T → Bool | ora _ => true | _ => false
/-- The seeds, the honest identity keys, the named description, the other descriptions in use, the runs, the signers, the
states of their links and the records. -/
structure State (T : Signer G) where
  (seed : Party G → Key) (vk : Party G → Option G.W.identity.VK) (description : Option (Description G)) (away : List (Description G))
  (runs : List (Party G × Option (Run G))) (signers : List (Group G × Held G)) (links : ℕ × ℕ → T.Link)
  (log : List (Dig × Party G × Note G))
/-- The set and seed that an offer stands for. An offer that names a signer of another group gives none. -/
def State.value (s : State T) (gid : Dig) (x : Offer G) : Option (PieceSet G × Key) := match x.2 with
  | .inl y => some (x.1, y)
  | .inr (n, d) => (s.signers[n]?.filter (·.1.gid = gid)).map fun a => (x.1, xor (a.2.seed x.1) d)
/-- If o is none, the seeds that signer n shares with the party q, given only if free holds. Otherwise the differences
between these seeds and those of signer o, if both signers have one group and one party. -/
def State.spared (s : State T) (free : Prop) (n : ℕ) (o : Option ℕ) (q : Party G) : Option (List Key) := do
  let a ← s.signers[n]?
  match o with
  | none => if free then some ((common a.2.i q).map a.2.seed) else none
  | some n' => do
    let b ← s.signers[n']?
    if b.1.gid = a.1.gid ∧ b.2.i = a.2.i then some ((common a.2.i q).map fun C => xor (a.2.seed C) (b.2.seed C)) else none
/-- How the game answers each call. Key generation, recovery, requests and away are those of the inner game. spare shows
seeds in the clear only for a corrupt party q, and adopt runs Check and install for an honest party on at most N times
G.width offers. -/
def answer : (x : Call T) → State T → X T (x.Reply × State T)
  | .ora z, s => (·, s) <$> call z
  | .name p, s => pure ((), if s.description = none ∧ p ∉ s.away ∧ Injective p.keys ∧ ∀ i, Honest i → s.vk i = some (p.keys i)
      then { s with description := p } else s)
  | .start i, s => match s.description with
    | some p => if Honest i ∧ s.runs.length < G.W.qRun ∧ (i = G.W.h → s.runs.countP (·.1 = i) < G.W.qG) then
        (fun r => (r.map (·.1), { s with runs := s.runs ++ [(i, r.map (·.2))] })) <$> (start p (s.seed i) i).run
      else pure (none, s)
    | none => pure (none, s)
  | .step m r, s => match s.description, s.runs[m]? with
    | some p, some (i, some a) =>
      (a.step p (s.seed i) i r).run >>= fun o => (·, { s with runs := s.runs.set m (i, o.bind (·.2)) }) <$>
        o.elim (a.spill i r).run fun x => pure (some x.1)
    | _, _ => pure (none, s)
  | .recover i r, s => match s.description with
    | some p => if Honest i then
        (recover p (s.seed i) i r).run >>= fun o => (fun b => ((o.isSome, b.getD []), { s with signers := s.signers ++ o.toList })) <$>
          o.elim (unboxed p (s.seed i) i r).run fun _ => pure none
      else pure ((false, []), s)
    | none => pure ((false, []), s)
  | .request n l x, s => match s.signers[n]? with
    | some (g, a) => (fun r => (r.1, { s with links := update s.links (n, l) r.2.1, log := r.2.2.map (g.gid, a.i, ·) ++ s.log }))
        <$> (T.step g a.toShare (room s.log g.gid) x (s.links (n, l))).via a.answer
    | none => pure (none, s)
  | .away i x, s => if Honest i ∧ ∀ p ∈ s.description, x.root ≠ some (.inl p) then
      (·, { s with away := (x.root.bind Sum.getLeft?).toList ++ s.away }) <$> (x.answer (s.seed i)).run
    else pure (none, s)
  | .spare n o q, s => pure (s.spared (¬ Honest q) n o q, s)
  | .adopt r q l, s => match s.description with
    | some p => if Honest q ∧ l.length ≤ G.n * G.width then (check p r).run >>= fun o => match o with
        | some g => (fun x => ((x.1.isSome, x.2), { s with signers := s.signers ++ x.1.toList.map (g, ·) })) <$>
            install q r.publicValues (l.filterMap (s.value g.gid))
        | none => pure ((false, [], []), s)
      else pure ((false, [], []), s)
    | none => pure ((false, [], []), s)
/-- The game below repair. -/
def game (T : Signer G) (c : Win) : Game (Party G → Option G.W.identity.VK) (Call.Reply (T := T)) (Forgery G) where
  σ := State T
  Z := Ora T
  V := Ora.Ans
  ν := Ora.law
  first _ := lower do
    let seed ← sample (unif (Party G → Key))
    let xi ← each G.n fun i => if Honest i then (H (T := T) (.identity (seed i))).run else pure none
    let vk := fun i => (xi i).map fun x => (G.W.identity.gen x).1
    pure (vk, ⟨seed, vk, none, [], [], [], fun _ => T.empty, []⟩)
  host x s := lower (answer x s)
  last f s := lower <| s.description.elim (pure false) fun p => do
    (← (check p f.recoveryData).run).elim (pure false) fun g =>
      verdict T c (fun y => call (Ora.f y)) g.pk (under s.log g.gid) f.ctx f.msg f.first f.second
/-- An adversary of this game. It gets the honest identity keys and hands in a forgery. -/
abbrev Attacker (T : Signer G) := (Party G → Option G.W.identity.VK) → Prog (Call T) Call.Reply (Forgery G)
end Rime.Estimates.Repair.Still

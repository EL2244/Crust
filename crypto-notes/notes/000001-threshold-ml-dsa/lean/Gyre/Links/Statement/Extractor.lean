import Gyre.Links.Statement.Hashed
import Gyre.Links.Statement.Simulator
/-! # The extractor, and the claims on real digests

The extractor plays an adversary of the protocol with digests inside the game of `Gyre.Links.Statement.Real`. It gives each digest a
meaning when the digest is made, from the meanings of the digests in its input, and passes each other call of the oracle on
with meanings in place of digests. It holds identity keys of its own and signs the texts with digests itself.

Limits of the claims: calls of the oracle are classical. The stock signer's game shows all of `t` (`euf65 true`). The signature
scheme, the KEM and ExpandA are parameters with no instance or number here. Spare keys have no term, since no honest party
objects to an honest dealer on the ideal service. The caps on the counts only keep the bounds' arithmetic in range. No claim counts time, and the simulator
keeps the costs that `Gyre.Links.Statement.Simulator` lists. The extractor
multiplies the calls by `N + 1`, which costs up to 9 bits on guesses of keys and up to 27 on the terms
over `2 ^ 512`, beside the proof of Theorem 4 in proofs/gyre-links.md. -/
noncomputable section
namespace Gyre.Links.Hashed
open Common Gyre.Circuit Gyre.Engine Classical Finset
open scoped BigOperators
variable {p : Setup} {π : Primitives} [Inhabited π.kem.CT]

inductive Meaning (p : Setup) (π : Primitives)
  | wire (w : Parcel p π) | batch (sid : Batch p π.bare) | script (sid : Batch p π.bare) (V : Script p π.bare)
  | label (a : Label p π.bare) | body (v : List Fq) | nonce (n : ℕ) (i : Party p) (job : Job) (ek : π.kem.EK)
/-- The inputs that were hashed, the meanings, and the corrupt headers at their first sight. -/
structure Core (p : Setup) (π : Primitives) where
  (seen : List (In p π)) (means : List (Digest × Meaning p π)) (entries : List ((Digest × Party p × Digests p) × Wires p π.bare))
namespace Core
variable (c : Core p π)
def get (d : Digest) : Option (Meaning p π) := (c.means.find? (·.1 = d)).map (·.2)
def wire (d : Digest) : Option (Parcel p π) := (c.get d).bind fun | .wire w => some w | _ => none
def batch (d : Digest) : Option (Batch p π.bare) := (c.get d).bind fun | .batch b => some b | _ => none
def script (d : Digest) : Option (Batch p π.bare × Script p π.bare) := (c.get d).bind fun | .script b V => some (b, V) | _ => none
def label (d : Digest) : Option (Label p π.bare) := (c.get d).bind fun | .label a => some a | _ => none
def body (d : Digest) : Option (List Fq) := (c.get d).bind fun | .body v => some v | _ => none
def job : Job → Option (Links.Job p π.bare) | .keygen => some .keygen | .sign d w B => (c.label d).map (.sign · w B)
def within (b : Batch p π.bare) (V : Digest) : Option (Script p π.bare) := ((c.script V).filter (·.1 = b)).map (·.2)
def claim (b : Batch p π.bare) : Claim → Option (Links.Claim p π.bare)
  | .vouch V => (c.within b V).map .vouch
  | .shares V d => do pure (.shares (← c.within b V) (← c.body d))
  | .vote => some .vote
/-- The parcels behind a header. Those of an honest dealer must all be known. -/
def wires (sid : Digest) (i : Party p) (d : Digests p) : Option (Wires p π.bare) :=
  if i ∈ p.C then (c.entries.find? (·.1 = (sid, i, d))).map (·.2)
  else if ∀ l, ∀ a ∈ d l, (c.wire a).isSome then some fun l => (d l).bind c.wire else none
/-- A corrupt header is read at its first sight. The dealer's own parcel holds the entry's number, so that the map is one to one. -/
def sight (sid : Digest) (i : Party p) (d : Digests p) : Core p π :=
  if i ∈ p.C ∧ (c.wires sid i d).isNone then { c with entries := c.entries ++ [((sid, i, d), fun l =>
    if l = i then some ⟨false, (default : π.kem.CT), 0, 0, fun t => (c.entries.length / q ^ t.val : ℕ)⟩
    else if l ∈ p.C then none else (d l).bind c.wire)] } else c
/-- A list. A corrupt hello becomes the number of the list, and an honest one must be that of a process. -/
def members (job : Job) (M : Hellos p π) (o : Finset (Party p × Party p)) : Option (Members p) :=
  let named (i : Party p) (m : Digest × π.kem.EK) : Option ℕ := if i ∈ p.C then some c.seen.length else
    (c.get m.1).bind fun | .nonce n i' job' ek => if i' = i ∧ job' = job ∧ ek = m.2 then some n else none | _ => none
  if (o = ∅ ∨ ∃ i ∈ p.C, (M i).isSome) ∧ ∀ i, ∀ m ∈ M i, (named i m).isSome then some fun i => (M i).bind (named i) else none
/-- The input with meanings in place of digests. -/
def route : (x : In p π) → Option {y : Links.In p π.bare // y.Out = x.Out}
  | .mask f K ct sid i l κ => (c.batch sid).map fun b => ⟨.mask f K ct b i l κ, rfl⟩
  | .kappa k sid i l => (c.batch sid).map fun b => ⟨.kappa k b i l, rfl⟩
  | .stream k sid i l => (c.batch sid).map fun b => ⟨.stream k b i l, rfl⟩
  | .half k sid i l => (c.batch sid).map fun b => ⟨.half k b i l, rfl⟩
  | .tag k sid i l y => (c.batch sid).bind fun b => (c.claim b y).map fun z => ⟨.tag k b i l z, rfl⟩
  | .pad k sid V G v i l => (c.batch sid).bind fun b => (c.within b V).map fun W => ⟨.pad k b W G v i l, rfl⟩
  | .deal sid i d => (c.batch sid).bind fun b => (c.wires sid i d).map fun w => ⟨.deal b i w, rfl⟩
  | .coin V => (c.script V).map fun y => ⟨.coin y.1 y.2, rfl⟩
  | _ => none
/-- The meaning of a new digest, given the challenges of the headers in a first transcript. -/
def meaning (γ : Party p → Ext Fq) : In p π → Option (Meaning p π)
  | .hash (.parcel w) => some (.wire w)
  | .hash (.list job M o) => do pure (.batch (← c.job job, ← c.members job M o))
  | .hash (.first sid D h) => do
    let b ← c.batch sid
    if ∀ i, ∀ k ∈ h i, (c.wires sid i k.digests).isSome then
      pure (.script b ⟨D, fun i => (h i).bind fun k => (c.wires sid i k.digests).map (⟨·, k.sigma, γ i⟩), []⟩) else none
  | .hash (.next V e) => (c.script V).map fun y => .script y.1 (y.2.push e)
  | .hash (.name sid V rho t) => do
    let b ← c.batch sid
    if b.1 = .keygen then pure (.label ⟨b.2, ← c.within b V, rho, t⟩) else none
  | .hash (.body v) => some (.body v)
  | .nonce n i job ek => if ∀ y ∈ c.means, ∀ i job ek, y.2 ≠ .nonce n i job ek then some (.nonce n i job ek) else none
  | _ => none
end Core
/-- The corrupt headers in an input are read before it is answered. -/
def Core.before (c : Core p π) : In p π → Core p π
  | .deal sid i d => c.sight sid i d
  | .hash (.first sid _ h) => (List.finRange p.N).foldl (fun c i => (h i).elim c fun k => c.sight sid i k.digests) c
  | _ => c
def In.digest : (x : In p π) → x.Out → Option Digest | .hash _, v | .nonce .., v => some v | _, _ => none
/-- One call of the oracle, answered by `back`, with the record kept up. -/
def note {Q : Type} {R : Q → Type} (back : Core p π → (x : In p π) → Prog Q R x.Out) (x : In p π) (c : Core p π) :
    Prog Q R (x.Out × Core p π) := do
  let c := c.before x
  let γ ← match x with
    | .hash (.first sid _ h) => each p.N fun i => (h i).elim (pure 0) fun k => back c (.deal sid i k.digests)
    | _ => pure 0
  let v ← back c x
  pure (v, match x.digest v with
    | some d => if x ∈ c.seen then c else
      { c with seen := x :: c.seen, means := c.means ++ ((c.meaning γ x).map (d, ·)).toList }
    | none => c)

/-! ## The extractor -/
/-- What is public of a process. -/
structure Face (p : Setup) (π : Primitives) where
  (party : Party p) (job : Job) (hello : Digest × π.kem.EK) (batch : Option (Digest × Hellos p π)) (own : Option (Head p)) (V : Digest)
structure Desk (p : Setup) (π : Primitives) where (core : Core p π) (book : Book p.N π) (faces : List (Face p π))
abbrev Below (p : Setup) (π : Primitives) := Two (Two (Links.In.Out (p := p) (π := π.bare)) fun _ : Links.Move p π.bare => Links.Sent p π.bare)
  (In.Out (p := p) (π := π))
/-- It calls the game below and a private table. -/
abbrev Ex (p : Setup) (π : Primitives) := StateT (Desk p π) (Prog ((Links.In p π.bare ⊕ Links.Move p π.bare) ⊕ In p π) (Below p π))
def routed (c : Core p π) (x : In p π) : Prog ((Links.In p π.bare ⊕ Links.Move p π.bare) ⊕ In p π) (Below p π) x.Out :=
  match c.route x with
  | some y => cast y.2 <$> call (R := Below p π) (.inl (.inl y.1))
  | none => call (R := Below p π) (.inr x)
def move (mv : Links.Move p π.bare) : Ex p π (Links.Sent p π.bare) := StateT.lift (call (R := Below p π) (.inl (.inr mv)))
variable (z : Seeds p.N π) (enc : Text p π → Bytes)
/-- Public code of the parties. It enrols the keys of corrupt parties, signs under the extractor's keys, verifies under these and the enrolled keys, and uses no link and no decapsulation. -/
def own {α : Type} (c : Code p π α) : Ex p π α := fun s => c.serve (fun
  | .inl x, s => (fun y => (y.1, { s with book := y.2 })) <$> service p.C True True z x s.book
  | .inr x, s => (fun y => (y.1, { s with core := y.2 })) <$> note routed x s.core) s
def plain (o : Links.Sent p π.bare) : Sent p π := { values := o.values, keys := o.keys, tags := o.tags, ct := o.ct }
def proofs (sid : Digest) (y : Party p → Claim) (τ : Proofs p π) : Code p π (Proofs p π.bare) := each p.N fun i => match τ i with
  | some (.inl a) => pure (some (.inl a))
  | some (.inr s) => (fun (b : Prop) => if b then some (.inr ()) else none) <$> signedBy enc i (.claim sid (y i)) (some s)
  | none => pure none
def setFace (n : ℕ) (x : Face p π) : Ex p π Unit := modify fun s => { s with faces := s.faces.set n x }
/-- A move below, and the digests that the process makes if it goes on. -/
def follow (n : ℕ) (x : Face p π) (sid : Digest) (old : Links.Sent p π.bare) (mv : Links.Move p π.bare) (body : Bool := false) :
    Ex p π (Sent p π) := do
  let o ← move mv
  let new ← move (.status n)
  if body then let _ ← own z (hash (.body o.values))
  if let (some V, some W) := (old.script, new.script) then
    if let some e := W.rest[V.rest.length]? then
      let d ← own z (hash (.next x.V e))
      setFace n { x with V := d }
      if let some a := new.names[old.names.length]? then let _ ← own z (hash (.name sid d a.rho a.t))
  pure (plain o)
def act (n : ℕ) (x : Face p π) (sid : Digest) (M : Hellos p π) (old : Links.Sent p π.bare) : Move p π → Ex p π (Sent p π)
  | .answer _ l t => do
    if ← own z (signedBy enc l (.objection x.party) (some t)) then plain <$> move (.answer n l ()) else pure {}
  | .attest _ y => do
    let c := (← get).core
    let some y' := (c.batch sid).bind (c.claim · y) | pure {}
    if ((← move (.attest n y')).sigs x.party).isSome then
      (fun σ => { sigs := fun _ => σ }) <$> own z (use (.sign x.party (enc (.claim sid y)))) else pure {}
  | .vote _ => plain <$> move (.vote n)
  | .disclose _ τ => do plain <$> move (.disclose n (← own z (proofs enc sid (fun _ => .vote) τ)))
  | .test _ D h w t a => if old.halted ∨ old.script.isSome then pure {} else do
    if ¬ (← own z (signed enc sid h t)) then return {}
    let (ok, γ) ← own z (opened x.party sid M D h w)
    if ¬ (ok ∧ h x.party = x.own) then return plain (← move (.test n ∅ (fun _ => none) (fun _ => none) fun _ => none))
    let c := (← get).core
    let o ← move (.test n D (fun i => (h i).bind fun k => (c.wires sid i k.digests).map (⟨·, k.sigma, γ i⟩)) (fun _ => some ()) a)
    let σ ← own z (each p.N fun i => if (o.sigs i).isSome then use (.sign x.party (enc (.objection i))) else pure none)
    if (← move (.status n)).script.isSome then setFace n { x with V := ← own z (hash (.first sid D h)) }
    pure { sigs := σ }
  | mv => if old.halted ∨ old.script.isNone then pure {} else match mv with
    | .parts _ g => plain <$> move (.parts n g)
    | .vouch _ => plain <$> move (.vouch n)
    | .sums _ o => follow z n x sid old (.sums n o)
    | .coin _ => follow z n x sid old (.coin n)
    | .message _ m => follow z n x sid old (.message n m)
    | .release _ => follow z n x sid old (.release n) true
    | .pass _ τ => do follow z n x sid old (.pass n (← own z (proofs enc sid (fun _ => .vouch x.V) τ)))
    | .take _ P τ => do
      let d ← own z (each p.N fun i => hash (.body (P.map (·.at i))))
      follow z n x sid old (.take n P (← own z (proofs enc sid (fun i => .shares x.V (d i)) τ)))
    | _ => pure {}
def mimic (mv : Move p π) : Ex p π (Sent p π) := do
  let s ← get
  match mv, s.faces[mv.proc]? with
  | .enrol i vk ek, _ => do own z (use (.enrol i vk ek)); plain <$> move (.enrol i () ek)
  | .start i job, _ => do
    let some job' := s.core.job job | pure {}
    let some e := (← move (.start i job')).ek | pure {}
    let v : Digest ← own z (ask (π := π) (.nonce s.faces.length i job e))
    let σ ← own z (use (.sign i (enc (.hello job v e))))
    modify fun s => { s with faces := s.faces ++ [⟨i, job, (v, e), none, none, 0⟩] }
    pure { hello := some (v, e), sigs := fun _ => σ }
  | .deal n M a b, some x => do
    let j := x.party
    if ¬ (x.batch = none ∧ M j = some x.hello ∧ (← own z (vetted enc x.job M a b))) then return {}
    let sid ← own z (hash (.list x.job M {y | (b y.1 y.2).isSome}))
    let some sid' := (← get).core.batch sid | pure {}
    let o ← move (.deal n sid'.2 (fun i => ((M i).getD x.hello).2) (fun _ => some ()) fun l => (b l j).map fun _ => ())
    let some k := o.head | pure {}
    let d ← own z (each p.N fun l => (k.wires l).elim (pure none) fun w => some <$> hash (.parcel w))
    let σ ← own z (use (.sign j (enc (.head sid ⟨d, k.sigma⟩))))
    setFace n { x with batch := some (sid, M), own := some ⟨d, k.sigma⟩ }
    pure { head := some (⟨d, k.sigma⟩, k.wires), sigs := fun _ => σ }
  | mv, some x => x.batch.elim (pure {}) fun b => do act z enc mv.proc x b.1 b.2 (← move (.status mv.proc)) mv
  | _, none => pure {}
def respond : (x : In p π ⊕ Move p π) → Ex p π (Two In.Out (fun _ => Sent p π) x)
  | .inl (.nonce ..) => pure 0
  | .inl x => own z (ask x)
  | .inr mv => mimic z enc mv
/-- The adversary of the game with ideal digests. It uses the identity keys of its own seeds. -/
def extractor (𝒜 : Adversary p π) : Links.Adversary p π.bare := fun keys => do
  let z₀ ← closed (seeds π)
  let z := { z₀ with kem := fun i => ((keys i).2, (z₀.kem i).2) }
  aside In.law do
    let ((a, y), s) ← (𝒜 z.public).serve (respond z enc) ⟨⟨[], [], []⟩, .empty, []⟩
    pure ((s.core.label a).getD ⟨fun _ => none, ⟨∅, fun _ => none, []⟩, 0, 0⟩, y)

/-! ## The claims -/
/-- The adversary and the parties call the oracle at most `Q` times in all, and the adversary makes at most `a` moves. -/
def Counted (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) (𝒜 : Adversary p π) (Q a : ℕ) : Prop :=
  ∀ k, (served enc Γ H E 𝒜 k).Calls Sum.isRight Q ∧ (𝒜 k).Calls Sum.isLeft Q ∧ (𝒜 k).Calls Sum.isRight a
/-- A new digest meets one that was named before. -/
def clashes (p : Setup) (Q : ℕ) : ℝ := (p.N ^ 2 + 3) * Q ^ 2 / 2 ^ 512
/-- On the ideal service, a forger against the parties with digests gives one against the parties with ideal digests. -/
def Hashes : Prop := ∀ (p : Setup) (π : Primitives) [Inhabited π.kem.CT] (enc : Text p π → Bytes) (enc₀ : Links.Text p π.bare → Bytes)
  Γ H E (𝒜 : Adversary p π) (NG N Q a : ℕ), p.Ok → Function.Injective enc → Function.Injective enc₀ → Counted enc Γ H E 𝒜 Q a → Q ≤ 2 ^ 250 →
  chance p.C True (client enc Γ H E NG N 𝒜) ≤ chance p.C True (Links.client enc₀ Γ H E NG N (extractor enc 𝒜)) + clashes p Q ∧
  Links.Counted (extractor enc 𝒜) ((p.N + 1) * (Q + 2 * a)) (3 * a)
/-- From the protocol with real digests, links, tags and signatures to the stock signer, ML-DSA-65's own MLWE instance, the
identity signatures and the KEM. -/
def Unforgeable : Prop := ∀ (p : Setup) (π : Primitives) [Inhabited π.kem.CT] [Inhabited π.sig.Sig] (enc : Text p π → Bytes)
  (enc₀ : Links.Text p π.bare → Bytes) H E (𝒜 : Adversary p π) (NG N Q a L : ℕ), p.Ok → Function.Injective enc →
  Function.Injective enc₀ → Counted enc gyre H E 𝒜 Q a → Q ≤ 2 ^ 250 → a ≤ 2 ^ 250 → 6 ≤ L →
  let W := World.plain H E; let B := client enc gyre H E NG N 𝒜; let S := simulator enc₀ gyre H E (extractor enc 𝒜)
  let Q' := (p.N + 1) * (Q + 2 * a)
  chance p.C False B ≤ ∑ g ∈ range NG, (W.euf65 true L (Online.toStock W L (toOnline H E g N S)) +
      ∑ τ ∈ range N, W.mlwe65 (Online.toMlwe W false L (toOnline H E g N S) τ)) +
    NG * (N * (𝔼 rho, min 1 (7 / 4 * Common.Regularity.fine (E rho))) + N / 2 ^ 299) + (Q' + 6 * p.N * a) * luck p +
    ∑ i ∈ p.Cᶜ, π.sig.euf Env.closed (forger p.C B i) + ∑ x ∈ p.Cᶜ ×ˢ p.Cᶜ, π.kem.cca Env.closed (opener p.C B x.1 x.2) +
    #(p.Cᶜ ×ˢ p.Cᶜ) * π.failure + guesses p Q' (3 * a) + clashes p Q
end Gyre.Links.Hashed

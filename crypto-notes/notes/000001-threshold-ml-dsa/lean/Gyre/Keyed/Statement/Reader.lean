import Gyre.Keyed.Statement.Meanings
import Gyre.Keyed.Statement.Simulator
/-! # The extractor's moves, and the claim on typed inputs

Limits of the claims, beside those of the simulator's file: corruption is static, with at most `f < T / 2` corrupt parties of `N ≤ 128`
(`p.Ok`). Calls of the oracle are classical, and the oracle is independent of `H`, ExpandA, the KEM and the signatures. There is one record,
so `NG` counts tries at its key. The stock signer's game shows all of `t`. The caps `2 ^ 250` only keep counters small.
No claim counts time, signatures or decapsulations, and a call for a stream or pads draws `2 ^ 25` values.
The extractor runs the public form of a program again at each move (`shape`). -/
noncomputable section
namespace Gyre.Keyed.Typed
open Common Gyre.Circuit Gyre.Engine Classical Finset
open scoped BigOperators
variable {p : Setup} {π : Primitives} [Inhabited π.kem.CT]

/-- What is public of a process. -/
structure Face (p : Setup) (π : Primitives) where
  (party : Party p) (job : Job) (task : Digest) (key : Rho × Vec 6 Fq × Digest) (hello : Digest × π.kem.EK) (batch : Option (Batch p π))
  (own : Option (Head p)) (V : Digest) (approved : Option Digest)
structure Desk (p : Setup) (π : Primitives) where
  (core : Core p π) (book : Book p.N π) (faces : List (Face p π)) (linked : Finset (Party p)) (record : Option (Record p π))
  (names : List (Party p × Digest × Rho × Vec 6 Fq))
abbrev Under (p : Setup) (π : Primitives) := Two (Two (Keyed.In.Out (p := p) (π := π.bare)) fun _ : Keyed.Move p π.bare => Keyed.Sent p π.bare)
  (In.Out (p := p) (π := π))
/-- It calls the game below and a private table. -/
abbrev Ex (p : Setup) (π : Primitives) := StateT (Desk p π) (Prog ((Keyed.In p π.bare ⊕ Keyed.Move p π.bare) ⊕ In p π) (Under p π))
def routed (c : Core p π) (x : In p π) : Prog ((Keyed.In p π.bare ⊕ Keyed.Move p π.bare) ⊕ In p π) (Under p π) x.Out :=
  match c.route x with
  | some y => cast y.2 <$> call (R := Under p π) (.inl (.inl y.1))
  | none => call (R := Under p π) (.inr x)
def move (mv : Keyed.Move p π.bare) : Ex p π (Keyed.Sent p π.bare) := StateT.lift (call (R := Under p π) (.inl (.inr mv)))
variable (z : Seeds p.N π) (enc : Use × Digest → Bytes) (mat : Rho → Vec 6 Fq → List Fq) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
/-- Public code of the parties. It enrols, signs and verifies under the extractor's keys. -/
def own {α : Type} (c : Code p π α) : Ex p π α := fun s => c.serve (fun
  | .inl (.enrol i vk ek), s => pure ((), if i ∈ p.C ∧ s.book.enrolled i = none ∧ ∀ j ∉ p.C, (z.kem j).1 ≠ ek then
      { s with book := { s.book with enrolled := Function.update s.book.enrolled i (some (vk, ek)) } } else s)
  | .inl x, s => (fun y => (y.1, { s with book := y.2 })) <$> service p.C True True z x s.book
  | .inr x, s => (fun y => (y.1, { s with core := y.2 })) <$> note mat Γ H E routed x s.core) s
def plain (o : Keyed.Sent p π.bare) : Sent p π := { values := o.values, keys := o.keys, tags := o.tags, ct := o.ct }
def proofs (y : Party p → Digest) (τ : Proofs p π) : Code p π (Proofs p π.bare) := each p.N fun i => match τ i with
  | some (.inl a) => pure (some (.inl a))
  | some (.inr s) => (fun (b : Prop) => if b then some (.inr ()) else none) <$> checked enc i .statement (y i) (some s)
  | none => pure none
def setFace (n : ℕ) (x : Face p π) : Ex p π Unit := modify fun s => { s with faces := s.faces.set n x }
/-- The digests that the process makes if it has gone on since the status `old`. The face `x` is kept in that case. -/
def follow (n : ℕ) (x : Face p π) (sid : Digest) (old : Keyed.Sent p π.bare) : Ex p π Unit := do
  let new ← move (.status n)
  if let (some V, some W) := (old.script, new.script) then
    if let some e := W.rest[V.rest.length]? then
      let d ← own z mat Γ H E (hash (.next x.V e))
      setFace n { x with V := d }
      if let some a := new.names[old.names.length]? then
        let name ← own z mat Γ H E do hash (.name sid d (← hash (.key a.rho a.t)))
        modify fun s => { s with names := s.names ++ [(x.party, name, a.rho, a.t)] }
def act (c₀ : Record p π) (n : ℕ) (x : Face p π) (b : Batch p π) (old : Keyed.Sent p π.bare) (mv : Move p π) : Ex p π (Sent p π) :=
  let j := x.party; let sid := b.sid
  let run {α : Type} (c : Code p π α) := own z mat Γ H E c
  match mv with
  | .answer _ l t => if ¬ ((b.M l).isSome ∧ l ≠ j) then pure {} else do
    if ← run (signedBy enc l .objection (.objection (c₀.keys l).2 (c₀.keys j).1) (some t)) then plain <$> move (.answer n l ()) else pure {}
  | .attest _ y => do
    let c := (← get).core
    let some y' := (c.batch sid).bind (c.claim · y) | pure {}
    if ((← move (.attest n y')).sigs j).isSome then (fun σ => { sigs := fun _ => σ }) <$> run (use (.sign j (enc (.statement, y)))) else pure {}
  | .vote _ => do let _ ← run (hash (.statement 7 sid 0 0)); plain <$> move (.vote n)
  | .disclose _ τ => do
    let y ← run (hash (.statement 7 sid 0 0))
    plain <$> move (.disclose n (← run (proofs enc (fun _ => y) τ)))
  | .test _ D h w t a => if old.halted ∨ old.script.isSome then pure {} else do
    if ¬ (← run (signed enc sid h t)) then return {}
    let (ok, γ) ← run (opened j (rows x.job b.M) b D h w)
    if ¬ (ok ∧ h j = x.own) then return plain (← move (.test n ∅ (fun _ => none) (fun _ => none) fun _ => none))
    let c := (← get).core
    let some b' := c.batch sid | pure {}
    let o ← move (.test n D (c.heads sid b' h γ) (fun _ => some ()) a)
    let σ ← run (each p.N fun i => if (o.sigs i).isSome then signOn enc j .objection (.objection (c₀.keys j).2 (c₀.keys i).1) else pure none)
    if (← move (.status n)).script.isSome then
      let m ← run (match x.job with | .keygen => pure none | .sign .. => some <$> hash (.matrix (mat x.key.1 x.key.2.1)))
      setFace n { x with V := ← run (hash (.first sid D h m)) }
    pure { sigs := σ }
  | mv => do
    let (false, some W, some b') := (old.halted, old.script, (← get).core.batch sid) | pure {}
    let (locked, shown) := shape Γ H E b' W
    match mv with
    | .parts _ g => do
      let _ ← run ((List.range #W.D).mapM fun k => (g k).elim (pure 0) fun G => hash (.group x.V G))
      plain <$> move (.parts n g)
    | .vouch _ => do let _ ← run (vouching locked sid x.V); plain <$> move (.vouch n)
    | .sums _ o => do let _ ← move (.sums n o); follow z mat Γ H E n x sid old; pure {}
    | .coin _ => do let _ ← move (.coin n); follow z mat Γ H E n x sid old; pure {}
    | .message _ m σ => do
      if ← run (allowed enc x.approved (c₀.name, x.key.2.2) m σ) then
        let _ ← move (.message n m); follow z mat Γ H E n { x with approved := σ.bind fun _ => x.approved } sid old
      pure {}
    | .release _ => do
      let o ← move (.release n)
      let _ ← run (sharing locked shown sid x.V o.values)
      follow z mat Γ H E n x sid old
      pure (plain o)
    | .pass _ τ => do
      let y ← run (vouching locked sid x.V)
      let _ ← move (.pass n (← run (proofs enc (fun _ => y) τ))); follow z mat Γ H E n x sid old; pure {}
    | .take _ P τ => do
      let y ← run (each p.N fun i => sharing locked shown sid x.V (P.map (·.at i)))
      let _ ← move (.take n P (← run (proofs enc y τ))); follow z mat Γ H E n x sid old; pure {}
    | _ => pure {}
def mimic (mv : Move p π) : Ex p π (Sent p π) := do
  let s ← get
  let run {α : Type} (c : Code p π α) := own z mat Γ H E c
  let stored (i : Party p) (name : Digest) := (s.names.find? fun k => k.1 = i ∧ k.2.1 = name).map (·.2.2)
  match mv, s.record, s.faces[mv.proc]? with
  | .link i u, _, _ => if ¬ (i ∉ p.C ∧ i ∉ s.linked) then pure {} else do
      let σ ← run (signOn enc i .link (.link u (z.public i).2))
      modify fun s => { s with linked := insert i s.linked }
      pure { sigs := fun _ => σ }
  | .record c, none, _ => if ¬ ∀ i ∉ p.C, (c.keys i).1 = (z.public i).1 then pure {} else do
      let _ ← each p.N fun i => do run (use (.enrol i (c.keys i).1 (c.keys i).2)); move (.enrol i () (c.keys i).2)
      modify fun s => { s with record := some c }
      pure {}
  | .certify i d, _, _ => (fun σ => { sigs := fun _ => σ }) <$> run (use (.sign i (enc (.certificate, d))))
  | .endorse i name m, _, _ => (stored i name).elim (pure {}) fun k =>
      (fun σ => { sigs := fun _ => σ }) <$> run do signOn enc i .approval (.approval ((s.record.map (·.name)).getD 0, ← hash (.key k.1 k.2)) m)
  | .start i job, some c, _ => do
    let ok ← run (linksSigned enc c)
    let some k := (match job with | .keygen => some (0, 0) | .sign name .. => stored i name : Option (Rho × Vec 6 Fq)) | pure {}
    if ¬ (i ∉ p.C ∧ s.faces.length < p.procs ∧ (∀ l, ok l) ∧ Function.Injective fun l => (c.keys l).1) then return {}
    let (task, d) ← run (naming c job k)
    let some job' := (← get).core.task task | pure {}
    let some e := (← move (.start i job')).ek | pure {}
    let v : Digest ← run (ask (π := π) (.nonce s.faces.length i task e))
    let σ ← run (signOn enc i .hello (.hello task i v e))
    modify fun s => { s with faces := s.faces ++ [⟨i, job, task, (k.1, k.2, d), (v, e), none, none, 0, none⟩] }
    pure { hello := some (v, e), sigs := fun _ => σ }
  | .status n, _, some x => do
    let o ← move (.status n)
    pure { seen := o.script.map fun W => (W.rest, x.V), halted := o.halted, names := (s.names.filter (·.1 = x.party)).map (·.2) }
  | .approve n m, _, some x => match x.job with
    | .sign .. => do setFace n { x with approved := some (← run (hash (.message m))) }; pure {}
    | .keygen => pure {}
  | .deal n M a o, some c, some x => do
    let j := x.party; let objs : Finset (Party p × Party p) := {y | (o y.1 y.2).isSome}
    if ¬ (x.batch = none ∧ M j = some x.hello ∧ (← run (vetted enc c x.task M a o))) then return {}
    let sid ← run (hash (.list x.task M objs))
    let some b := (← get).core.batch sid | pure {}
    let y ← move (.deal n b.2 (fun i => ((M i).getD x.hello).2) (fun _ => some ()) fun l => (o l j).map fun _ => ())
    let some k := y.head | pure {}
    let w (l : Party p) : Option (Parcel π) := (k.wires l).map fun a =>
      ⟨a.ct, a.c, a.kappa, if l ∈ seeded (listed M) j then [] else flat (rows x.job M) a.item⟩
    let d ← run ((roll (listed M)).mapM fun l => hash (.parcel (w l)))
    let _ ← run (gamma sid j d)
    let h : Head p := ⟨d, values (listed M) j k.sigma⟩
    let σ ← run (signOn enc j .header (.head sid j h))
    setFace n { x with batch := some ⟨sid, M, objs⟩, own := some h }
    pure { head := some (h, w), sigs := fun _ => σ }
  | mv, some c, some x => x.batch.elim (pure {}) fun b => do act z enc mat Γ H E c mv.proc x b (← move (.status mv.proc)) mv
  | _, _, _ => pure {}
def respond : (x : In p π ⊕ Move p π) → Ex p π (Two In.Out (fun _ => Sent p π) x)
  | .inl (.nonce ..) => pure 0
  | .inl x => own z mat Γ H E (ask x)
  | .inr mv => mimic z enc mat Γ H E mv
/-- The adversary of the game with ideal digests. It uses the identity keys of its own seeds. -/
def extractor (𝒜 : Adversary p π) : Keyed.Adversary p π.bare := fun keys => do
  let z₀ ← closed (seeds π)
  let z := { z₀ with kem := fun i => ((keys i).2, (z₀.kem i).2) }
  aside In.law do
    let ((a, y), s) ← (𝒜 z.public).serve (respond z enc mat Γ H E) ⟨⟨[], [], []⟩, .empty, [], ∅, none, []⟩
    pure ((s.core.label a).getD ⟨fun _ => none, ⟨∅, fun _ => none, []⟩, 0, 0⟩, y)

/-- The adversary and the parties call the oracle at most `Q` times in all, and the adversary makes at most `a` moves. -/
def Counted (𝒜 : Adversary p π) (Q a : ℕ) : Prop :=
  ∀ k, (served enc mat Γ H E 𝒜 k).Calls Sum.isRight Q ∧ (𝒜 k).Calls Sum.isLeft Q ∧ (𝒜 k).Calls Sum.isRight a
/-- A new digest meets one that was named before. The factor is above `N ^ 2 + 3`, since a first view makes the extractor hash
the input of each header's challenge. -/
def clashes (p : Setup) (Q : ℕ) : ℝ := (p.N + 2) ^ 4 * (Q + 1) ^ 2 / 2 ^ 512
/-- On the ideal service, a forger against the parties with typed inputs gives one against the parties with ideal digests. -/
def Reads (Γ : Suite) : Prop := ∀ (p : Setup) (π : Primitives) [Inhabited π.kem.CT] enc (enc₀ : Keyed.Text p π.bare → Bytes) mat H E
  (𝒜 : Adversary p π) (NG N Q a : ℕ), p.Ok → Function.Injective enc → Function.Injective enc₀ → Counted enc mat Γ H E 𝒜 Q a → Q ≤ 2 ^ 250 →
  chance p.C True (client enc mat Γ H E NG N 𝒜) ≤
    chance p.C True (Keyed.client enc₀ Γ H E NG N (extractor enc mat Γ H E 𝒜)) + clashes p Q ∧
  Keyed.Counted (extractor enc mat Γ H E 𝒜) ((p.N + 1) * (Q + 3 * a)) ((p.N + 3) * a)
/-- From the party with typed inputs to the stock signer, ML-DSA-65's own MLWE instance, the identity signatures and the KEM. -/
def Unforgeable : Prop := ∀ (p : Setup) (π : Primitives) [Inhabited π.kem.CT] [Inhabited π.sig.Sig] enc
  (enc₀ : Keyed.Text p π.bare → Bytes) mat H E (𝒜 : Adversary p π) (NG N Q a L : ℕ), p.Ok → 2 ≤ p.T → p.rows ≤ 2 ^ 24 →
  Function.Injective enc → Function.Injective enc₀ → Counted enc mat gyre H E 𝒜 Q a → Q ≤ 2 ^ 250 → a ≤ 2 ^ 250 → 6 ≤ L →
  let W := World.plain H E; let B := client enc mat gyre H E NG N 𝒜; let S := simulator enc₀ gyre H E (extractor enc mat gyre H E 𝒜)
  let Q' := (p.N + 1) * (Q + 3 * a); let a' := (p.N + 3) * a
  chance p.C False B ≤ ∑ g ∈ range NG, (W.euf65 true L (Online.toStock W L (toOnline H E g N S)) +
      ∑ τ ∈ range N, W.mlwe65 (Online.toMlwe W false L (toOnline H E g N S) τ)) +
    NG * (N * (𝔼 rho, min 1 (7 / 4 * Common.Regularity.fine (E rho))) + N / 2 ^ 299) + (Q' + 2 * p.N * a') * luck p +
    ∑ i ∈ p.Cᶜ, π.sig.euf Env.closed (forger p.C B i) + ∑ x ∈ p.Cᶜ ×ˢ p.Cᶜ, π.kem.cca Env.closed (distinguisher p.C B x.1 x.2) +
    #(p.Cᶜ ×ˢ p.Cᶜ) * π.failure + guesses p Q' a' + clashes p Q
end Gyre.Keyed.Typed

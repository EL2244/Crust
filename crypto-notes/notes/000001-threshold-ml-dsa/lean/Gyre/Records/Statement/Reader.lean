import Gyre.Records.Statement.Meanings
import Gyre.Records.Statement.Simulator
/-! # The extractor's moves, and the claim on typed inputs with resharing

Limits of the claims, beside those of `Typed` and of the simulator's file: no honest newcomer is handed a share from a committee beyond its bound, a link key
is not named before it is shown, corruption is static, calls of the oracle are classical, and the oracle is independent of `H`, ExpandA, the KEM and the
signatures. The stock signer's game shows all of `t`. `Blind` holds for the rows of the code, and not for a table that reads the number whole.

`NG` counts the key generations of all records and `N` the attempts to sign, so there are `NG * N` terms of MLWE. `p.N` counts the honest parties and the places
of corrupt ones. `Q` counts the calls of the adversary and those of the parties. The factors of the extractor grow with `p.T`, the cap on committees, while
`guesses` grows with `p.N ^ 2` and with the slots. The caps `2 ^ 250` keep counters small, and the bound is void well below them.
`Gyre.Band.Records.Typed.Figures` gives the size of the terms for the oracle, which are the same for both forms of masks.

No claim counts time, and a call for a stream or pads draws `2 ^ 25` values. `Requests` counts signatures and decapsulations. The extractor runs the public
form of a program again at each move and at each hashed statement (`shape`), and searches its list of meanings at each call, which is quadratic in `Q` as
written. The numberings `mark` and `Record.number` are picked by choice. The proofs use only that they are one to one, so any efficient such map serves. -/
noncomputable section
namespace Gyre.Records.Typed
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick luck toOnline)
open Gyre.Keyed (Key closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open scoped BigOperators
variable {p : Setup} {π : Primitives} [Inhabited π.kem.CT] [Inhabited π.kem.EK]

/-- What is public of a process. -/
structure Face (p : Setup) (π : Primitives) where
  (party : Party p) (duty : Duty p π) (hello : Digest × π.kem.EK) (batch : Option (Batch p π))
  (own : Option (Head p)) (V : Digest) (approved : Option Digest)
structure Desk (p : Setup) (π : Primitives) where
  (core : Core p π) (book : Book p.N π) (faces : List (Face p π)) (seeds : Drawn p π) (names : List (Held p π))
abbrev Under (p : Setup) (π : Primitives) := Two (Two (Records.In.Out (p := p) (π := π.bare)) fun _ : Records.Move p π.bare => Records.Sent p π.bare)
  (In.Out (p := p) (π := π))
/-- It calls the game below and a private table. -/
abbrev Ex (p : Setup) (π : Primitives) := StateT (Desk p π) (Prog ((Records.In p π.bare ⊕ Records.Move p π.bare) ⊕ In p π) (Under p π))
def routed (c : Core p π) (x : In p π) : Prog ((Records.In p π.bare ⊕ Records.Move p π.bare) ⊕ In p π) (Under p π) x.Out :=
  match c.route x with
  | some y => (c.turn x ∘ cast y.2) <$> call (R := Under p π) (.inl (.inl y.1))
  | none => call (R := Under p π) (.inr x)
def move (mv : Records.Move p π.bare) : Ex p π (Records.Sent p π.bare) := StateT.lift (call (R := Under p π) (.inl (.inr mv)))
variable (z : Seeds p.N π) (enc : Use × Digest → Bytes) (mat : Rho → Vec 6 Fq → List Fq) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
/-- Public code of the parties. It signs and verifies under the extractor's keys. -/
def own {α : Type} (c : Code p π α) : Ex p π α := fun s => c.serve (fun
  | .inl x, s => (fun y => (y.1, { s with book := y.2 })) <$> service p.C True True z x s.book
  | .inr x, s => (fun y => (y.1, { s with core := y.2 })) <$> note z.public mat Γ H E routed x s.core) s
def plain (o : Records.Sent p π.bare) : Sent p π := { values := o.values, keys := o.keys, tags := o.tags, ct := o.ct }
def proofs (c : Record p π) (y : Party p → Digest) (τ : Proofs p π) : Code p π (Proofs p π.bare) := each p.N fun i => match τ i with
  | some (.inl a) => pure (some (.inl a))
  | some (.inr s) => (fun (b : Prop) => if b then some (.inr ()) else none) <$> checked enc c i .statement (y i) (some s)
  | none => pure none
def setFace (n : ℕ) (x : Face p π) : Ex p π Unit := modify fun s => { s with faces := s.faces.set n x }
/-- The digests that the process makes if it has gone on since the status `old`. The face `x` is kept in that case. -/
def follow (n : ℕ) (x : Face p π) (sid : Digest) (old : Records.Sent p π.bare) : Ex p π Unit := do
  let new ← move (.status n)
  if let (some V, some W) := (old.script, new.script) then
    if let some e := W.rest[V.rest.length]? then
      let d ← own z mat Γ H E (hash (.next x.V e))
      setFace n { x with V := d }
      if let some a := new.names[old.names.length]? then
        let name ← own z mat Γ H E do hash (.name sid d (← hash (.key a.bare.key.1 a.bare.key.2)))
        modify fun s => { s with names := s.names ++ [⟨x.party, name, a.bare.key.1, a.bare.key.2, x.duty.who, x.duty.purpose,
          x.duty.committee, name, x.duty.who.com.Fit⟩] }
def act (n : ℕ) (x : Face p π) (b : Batch p π) (old : Records.Sent p π.bare) (mv : Move p π) : Ex p π (Sent p π) :=
  let j := x.party; let sid := b.sid; let d₀ := x.duty; let com := d₀.who.com
  let run {α : Type} (c : Code p π α) := own z mat Γ H E c
  match mv with
  | .answer _ l t => if ¬ ((b.M l).isSome ∧ l ≠ j) then pure {} else do
    if ← run (signedBy enc d₀.who l .objection (.objection (d₀.who.keys l) (d₀.who.vk j)) (some t)) then plain <$> move (.answer n l ()) else pure {}
  | .attest _ y => do
    let c := (← get).core
    let some y' := (c.batch sid).bind (c.claim · y) | pure {}
    if ((← move (.attest n y')).sigs j).isSome then (fun σ => { sigs := fun _ => σ }) <$> run (use (.sign j (enc (.statement, y)))) else pure {}
  | .vote _ => do let _ ← run (hash (.statement 7 sid 0 0)); plain <$> move (.vote n)
  | .disclose _ τ => do
    let y ← run (hash (.statement 7 sid 0 0))
    plain <$> move (.disclose n (← run (proofs enc d₀.who (fun _ => y) τ)))
  | .test _ D h w t a => if old.halted ∨ old.script.isSome then pure {} else do
    if ¬ (← run (signed enc d₀.who sid h t)) then return {}
    let (ok, γ) ← run (opened com j (d₀.rows b.M) b D h w)
    if ¬ (ok ∧ h j = x.own) then return plain (← move (.test n ∅ (fun _ => none) (fun _ => none) fun _ => none))
    let c := (← get).core
    let some b' := c.batch sid | pure {}
    let o ← move (.test n D (c.heads sid b' h γ) (fun _ => some ()) a)
    let σ ← run (each p.N fun i => if (o.sigs i).isSome then signOn enc j .objection (.objection (d₀.who.keys j) (d₀.who.vk i)) else pure none)
    if (← move (.status n)).script.isSome then
      let m ← run (match d₀.job with | .keygen _ => pure none | _ => some <$> hash (.matrix (mat d₀.key.1 d₀.key.2.1)))
      setFace n { x with V := ← run (hash (.first sid (numbers com D) (lines com h m))) }
    pure { sigs := σ }
  | mv => do
    let (false, some W, some b') := (old.halted, old.script, (← get).core.batch sid) | pure {}
    let (locked, shown) := shape Γ H E b' W
    match mv with
    | .parts _ g => do
      let _ ← run ((List.range #W.D).mapM fun k => (g k).elim (pure 0) fun G => hash (.group x.V (numbers com G)))
      plain <$> move (.parts n g)
    | .vouch _ => do let _ ← run (vouching locked sid x.V); plain <$> move (.vouch n)
    | .sums _ o => do let _ ← move (.sums n o); follow z mat Γ H E n x sid old; pure {}
    | .coin _ => do let _ ← move (.coin n); follow z mat Γ H E n x sid old; pure {}
    | .message _ m σ => do
      if ← run (allowed enc d₀.who x.approved (d₀.committee, d₀.key.2.2) m σ) then
        let _ ← move (.message n m); follow z mat Γ H E n { x with approved := σ.bind fun _ => x.approved } sid old
      pure {}
    | .release _ => do
      let o ← move (.release n)
      let _ ← run (sharing locked shown sid x.V o.values)
      follow z mat Γ H E n x sid old
      if (d₀.job matches .reshare ..) ∧ (o.sigs j).isSome then run (signGifts enc j d₀ sid x.V o.parcels) else pure (plain o)
    | .pass _ τ => do
      let y ← run (vouching locked sid x.V)
      let _ ← move (.pass n (← run (proofs enc d₀.who (fun _ => y) τ))); follow z mat Γ H E n x sid old; pure {}
    | .take _ P τ => do
      let y ← run (each p.N fun i => sharing locked shown sid x.V (P.map (com.at · i)))
      let _ ← move (.take n P (← run (proofs enc d₀.who y τ))); follow z mat Γ H E n x sid old; pure {}
    | _ => pure {}
def mimic (mv : Move p π) : Ex p π (Sent p π) := do
  let s ← get
  let run {α : Type} (c : Code p π α) := own z mat Γ H E c
  match mv, s.faces[mv.proc]? with
  | .draw i label origin old f T ids, _ => do
    let u ← run (purposeOf label origin old f T ids)
    if ¬ ((i ∉ p.C ∧ i ∈ (seats z.public f T ids).members) ∧ (∀ x ∈ s.seeds, ¬ (x.1 = i ∧ x.2.1 = u)) ∧ s.seeds.length < π.slots) then return {}
    let some u' := (← get).core.purpose u | pure {}
    let some ek := (← move (.draw i u')).ek | pure {}
    let σ ← run (signOn enc i .link (.link u ek))
    let x : Party p × Digest × Option Digest × π.kem.EK := (i, u, old.map (·.1), ek)
    modify fun s => { s with seeds := s.seeds ++ [x] }
    pure { ek := some ek, sigs := fun _ => σ }
  | .certify i d, _ => (fun σ => { sigs := fun _ => σ }) <$> run (use (.sign i (enc (.certificate, d))))
  | .endorse i a key m, _ => if i ∈ p.C then pure {} else
      (fun σ => { sigs := fun _ => σ }) <$> run do signOn enc i .approval (.approval (a, ← hash (.key key.1 key.2)) m)
  | .start i job c links, _ => do
    let some (d, _) ← run (enlist enc s.seeds s.names i job (c.seated z.public) links) | pure {}
    if ¬ s.faces.length < p.procs then return {}
    let some job' := (← get).core.task d.task | pure {}
    let some e := (← move (.start i job' fun _ => some ())).ek | pure {}
    let v : Digest ← run (ask (π := π) (.nonce s.faces.length i d.task e))
    let σ ← run (signOn enc i .hello (.hello d.task (num d.who.com i) v e))
    modify fun s => { s with faces := s.faces ++ [⟨i, d, (v, e), none, none, 0, none⟩] }
    pure { hello := some (v, e), sigs := fun _ => σ }
  | .receive j who key c links sid V gifts n, _ => do
    let who := who.seated z.public; let c := c.seated z.public
    let some a ← run (welcome enc s.seeds s.names j who key c links sid V gifts n) | pure {}
    let core := (← get).core
    let some (b, W) := (core.script V).filter fun y => core.batch sid = some y.1 ∧ core.task a.task = some y.1.1 | pure {}
    let parcels (i : Party p) (g : List Digest × Gift π) (l : Party p) : Option (Gift π) :=
      if i ∈ p.C then (if l = j then some g.2 else none)
      else if l ∈ c.com.members then (g.1[(everyone c.com).idxOf l]?).bind core.gift else none
    if (← move (.receive j b W (fun _ => some ()) fun i => (a.gifts i).map fun g => (parcels i g, ()))).stored then
      modify fun s => { s with names := s.names ++ [a.held] }
      run (receipt enc a.held)
    else pure {}
  | .status n, some x => do
    let o ← move (.status n)
    pure { seen := o.script.map fun W => (W.rest, x.V), halted := o.halted, names := (s.names.filter (·.party = x.party)).map fun k => (k.name, k.rho, k.t) }
  | .approve n m, some x => match x.duty.job with
    | .sign .. => do setFace n { x with approved := some (← run (hash (.message m))) }; pure {}
    | _ => pure {}
  | .deal n M a o, some x => do
    let j := x.party; let c := x.duty.who; let objs : Finset (Party p × Party p) := {y | (o y.1 y.2).isSome}
    if ¬ (x.batch = none ∧ M j = some x.hello ∧ (∀ i, (M i).isSome → i ∈ c.com.members) ∧ (← run (vetted enc c x.duty.task M a o))) then return {}
    let sid ← run (hash (.list x.duty.task (hellos c.com M) (pairs c.com objs)))
    let some b := (← get).core.batch sid | pure {}
    let y ← move (.deal n b.2 (fun i => ((M i).getD x.hello).2) (fun _ => some ()) fun l => (o l j).map fun _ => ())
    let some k := y.head | pure {}
    let w (l : Party p) : Option (Parcel π) := (k.wires l).map fun a =>
      ⟨a.ct, a.c, a.kappa, if l ∈ seeded c.com (listed M) j then [] else flat (x.duty.rows M) a.item⟩
    let d ← run ((roll c.com (listed M)).mapM fun l => hash (.parcel (w l)))
    let _ ← run (gamma sid (num c.com j) d)
    let h : Head p := ⟨d, values c.com (listed M) j k.sigma⟩
    let σ ← run (signOn enc j .header (.head sid (num c.com j) (h.lines c.com)))
    setFace n { x with batch := some ⟨sid, M, objs⟩, own := some h }
    pure { head := some (h, w), sigs := fun _ => σ }
  | mv, some x => x.batch.elim (pure {}) fun b => do act z enc mat Γ H E mv.proc x b (← move (.status mv.proc)) mv
  | _, none => pure {}
def respond : (x : In p π ⊕ Move p π) → Ex p π (Two In.Out (fun _ => Sent p π) x)
  | .inl (.nonce ..) => pure 0
  | .inl x => own z mat Γ H E (ask x)
  | .inr mv => mimic z enc mat Γ H E mv
/-- The adversary of the game with ideal digests. It uses the identity keys of its own seeds, and enrols the corrupt parties first. -/
def extractor (𝒜 : Adversary p π) : Records.Adversary p π.bare := fun _ => do
  let z ← closed (seeds π)
  let _ ← p.C.toList.mapM fun i => call (R := Two Records.In.Out fun _ => Records.Sent p π.bare) (Sum.inr (Records.Move.enrol i ()))
  aside In.law do
    let ((a, y), s) ← (𝒜 z.public).serve (respond z enc mat Γ H E) ⟨⟨[], [], []⟩, .empty, [], [], []⟩
    pure ((s.core.label a).getD (Core.blank (none, 0, ⟨∅, 0, 0, 0⟩) ⟨0, ⟨∅, 0, 0, 0⟩, fun _ => (default : π.kem.EK)⟩), y)

/-- The adversary and the parties call the oracle at most `Q` times in all, and the adversary makes at most `a` moves. -/
def Counted (𝒜 : Adversary p π) (Q a : ℕ) : Prop :=
  ∀ k, (served enc mat Γ H E 𝒜 k).Calls Sum.isRight Q ∧ (𝒜 k).Calls Sum.isLeft Q ∧ (𝒜 k).Calls Sum.isRight a
/-- A new digest meets one that was named before. -/
def clashes (p : Setup) (Q : ℕ) : ℝ := (p.T + 4) ^ 4 * (Q + 1) ^ 2 / 2 ^ 512
/-- The rows of a dealing follow from the setting and the list, and not from the number of a record. -/
def Blind (p : Setup) : Prop := ∀ r x m, p.used (some (Nat.pair r x)) m = p.used (some (Nat.pair r 0)) m
/-- On the ideal service, a forger against the parties with typed inputs gives one against the parties with ideal digests. -/
def Reads (Γ : Suite) : Prop := ∀ (p : Setup) (π : Primitives) [Inhabited π.kem.CT] [Inhabited π.kem.EK] enc
  (enc₀ : Text p π.bare → Bytes) mat H E (𝒜 : Adversary p π) (NG N Q a : ℕ), Blind p → Countable π.sig.PK → Function.Injective enc → Function.Injective enc₀ →
  Counted enc mat Γ H E 𝒜 Q a → Q ≤ 2 ^ 250 →
  chance p.C True (client enc mat Γ H E NG N 𝒜) ≤
    chance p.C True (Records.client enc₀ Γ H E NG N (extractor enc mat Γ H E 𝒜)) + clashes p Q ∧
  Records.Counted (extractor enc mat Γ H E 𝒜) ((p.T + 1) * (Q + 3 * a)) (p.N + 5 * a)
/-- The premises of the bounds. -/
def Fair (p : Setup) (π : Primitives) [Inhabited π.kem.EK] (enc : Use × Digest → Bytes) (enc₀ : Text p π.bare → Bytes) (mat : Rho → Vec 6 Fq → List Fq) (Γ : Suite)
    (H : Bytes → Out) (E : Rho → Mat) (𝒜 : Adversary p π) (Q a : ℕ) : Prop :=
  p.N ≤ 2 ^ 20 ∧ p.rows ≤ 2 ^ 24 ∧ π.slots ≤ 2 ^ 40 ∧ p.T ≤ 2 ^ 20 ∧ Countable π.kem.EK ∧ Countable π.sig.PK ∧ Blind p ∧ enc.Injective ∧ enc₀.Injective ∧
    Counted enc mat Γ H E 𝒜 Q a ∧ Q ≤ 2 ^ 250 ∧ a ≤ 2 ^ 250 ∧ p.T ≤ π.seats
/-- From the party with typed inputs to the stock signer, ML-DSA-65's own MLWE instance, the identity signatures and the KEM. -/
def Unforgeable : Prop := ∀ (p : Setup) (π : Primitives) [Inhabited π.kem.CT] [Inhabited π.kem.EK] [Inhabited π.sig.Sig] enc
  (enc₀ : Text p π.bare → Bytes) mat H E (𝒜 : Adversary p π) (NG N Q a L : ℕ), Fair p π enc enc₀ mat gyre H E 𝒜 Q a → 6 ≤ L →
  let W := World.plain H E; let B := client enc mat gyre H E NG N 𝒜; let S := simulator enc₀ gyre H E (extractor enc mat gyre H E 𝒜)
  let Q' := (p.T + 1) * (Q + 3 * a); let a' := p.N + 5 * a
  chance p.C False B ≤ ∑ g ∈ range NG, (W.euf65 true L (Online.toStock W L (toOnline H E g N S)) +
      ∑ τ ∈ range N, W.mlwe65 (Online.toMlwe W false L (toOnline H E g N S) τ)) +
    NG * (N * (𝔼 rho, min 1 (7 / 4 * Common.Regularity.fine (E rho))) + N / 2 ^ 299) + (Q' + (p.N + p.T) * a') * luck p +
    linkTerms B + guesses p π.bare Q' a' + clashes p Q
end Gyre.Records.Typed

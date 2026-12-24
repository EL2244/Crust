import Gyre.Links.Statement.Real
/-! # The simulator, and the claims on real links

The simulator plays an adversary of the real protocol inside the ideal game of `Gyre.Engine`. It runs the ideal service and the
parties' own code on shadows of the processes, and takes dealings, parts, shares and challenges from the ideal game. It keeps two
tables. Honest code reads the private one at keys that honest dealers drew and at uniform link keys. The adversary reads it
only at keys that are shown.

Limits of the claims: calls of the oracle are classical. The stock signer's game shows all of `t` (`euf65 true`). The signature
scheme, the KEM and ExpandA are parameters with no instance or number here. Spare keys have no term, since no honest party
objects to an honest dealer on the ideal service. The cap on the counts keeps the numbers of entries below `q ^ 16`. No claim counts time: a stream is one call
of `p.rows + 16` values, keys are drawn for all processes, whose number no premise caps, and the simulator runs each party's program again on its transcript. -/
noncomputable section
namespace Gyre.Links
open Common Gyre.Circuit Gyre.Engine Classical Finset
open scoped BigOperators
variable {p : Setup} {π : Primitives}

/-- A corrupt dealing at its first sight: the points and keys that the table then gave. -/
structure Entry (p : Setup) (π : Primitives) where
  (sid : Batch p π) (i : Party p) (wires : Wires p π) (points : Party p → Rows p Fq) (keys : Party p → Option Key)
/-- `known n l` holds the points of process `n` for member `l` once the ideal game has shown them. -/
structure Shadow (p : Setup) (π : Primitives) where
  (state : State p π) (book : Book p.N π) (entries : List (Entry p π)) (known : ℕ → Party p → Option (Rows p Fq))
  (items : ℕ → Party p → Rows p Fq) (opened : List ℕ)
  (hashed : List (Key × Batch p π × Party p × Party p × Digest))
/-- The simulator calls the ideal game, a public table and a private one. -/
abbrev Outer (p : Setup) (π : Primitives) := Prog (Engine.Move p ⊕ In p π ⊕ In p π) (Two (fun _ => List Fq) (Two In.Out In.Out))
abbrev Sim (p : Setup) (π : Primitives) := StateT (Shadow p π) (Outer p π)
def ideal (mv : Engine.Move p) : Sim p π (List Fq) :=
  StateT.lift (call (R := Two (fun _ => List Fq) (Two In.Out In.Out)) (.inl mv))
def hidden (x : In p π) : Sim p π x.Out := StateT.lift (call (R := Two (fun _ => List Fq) (Two In.Out In.Out)) (.inr (.inr x)))
/-- The public table, with a log of hashed keys. -/
def table (x : In p π) : Sim p π x.Out := do
  let y : x.Out ← StateT.lift (call (R := Two (fun _ => List Fq) (Two In.Out In.Out)) (.inr (.inl x)))
  match x, y with
  | .kappa k sid i l, y => modify fun s => { s with hashed := s.hashed ++ [(k, sid, i, l, y)] }
  | _, _ => pure ()
  pure y
def idealG (x : HashIn p) : Sim p π (Ext Fq) := (fun o => Ext.read (o.getD · 0) 0) <$> ideal (.hash x)
/-- The number, keys and header of the process of the honest dealer `i` in this batch, once it has dealt. -/
def Shadow.dealer (s : Shadow p π) (sid : Batch p π) (i : Party p) : Option (ℕ × (Party p → Key) × Option (Head p π)) :=
  (sid.2 i).bind fun n => ((s.state.procs[n]?).filter fun x =>
    x.party = i ∧ x.job = sid.1 ∧ x.members.map (·.1) = some sid.2).map fun x => (n, x.out, x.own)

/-! ## Translation into the ideal game -/
/-- The entry of a corrupt dealing. The dealer's own row holds the entry's number, so that the translation is one to one. -/
def entry (sid : Batch p π) (i : Party p) (w : Wires p π) : Sim p π (Entry p π) := do
  let s ← get
  if let some e := s.entries.find? fun e => e.sid = sid ∧ e.i = i ∧ e.wires = w then return e
  let keys (l : Party p) : Option Key := if l ∈ p.C then none else (w l).bind fun a =>
    (s.hashed.find? fun y => y.2 = (sid, i, l, a.kappa)).map (·.1)
  let points ← each p.N fun l => match keys l, w l with
    | some k, some a => (fun (v : Rows p Fq) => trim sid.rows v + a.item) <$> table (.stream k sid i l)
    | _, _ => pure (if l = i then fun t => (s.entries.length / q ^ t.val : ℕ) else 0)
  let e : Entry p π := ⟨sid, i, w, points, keys⟩
  modify fun s => { s with entries := s.entries ++ [e] }
  pure e
/-- A header of an honest dealer translates only if it is the dealer's own. -/
def view (sid : Batch p π) (V : Script p π) : OptionT (Sim p π) (View p) := do
  let h ← each p.N fun i => (V.heads i).elim (pure none) fun k =>
    if i ∈ p.C then (fun e => some ⟨some e.points, k.sigma, k.gamma, sid.rows⟩) <$> OptionT.lift (entry sid i k.wires)
    else do
      let s ← OptionT.lift get
      if ∃ x ∈ s.dealer sid i, x.2.2 = some k then pure (some (⟨none, k.sigma, k.gamma, sid.rows⟩ : Header p)) else failure
  pure (.dealt V.D h :: V.rest)
def name (a : Label p π) : OptionT (Sim p π) (Name p) := (⟨a.members, ·, a.rho, a.t⟩) <$> view (.keygen, a.members) a.script
def task : Job p π → OptionT (Sim p π) (Task p) | .keygen => pure .keygen | .sign a w B => (.sign · w B) <$> name a
def batch (sid : Batch p π) : OptionT (Sim p π) (Sid p) := (·, sid.2) <$> task sid.1

/-! ## The oracle -/
variable (z : Seeds p.N π)
/-- A key of an honest dealer, for honest code or once it is shown. For a stream that is still hidden, honest code gets points
that pass the test. The shadow runs its program on them, and no reply holds a value that the program computes from them. -/
def keyed (honest : Prop) (x : In p π) (k : Key) (sid : Batch p π) (i l : Party p) (stream : Rows p Fq → Option x.Out) :
    Sim p π x.Out := do
  let s ← get
  let some (n, _, own) := (s.dealer sid i).filter fun y => y.2.1 l = k ∧ (honest ∨ (s.known y.1 l).isSome) | table x
  let filler : Rows p Fq := fun t => if p.rows ≤ t.val then
    own.elim 0 fun h => nth (∑ e, point l ^ e.val • h.sigma e) (t.val - p.rows) else 0
  (stream ((s.known n l).getD filler - s.items n l)).elim (hidden x) pure
/-- One half of a pad key, where the adversary can know it. -/
def halfOf (sid : Batch p π) (V : Script p π) (i l : Party p) : OptionT (Sim p π) Key := do
  let s ← OptionT.lift get
  let some h := V.heads i | failure
  if i ∈ p.C then
    let some k := (← OptionT.lift (entry sid i h.wires)).keys l | failure
    OptionT.lift (table (.half k sid i l))
  else
    let some (n, out, _) := s.dealer sid i | failure
    if (s.known n l).isSome then OptionT.lift (hidden (.half (out l) sid i l)) else failure
/-- The pad of two honest members at its true key. -/
def pairPad (k : Key) (sid : Batch p π) (V : Script p π) (G : Finset (Party p)) (v : ℕ) (i l : Party p) : Sim p π Fq := do
  let some (a, b) ← (do pure (← batch sid, ← view sid V) : OptionT (Sim p π) _).run | hidden (.pad k sid V G v i l)
  (·.getD 0 0) <$> ideal (.pad (a, b, G, v, i, l))
def read (honest : Prop) : (x : In p π) → Sim p π x.Out
  | .mask b K ct sid i l κ =>
    if honest ∧ b = false ∧ l ∉ p.C ∧ uniformKey p.C True z l ct = some K then hidden (.mask b K ct sid i l κ)
    else table (.mask b K ct sid i l κ)
  | .kappa k sid i l => keyed honest (.kappa k sid i l) k sid i l fun _ => none
  | .half k sid i l => keyed honest (.half k sid i l) k sid i l fun _ => none
  | .tag k sid i l y => keyed honest (.tag k sid i l y) k sid i l fun _ => none
  | .stream k sid i l => keyed honest (.stream k sid i l) k sid i l some
  | .pad k sid V G v i l =>
    if i = l then table (.pad k sid V G v i l) else if i ∈ p.C ∨ l ∈ p.C then do
      let some (a, b) ← (do
        let a ← batch sid; let b ← view sid V
        if k = (← halfOf sid V i l) + (← halfOf sid V l i) then pure (a, b) else failure : OptionT (Sim p π) _).run
        | table (.pad k sid V G v i l)
      (·.getD 0 0) <$> ideal (.pad (a, b, G, v, i, l))
    else do
      let s ← get
      let shown (i l : Party p) := (s.dealer sid i).filter fun y => (s.known y.1 l).isSome
      let (some a, some b) := (shown i l, shown l i) | table (.pad k sid V G v i l)
      let k' : Key := (← hidden (.half (a.2.1 l) sid i l)) + (← hidden (.half (b.2.1 i) sid l i))
      if k = k' then pairPad k sid V G v i l else table (.pad k sid V G v i l)
  | .deal sid i w => do
    let some a ← (batch sid).run | table (.deal sid i w)
    if i ∈ p.C then idealG (a, .inl (i, some (← entry sid i w).points))
    else if ∃ x ∈ (← get).dealer sid i, ∃ h ∈ x.2.2, h.wires = w then idealG (a, .inl (i, none)) else table (.deal sid i w)
  | .coin sid V => do
    let some (a, b) ← (do pure (← batch sid, ← view sid V) : OptionT (Sim p π) _).run | table (.coin sid V)
    idealG (a, .inr b)
/-- The parties' code, on the ideal service and with honest reads. -/
def run {α : Type} (c : Code p π α) : Sim p π α := fun s => c.serve (fun
  | .inl x, s => (fun y => (y.1, { s with book := y.2 })) <$> service p.C True True z x s.book
  | .inr x, s => read z True x s) s

/-! ## The moves -/
def State.dealer (s : State p π) (sid : Batch p π) (i : Party p) : Option (ℕ × Proc p π) :=
  (sid.2 i).bind fun n => ((s.procs[n]?).filter fun x =>
    x.party = i ∧ x.job = sid.1 ∧ x.members.map (·.1) = some sid.2).map (n, ·)
/-- The proofs with each tag in the name of an honest party removed, unless its listed process made the statement and holds a key from the party of `x`. -/
def scrub (s : State p π) (x : Proc p π) (sid : Batch p π) (y : Party p → Claim p π) (τ : Proofs p π) : Proofs p π := fun i =>
  match τ i with
  | some (.inl a) => if i ∈ p.C ∨ ∃ w ∈ s.dealer sid i, y i ∈ w.2.said ∧ (w.2.keys x.party).isSome then some (.inl a) else none
  | t => t
def sieve (s : State p π) (mv : Move p π) : Move p π := match s.procs[mv.proc]? with
  | some x => match x.members, x.script, mv with
    | some M, some V, .pass n τ => .pass n (scrub s x (x.job, M.1) (fun _ => .vouch V) τ)
    | some M, some V, .take n P τ => .take n P (scrub s x (x.job, M.1) (fun i => .shares V (P.map (·.at i))) τ)
    | some M, _, .disclose n τ => .disclose n (scrub s x (x.job, M.1) (fun _ => .vote) τ)
    | _, _, mv => mv
  | none => mv
/-- What a stream lacks to the points: nothing for a seeded member on the rows in use, and else a uniform value. -/
def gaps (sid : Batch p π) (j : Party p) (u : Party p → Rows p Fq) (l : Party p) : Rows p Fq :=
  if l ∈ seeded sid.2 j then u l - trim sid.rows (u l) else u l
variable (enc : Text p π → Bytes) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) (keys : ℕ → Party p → Key)
/-- The real step on the shadows, with false tags dropped until the process has disclosed. It tells whether the process has moved. -/
def shadowed (mv : Move p π) : Sim p π (Sent p π × Prop) := do
  let s ← get
  let (o, t) ← run z (drive enc Γ H E (if mv.proc ∈ s.opened then mv else sieve s.state mv) s.state)
  modify fun s => { s with state := t }
  pure (o, t.procs ≠ s.state.procs)
def after (mv : Move p π) (mv' : Engine.Move p) : Sim p π (Sent p π) := do
  let (o, moved) ← shadowed z enc Γ H E mv
  if moved then let _ ← ideal mv'
  pure o
def mimic : Move p π → Sim p π (Sent p π)
  | mv@(.start i job) => do
    let some a ← (task job).run | pure {}
    after z enc Γ H E mv (.start i a)
  | .deal n M e a b => do
    let some x := (← get).state.procs[n]? | pure {}
    let some links ← run z (checkList enc n x M e a b) | pure {}
    let some sid ← (batch (x.job, M)).run | pure {}
    let o ← ideal (.deal n M)
    let γ ← idealG (sid, .inl (x.party, none))
    let u ← StateT.lift (sample (unif (Party p → Rows p Fq)))
    let κ ← each p.N fun l => hidden (.kappa (keys n l) (x.job, M) x.party l)
    let rows := p.rows + 16
    let item := gaps (x.job, M) x.party u
    let (y, x') ← run z (publish enc x M e links (keys n) κ (trim (rowsOf sid) ∘ item) (fun _ => pure γ)
      fun _ k => Ext.read (o.getD · 0) (#p.C * rows + 16 * k.val))
    modify fun s => { s with
      state := { s.state with procs := s.state.procs.set n x' }
      items := Function.update s.items n item
      known := Function.update s.known n fun l =>
        if l ∈ p.C then some fun t => o.getD (p.C.toList.idxOf l * rows + t.val) 0 else none }
    pure y
  | mv@(.test n D h _ _) => do
    let some x := (← get).state.procs[n]? | pure {}
    let some M := x.members | pure {}
    let V ← (view (x.job, M.1) ⟨D, h, []⟩).run
    let (o, _) ← shadowed z enc Γ H E mv
    let some y := (← get).state.procs[n]? | pure o
    if x.halted ∨ x.script.isSome then pure o
    else if y.halted then (fun _ => o) <$> ideal (.test n ∅ fun _ => none)
    else match y.script, V with
      | some _, some (.dealt D h :: _) => (fun _ => o) <$> ideal (.test n D h)
      | _, _ => pure o
  | .parts n g => (fun o => { values := o }) <$> ideal (.parts n g)
  | .release n => do
    let s ← get
    let some x := s.state.procs[n]? | pure {}
    let (some M, some V, false) := (x.members, x.script, x.halted) | pure {}
    let finish (tagged : Bool) (y : Proc p π) : Sim p π (Sent p π) := do
      let v ← ideal (.release n)
      let τ ← if tagged then run z (tagsOn x (x.job, M.1) (.shares V v)) else pure fun _ => none
      modify fun s => { s with state := { s.state with procs := s.state.procs.set n { y with said := .shares V v :: y.said } } }
      pure { values := v, tags := τ }
    match (place Γ H E s.state x).1 with
    | .show .. => finish true x
    | .tell .. => finish false { x with script := some (V.push .told) }
    | _ => pure {}
  | mv@(.disclose n _) => do
    let (o, _) ← shadowed z enc Γ H E mv
    if o.keys ≠ [] then
      let v ← ideal (.disclose n)
      let c : Rows p (Poly p) := fun t k => v.getD (t.val * (p.f + 1) + k.val) 0
      let r := (((← get).state.procs[n]?).bind fun x => x.members.map fun M => Batch.rows (x.job, M.1)).getD 0
      modify fun s => { s with opened := n :: s.opened, known := Function.update s.known n fun l => some fun t => (trim r c t).at l }
    pure o
  | mv@(.sums n o) => after z enc Γ H E mv (.sums n o)
  | mv@(.coin n) => after z enc Γ H E mv (.coin n)
  | mv@(.vouch n) => after z enc Γ H E mv (.vouch n)
  | mv@(.pass n _) => after z enc Γ H E mv (.pass n)
  | mv@(.take n P _) => after z enc Γ H E mv (.take n P)
  | mv@(.message n m) => after z enc Γ H E mv (.message n m)
  | mv@(.vote n) => after z enc Γ H E mv (.vote n)
  | mv => Prod.fst <$> shadowed z enc Γ H E mv
def respond : (x : In p π ⊕ Move p π) → Sim p π (Two In.Out (fun _ => Sent p π) x)
  | .inl x => read z False x
  | .inr mv => mimic z enc Γ H E keys mv
/-- The adversary of the ideal game. -/
def simulator (𝒜 : Adversary p π) : Engine.Adversary p := do
  let z ← closed (seeds π)
  let keys ← sample (unif (Fin p.procs → Party p → Key))
  aside (V' := Two In.Out In.Out) (fun | .inl x => x.law | .inr x => x.law) do
    let ((a, y), s) ← (𝒜 z.public).serve (respond z enc Γ H E (nth keys)) ⟨⟨[], [], []⟩, .empty, [], fun _ _ => none, 0, [], []⟩
    let (b, _) ← (name a).run s
    pure (b.getD ⟨fun _ => none, [], a.rho, a.t⟩, y)

/-! ## The claims -/
/-- At most `Q` calls of the oracle and `a` other moves. -/
def Counted (𝒜 : Adversary p π) (Q a : ℕ) : Prop :=
  ∀ k, (𝒜 k).Calls Sum.isLeft Q ∧ (𝒜 k).Calls Sum.isRight a
/-- Guesses of keys and tags, and collisions or late preimages of hashed keys. -/
def guesses (p : Setup) (Q a : ℕ) : ℝ := (3 * Q + 2 * p.N * a) / 2 ^ 256 + 8 * p.N ^ 2 * (Q + a + 1) ^ 2 / 2 ^ 512
/-- On the ideal service, a forger against the real parties gives a forger in the ideal game, with the signing circuit `Γ`. -/
def Hides (Γ : Suite) : Prop := ∀ (p : Setup) (π : Primitives) (enc : Text p π → Bytes) H E (𝒜 : Adversary p π) (NG N Q a : ℕ), p.Ok →
  Function.Injective enc → Counted 𝒜 Q a → Q + a ≤ 2 ^ 300 →
  chance p.C True (client enc Γ H E NG N 𝒜) ≤
    (World.plain H E).Pr (Engine.game Γ H E NG N (simulator enc Γ H E 𝒜)) + guesses p Q a ∧
  Bounded (simulator enc Γ H E 𝒜) (Q + p.N * a) a
/-- From the real protocol to the stock signer, ML-DSA-65's own MLWE instance, the identity signatures and the KEM. -/
def Unforgeable : Prop := ∀ (p : Setup) (π : Primitives) [Inhabited π.sig.Sig] (enc : Text p π → Bytes) H E (𝒜 : Adversary p π)
  (NG N Q a L : ℕ), p.Ok → Function.Injective enc → Counted 𝒜 Q a → Q + a ≤ 2 ^ 300 → 6 ≤ L →
  let W := World.plain H E; let B := client enc gyre H E NG N 𝒜; let S := simulator enc gyre H E 𝒜
  chance p.C False B ≤ ∑ g ∈ range NG, (W.euf65 true L (Online.toStock W L (toOnline H E g N S)) +
      ∑ τ ∈ range N, W.mlwe65 (Online.toMlwe W false L (toOnline H E g N S) τ)) +
    NG * (N * (𝔼 rho, min 1 (7 / 4 * Common.Regularity.fine (E rho))) + N / 2 ^ 299) + (Q + 2 * p.N * a) * luck p +
    ∑ i ∈ p.Cᶜ, π.sig.euf Env.closed (forger p.C B i) + ∑ x ∈ p.Cᶜ ×ˢ p.Cᶜ, π.kem.cca Env.closed (opener p.C B x.1 x.2) +
    #(p.Cᶜ ×ˢ p.Cᶜ) * π.failure + guesses p Q a
end Gyre.Links

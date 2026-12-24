import Glaze.Game.Quantum.Statement.Argument

/-! # Glaze's pool against calls in superposition: the check is realized

The games are those of `Glaze/Game/Statement/Realize`. The classical simulator `realize` reads the secrets of cheaters from its table and writes the toss there. So a
second translator, the *clerk*, stands between the adversary and `realize`.

* The three oracles that commit to secrets and to check shares are one compressed database. The clerk measures it when an honest party accepts a list, and
  commits to stand-ins by classical calls. A stand-in for a check share is made for each party that receives it.
* When the last honest secret of a list opens, the clerk reads the seed of the list, and the values that honest parties will read under it, from the oracles of the game,
  and lists them. Other points under such a seed have a private oracle of their own.
* The adversary reads pads and masks under all keys from private tables. For the keys that cheaters hold, the clerk moves the named shares, the check shares and the
  responses by the difference to the values of the game.

Behind it stands an adversary that calls `H` and the oracles for commitments to pads, cell pads and contents in superposition, and all others classically. A slot makes one
query of the database, one call of a private oracle or one call of the game below, or it adds a listed value (`ClerkCosts`). `Statement/PoolCircuits` names the solvers
around it, and `Statement/Whole` joins the layers.

**Ideal here.** All that `Realize` lists but for the classical calls: the coins, the board, the dealer, typed oracles that are independent, and static corruption. Secrets and
salts are uniform draws, where the specification reads them from streams on 32 fresh bytes (`Statement/Streams`, which has no quantum form). By estimate such a form would add at
least `2 √(d q/2²⁵⁶)` to the root term. Pair keys are uniform, and `Seeds` in `Statement/Whole` adds the seeds of the dealer. The engine's use of the pair keys is outside.

**Costs.** Gates, time and memory are not counted, so the counts of queries read better than the work.
* The database has an entry for each query. By the time that `Quantum/Extract/Statement/Front` quotes, `s` queries of either kind cost about `s²` steps. This is `2¹⁹²` at
  `s = 2⁹⁶`, `2²⁰⁶` at `2¹⁰³` classical calls and `2²⁵⁶` at `2¹²⁸` queries.
* The lists hold up to about `N (N + 1) Qa` values, and up to 40 extracted preimages for a move. A value of `tossOut` is a whole twist with 214,659 bytes of coins, so the lists can pass
  `2⁹⁸` bytes at `N = 20` and `Qa = 2⁷²`. A slot looks them up at an address in superposition, which needs memory with quantum addresses.
* The clerk reads 13 private random oracles, nine of them on infinite domains and two with twists as answers. The end problems are assumed hard for solvers with
  such oracles. A program would need a pseudorandom function for quantum calls and a reversible sampler of twists, and no term pays for them.

**Where it has content.** `PoolSizes` reads the bound up to `2¹²⁸` queries in `2⁶⁴` layers, and `PoolVoid` and `PoolDepths` say where it is void. These figures hold over the ideal board. With the
argument in its place the chain is void far earlier (`Void` in `Statement/Argument`). -/
noncomputable section
namespace Glaze.Game.Quantum
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest _root_.Quantum
open _root_.Quantum.Extract (Call)
open Finset hiding image
variable {Γ : Setting} {α Z : Type}

/-! ## The database and the private oracles -/
/-- Kind (0 toss, 1 check, 2 share), pool and party. -/
abbrev Label (Γ : Setting) := Fin 3 × B32 × Party Γ.ρ
/-- A point of a commitment: value and salt. A point with no salt lies under a salt that has opened. -/
abbrev Cell₂ (Γ : Setting) := Label Γ × Ext × Option B32
/-- Extraction reads this order at equal marks alone. It comes by choice, so a program would fix another one. -/
instance : LinearOrder (Cell₂ Γ) := .lift' (Fintype.equivFin _) (Equiv.injective _)
def mark₂ (c : Cell₂ Γ) (y : Dig) : Label Γ × Dig := (c.1, y)
/-- The private oracles: a copy of the typed oracles, and a second copy for points under a listed seed. -/
abbrev Mine₂ (Γ : Setting) := (Ora Γ ⊕ Ora₂ Γ) ⊕ Ora₂ Γ
abbrev Mine₂.Ans : Mine₂ Γ → Type := Two (Typed Γ) Ora₂.Ans
def Mine₂.law : (z : Mine₂ Γ) → PMF (Mine₂.Ans z) | .inl (.inl z) => z.law | .inl (.inr z) | .inr z => z.law
/-- The commitment to the value `x` with the salt `s` under a label. -/
def Label.point (h : Label Γ) (x : Ext) (s : B32) : {z : Ora₂ Γ // z.Ans = Dig} :=
  if h.1 = 0 then ⟨.tossCommit h.2.1 h.2.2 s, rfl⟩ else if h.1 = 1 then ⟨.checkCommit h.2.1 h.2.2 s, rfl⟩ else ⟨.shareCommit h.2.1 h.2.2 x s, rfl⟩
/-- The seed under which a point lies. -/
def seedOf : Ora₂ Γ → Option Dig | .link s | .tossOut s .. | .weights s _ | .view _ s _ => some s | _ => none

/-! ## The clerk -/
/-- The public part of a pool at an honest party, in the adversary's terms: members, attempts, last step, its own line and the accepted list, the seed of the toss, view and
links, the shift of its check share, the accepted commitments to check shares, and the stand-ins for them. -/
structure Chair (Γ : Setting) where
  (set : Finset (Party Γ.ρ)) (size step : ℕ) (own : Line) (lines : Party Γ.ρ → Line := 0) (seed view : Dig := 0) (links : ℕ → Four := 0) (shift : Ext := 0)
  (commits : Party Γ.ρ → Dig := 0) (stand : Party Γ.ρ → Ext × B32 := 0)
/-- What is listed for the oracles: commitments that honest parties made and opened, preimages that were measured, written points and their seeds. -/
structure Lists (Γ : Setting) where
  (made : Label Γ → Option Dig := fun _ => none) (opened : Label Γ → Option (B32 × Ext × Dig) := fun _ => none)
  (found : Label Γ × Dig → Option (Option (Ext × Option B32)) := fun _ => none) (written : (z : Ora₂ Γ) → Option z.Ans := fun _ => none)
  (seeds : Set Dig := ∅)
structure Clerk (Γ : Setting) extends Lists Γ where
  (key : Public) (pair : Party Γ.ρ → Party Γ.ρ → B32) (chair : Party Γ.ρ → B32 → Option (Chair Γ) := fun _ _ => none)
  /-- The stand-in secret with its commitment, and the content and attempt of each proved block. -/
  (stand : Label Γ × Dig → Option (B32 × Dig) := fun _ => none) (block : Site Γ → Option (Dig × ℕ) := fun _ => none)
abbrev Deep₂ (Γ : Setting) := Extract.Code (Cell₂ Γ) (Label Γ × Dig) Dig (Mine₂.Ans (Γ := Γ))
def mine₂ (z : Mine₂ Γ) : Deep₂ Γ (Mine₂.Ans z) := call (R := Call.Reply Dig Mine₂.Ans) (.other z)
namespace Lists
variable (s : Lists Γ)
/-- A commitment, from the list of opened ones or from the database. -/
def commitment (h : Label Γ) (x : Ext) (salt : B32) : Deep₂ Γ Dig :=
  let cell (o) : Deep₂ Γ Dig := call (R := Call.Reply Dig Mine₂.Ans) (.hash (h, x, o))
  ((s.opened h).filter (·.1 = salt)).elim (cell (some salt)) fun y => if y.2.1 = x then pure y.2.2 else cell none
/-- **The answer to a call of an oracle of the pool.** -/
def read : (z : Ora₂ Γ) → Deep₂ Γ z.Ans
  | .tossCommit id i x => s.commitment (0, id, i) 0 x
  | .checkCommit id i x => s.commitment (1, id, i) 0 x
  | .shareCommit id i x salt => s.commitment (2, id, i) x salt
  | z => (s.written z).elim (if ∃ x ∈ seedOf z, x ∈ s.seeds then mine₂ (.inr z) else mine₂ (.inl (.inr z))) pure
/-- Measures the preimage of a commitment that no honest party made, once. -/
def find (h : Label Γ) (cm : Dig) : Deep₂ Γ (Lists Γ) := if s.made h = some cm ∨ s.found (h, cm) ≠ none then pure s else
  (fun c => { s with found := update s.found (h, cm) (some (c.map (·.2))) }) <$>
    call (R := Call.Reply Dig Mine₂.Ans) (.extract (h, cm))
/-- The secret behind a listed commitment, if it has opened or was found. -/
def secret (h : Label Γ) (cm : Dig) : Option B32 := if s.made h = some cm then (s.opened h).map (·.1) else
  (s.found (h, cm)).join.bind fun y => y.2.or ((s.opened h).map (·.1))
/-- The secrets behind the commitments `cms` of all members, if all are known. -/
def secrets (kind : Fin 3) (id : B32) (S : Finset (Party Γ.ρ)) (cms : Party Γ.ρ → Dig) : Option (Party Γ.ρ → B32) :=
  if ∀ l ∈ S, s.secret (kind, id, l) (cms l) ≠ none then some fun l => (s.secret (kind, id, l) (cms l)).getD 0 else none
def write (z : Ora₂ Γ) (v : z.Ans) : Lists Γ := { s with written := update s.written z (some v) }
/-- A salt for a stand-in. It names the party `i`, and differs from a salt that has opened under the label. -/
def salt (i : Party Γ.ρ) (h : Label Γ) : B32 := fun k => if k = 0 then .ofNat _ i else (s.opened h).elim 0 (·.1 k + 1)
end Lists
section Clerk
variable (V : Z → Type)
/-- The calls below: the game over the board, the adversary's own oracles, and the private oracles of the clerk. -/
abbrev Beneath : Move (scheme₂ Γ) ⊕ Z ⊕ Mine₂ Γ → Type := Two Move.Reply (Two V Mine₂.Ans)
abbrev OnDesk (Γ : Setting) := Extract.Code (Cell₂ Γ) (Label Γ × Dig) Dig (Beneath (Γ := Γ) V)
variable {V}
def inside (p : Deep₂ Γ α) : OnDesk V Γ α := p.via fun
  | .hash c => call (R := Call.Reply Dig (Beneath V)) (.hash c) | .extract t => call (R := Call.Reply Dig (Beneath V)) (.extract t)
  | .other z => call (R := Call.Reply Dig (Beneath V)) (.other (.inr (.inr z)))
def outside (x : Move (scheme₂ Γ)) : OnDesk V Γ x.Reply := call (R := Call.Reply Dig (Beneath V)) (.other (.inl x))
/-- A classical call of an oracle of the pool in the game. -/
def given₂ (z : Ora₂ Γ) : OnDesk V Γ z.Ans := outside (.oracle (.inr (.inr z)))
/-- The private value at a point less the value in the game. -/
def excess (z : Ora₂ Γ) [Sub z.Ans] : OnDesk V Γ z.Ans := do pure ((← inside (mine₂ (.inl (.inr z)))) - (← given₂ z))
namespace Clerk
variable (s : Clerk Γ) (C : Finset (Party Γ.ρ))
def sit (i : Party Γ.ρ) (id : B32) (p : Chair Γ) : Clerk Γ := { s with chair := update s.chair i (update (s.chair i) id (some p)) }
/-- Lists the values of the game at the points `zs`. -/
def copy (zs : List (Ora₂ Γ)) : OnDesk V Γ (Clerk Γ) :=
  zs.foldlM (fun s z => if s.written z = none then (fun v => { s with toLists := s.write z v }) <$> given₂ z else pure s) s
/-- Lists the seed at the point `z`, from the point `z'` of the game, with the points `under` it. -/
def expose (z z' : {z : Ora₂ Γ // z.Ans = Dig}) (under : Dig → List (Ora₂ Γ)) : OnDesk V Γ (Clerk Γ) :=
  if s.written z.1 = none then do
    let seed := cast z'.2 (← given₂ z'.1)
    { s with toLists := { s.write z.1 (cast z.2.symm seed) with seeds := insert seed s.seeds } }.copy (under seed)
  else pure s
/-- A listed commitment and its secret in the game: the stand-in, if there is one. -/
def standing (h : Label Γ) (cm : Dig) (x : B32) : Dig × B32 := (s.stand (h, cm)).elim (cm, x) fun y => (y.2, y.1)
/-- Measures the preimage of a listed commitment to a secret, and makes its stand-in. -/
def replace (i : Party Γ.ρ) (h : Label Γ) (cm : Dig) : OnDesk V Γ (Clerk Γ) :=
  if s.made h = some cm ∨ s.stand (h, cm) ≠ none then pure s else do
    let t ← inside (s.find h cm); let z := h.point 0 (s.salt i h)
    pure { s with toLists := t, stand := update s.stand (h, cm) (some (s.salt i h, cast z.2 (← given₂ z.1))) }
/-- After a secret for the toss, or for the check, has opened: lists the seeds of all lists whose secrets are now known. -/
def tosses (id : B32) : OnDesk V Γ (Clerk Γ) := do
  let tr := take 64 (← outside (.oracle (.inl s.key.pk.encode)))
  (List.finRange Γ.ρ.N).foldlM (fun s i => (do
      let p ← (s.chair i id).filter fun p : Chair Γ => 2 ≤ p.step
      pure (p, ← s.secrets 0 id p.set fun l => (p.lines l).2.1)).elim (pure s) fun (p, x) =>
    s.expose ⟨.toss tr id (onSet p.set fun l => ((p.lines l).1, (p.lines l).2.1, x l)), rfl⟩
      ⟨.toss tr id (onSet p.set fun l => ((p.lines l).1, s.standing (0, id, l) (p.lines l).2.1 (x l))), rfl⟩ fun seed =>
      .link seed :: p.set.toList.flatMap fun l => (List.range p.size).map (.tossOut seed l)) s
def checks (id : B32) : OnDesk V Γ (Clerk Γ) :=
  (List.finRange Γ.ρ.N).foldlM (fun s i => (do
      let p ← (s.chair i id).filter fun p : Chair Γ => 4 ≤ p.step
      pure (p, ← s.secrets 1 id p.set fun l => (p.lines l).2.2)).elim (pure s) fun (p, x) => do
    let z := Ora₂.checkSeed id p.seed (onSet p.set fun l => ((p.lines l).2.2, x l))
    let s ← s.expose ⟨z, rfl⟩ ⟨.checkSeed id p.seed (onSet p.set fun l => s.standing (1, id, l) (p.lines l).2.2 (x l)), rfl⟩ fun seed =>
      (List.range p.size).map (.weights seed)
    s.copy [.view p.seed ((s.written z).getD 0) ((List.range p.size).map p.links)]) s
/-- Whether the openings `x` fit the commitments `cms` of all members. -/
def fits (kind : Fin 3) (id : B32) (S : Finset (Party Γ.ρ)) (cms : Party Γ.ρ → Dig) (x : Party Γ.ρ → Ext × B32) : OnDesk V Γ Prop :=
  (fun v => ∀ l ∈ S, v l = cms l) <$> forMembers S 0 fun l => inside (s.commitment (kind, id, l) (x l).1 (x l).2)
variable (i : Party Γ.ρ)
/-- Before steps 2 to 7 of a pool: the input for the party, or `none` if it would refuse. -/
def before (id : B32) (p : Chair Γ) : In₂ Γ → OnDesk V Γ (Option (In₂ Γ) × Clerk Γ)
  | .pool2 _ lines => if p.step = 1 ∧ lines i = p.own then do
      let s ← p.set.toList.foldlM (fun s l => do (← s.replace i (0, id, l) (lines l).2.1).replace i (1, id, l) (lines l).2.2) s
      pure (some (.pool2 id fun l => ((lines l).1, (s.standing (0, id, l) (lines l).2.1 0).1, (s.standing (1, id, l) (lines l).2.2 0).1)), s)
    else pure (none, s)
  | .pool3 _ x => if p.step = 2 then (fun ok => (if ok then some (.pool3 id fun l => (s.standing (0, id, l) (p.lines l).2.1 (x l)).2) else none, s)) <$>
      s.fits 0 id p.set (fun l => (p.lines l).2.1) fun l => (0, x l) else pure (none, s)
  | .pool4 _ links => pure (if p.step = 3 then some (.pool4 id links) else none, s)
  | .pool5 _ x => if p.step = 4 then (fun ok => (if ok then some (.pool5 id fun l => (s.standing (1, id, l) (p.lines l).2.2 (x l)).2) else none, s)) <$>
      s.fits 1 id p.set (fun l => (p.lines l).2.2) fun l => (0, x l) else pure (none, s)
  | .pool6 _ commits => if p.step = 5 ∧ s.made (2, id, i) = some (commits i) then do
      let foreign := p.set.filter fun l => s.made (2, id, l) ≠ some (commits l)
      let t ← foreign.toList.foldlM (fun t l => inside (t.find (2, id, l) (commits l))) s.toLists
      let stand (l) : Ext × B32 := ((t.found ((2, id, l), commits l)).join.elim 0 (·.1) +
        (if foreign.min = l then ∑ m ∈ p.set \ foreign, (s.chair m id).elim 0 (·.shift) else 0), s.salt i (2, id, l))
      let cms ← forMembers foreign 0 fun l => given₂ (.shareCommit id l (stand l).1 (stand l).2)
      pure (some (.pool6 id fun l => if l ∈ foreign then cms l else commits l), { s with toLists := t }.sit i id { p with stand })
    else pure (none, s)
  | .pool7 _ x => if p.step = 6 then (fun ok => (if ok then some (.pool7 id fun l => if s.made (2, id, l) = some (p.commits l) then
        ((x l).1 - (s.chair l id).elim 0 (·.shift), (x l).2) else p.stand l) else none, s)) <$> s.fits 2 id p.set p.commits x else pure (none, s)
  | _ => pure (none, s)
/-- After such a step with the input `x`: the reply in the adversary's terms. -/
def after (id : B32) (p : Chair Γ) : In₂ Γ → Said₂ Γ → OnDesk V Γ (Said₂ Γ × Clerk Γ)
  | .pool2 _ lines, .secret x => (.secret x, ·) <$> Clerk.tosses
      ({ s with opened := update s.opened (0, id, i) (some (x, 0, p.own.2.1)) }.sit i id { p with step := 2, lines }) id
  | .pool3 _ x, y => do
    let tr := take 64 (← outside (.oracle (.inl s.key.pk.encode)))
    pure (y, s.sit i id { p with
      step := 3, seed := (s.written (.toss tr id (onSet p.set fun l => ((p.lines l).1, (p.lines l).2.1, x l)))).getD 0 })
  | .pool4 _ links, .secret x => (.secret x, ·) <$> Clerk.checks
      ({ s with opened := update s.opened (1, id, i) (some (x, 0, p.own.2.2)) }.sit i id { p with step := 4, links }) id
  | .pool5 _ x, .commit cm => do
    let seed : Dig := (s.written (.checkSeed id p.seed (onSet p.set fun l => ((p.lines l).2.2, x l)))).getD 0
    let view : Dig := (s.written (.view p.seed seed ((List.range p.size).map p.links))).getD 0
    let r ← forMembers (p.set ∩ C) 0 fun l => excess (.checkPad (s.pair l i) id view (min i l) (max i l))
    pure (.commit cm, { s with made := update s.made (2, id, i) (some cm) }.sit i id { p with step := 5, view, shift := signed p.set i r })
  | .pool6 _ commits, .opening x salt => pure (.opening (x + p.shift) salt,
      { s with opened := update s.opened (2, id, i) (some (salt, x + p.shift, commits i)) }.sit i id { p with step := 6, commits })
  | .pool7 .., y => pure (y, s.sit i id { p with step := 7 })
  | _, y => pure (y, s)
/-- The reply to another step, in the adversary's terms. -/
def note : In₂ Γ → Said₂ Γ → OnDesk V Γ (Said₂ Γ × Clerk Γ)
  | .pool1 id S B, .line own => pure (.line own, { s with made := update (update s.made (0, id, i) (some own.2.1)) (1, id, i) (some own.2.2) }.sit i id
      { set := S, size := min (B * Γ.ρ.K) (2 ^ 16), step := 1, own })
  | .prove id b .., .proved (.proved ct k o) ℓ => pure (.proved (.proved ct k o) ℓ, { s with block := update s.block (id, b, i) (some (ct, number b k)) })
  | .answer id b _, .inner (.response z) => do
    let some (p, x) := (do pure (← s.chair i id, ← s.block (id, b, i))) | pure (.inner (.response z), s)
    let r' ← masks (fun l => outside (.oracle (.inr (.inl (.mask (s.pair l i) x.1 x.2))))) (p.set ∩ C) i
    let r ← masks (fun l => inside (mine₂ (.inl (.inl (.mask (s.pair l i) x.1 x.2))))) (p.set ∩ C) i
    pure (.inner (.response (z - r' + r)), s)
  | _, y => pure (y, s)
/-- The named shares for the game: each honest member gains the difference of its pads with cheaters, and the coordinator loses the sum. -/
def renamed (id : B32) (S : Finset (Party Γ.ρ)) (B : ℕ) (last : Party Γ.ρ) (named : ℕ → Party Γ.ρ → Coin) : OnDesk V Γ (ℕ → Party Γ.ρ → Coin) := do
  let δ ← each (B * Γ.ρ.K) fun n => forMembers (S \ C) 0 fun a =>
    signed S a <$> forMembers (S ∩ C) 0 fun l => excess (.pads (s.pair l a) id (min a l) (max a l) n)
  pure fun n l => if h : n < B * Γ.ρ.K then named n l + (if l = last then -∑ a ∈ S \ C, δ ⟨n, h⟩ a else δ ⟨n, h⟩ l) else named n l
end Clerk
/-- The pool that steps 2 to 7 name. -/
def poolOf : In₂ Γ → Option B32
  | .pool2 id _ | .pool3 id _ | .pool4 id _ | .pool5 id _ | .pool6 id _ | .pool7 id _ => some id | _ => none
variable (C : Finset (Party Γ.ρ))
/-- How the clerk answers the moves of an adversary that has corrupted `C`, and the calls of its own oracles. -/
def clerking : (x : Move (scheme₂ Γ) ⊕ Z) → Clerk Γ → OnDesk V Γ (Two Move.Reply V x × Clerk Γ)
  | .inr z, s => (·, s) <$> call (R := Call.Reply Dig (Beneath V)) (.other (.inr (.inl z)))
  | .inl (.oracle (.inr (.inr z))), s => (·, s) <$> inside (s.read z)
  | .inl (.oracle (.inr (.inl (.mask key ct n)))), s => (·, s) <$> inside (mine₂ (.inl (.inl (.mask key ct n))))
  | .inl (.ideal none (.make id S B last named)), s => if B * Γ.ρ.K < 2 ^ 16 then do
      (·, s) <$> outside (.ideal none (.make id S B last (← s.renamed C id S B last named))) else pure (some (), s)
  | .inl (.step i run (.inr x)), s => (poolOf x).elim (do
      let some y ← outside (.step i run (.inr x)) | pure (none, s)
      (fun r => (some (r.1, y.2), r.2)) <$> s.note C i x y.1) fun id => if i ∈ C then pure (none, s) else do
    let some p := s.chair i id | pure (some (.inner .refused, []), s)
    let (some x', s) ← s.before i id p x | pure (some (.inner .refused, []), s)
    let some y ← outside (.step i run (.inr x')) | pure (none, s)
    (fun r => (some (r.1, y.2), r.2)) <$> s.after C i id ((s.chair i id).getD p) x y.1
  | .inl x, s => (·, s) <$> outside x
/-- **The adversary behind the clerk**: the adversary, the clerk and the database. -/
def clerked (𝒜 : Quantal (scheme₂ Γ) V) : Quantal (scheme₂ Γ) (Two V (Mine₂.Ans (Γ := Γ))) :=
  ⟨Extract.regs 𝒜.S (Cell₂ Γ) Dig, Extract.empty 𝒜.start, fun x => Extract.compress mark₂ ((𝒜.tree x).serve (clerking C) (fun a _ => pure a)
    { key := x.1.1, pair l i := (x.2 l).elim 0 (·.1.2.2.pair i) }) ∅⟩
/-- The adversary and the clerk, with the calls of the database in view. -/
def atDesk (𝒜 : Quantal (scheme₂ Γ) V) (x : (types Γ).Pub × (Party Γ.ρ → Option (scheme₂ Γ).State)) :=
  (𝒜.tree x).serve (clerking C) (fun a _ => pure a) { key := x.1.1, pair l i := (x.2 l).elim 0 (·.1.2.2.pair i) }
/-- Masks and the oracles of the pool in the game, which the clerk calls classically. -/
def deskCall : Move (scheme₂ Γ) ⊕ Z → Bool | .inl (.oracle (.inr (.inl (.mask ..)))) | .inl (.oracle (.inr (.inr _))) => true | _ => false
/-- All other oracles, the private ones among them, which slots may call. -/
def slotCall (x : Move (scheme₂ Γ) ⊕ Z) : Bool := x.elim Move.isOracle (fun _ => true) && !deskCall x
end Clerk

/-! ## The claims -/
section Terms
variable (q d h M N Qr : ℕ)
/-- The count of classical calls in the terms: those of the adversary, and `2²⁵` for a move. It bounds each of the two kinds in `ClerkCosts`, and not their sum. -/
def poolReads : ℕ := h + 2 ^ 25 * (M + 1)
/-- The two terms in root form: pair keys, secrets and salts, extraction, written seeds and points under them, and then preimages that were missed, with rare clashes
of fresh values. The term for pair keys counts all pairs of parties, though only the keys of honest pairs are hidden. So it is paid in full with one honest party too.
The count of pairs comes from the masks, whose input names no party. -/
def poolRoot : ℝ := let s : ℝ := q + poolReads h M
  2 * √(d * q * N.choose 2 / 2 ^ 256) + 2 * √(d * q / 2 ^ 256) + 8 * s * √(2 ^ 6 * (M + 1) / 2 ^ 512) + √(s * (2 * Qr) / 2 ^ 256) +
    2 * √(d * q * (2 * Qr) / 2 ^ 512)
def poolPlain : ℝ := let c : ℝ := poolReads h M; let s := q + c
  (c * (N.choose 2 + 2) + N ^ 4 + s * (2 * Qr)) / 2 ^ 256 + (72 * s ^ 3 + (c + 2 * Qr) * (2 * Qr)) / 2 ^ 512
/-- The gains of the adversary over the check. -/
def overCheck : Gains := (sharp q d (poolReads h M)).under (max · 1) (2 ^ 17 * (M + 1))
end Terms
/-- **The pool realizes the check.** The fields `q` and `qM` of the numbers are not read. The classical loss is paid for the calls of the clerk alone. The adversary's own
oracles have countable answers. Twists need not be countable, and the claim does not ask it. -/
def Realizes : Prop := ∀ (Γ : Setting) (C : Finset (Party Γ.ρ)) (n : Numbers) (Qr : ℕ) (Z : Type) (V : Z → Type) [∀ z, Countable (V z)] ν
  (𝒜 : Quantal (scheme₂ Γ) V) (q d h M : ℕ), Γ.ρ ∈ rows → #C < Γ.ρ.T → 𝒜.Counts q d h M →
  let B := realize C n.Qa n.Qs Qr ((clerked C 𝒜).plays (both ν Mine₂.law))
  Near (advantage₂ C n Qr (𝒜.plays ν)) (advantage n C B + poolLoss { n with q := 2 ^ 25 * (M + 1), qM := M } Qr Γ.ρ.N)
    (poolRoot q d h M Γ.ρ.N Qr) (poolPlain q h M Γ.ρ.N Qr) ∧ Gained { n with qM := 2 * M } (overCheck q d h M) B
/-- **What the clerk costs in calls.** The adversary behind it keeps slots, layers and moves. For a move the clerk makes at most `2²⁵` classical calls of each of the two kinds, 20
classical queries of the database and 40 extractions, on all branches. A classical query measures the database too. -/
def ClerkCosts : Prop := ∀ (Γ : Setting) (C : Finset (Party Γ.ρ)) (Z : Type) (V : Z → Type) (𝒜 : Quantal (scheme₂ Γ) V) (q d h M : ℕ), Γ.ρ ∈ rows →
  𝒜.Counts q d h M → let ℬ := clerked C 𝒜
  ℬ.Caps slotCall 1 q d (poolReads h M) ∧ ∀ x, Law.Calls deskCall (ℬ.tree x).skel (2 ^ 25 * M) ∧
    Law.Calls (Sum.elim (!·.isOracle) fun _ => false) (ℬ.tree x).skel M ∧ ℬ.tree x = Extract.compress mark₂ (atDesk C 𝒜 x) ∅ ∧
    Extract.Fits slotCall 1 q d (h + 20 * (M + 1)) (40 * (M + 1)) (atDesk C 𝒜 x)
/-- **The games with the pool and with the argument answer an oracle call by at most one call**, on tables that can be drawn whole. `PoolBorn` in `Statement/PoolCircuits`
reads the chance of a forgery by Born's rule. -/
def PoolPlayed : Prop := ∀ (Γ : Setting) Qa Qs Qr,
  (Law.Pointwise Move.isOracle (fun _ => true) 1 (model₂ Γ Qa Qs Qr).answer ∧ Tabled (world₂ Γ).env fun _ => true) ∧
  Law.Pointwise Move.isOracle (fun _ => true) 1 (model₃ Γ Qa Qs Qr).answer ∧ Tabled (world₃ Γ).env fun _ => true
/-- **The bound in numbers**, for `2¹²⁸` queries in `2⁶⁴` layers, `2¹⁰³` classical calls, `2⁷⁷` moves, 20 parties, `2⁶⁴` first steps and `2⁷²` attempts. Here `a` is the advantage
over the check. The cross term with `√a` can lead: it is `2^-42.5` at `a = 2⁻³³`. Among the root terms pair keys lead from about `2⁵⁵` layers on. Below that written seeds
lead, and they keep the bound over `2⁻⁶¹` at each depth (`PoolDepths`). At `2⁹⁶` layers the square of the root term is about `2^-22.2`. Up to `2⁹⁶` queries the check of links in
the classical loss leads. -/
def PoolSizes : Prop := ∀ (n : Numbers), ∀ q ≤ 2 ^ 128, ∀ d ≤ 2 ^ 64, ∀ h ≤ 2 ^ 103, ∀ M ≤ 2 ^ 77, ∀ N ≤ 20, ∀ Qr ≤ 2 ^ 64, n.Qa ≤ 2 ^ 72 →
  let x := poolRoot q d h M N Qr; let e := poolPlain q h M N Qr; let l := poolLoss { n with q := 2 ^ 25 * (M + 1), qM := M } Qr N
  x ^ 2 ≤ 1 / 2 ^ 54 ∧ e ≤ 1 / 2 ^ (62.9 : ℝ) ∧ l ≤ 1 / 2 ^ (66.7 : ℝ) ∧ ∀ p a, 0 ≤ a → Near p (a + l) x e →
    p ≤ a + 2 * (31 / 2 ^ 32) * √a + 1 / 2 ^ (53.9 : ℝ) ∧ (q ≤ 2 ^ 96 → p ≤ a + 2 * (50 / 2 ^ 48) * √a + 1 / 2 ^ (66.7 : ℝ))
/-- **Where the bound is void.** At full depth the term for pair keys passes 1 from `2¹²⁴` queries with 20 parties, and from `2¹²⁵` with 7. The terms for written seeds and for
binding have no depth, and they count classical calls too. Both terms together pass 1 from `(q + h) Qr = 2²⁵³` on (`PoolDepths`). -/
def PoolVoid : Prop := ∀ q d h M N Qr : ℕ, (2 ^ 254 ≤ d * q * N.choose 2 ∨ 2 ^ 255 ≤ (q + h) * Qr → 1 ≤ poolRoot q d h M N Qr) ∧
  (2 ^ 169 ≤ q + h → 1 ≤ poolPlain q h M N Qr)

end Glaze.Game.Quantum

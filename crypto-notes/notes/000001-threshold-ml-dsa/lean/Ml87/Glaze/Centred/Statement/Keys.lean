import Ml87.Glaze.Centred.Statement.Rounds
-- A copy of `Glaze.Centred.Statement.Keys` at the constants of ML-DSA-87.
/-! # The centred row: what key generation leaves to a coalition

Lemma G′ (a) to (d) of proofs/glaze-keygen.md, in three steps. The game is a *client* of a service that holds the honest secret keys (`Served`). The service may log signatures and give uniform keys
to the encapsulations between honest parties, in both directions (`Provides`). The simulator `planting` then plays the game `offered` (`Plants`). It runs the parties' own checks on its own keys,
seeds and oracles. It sends uniform strings for honest commitments and for the values under agree between honest parties. When the last honest coin on a name opens, it writes the next
deal into the oracles. At the first honest opening it reads the corrupt openings from its table, names the shift, forms all honest openings, and writes the pair keys with corrupt parties.

With `h` honest parties there are `h` terms for signatures and `R₀ h (h - 1)` for the KEM. The bound of proofs/glaze-keygen.md has `m` in the place of `h`,
since it counts `T - 1` parties as corrupt. The choices in `plant` and `openings` stand for an index of the table,
interpolation, and a last part that is formed from the sum. Work is not counted: each
solver draws all `R₀ N²` encapsulations at the start, searches them for each ciphertext, and runs all key checks. -/
noncomputable section
namespace Glaze.Game.Generated
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Named
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
variable {Γ : Setting} {α : Type} (π : Primitives) (R₀ : ℕ)

/-! ## The service -/
variable (Γ)
/-- The encapsulation of a party to another in one of its runs: run, sender and receiver. -/
abbrev Link := Fin R₀ × Party Γ.ρ × Party Γ.ρ
inductive Service | sign (i : Party Γ.ρ) (m : Bytes) | verify (i : Party Γ.ρ) (m : Bytes) (s : π.sig.Sig) | link (x : Link Γ R₀)
  | decaps (l : Party Γ.ρ) (c : π.kem.CT)
/-- The keys of all parties, the encapsulations, and the key that each carries in the ideal service. -/
structure Stock where
  (id : Party Γ.ρ → π.sig.PK × π.sig.SK) (kem : Party Γ.ρ → π.kem.EK × π.kem.DK) (link : Link Γ R₀ → Capsule π) (key : Link Γ R₀ → Shared32)
def stock : Prog Empty Nil (Stock Γ π R₀) := do
  let id ← each _ fun _ => π.sig.keygen; let kem ← each _ fun _ => π.kem.keygen
  pure ⟨id, kem, ← across fun x : Link Γ R₀ => π.kem.encaps (kem x.2.2).1, ← sample (Common.unif _)⟩
variable {Γ π R₀}
abbrev Service.Reply : Service Γ π R₀ → Type
  | sign .. => Option π.sig.Sig | verify .. => Prop | link _ => Capsule π | decaps .. => Shared32
variable (Γ π R₀) in
/-- A program over the service, which gets the public keys. -/
abbrev Client := Listed Γ π → Prog (Service Γ π R₀) Service.Reply Prop
variable (C : Finset (Party Γ.ρ))
def Stock.public (z : Stock Γ π R₀) : Listed Γ π := fun i => ((z.id i).1, (z.kem i).1)
/-- The listed key for a ciphertext of an honest party to `l`, if `S` holds. -/
def Stock.listed (S : Prop) (z : Stock Γ π R₀) (l : Party Γ.ρ) (c : π.kem.CT) : Option Shared32 :=
  (univ.toList.find? fun x : Link Γ R₀ => S ∧ x.2.1 ∉ C ∧ x.2.1 ≠ l ∧ x.2.2 = l ∧ (z.link x).1 = c).map z.key
/-- The service, with the list of signed texts. `logs` makes signatures ideal, and `S` the encapsulations. `signer` and `opener` stand for the secret keys. -/
def serving {Q : Type} {R : Q → Type} (logs S : Prop) (z : Stock Γ π R₀) (signer : Party Γ.ρ → Bytes → Prog Q R (Option π.sig.Sig))
    (opener : Party Γ.ρ → π.kem.CT → Prog Q R Shared32) : (x : Service Γ π R₀) → List (Party Γ.ρ × Bytes) → Prog Q R (x.Reply × List (Party Γ.ρ × Bytes))
  | .sign i m, b => if i ∈ C then pure (none, b) else (·, (i, m) :: b) <$> signer i m
  | .verify i m s, b => pure (i ∉ C ∧ π.checks (z.id i).1 m s ∧ (logs → (i, m) ∈ b), b)
  | .link x, b => pure (if x.2.1 ∈ C ∨ x.2.2 ∈ C ∨ x.2.1 = x.2.2 then z.link x else ((z.link x).1, (z.listed C S x.2.2 (z.link x).1).getD (z.link x).2), b)
  | .decaps l c, b => if l ∈ C then pure (0, b) else (·, b) <$> (z.listed C S l c).elim (opener l c) pure
/-- The service on the keys `z`, real or ideal. -/
def Stock.serve {Q : Type} {R : Q → Type} (z : Stock Γ π R₀) (ideal : Prop) :=
  serving (Q := Q) (R := R) C ideal ideal z (fun i m => closed (π.sig.sign (z.id i).2 m)) fun l c => pure (π.opens (z.kem l).2 c)
/-- The chance that the client returns true. -/
def served (ideal : Prop) (B : Client Γ π R₀) : ℝ := Env.closed.Pr do
  let z ← stock Γ π R₀
  Prod.fst <$> (B z.public).serve (z.serve C ideal) []
/-- The forger for party `i`. It plants the key, and returns the first valid signature on a text that was not signed. From then on it asks for no signature. -/
def signForger [Inhabited π.sig.Sig] (B : Client Γ π R₀) (i : Party Γ.ρ) : π.sig.Forger (Bytes × π.sig.Sig) := fun vk => do
  let z₀ ← closed (stock Γ π R₀)
  let z := { z₀ with id := update z₀.id i (vk, (z₀.id i).2) }
  let ask (m : Bytes) := call (R := Two Nil fun _ => Option π.sig.Sig) (Sum.inr m)
  let h (done : Bool) := serving C True False z (fun j m => if j ≠ i then closed (π.sig.sign (z.id j).2 m) else if done then pure none else ask m)
    fun l c => pure (π.opens (z.kem l).2 c)
  let r ← (B z.public).serve (fun x (s : List (Party Γ.ρ × Bytes) × Option (Bytes × π.sig.Sig)) => (fun y => (y.1, y.2, s.2 <|> match x with
    | .verify j m t => if j = i ∧ π.checks vk m t ∧ (i, m) ∉ s.1 then some (m, t) else none
    | _ => none)) <$> h s.2.isSome x s.1) ([], none)
  pure (r.2.2.getD ([], default))
/-- The distinguisher for the encapsulation `y`. Earlier ones carry their ideal keys, and this one the challenge. -/
def kemTester (B : Client Γ π R₀) (y : Link Γ R₀) (x : π.kem.EK × Capsule π) : Prog (Empty ⊕ π.kem.CT) (Two Nil fun _ => Option Shared32) Prop := do
  let z₀ ← closed (stock Γ π R₀); let l := y.2.2
  let fresh ← closed (across fun _ : Link Γ R₀ => π.kem.encaps x.1)
  let link (a : Link Γ R₀) := if a.2.2 ≠ l then z₀.link a else if a = y then x.2 else fresh a
  let z : Stock Γ π R₀ := { z₀ with
    kem := update z₀.kem l (x.1, (z₀.kem l).2), link
    key a := if Fintype.equivFin _ a < Fintype.equivFin _ y then z₀.key a else (link a).2 }
  let ask (c : π.kem.CT) := (·.getD 0) <$> call (R := Two Nil fun _ => Option Shared32) (Sum.inr c)
  Prod.fst <$> (B z.public).serve (serving C True True z (fun j m => closed (π.sig.sign (z.id j).2 m))
    fun j c => if j = l then ask c else pure (π.opens (z.kem j).2 c)) []
/-- The terms for the two primitives. -/
def primitiveTerms [Inhabited π.sig.Sig] (B : Client Γ π R₀) : ℝ := ∑ i ∈ Cᶜ, π.sig.euf Env.closed (signForger C B i) +
  ∑ y : Link Γ R₀ with y.2.1 ∉ C ∧ y.2.2 ∉ C ∧ y.2.1 ≠ y.2.2, (π.kem.cca Env.closed (kemTester C B y) + π.failure)

/-! ## The game as a client -/
abbrev OnService (Γ : Setting) (π : Primitives) (R₀ : ℕ) := Prog (Service Γ π R₀ ⊕ Hash₅ Γ π) (Two Service.Reply (Hashes₅ Γ π))
/-- The primitives through the service `ask`, where honest keys are used. -/
def checkBy {Q : Type} {R : Q → Type} (ask : (x : Service Γ π R₀) → Prog Q R x.Reply) (l : Party Γ.ρ) (vk : π.sig.PK) (m : Bytes) (s : π.sig.Sig) : Prog Q R Prop :=
  if l ∈ C then pure (π.checks vk m s) else ask (.verify l m s)
def byService {Q : Type} {R : Q → Type} (ask : (x : Service Γ π R₀) → Prog Q R x.Reply) (i : Party Γ.ρ) : (x : Crypt Γ π) → Prog Q R x.Ans
  | .sign m => ask (.sign i m) | .verify l vk m s => checkBy C ask l vk m s
  | .encaps k l ek => if h : l ∉ C ∧ k < R₀ then ask (.link (⟨k, h.2⟩, i, l)) else closed (π.kem.encaps ek)
  | .decaps c => ask (.decaps i c)
variable {D : Draws Γ.Δ Γ.R} {test : ℕ → Pair → Prop} (U : PieceSet Γ.ρ) (n : Numbers) (Qr R : ℕ) (R₀)
/-- The whole game, with all random oracles. The cap `R` on names may read the lists on which coins opened. -/
def client (A : Adversary (scheme₅ π D test) (Claimed π Γ)) : Client Γ π R₀ := fun keys =>
  let ora (z : Hash₅ Γ π) : OnService Γ π R₀ (Hashes₅ Γ π z) := call (R := Two Service.Reply (Hashes₅ Γ π)) (.inr z)
  let ask (x : Service Γ π R₀) : OnService Γ π R₀ x.Reply := call (R := Two Service.Reply (Hashes₅ Γ π)) (.inl x)
  let use (i) (_ : π.sig.SK × π.kem.DK) := byService C ask i; let list (i k) := if i ∈ C then k else keys i
  let S := schemeOn D test True True ora use list
  aside laws₅ ((modelOn D test True True ora use list R₀ n.Qa n.Qs Qr).game C (forgedOn (checkBy C ask) R) fun x => (A x).via fun
    | .oracle z => call (Q := Move S) (.oracle (.inr z)) | .step i run y => call (Q := Move S) (.step i run y)
    | .corrupt i => call (Q := Move S) (.corrupt i) | .ideal c y => call (Q := Move S) (.ideal c y))

/-! ## The simulator -/
/-- What the simulator keeps: its oracles, the register and the signed texts; for each name the runs whose coins opened, with the coins, its number and the honest openings; the values under
agree between honest parties; and the names of records that belong to a deal. -/
structure Lab (Γ : Setting) (π : Primitives) (R : ℕ) where
  (table : (z : Ora₅ π Γ.ρ) → Option z.Ans := fun _ => none) (register : Register Γ π) (signed : List (Party Γ.ρ × Bytes) := [])
  (opened : Dig → Party Γ.ρ → Option (Dig × Run π Γ.ρ) := fun _ _ => none) (count : ℕ := 0) (number : Dig → Option (Fin R) := fun _ => none)
  (parts : Dig → Option (Party Γ.ρ → Residue × Common.Vec 8 Fq) := fun _ => none) (agreed : Dig × Party Γ.ρ × Party Γ.ρ → Option B32 := fun _ => none)
  (keyed : Dig → Option (Fin R) := fun _ => none)
abbrev OnOffer (D : Draws Γ.Δ Γ.R) (R : ℕ) := Prog (Offer D R) Offer.Reply
variable {R R₀}
def moveAt (r : Fin R) (x : Late (signing D).scheme) : OnOffer D R (Late.Reply _ x) := call (R := Offer.Reply) (.inr (r, .inl x))
def Lab.read (z : Ora₅ π Γ.ρ) (g : Lab Γ π R) : OnOffer D R (z.Ans × Lab Γ π R) :=
  (g.table z).elim ((fun v => (v, { g with table := update g.table z (some v) })) <$> sample z.law) fun v => pure (v, g)
def Lab.write (g : Lab Γ π R) (z : Ora₅ π Γ.ρ) (v : z.Ans) : Lab Γ π R := { g with table := update g.table z (some v) }
/-- Runs a program on the simulator's oracles. -/
def Lab.run (p : Prog (Ora₅ π Γ.ρ) Ora₅.Ans α) (g : Lab Γ π R) : OnOffer D R (α × Lab Γ π R) := p.serve Lab.read g
/-- The parts of a deal that the parties of `U` hold together: all pieces but that of `U`, the estimates of the groups that meet `U`, and `u₀`. -/
def known (e : Early Γ.ρ) : Deal Γ.ρ :=
  ⟨fun V => ((anyOf (· ∈ U.1 \ V.1)).bind e.2.2).elim 0 (·.1.piece V), fun G => if G = ∅ then e.2.1 else ((anyOf (· ∈ U.1 ∩ G)).bind e.2.2).elim 0 (·.1.estimate G)⟩
/-- Writes the deal that shows `e` for the name `sid`: seed and a fresh salt at the coins, the matrix at the seed, and the pieces and noises of the sets that hold an honest and a corrupt party,
each at the root of one honest member. -/
def plant (sid : Dig) (e : Early Γ.ρ) (g : Lab Γ π R) : OnOffer D R (Lab Γ π R) := do
  let salt ← sample (Common.unif Dig); let d := known U e
  let run (G : Finset (Party Γ.ρ)) := (anyOf (· ∈ G \ C)).bind (g.opened sid)
  let coins (l) : Dig := (g.opened sid l).elim ((anyOf fun c => ∃ y ∈ run univ, g.table (.coin l c) = some (y.2.cms l)).getD 0) (·.1)
  let (root, g) ← Lab.run (across fun G : Finset (Party Γ.ρ) => if Disjoint G C ∨ Γ.ρ.m < #G then pure none else
    (run G).elim (pure none) fun y => some <$> call (Ora₅.root sid G (among y.2.seeds G))) g
  pure { g with table := fun z => Option.or (match z with
    | .toss sid' c => if sid' = sid ∧ c = coins then some (e.1.1, salt) else none
    | .matrix rho => if rho = e.1.1 then some e.1.2 else none
    | .piece salt' V x => if salt' = salt ∧ root V.1ᶜ = some x then some (d.piece V) else none
    | .noise salt' G x => if salt' = salt ∧ root G = some x ∧ Γ.ρ.noise G ≠ none then some (d.estimate G - ∑ V with Disjoint V.1 G, d.piece V) else none
    | _ => none) (g.table z) }
/-- The honest openings on the name of the run `r`, whose list is the first that an honest party took, for the deal `k` that shows `e`. The corrupt openings give `u₀` and the false part `δ` of the
image, and these give the shift and `t`. The honest images follow from `t`, and the honest parts are uniform under their sum. If the openings give a record, its name belongs to the deal. -/
def openings (r : Run π Γ.ρ) (k : Fin R) (e : Early Γ.ρ) (g : Lab Γ π R) : OnOffer D R (Lab Γ π R) := do
  let d := known U e; let A := e.1.2
  let op (l) : Opened₅ := (anyOf fun x => g.table (.commit r.sid l x) = some (r.coms l)).getD 0
  let root (i l) : Dig := (g.opened r.sid i).elim 0 (·.2.roots l)
  let (m, g) ← Lab.run (across fun p : Party Γ.ρ × Party Γ.ρ => if p.1 ∉ C ∧ p.2 ∈ C ∧ Γ.ρ.α₀ ≠ none then
    call (Ora₅.mask r.salt {p.1, p.2} (root p.1 p.2)) else pure 0) g
  let v := if Γ.ρ.α₀ = none then 0 else modPair (e.2.1 - ∑ V with ∃ l ∈ C, Deals l V, d.piece V) + ∑ i ∈ Cᶜ, signed C i fun l => m (i, l)
  let u := v + ∑ l ∈ C, (op l).1
  let seen (l) := ∑ V : PieceSet Γ.ρ with ¬ V.1ᶜ ⊆ C, lagrange V (point l) • image A (d.piece V)
  let δ := (atZero fun l => if l ∈ C then (op l).2.1 - seen l else 0).getD 0
  let w := centredPair u + ∑ V : PieceSet Γ.ρ with V.1ᶜ ⊆ C, d.piece V - (0, centred δ)
  let y ← moveAt k (.inr (w - e.2.1)); let t := y.elim 0 (·.1.1.2)
  let hidden := t + image A (w - ∑ V, d.piece V)
  let parts ← sample (given (Common.unif (Party Γ.ρ → Residue)) fun p => (Γ.ρ.α₀ = none → p = 0) ∧ ∑ l ∈ Cᶜ, p l = v)
  let own (l) := (parts l, seen l + lagrange U (point l) • hidden)
  let g := { g with parts := update g.parts r.sid (some own) }
  let some (u, t) := outcome A fun l => if l ∈ C then op l else ((own l).1, (own l).2, 0) | pure g
  let (kid, g) ← Lab.run (do call (Ora₅.id ⟨r.sid, ← call (Ora₅.list r.sid r.coms), r.salt, e.1.1, u, t⟩)) g
  pure { g with
    keyed := update g.keyed kid (some k)
    table z := Option.or (match z with
      | .pair kid' G x => (anyOf fun p : Party Γ.ρ × Party Γ.ρ => kid' = kid ∧ p.1 ∉ C ∧ p.2 ∈ C ∧ G = {p.1, p.2} ∧ x = root p.1 p.2).bind fun p =>
          (e.2.2 p.2).map (·.2 p.1)
      | _ => none) (g.table z) }
/-- Calls of the register. The coins under the name of a deal are those of the game. -/
def Lab.ask (c : Option (Party Γ.ρ)) (x : Ask₅ Γ π) (g : Lab Γ π R) : OnOffer D R (x.Ans × Lab Γ π R) :=
  let own (x : Ask₅ Γ π) : OnOffer D R (x.Ans × Lab Γ π R) := (fun r => (r.1, { g with register := r.2 })) <$> Generated.register (· ∈ C) c x g.register
  match x with
  | .coins kid y => (g.keyed kid).elim (own (.coins kid y)) fun k => do
      (← moveAt k (.inl (.ideal c y))).elim (own (.coins kid y)) fun a => pure (a, g)
  | x => own x
variable (z : Stock Γ π R₀) (E : Fin R → Early Γ.ρ)
/-- How the simulator answers the operations of the honest party `i`, with the keys `z` and for the deals that show `E`. -/
def pretend₅ (i : Party Γ.ρ) (run : ℕ) : (x : Op₅ π Γ) → Lab Γ π R → OnOffer D R (x.Ans × Lab Γ π R)
  | .ora y, g => g.read y
  | .crypt x, g => (fun r => (r.1, { g with signed := r.2 })) <$> (byService C call i x).serve (z.serve C True) g.signed
  | .describe, g => g.ask C (some i) .describe
  | .toss, g | .commit _, g => (·, g) <$> sample (Common.unif Dig)
  | .coin r, g => do
    let c ← sample (Common.unif Dig)
    let g := { g.write (.coin i c) r.cm with opened := update g.opened r.sid (update (g.opened r.sid) i (some (c, r))) }
    if h : (∀ l ∉ C, g.opened r.sid l ≠ none) ∧ g.number r.sid = none ∧ g.count < R then
      let k : Fin R := ⟨g.count, h.2.2⟩
      (c, ·) <$> plant C U r.sid (E k) { g with count := g.count + 1, number := update g.number r.sid (some k) }
    else pure (c, g)
  | .draw r, g => (g.number r.sid).elim (pure (False, g)) fun k => (·, g) <$> call (R := Offer.Reply) (.inr (k, .inr i))
  | .agree r j out, g => let (a, b) := if out then (i, j) else (j, i)
    if j ∈ C then g.read (.agree r.salt a b (r.roots j) (commonSum ((g.number r.sid).elim ⟨0, 0⟩ fun k => known U (E k)) {i, j}))
    else (fun y => (y.1, { g with agreed := y.2 })) <$> cell g.agreed (r.sid, a, b) (sample (Common.unif B32))
  | .open r, g => do
    let some k := g.number r.sid | pure (0, g)
    let g ← if g.parts r.sid = none then openings C U r k (E k) g else pure g
    let y := (g.parts r.sid).elim 0 (· i); let op : Opened₅ := (y.1, y.2, ← sample (Common.unif B32))
    pure (op, g.write (.commit r.sid i op) r.com)
  | .store .., g | .load _, g => pure ((), g)
  | .session kid y, g => (g.keyed kid).elim (pure (.installed none, g)) fun k =>
      (fun o => (o.elim (.installed none) (·.1), g)) <$> moveAt k (.inl (.step i run y))
variable (test) in
/-- How the simulator answers the moves of the adversary. -/
def plantedMove : (x : Move (scheme₅ π D test)) → Log (scheme₅ π D test) × (Party Γ.ρ → (ℕ → Option (Run π Γ.ρ)) × Folder) × Lab Γ π R →
    OnOffer D R (x.Reply × Log (scheme₅ π D test) × (Party Γ.ρ → (ℕ → Option (Run π Γ.ρ)) × Folder) × Lab Γ π R)
  | .oracle (.inl y), g => (·, g) <$> call (R := Offer.Reply) (.inl y)
  | .oracle (.inr y), g => (fun r => (r.1, g.1, g.2.1, r.2)) <$> g.2.2.read y
  | .corrupt _, g => pure (none, g)
  | .ideal c x, g => if ∀ i ∈ c, i ∈ C then (fun r => (some r.1, g.1, g.2.1, r.2)) <$> g.2.2.ask C c x else pure (none, g)
  | .step i run x, (w, st, g) =>
    if i ∉ C ∧ (modelOn D test True True _ _ _ R₀ n.Qa n.Qs Qr).allows w i run x ∧ (x.isLeft → ∀ t, ¬ w.Started i run t) then do
      let ((y, r, f), g) ← (control₅ i True True x ((st i).1 run) (st i).2).serve (pretend₅ C U z E i run) g
      let notes := match y with | .loaded k => [.key k] | _ => []
      pure (some (y, notes), w.add (.step i run x y notes), update st i (update (st i).1 run r, f), g)
    else pure (none, w, st, g)
variable (R R₀) in
/-- The adversary of the game with `R` deals. -/
def planting (A : Adversary (scheme₅ π D test) (Claimed π Γ)) : Chooser D R := fun E => do
  let z ← closed (stock Γ π R₀)
  let ((x, _, M, σ), g) ← (A ((), fun i => if i ∈ C then some (((z.id i).2, (z.kem i).2), fun _ => (none, {}), {}, fun _ => none) else none)).serve
    (plantedMove C test U n Qr z E) (⟨(), C.toList.map .corrupt⟩, fun _ => (fun _ => none, {}), { register := { keys := z.public } })
  let k := (g.2.2.table (.id x)).bind g.2.2.keyed
  pure (k, ⟨holding (k.elim 0 fun k => ((E k).1, x.t)), M, σ⟩)

/-! ## The claims -/
/-- The terms of `ε′_gen` for hashes: guessed keys, seeds and strings, a seed of a matrix that was asked before, then collisions, late preimages and guessed coins, roots, salts and names, and a record that is hashed before its `t` is drawn.
`Q` bounds all calls of the oracles of key generation. -/
def generationLoss (R N : ℕ) : ℝ := let Q : ℝ := n.q + 2 ^ (N + 3) * (n.qM + 1); 10 * Q / 2 ^ 256 + R * Q / 2 ^ 256 + 16 * Q ^ 2 / 2 ^ 512
/-- **The game is a client of the real service.** -/
def Served : Prop := ∀ (Γ : Setting) π (D : Draws Γ.Δ Γ.R) test C n Qr R R₀ (A : Adversary (scheme₅ π D test) _),
  generated C n Qr R R₀ A = served C False (client R₀ C n Qr R A)
/-- **For each client, real signatures and encapsulations act as ideal ones.** -/
def Provides : Prop := ∀ (Γ : Setting) (π : Primitives) [Inhabited π.sig.Sig] R₀ C (B : Client Γ π R₀), served C False B ≤ served C True B + primitiveTerms C B
/-- **Lemma G′ (a) to (d).** Over the ideal service, key generation gives no more than `R` deals that the coalition may shift. -/
def Plants : Prop := ∀ (Γ : Setting) π (D : Draws Γ.Δ Γ.R) test (C : Finset (Party Γ.ρ)) (U : PieceSet Γ.ρ) (n : Numbers) Qr R R₀ (A : Adversary (scheme₅ π D test) _),
  Γ.ρ ∈ rows → Γ.ρ.T < Γ.ρ.N → Unweighted Γ.Δ → C ⊆ U.1 → Counted₅ n A →
  served C True (client R₀ C n Qr R A) ≤ offered test C U n Qr (planting R₀ C U n Qr R A) + generationLoss n R Γ.ρ.N ∧
  (planting R₀ C U n Qr R A).Calls n.q (2 * n.qM)
/-- **The solvers for the primitives** ask for at most `R₀` signatures and `(N - 1) R₀` decapsulations. -/
def SolverCalls : Prop := ∀ (Γ : Setting) (π : Primitives) [Inhabited π.sig.Sig] (D : Draws Γ.Δ Γ.R) test C n Qr R R₀ (A : Adversary (scheme₅ π D test) _),
  let B := client R₀ C n Qr R A
  (∀ i vk, Law.Calls Sum.isRight (signForger C B i vk) R₀) ∧ ∀ y x, Law.Calls Sum.isRight (kemTester C B y x) ((Γ.ρ.N - 1) * R₀)
/-- **At `R = R₀` the clause on `R` never binds**, if some party is honest. -/
def AllNames : Prop := ∀ (Γ : Setting) π (D : Draws Γ.Δ Γ.R) test (C : Finset (Party Γ.ρ)) (n : Numbers) Qr R R₀ (A : Adversary (scheme₅ π D test) _), C ≠ univ →
  generated C n Qr R R₀ A ≤ generated C n Qr R₀ R₀ A

end Glaze.Game.Generated

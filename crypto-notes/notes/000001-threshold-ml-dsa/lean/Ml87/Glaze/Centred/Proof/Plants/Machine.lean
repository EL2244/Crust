import Ml87.Glaze.Centred.Proof.Plants.Caller
-- A copy of `Glaze.Centred.Proof.Plants.Machine` at the constants of ML-DSA-87.
/-! # The machine: the operations of the parties over the safe

Levels: 0 is the parties' code. At 1 a call out of order ends the run. At 2 commitments are uniform strings, and coins and fresh strings are drawn when they open. At 3 deals are written into the oracles.
At 4 the honest openings are drawn at the first opening. At 5 the name of the key and the pair keys are fixed then too. At 6 the game with `R` deals runs the keys, and at 7 a record that
was hashed before its `t` counts as lost. -/
noncomputable section
namespace Glaze.Game.Generated.Plants
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Named
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
variable {Γ : Setting} {π : Primitives} {D : Draws Γ.Δ Γ.R} {R R₀ : ℕ} {α : Type}

/-! ## The caller -/
inductive Inner (π : Primitives) (Γ : Setting)
  | hash (y : Hash₇ Γ) | ora (y : Ora₅ π Γ.ρ) | ask (c : Option (Party Γ.ρ)) (x : Ask₅ Γ π) | act (i : Party Γ.ρ) (run : ℕ) (x : Act π Γ)
  | certified (kid : Dig) (sigs : Party Γ.ρ → π.sig.Sig) | close (kid : Dig) (x : Record) (A : Mat) (M : Bytes) (σ : Sig)
abbrev Inner.Ans : Inner π Γ → Type | hash y => Hashes₇ Γ y | ora y => y.Ans | ask _ x => x.Ans | act _ _ x => x.Ans | certified .. | close .. => Prop
abbrev Caller (π : Primitives) (Γ : Setting) := Prog (Inner π Γ) Inner.Ans Prop
variable (test : ℕ → Pair → Prop) (C : Finset (Party Γ.ρ)) (U : PieceSet Γ.ρ) (n : Numbers) (Qr : ℕ)
variable (π D) in
abbrev Top := Log (scheme₅ π D test) × (Party Γ.ρ → (ℕ → Option (Run π Γ.ρ)) × Folder)
variable (R₀) in
def ruling : (x : Move (scheme₅ π D test)) → Top π D test → Prog (Inner π Γ) Inner.Ans (x.Reply × Top π D test)
  | .oracle (.inl y), g => (·, g) <$> call (R := Inner.Ans) (.hash y)
  | .oracle (.inr y), g => (·, g) <$> call (R := Inner.Ans) (.ora y)
  | .corrupt _, g => pure (none, g)
  | .ideal c x, g => if ∀ i ∈ c, i ∈ C then (some ·, g) <$> call (R := Inner.Ans) (.ask c x) else pure (none, g)
  | .step i run x, (w, st) =>
    if i ∉ C ∧ (modelOn D test True True _ _ _ R₀ n.Qa n.Qs Qr).allows w i run x ∧ (x.isLeft → ∀ t, ¬ w.Started i run t) then do
      let (y, r, f) ← (lead i x ((st i).1 run) (st i).2).via fun o => call (R := Inner.Ans) (.act i run o)
      let notes := match y with | .loaded k => [.key k] | _ => []
      pure (some (y, notes), w.add (.step i run x y notes), update st i (update (st i).1 run r, f))
    else pure (none, w, st)
variable (R R₀) in
def caller (A : Adversary (scheme₅ π D test) (Claimed π Γ)) (z : Stock Γ π R₀) : Caller π Γ := do
  let ((x, sigs, M, σ), g) ← (A ((), fun i => if i ∈ C then some (((z.id i).2, (z.kem i).2), fun _ => (none, {}), {}, fun _ => none) else none)).serve
    (ruling R₀ test C n Qr) (⟨(), C.toList.map .corrupt⟩, fun _ => (fun _ => none, {}))
  let kid ← call (R := Inner.Ans) (.ora (.id x)); let a ← call (R := Inner.Ans) (.ora (.matrix x.rho))
  if (← call (R := Inner.Ans) (.certified kid sigs)) ∧ #(numbered g.1) ≤ R ∧
      ∀ i run r, g.1.Started i run (.sign r) → (plainRequest r).share = holding ((x.rho, a), x.t) → r.msg ≠ M then
    call (R := Inner.Ans) (.close kid x a M σ) else pure False
/-- The points, digests and names that a call can add. -/
def cost : Inner π Γ → ℕ
  | .ora _ | .ask _ (.coins ..) | .act _ _ (.ora _) | .act _ _ .toss => 1
  | .act _ _ (.agree ..) => 2
  | .act _ _ (.deal ..) | .act _ _ (.take ..) | .act _ _ (.greet ..) | .act _ _ (.meet ..) | .act _ _ (.check ..) => 2 * Γ.ρ.N
  | .act _ _ (.commit _) | .act _ _ (.store ..) => 2 * Γ.ρ.N + 4
  | .act _ _ (.open _) => 4 * Γ.ρ.N ^ 2 + 6
  | .act _ _ (.coin _) | .act _ _ (.draw ..) => 2 ^ (Γ.ρ.N + 2) + 2
  | _ => 0

/-! ## The state -/
variable (π D R) in
/-- The register, the signed texts, the secrets of each run by party and first digest, the stored keys, what the simulator keeps, and notes on the order of calls. -/
structure Mach where
  (register : Register Γ π) (signed : List (Party Γ.ρ × Bytes) := [])
  (secrets : Party Γ.ρ × Dig → Secrets Γ.ρ := fun _ => {}) (stored : Party Γ.ρ → Stored D := fun _ _ => none)
  (opened : Dig → Party Γ.ρ → Option (Dig × Run π Γ.ρ) := fun _ _ => none) (count : ℕ := 0) (number : Dig → Option (Fin R) := fun _ => none)
  (parts : Dig → Option (Party Γ.ρ → Residue × Common.Vec 8 Fq) := fun _ => none) (agreed : Dig × Party Γ.ρ × Party Γ.ρ → Option B32 := fun _ => none)
  (keyed : Dig → Option (Fin R) := fun _ => none)
  /-- The first digests, whether one came twice, the run of a party on a name, and the runs that passed the test under same. -/
  (tossed : Set (Party Γ.ρ × Dig) := ∅) (twice : Prop := False) (owner : Dig × Party Γ.ρ → Option Dig := fun _ => none) (met : Set (Party Γ.ρ × Dig) := ∅)
  /-- The coins that were fixed when a name got its number, salt and matrix, and the parties that drew, passed and committed. -/
  (coins : Dig → Party Γ.ρ → Dig := 0) (seed : Dig → Option (Dig × Rho × Mat) := fun _ => none) (drawn passed : Set (Dig × Party Γ.ρ) := ∅)
  (made : Dig × Party Γ.ρ → Option Dig := fun _ => none)
  /-- The values under agree that went out, the tests of them that ran, and whether one passed on a value that had not gone out. -/
  (told : Set (Dig × Party Γ.ρ × Party Γ.ρ) := ∅) (checked : Set (Dig × Party Γ.ρ) := ∅) (forged : Prop := False)
  /-- The list at the first opening with the corrupt openings, and the parties that opened and stored. -/
  (echo : Dig → Option ((Party Γ.ρ → Dig) × (Party Γ.ρ → Opened₅)) := fun _ => none) (showed filed : Set (Dig × Party Γ.ρ) := ∅)
  /-- The record under a name of a key, the stores on the first list, the loads, and the steps under each key. -/
  (record : Dig → Option Record := fun _ => none) (kept loaded : Set (Party Γ.ρ × Dig) := ∅) (logs : Dig → List (Event (scheme₇ D)) := fun _ => [])
  /-- The records that were hashed, and the names of keys in use. -/
  (asked : Set Record := ∅) (named : Set Dig := ∅)
namespace Mach
variable (m : Mach π D R)
def log (kid : Dig) : Log (scheme₇ D) := ⟨0, m.logs kid⟩
/-- The run is that of `i` on its name, and holds the salt and matrix of this name. -/
def Mine (i : Party Γ.ρ) (r : Run π Γ.ρ) : Prop := m.owner (r.sid, i) = some r.cm ∧ m.seed r.sid = some (r.salt, r.a)
/-- The list of the run is that of the first opening, with the honest commitments in place. -/
def Genuine (r : Run π Γ.ρ) : Prop := (∃ e ∈ m.echo r.sid, e.1 = r.coms) ∧ ∀ l ∉ C, m.made (r.sid, l) = some (r.coms l)
/-- All openings on a name. -/
def ops (sid : Dig) (l : Party Γ.ρ) : Opened₅ :=
  if l ∈ C then (m.echo sid).elim 0 (·.2 l) else (m.parts sid).elim 0 fun p => ((p l).1, (p l).2, 0)
/-- What each call asks of the notes. -/
def Fits : Inner π Γ → Prop
  | .hash _ | .ora _ | .certified .. => True
  | .ask c _ => ∀ i ∈ c, i ∈ C
  | .close kid x A M _ => m.record kid = some x ∧ m.seed x.sid = some (x.salt, x.rho, A) ∧ (∀ l ∉ C, (l, kid) ∈ m.kept ∧ (x.sid, l) ∈ m.passed) ∧
      ∀ i run r, (m.log kid).Started i run (.sign r) → r.share = holding ((x.rho, A), x.t) → r.msg ≠ M
  | .act i run x => i ∉ C ∧ match x with
    | .ora _ | .describe | .toss | .take .. | .sign _ | .verify .. => True
    | .deal cm .. => (i, cm) ∈ m.tossed
    | .greet cm sid => m.owner (sid, i) = none ∧ (i, cm) ∈ m.tossed ∧ ∀ sid', m.owner (sid', i) ≠ some cm
    | .coin r => m.owner (r.sid, i) = some r.cm ∧ m.opened r.sid i = none ∧ r.cms i = r.cm ∧ ∀ l, ∀ y ∈ m.opened r.sid l, y.2.cms = r.cms
    | .meet r _ => m.owner (r.sid, i) = some r.cm
    | .draw r coins => m.owner (r.sid, i) = some r.cm ∧ (i, r.cm) ∈ m.met ∧ m.number r.sid ≠ none ∧ coins = m.coins r.sid ∧ (r.sid, i) ∉ m.drawn ∧
        ∀ s ∈ m.seed r.sid, s = (r.salt, r.a)
    | .commit r => m.Mine i r ∧ (r.sid, i) ∈ m.passed ∧ m.made (r.sid, i) = none
    | .agree r j => m.Mine i r ∧ m.made (r.sid, i) ≠ none ∧ j ≠ i ∧ (r.sid, i, j) ∉ m.told
    | .check r _ => m.Mine i r ∧ m.made (r.sid, i) ≠ none ∧ (r.sid, i) ∉ m.checked
    | .open r => m.Mine i r ∧ m.made (r.sid, i) = some r.com ∧ r.coms i = r.com ∧ (r.sid, i) ∉ m.showed ∧ ∀ l ∉ C, m.made (r.sid, l) ≠ none
    | .store r lst kid u t => m.Mine i r ∧ (r.sid, i) ∈ m.showed ∧ (r.sid, i) ∉ m.filed ∧ (∀ x ∈ m.record kid, x = ⟨r.sid, lst, r.salt, r.a.1, u, t⟩) ∧
        (m.Genuine C r → outcome r.a.2 (m.ops C r.sid) = some (u, t))
    | .load kid => (i, kid) ∉ m.loaded ∧ ∀ l ∉ C, (l, kid) ∈ m.kept
    | .session kid y => (i, kid) ∈ m.loaded ∧ (model₇ D n.Qa n.Qs Qr).allows (m.log kid) i run y ∧
        (y.isLeft → (∀ t, ¬ (m.log kid).Started i run t) ∧ y matches .inl (.sign _))
/-- The call comes in order. -/
def Allows (y : Inner π Γ) : Prop := ¬ m.twice ∧ m.Fits C n Qr y
/-- All honest parties opened their coins on the name and list. -/
def Full (sid : Dig) (cms : Party Γ.ρ → Dig) : Prop := ∀ l ∉ C, ∃ y ∈ m.opened sid l, y.2.cms = cms
/-- What a public read adds to the notes. -/
def note : Ora₅ π Γ.ρ → Mach π D R
  | .id x => { m with asked := insert x m.asked }
  | .pair kid .. => { m with named := insert kid m.named }
  | _ => m
/-- What the machine notes after the call. -/
def after : (y : Inner π Γ) → y.Ans → Mach π D R
  | .ora y, _ | .act _ _ (.ora y), _ => m.note y
  | .ask _ (.coins kid _), _ => { m with named := insert kid m.named }
  | .act i _ .toss, cm => { m with tossed := insert (i, cm) m.tossed, twice := m.twice ∨ (i, cm) ∈ m.tossed }
  | .act i _ (.greet cm sid), _ => { m with owner := update m.owner (sid, i) (some cm) }
  | .act i _ (.meet r _), ok => if ok then { m with met := insert (i, r.cm) m.met } else m
  | .act i _ (.draw r _), ok => { m with
      seed := update m.seed r.sid (some (r.salt, r.a)), drawn := insert (r.sid, i) m.drawn, passed := {y | y ∈ m.passed ∨ ok ∧ y = (r.sid, i)} }
  | .act i _ (.commit r), com => { m with made := update m.made (r.sid, i) (some com) }
  | .act i _ (.agree r j), _ => { m with told := insert (r.sid, i, j) m.told }
  | .act i _ (.check r _), ok => { m with
      checked := insert (r.sid, i) m.checked, forged := m.forged ∨ ok ∧ ∃ l ∉ C, l ≠ i ∧ (r.sid, l, i) ∉ m.told }
  | .act i _ (.open r), _ => { m with showed := insert (r.sid, i) m.showed }
  | .act i _ (.store r lst kid u t), _ => let x : Record := ⟨r.sid, lst, r.salt, r.a.1, u, t⟩
    { m with
      filed := insert (r.sid, i) m.filed, record := update m.record kid (some x), kept := {y | y ∈ m.kept ∨ m.Genuine C r ∧ y = (i, kid)}
      asked := insert x m.asked, named := insert kid m.named }
  | .act i _ (.load kid), _ => { m with loaded := insert (i, kid) m.loaded }
  | .act i run (.session kid y), o => { m with logs := update m.logs kid (.step i run y o [] :: m.logs kid) }
  | _, _ => m
end Mach

/-! ## Calls below the machine -/
variable (D R) in
/-- The calls of the game with `R` deals, and its verdict. -/
abbrev Ext := Offer D R ⊕ Fin R × Forgery (types Γ)
abbrev Ext.Ans : Ext D R → Type := Two Offer.Reply fun _ => Prop
variable (π D R) in
abbrev Code := Prog (Sub π Γ (Ext D R)) (Sub.Ans Ext.Ans)
def safe (y : Chan π Γ) : Code π D R y.Ans := call (R := Sub.Ans Ext.Ans) (.safe y)
def pub (y : Ora₅ π Γ.ρ) : Code π D R y.Ans := safe (.pub y)
def offer (x : Offer D R) : Code π D R x.Reply := call (R := Sub.Ans Ext.Ans) (.ext (.inl x))
def stop (v : Bool) : Code π D R α := Empty.elim <$> call (R := Sub.Ans Ext.Ans) (.stop v)
/-- The run ends with the verdict `v` if `P` holds. -/
def stopIf (P : Prop) (v : Bool) : Code π D R Unit := if P then stop v else pure ()
def write (y : Ora₅ π Γ.ρ) (v : y.Ans) : Code π D R Unit := safe (.put 1 (update (fun _ => none) y (some v)))
/-- A read at the root of a group, by the run `cm` of `i`. -/
def fetch (i : Party Γ.ρ) (cm : Dig) (y : Use Γ.ρ) : Code π D R y.Ans :=
  if Disjoint y.group C then safe (.use i cm y) else do y.read pub (← safe (.root i cm y.group))
def move (k : Fin R) (x : Late (signing D).scheme) : Code π D R (Late.Reply _ x) := offer (.inr (k, .inl x))
/-- A deal with the noise of each party. -/
abbrev Full (Γ : Setting) := Drawn Γ.ρ × (Party Γ.ρ → Pair)
def fullDraw : PMF (Full Γ) := do
  let x ← drawing (deal Γ.ρ); let ψ ← indep fun _ => ownNoise Γ.ρ; let d := x.2.1
  pure ((x.1, ⟨d.piece, update d.estimate ∅ (if Γ.ρ.α₀ = none then 0 else ∑ U, d.piece U + ∑ l ∈ Cᶜ, ψ l)⟩, x.2.2), ψ)

/-! ## The answers -/
variable (j : ℕ) (z : Stock Γ π R₀) (X : Fin R → Full Γ)
/-- What the deal `k` shows at the start. -/
def shows (k : Fin R) : Early Γ.ρ := early U.1 C (X k).1
/-- The entries that the deal writes. -/
def planted (sid : Dig) (coins : Party Γ.ρ → Dig) (salt : Dig) (e : Early Γ.ρ) (root : Finset (Party Γ.ρ) → Option Dig) : Tab (Ora₅.Ans (π := π) (ρ := Γ.ρ)) :=
  let d := known U e
  fun
  | .toss sid' c => if sid' = sid ∧ c = coins then some (e.1.1, salt) else none
  | .matrix rho => if rho = e.1.1 then some e.1.2 else none
  | .piece salt' V x => if salt' = salt ∧ root V.1ᶜ = some x then some (d.piece V) else none
  | .noise salt' G x => if salt' = salt ∧ root G = some x ∧ Γ.ρ.noise G ≠ none then some (d.estimate G - ∑ V with Disjoint V.1 G, d.piece V) else none
  | _ => none
/-- The name gets its number. -/
def numbering (sid : Dig) (cms : Party Γ.ρ → Dig) (m : Mach π D R) : Code π D R (Mach π D R) :=
  if h : m.Full C sid cms ∧ m.number sid = none ∧ m.count < R then do
    let k : Fin R := ⟨m.count, h.2.2⟩; let T ← safe .peek
    let run (G : Finset (Party Γ.ρ)) := (anyOf (· ∈ G \ C)).bind fun l => (m.opened sid l).map fun y => (l, y.2)
    let coins (l) : Dig := (m.opened sid l).elim ((anyOf fun c => ∃ y ∈ run univ, T (.coin l c) = some (y.2.cms l)).getD 0) (·.1)
    let m := { m with count := m.count + 1, number := update m.number sid (some k), coins := update m.coins sid coins }
    if 3 ≤ j then
      let salt ← sample (Common.unif Dig)
      let root ← across fun G : Finset (Party Γ.ρ) => if Disjoint G C ∨ Γ.ρ.m < #G then pure none else
        (run G).elim (pure none) fun y => some <$> safe (.root y.1 y.2.cm G)
      (fun _ => m) <$> safe (.put (2 ^ (Γ.ρ.N + 1) + 2) (planted U sid coins salt (shows C U X k) root))
    else pure m
  else pure m
/-- The part of the key that `i` holds, with no `u₀`. -/
def keyOf (m : Mach π D R) (i : Party Γ.ρ) (r : Run π Γ.ρ) : Deal Γ.ρ :=
  if j ≤ 2 then (m.secrets (i, r.cm)).key else (m.number r.sid).elim ⟨0, 0⟩ fun k => let d := (X k).1.2.1.heldBy i; ⟨d.piece, update d.estimate ∅ 0⟩
/-- The value under agree from `i` to `l` if `out` holds, and else from `l` to `i`. -/
def agreeing (i : Party Γ.ρ) (r : Run π Γ.ρ) (out : Bool) (l : Party Γ.ρ) (m : Mach π D R) : Code π D R (B32 × Mach π D R) :=
  let a := if out then i else l; let b := if out then l else i
  if j ≤ 2 then (·, m) <$> fetch C i r.cm (.agree r.salt a b (commonSum (keyOf j X m i r) {i, l}))
  else if l ∈ C then (·, m) <$> fetch C i r.cm (.agree r.salt a b (commonSum ((m.number r.sid).elim ⟨0, 0⟩ fun k => known U (shows C U X k)) {i, l}))
  else (fun y => (y.1, { m with agreed := y.2 })) <$> cell m.agreed (r.sid, a, b) (sample (Common.unif B32))
/-- The pair keys of honest and corrupt parties. -/
def paired (kid : Dig) (e : Early Γ.ρ) (root : Party Γ.ρ × Party Γ.ρ → Dig) : Tab (Ora₅.Ans (π := π) (ρ := Γ.ρ))
  | .pair kid' G x => (anyOf fun p : Party Γ.ρ × Party Γ.ρ => kid' = kid ∧ p.1 ∉ C ∧ p.2 ∈ C ∧ G = {p.1, p.2} ∧ x = root p).bind fun p => (e.2.2 p.2).map (·.2 p.1)
  | _ => none
/-- The name of the key and the pair keys, once all openings on the name of `r` are fixed. -/
def naming (r : Run π Γ.ρ) (k : Fin R) (m : Mach π D R) : Code π D R (Mach π D R) := do
  let e := shows C U X k
  let some (u, t) := outcome e.1.2 (m.ops C r.sid) | pure m
  let x : Record := ⟨r.sid, ← pub (.list r.sid r.coms), r.salt, e.1.1, u, t⟩
  stopIf (j = 5 ∧ x ∈ m.asked) true
  let kid ← pub (.id x)
  stopIf (kid ∈ m.named) false
  let root ← across fun p : Party Γ.ρ × Party Γ.ρ => if p.1 ∉ C ∧ p.2 ∈ C then safe (.root p.1 ((m.owner (r.sid, p.1)).getD 0) {p.1, p.2}) else pure 0
  safe (.put (Γ.ρ.N ^ 2) (paired C kid e root))
  pure { m with keyed := update m.keyed kid (some k), asked := insert x m.asked, named := insert kid m.named }
/-- The first opening on a name fixes the list, the corrupt openings and the honest ones. -/
def fixing (r : Run π Γ.ρ) (m : Mach π D R) : Code π D R (Mach π D R) := do
  let T ← safe .peek
  let op (l) : Opened₅ := if l ∈ C then (anyOf fun x => T (.commit r.sid l x) = some (r.coms l)).getD 0 else 0
  let m := { m with echo := update m.echo r.sid (some (r.coms, op)) }; let cm (l) := (m.owner (r.sid, l)).getD 0
  let some k := if 4 ≤ j then m.number r.sid else none
    | pure { m with parts := update m.parts r.sid (some fun l => ((m.secrets (l, cm l)).op.1, (m.secrets (l, cm l)).op.2.1)) }
  let e := shows C U X k; let d := known U e; let A := e.1.2
  let mask ← across fun p : Party Γ.ρ × Party Γ.ρ => if p.1 ∉ C ∧ p.2 ∈ C ∧ Γ.ρ.α₀ ≠ none then fetch C p.1 (cm p.1) (.mask r.salt {p.1, p.2}) else pure 0
  let v := if Γ.ρ.α₀ = none then 0 else modPair (e.2.1 - ∑ V with ∃ l ∈ C, Deals l V, d.piece V) + ∑ i ∈ Cᶜ, signed C i fun l => mask (i, l)
  let seen (l) := ∑ V : PieceSet Γ.ρ with ¬ V.1ᶜ ⊆ C, lagrange V (point l) • image A (d.piece V)
  let hidden ← if j ≤ 5 then pure (image A ((X k).1.2.1.piece U)) else do
    let u := v + ∑ l ∈ C, (op l).1
    let δ := (atZero fun l => if l ∈ C then (op l).2.1 - seen l else 0).getD 0
    let w := centredPair u + ∑ V : PieceSet Γ.ρ with V.1ᶜ ⊆ C, d.piece V - (0, centred δ)
    let y ← move k (.inr (w - e.2.1)); let t := y.elim 0 (·.1.1.2)
    stopIf (∃ x ∈ m.asked, x.t = t) (j = 6)
    pure (t + image A (w - ∑ V, d.piece V))
  let parts ← sample (given (Common.unif (Party Γ.ρ → Residue)) fun p => (Γ.ρ.α₀ = none → p = 0) ∧ ∑ l ∈ Cᶜ, p l = v)
  let m := { m with parts := update m.parts r.sid (some fun l => (parts l, seen l + lagrange U (point l) • hidden)) }
  if 5 ≤ j then naming C U j X r k m else pure m
/-- Calls of the register. -/
def asking (c : Option (Party Γ.ρ)) (x : Ask₅ Γ π) (m : Mach π D R) : Code π D R (x.Ans × Mach π D R) :=
  let own (x : Ask₅ Γ π) : Code π D R (x.Ans × Mach π D R) := (fun r => (r.1, { m with register := r.2 })) <$> register (· ∈ C) c x m.register
  match x with
  | .coins kid y => (if 6 ≤ j then m.keyed kid else none).elim (own (.coins kid y)) fun k => do
      (← move k (.inl (.ideal c y))).elim (own (.coins kid y)) fun a => pure (a, m)
  | x => own x
/-- The answer to an operation of the honest party `i`. -/
def acting (i : Party Γ.ρ) (run : ℕ) : (x : Act π Γ) → Mach π D R → Code π D R (x.Ans × Mach π D R)
  | .ora y, m => (·, m) <$> pub y
  | .describe, m => asking C j (some i) .describe m
  | .toss, m => if 2 ≤ j then (·, m) <$> sample (Common.unif Dig) else do
      let c ← sample (Common.unif Dig); (fun cm => (cm, { m with secrets := update m.secrets (i, cm) { coin := c } })) <$> pub (.coin i c)
  | .deal cm count keys, m => do stopIf (j = 0 ∧ m.twice) true; (·, m) <$> safe (.deal i cm count keys)
  | .take cm cms parcels, m => (·, m) <$> safe (.take i cm cms parcels)
  | .greet cm sid, m => do stopIf (j = 0 ∧ m.owner (sid, i) ≠ none) true; (·, m) <$> safe (.greet i cm sid)
  | .coin r, m => do
    let c ← if 2 ≤ j then do let c ← sample (Common.unif Dig); write (.coin i c) r.cm; pure c else pure (m.secrets (i, r.cm)).coin
    let m := { m with opened := update m.opened r.sid (update (m.opened r.sid) i (some (c, r))) }
    stopIf (m.Full C r.sid r.cms ∧ R ≤ m.count) false
    (c, ·) <$> numbering C U j X r.sid r.cms m
  | .meet r same, m => (·, m) <$> safe (.meet i r.cm same)
  | .draw r coins, m => do
    if 1 ≤ j then
      let y ← pub (.toss r.sid coins); let A ← pub (.matrix y.1)
      stopIf ((y.2, y.1, A) ≠ (r.salt, r.a) ∨ 3 ≤ j ∧ ∀ k ∈ m.number r.sid, r.a ≠ (shows C U X k).1) false
    if j ≤ 2 then
      let p ← across fun V : PieceSet Γ.ρ => if i ∈ V.1 then pure 0 else fetch C i r.cm (.piece r.salt V)
      let e ← across fun G => if i ∉ G ∨ Γ.ρ.noise G = none then pure 0 else (∑ V with Disjoint V.1 G, p V + ·) <$> fetch C i r.cm (.noise r.salt G)
      pure (Clear Γ.Δ test ⟨p, e⟩ i, { m with secrets := update m.secrets (i, r.cm) { m.secrets (i, r.cm) with key := ⟨p, e⟩ } })
    else (m.number r.sid).elim (pure (False, m)) fun k =>
      if j ≤ 5 then pure (Clear Γ.Δ test (X k).1.2.1 i, m) else (·, m) <$> offer (.inr (k, .inr i))
  | .commit r, m => if 4 ≤ j then (·, m) <$> sample (Common.unif Dig) else do
      let ψ ← if j ≤ 2 then sample (ownNoise Γ.ρ) else pure ((m.number r.sid).elim 0 fun k => (X k).2 i)
      let mask ← forMembers (univ.erase i) 0 fun l => if Γ.ρ.α₀ = none then pure 0 else fetch C i r.cm (.mask r.salt {i, l})
      let d := keyOf j X m i r
      let v := if Γ.ρ.α₀ = none then 0 else modPair (ψ + ∑ V with Deals i V, d.piece V) + signed univ i mask
      let op : Opened₅ := (v, ∑ V, lagrange V (point i) • image r.a.2 (d.piece V), ← if j ≤ 1 then sample (Common.unif B32) else pure 0)
      (·, { m with secrets := update m.secrets (i, r.cm) { m.secrets (i, r.cm) with op } }) <$>
        if j ≤ 1 then pub (.commit r.sid i op) else sample (Common.unif Dig)
  | .agree r l, m => agreeing C U j X i r true l m
  | .check r agree, m => (fun y => (∀ l ≠ i, y.1 l = agree l, y.2)) <$>
      (forMembers (M := Prog (Party Γ.ρ) fun _ => B32) (univ.erase i) 0 call).serve (agreeing C U j X i r false) m
  | .open r, m => do
    let m ← if m.echo r.sid = none then fixing C U j X r m else pure m
    if j ≤ 1 then pure ((m.secrets (i, r.cm)).op, m) else
      let y := (m.parts r.sid).elim 0 (· i); let op : Opened₅ := (y.1, y.2, ← sample (Common.unif B32))
      (fun _ => (op, m)) <$> write (.commit r.sid i op) r.com
  | .store r lst kid u t, m => do
    if 1 ≤ j then
      let lst' ← pub (.list r.sid r.coms); let kid' ← pub (.id ⟨r.sid, lst, r.salt, r.a.1, u, t⟩)
      stopIf ((lst', kid') ≠ (lst, kid)) false
    let keep (pair) := { m with stored := update m.stored i (update (m.stored i) kid (some ((signing D).load
      ((((r.a, t), {}, { key := shift (keyOf j X m i r) (centredPair u), pair }), fun _ => none), 0, fun _ => none)))) }
    if j ≤ 4 then (fun pair => ((), keep pair)) <$> each _ fun l => fetch C i r.cm (.pair kid {i, l})
    else pure ((), if j = 5 ∧ m.Genuine C r then keep fun l => (m.number r.sid).elim 0 fun k => (X k).1.2.2 (min i l) (max i l) else m)
  | .sign t, m => (·, { m with signed := (i, t) :: m.signed }) <$> closed (π.sig.sign (z.id i).2 t)
  | .verify l vk t s, m => pure (if l ∈ C then π.checks vk t s else π.checks (z.id l).1 t s ∧ (l, t) ∈ m.signed, m)
  | .load _, m => pure ((), m)
  | .session kid y, m => if j ≤ 5 then (m.stored i kid).elim (pure (.installed none, m)) fun s =>
        (fun r => (r.1.1.1, { r.2 with stored := update m.stored i (update (m.stored i) kid (some r.1.2)) })) <$> ((scheme₇ D).step i run y () s).serve (fun
          | .inl h, m => (·, m) <$> offer (.inl h) | .inr x, m => asking C j (some i) (.coins kid x) m) m
      else (m.keyed kid).elim (pure (.installed none, m)) fun k => (fun o => (o.elim (.installed none) (·.1), m)) <$> move k (.inl (.step i run y))
def answer : (y : Inner π Γ) → Mach π D R → Code π D R (y.Ans × Mach π D R)
  | .hash y, m => (·, m) <$> offer (.inl y)
  | .ora y, m => (·, m) <$> pub y
  | .ask c x, m => asking C j c x m
  | .act i run x, m => acting test C U j z X i run x m
  | .certified kid sigs, m => pure (∀ l, if l ∈ C then π.checks (m.register.keys l).1 (text kid l) (sigs l)
      else π.checks (z.id l).1 (text kid l) (sigs l) ∧ (l, text kid l) ∈ m.signed, m)
  | .close kid x A M σ, m => (·, m) <$> if j ≤ 5 then accepts (fun b => offer (.inl (.inl (.inl b)))) 75 (Public.pk ((x.rho, A), x.t)) M σ
      else (m.keyed kid).elim (pure False) fun k => call (R := Sub.Ans Ext.Ans) (.ext (.inr (k, ⟨holding ((shows C U X k).1, x.t), M, σ⟩)))
def machine (y : Inner π Γ) (m : Mach π D R) : Code π D R (y.Ans × Mach π D R) :=
  if 1 ≤ j ∧ ¬ m.Allows C n Qr y then stop false else (fun r => (r.1, r.2.after C y r.1)) <$> answer test C U j z X y m

end Glaze.Game.Generated.Plants

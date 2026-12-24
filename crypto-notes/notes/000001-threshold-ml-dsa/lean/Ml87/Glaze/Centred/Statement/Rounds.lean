import Ml87.Glaze.Centred.Statement.Offered
import Ml87.Glaze.Gyre.Links.Statement.Provider
-- A copy of `Glaze.Centred.Statement.Rounds` at the constants of ML-DSA-87.
/-! # The centred row: key generation in five rounds

Sections 3 and 4 of specs/glaze-keygen.md, at `T < N`, on messages. Each party has an identity key and a KEM key, as of ML-DSA-87 and ML-KEM-1024. The adversary is the network and the
coordinator. It starts runs, delivers any reply, has any party load any name of a key, and starts sessions under all loaded keys. Under a key a party runs `scheme₇`, and all keys share
the oracles. A corrupt party may replace its two keys until an honest party first reads the description.

**Ideal here.** The coins of pools, apart for each name of a key. All parties read one description from a register: the keys, and the class, list and sets of the setting `Γ`. So no
input and no hash names it, and class, list and sets are fixed before the honest keys are drawn, where the adversary of proofs/glaze-keygen.md names list and
sets with these keys in view. The argument is at 192 bits. Identity and KEM keys serve this protocol alone. The two primitives call no oracle and draw from a
true source, and the input checks of FIPS 203 are not modelled. A run
draws its coin, seeds, noise `ψ` and fresh string directly, and `Statement/Seeds` reads them from one secret. Hashes are random oracles on typed inputs. Those for pieces and noises
answer with exact Gaussian draws, so no draw fails, and masks are exactly uniform.
**Left out**, since they pass on an unchanged store and a sound build: the second draw and the second forming in (G5), the digests under drawn, guard and store, (G9) and (G11). So is the host's record of public
keys in step 13. A party keeps its pieces and estimates and forms rests at each pool. It also reads a pair key with itself, which no step uses. It loads a name once and holds one state under it, where the
specification lets any process run Load at any time. One call of `pad` answers for all places of a box.
**A difference from proofs/glaze-keygen.md.** Identity signatures do not call the verifier's hash. At this set an identity key and the group key are both keys
of ML-DSA-87, and the proof there, with that of Corollary 3 in proofs/glaze.md, lets identity
signatures call the verifier's hash at the same lengths, as queries that Game 7 tests and the solver forwards. Here the scheme calls no oracle, while the verifier calls a random oracle on bytes.
So this step of the proof is in no claim, and no count of hash calls holds these calls.

As in `Game/Statement/Protocol`, `control₅` holds the checks and what a simulator may know, and `operate₅` the secrets. -/
noncomputable section
namespace Glaze.Game.Generated
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Named
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
variable {ρ : Row} {Γ : Setting} {α : Type}

/-! ## Values -/
/-- A pair modulo `q`. -/
abbrev Residue := Common.Vec 7 Fq × Common.Vec 8 Fq
def modPair (x : Pair) : Residue := (modq x.1, modq x.2)
def centredPair (x : Residue) : Pair := (centred x.1, centred x.2)
/-- An opening: the part `v` of `u₀`, which is zero if the class is not recentred, the image `y`, and a fresh string. -/
abbrev Opened₅ := Residue × Common.Vec 8 Fq × B32
/-- The members in rising order. -/
def members (H : Finset (Party ρ)) : List (Party ρ) := H.sort (· ≤ ·)
/-- The holders of the piece of `U` are the parties outside `U`. For the holder set at index `x` in lexicographic order, the member of rank `x mod m` deals its seed. -/
def Deals (i : Party ρ) (U : PieceSet ρ) : Prop := (members U.1ᶜ)[#{V : PieceSet ρ | members V.1ᶜ < members U.1ᶜ} % ρ.m]? = some i
/-- The seeds of the holder sets that contain `G`. -/
def among (s : SeedList ρ) (G : Finset (Party ρ)) : SeedList ρ := fun U => if Disjoint U.1 G then s U else none
/-- The point of a party, and `L_H` at a point, for the holders `H` of the piece of `U`. -/
def point (l : Party ρ) : Fq := (l.val + 1 : ℕ)
def lagrange (U : PieceSet ρ) (x : Fq) : Fq := ∏ u ∈ U.1, (point u - x) / point u
/-- The value at 0 of the polynomial of degree under `T` through the points `(x_l, y_l)`, if there is one. -/
def atZero (y : Party ρ → Common.Vec 8 Fq) : Option (Common.Vec 8 Fq) :=
  (anyOf fun F : Fin (8 * 256) → Polynomial Fq => ∀ i, (F i).degree < ρ.T ∧ ∀ l, (F i).eval (point l) = y l i).map fun F i => (F i).eval 0
/-- `Sum(i, j)` for `G = {i, j}`: the pieces and noises of all sets that hold `G`, modulo `2³²`. -/
def commonSum (d : Deal ρ) (G : Finset (Party ρ)) : Common.Vec 7 (ZMod (2 ^ 32)) × Common.Vec 8 (ZMod (2 ^ 32)) :=
  let x := ∑ U with Disjoint U.1 G, d.piece U + ∑ H with G ⊆ H ∧ ρ.noise H ≠ none, (d.estimate H - ∑ U with Disjoint U.1 H, d.piece U)
  (fun i => x.1 i, fun i => x.2 i)
/-- The record of a key. -/
structure Record where (sid lst salt : Dig) (rho : Rho) (u : Residue) (t : Common.Vec 8 Fq)
/-- (G7) beside the commitments, and step 11: `u₀` and `t` from the openings. -/
def outcome (A : Mat) (ops : Party ρ → Opened₅) : Option (Residue × Common.Vec 8 Fq) := do
  let F ← atZero fun l => (ops l).2.1; let u := ∑ l, (ops l).1
  if (ρ.α₀ = none → ∀ l, (ops l).1 = 0) ∧ (∀ i, |centred u.1 i| < 2 ^ 18) ∧ ∀ i, |centred u.2 i| < 2 ^ 18 then some (u, F - image A (centredPair u)) else none
/-- The text that party `l` signs. -/
def text (kid : Dig) (l : Party ρ) : Bytes := List.ofFn kid ++ [Fin.ofNat 256 l.val]
/-- One value for each index of a finite type. -/
def across {M : Type → Type 1} [Monad M] {ι β : Type} [Fintype ι] (f : ι → M β) : M (ι → β) :=
  (· ∘ Fintype.equivFin ι) <$> each _ fun k => f ((Fintype.equivFin ι).symm k)

/-! ## Messages, oracles and resources -/
abbrev Shared32 := Gyre.Links.Key
/-- Seeds by their places. The box from `i` to `j` has the places that `i` deals and `j` holds, and zero stands for the others. -/
abbrev Box (ρ : Row) := PieceSet ρ → B32
def Box.only (i j : Party ρ) (b : Box ρ) : Box ρ := fun U => if Deals i U ∧ j ∉ U.1 then b U else 0
variable (π : Primitives)
abbrev Capsule := π.kem.CT × Shared32
structure Parcel (ρ : Row) where (ct : π.kem.CT) (box : Box ρ) (tag : B32)
/-- The labels of the specification. `matrix` is ExpandA. -/
inductive Ora₅ (ρ : Row)
  | coin (i : Party ρ) (c : Dig) | pad (i j : Party ρ) (cm : Dig) (e : Capsule π) | tag (i j : Party ρ) (cm : Dig) (e : Capsule π) (box : Box ρ)
  | view (cms : Party ρ → Dig) | root (sid : Dig) (G : Finset (Party ρ)) (s : SeedList ρ) | same (sid : Dig) (i j : Party ρ) (e : Capsule π) (root : Dig)
  | toss (sid : Dig) (coins : Party ρ → Dig) | matrix (rho : Rho) | piece (salt : Dig) (U : PieceSet ρ) (root : Dig)
  | noise (salt : Dig) (G : Finset (Party ρ)) (root : Dig) | mask (salt : Dig) (G : Finset (Party ρ)) (root : Dig) | commit (sid : Dig) (i : Party ρ) (op : Opened₅)
  | agree (salt : Dig) (i j : Party ρ) (root : Dig) (sum : Common.Vec 7 (ZMod (2 ^ 32)) × Common.Vec 8 (ZMod (2 ^ 32)))
  | list (sid : Dig) (coms : Party ρ → Dig) | id (record : Record) | pair (kid : Dig) (G : Finset (Party ρ)) (root : Dig)
variable {π}
abbrev Ora₅.Ans : Ora₅ π ρ → Type
  | coin .. | view _ | root .. | commit .. | list .. | id _ => Dig | pad .. => Box ρ | tag .. | same .. | agree .. | pair .. => B32
  | toss .. => Rho × Dig | matrix _ => Mat | piece .. | noise .. => Pair | mask .. => Residue
def Ora₅.law : (z : Ora₅ π ρ) → PMF z.Ans
  | piece .. => wide ρ ρ.piece | noise _ G _ => wide ρ (ρ.var G)
  | coin .. | view _ | root .. | commit .. | list .. | id _ | pad .. | tag .. | same .. | agree .. | pair .. | toss .. | matrix _ | mask .. => Common.unif _
variable (π) (Γ)
abbrev Hash₅ := Hash₇ Γ ⊕ Ora₅ π Γ.ρ
abbrev Hashes₅ : Hash₅ Γ π → Type := Two (Hashes₇ Γ) Ora₅.Ans
abbrev Listed := Party Γ.ρ → π.sig.PK × π.kem.EK
/-- The description, whether an honest party has read it, and the coins under each name of a key. -/
structure Register where (keys : Listed Γ π) (fixed : Prop := False) (coins : Dig → Ideal Γ := fun _ => {})
inductive Ask₅ | enrol (vk : π.sig.PK) (ek : π.kem.EK) | describe | coins (kid : Dig) (y : Ask₃ Γ)
/-- The uses of the primitives. `encaps k l` is for the party `l` in the run number `k` of the caller. -/
inductive Crypt | sign (m : Bytes) | verify (l : Party Γ.ρ) (vk : π.sig.PK) (m : Bytes) (s : π.sig.Sig)
  | encaps (k : ℕ) (l : Party Γ.ρ) (ek : π.kem.EK) | decaps (c : π.kem.CT)
variable {π Γ}
def laws₅ : (z : Hash₅ Γ π) → PMF (Hashes₅ Γ π z) | .inl z => laws₇ z | .inr z => z.law
abbrev Ask₅.Ans : Ask₅ Γ π → Type | enrol .. => Unit | describe => Listed Γ π | coins _ y => y.1.Ans
abbrev Crypt.Ans : Crypt Γ π → Type | sign _ => Option π.sig.Sig | verify .. => Prop | encaps .. => Capsule π | decaps _ => Shared32
def register {Q : Type} {R : Q → Type} (bad : Party Γ.ρ → Prop) (c : Option (Party Γ.ρ)) : (x : Ask₅ Γ π) → Register Γ π → Prog Q R (x.Ans × Register Γ π)
  | .enrol vk ek, z => pure ((), if z.fixed then z else c.elim z fun i => { z with keys := update z.keys i (vk, ek) })
  | .describe, z => pure (z.keys, { z with fixed := z.fixed ∨ ∃ i ∈ c, ¬ bad i })
  | .coins x y, z => (fun r => (r.1, { z with coins := update z.coins x r.2 })) <$> sample (ideal₂ bad c y.1 (z.coins x))

/-! ## The steps of a party -/
/-- A request to sign names the key. -/
abbrev types₅ (Γ : Setting) : Types := { types Γ with Pub := Unit, Aux := Dig }
def plainRequest (r : Threshold.Request (types₅ Γ)) : Threshold.Request (types Γ) :=
  ⟨⟨r.share.key, r.share.com.T, r.share.com.parties, r.share.com.label⟩, r.signers, r.msg, ()⟩
variable (π)
/-- The replies for rounds 2 to 5, Load, and the messages of sessions. -/
inductive In₅ (Γ : Setting)
  | two (cms : Party Γ.ρ → Dig) (parcels : Party Γ.ρ → Parcel π Γ.ρ) | three (coins : Party Γ.ρ → Dig) (same : Party Γ.ρ → B32)
  | four (coms : Party Γ.ρ → Dig) (agree : Party Γ.ρ → B32) | five (ops : Party Γ.ρ → Opened₅)
  | load (kid : Dig) (sigs : Party Γ.ρ → π.sig.Sig) | session (kid : Dig) (y : In₇ Γ)
inductive Said₅ (Γ : Setting)
  | quiet | one (cm : Dig) (parcels : Party Γ.ρ → Option (Parcel π Γ.ρ)) | two (coin : Dig) (same : Party Γ.ρ → B32) | three (com : Dig) (agree : Party Γ.ρ → B32)
  | four (op : Opened₅) | five (σ : Option π.sig.Sig) | loaded (key : PK) | inner (y : Said₇ Γ)
/-- What a run holds beside its secrets: the next round, and the values that it sent, took and derived. `sent j` is its encapsulation to `j`, and `roots j` is `Root({i, j})`. -/
structure Run (ρ : Row) where
  (round : ℕ) (cm : Dig) (sent : Party ρ → Option (Capsule π)) (seeds : SeedList ρ)
  (cms roots coms : Party ρ → Dig := 0) (sid salt com : Dig := 0) (a : Rho × Mat := 0)
/-- What a party holds over its runs: their count, the public keys of the records that it signed, and the names that it loaded. -/
structure Folder where (count : ℕ := 0) (stored : Dig → Option Public := fun _ => none) (loaded : Set Dig := ∅)
inductive Op₅ (Γ : Setting)
  | ora (z : Ora₅ π Γ.ρ) | crypt (x : Crypt Γ π) | describe | toss | coin (r : Run π Γ.ρ) | draw (r : Run π Γ.ρ) | commit (r : Run π Γ.ρ)
  | agree (r : Run π Γ.ρ) (j : Party Γ.ρ) (out : Bool) | «open» (r : Run π Γ.ρ) | store (r : Run π Γ.ρ) (kid : Dig) (k : Public) (u : Residue) | load (kid : Dig)
  | session (kid : Dig) (y : Command (types Γ) ⊕ In₇ Γ)
variable {π}
abbrev Op₅.Ans : Op₅ π Γ → Type
  | ora z => z.Ans | crypt x => x.Ans | describe => Listed Γ π | toss | coin _ | commit _ => Dig | draw _ => Prop | agree .. => B32 | «open» _ => Opened₅
  | store .. | load _ => Unit | session .. => Said₇ Γ
abbrev Code₅ (π : Primitives) (Γ : Setting) := Prog (Op₅ π Γ) Op₅.Ans
def op₅ (x : Op₅ π Γ) : Code₅ π Γ x.Ans := call x
def hashed (z : Ora₅ π Γ.ρ) : Code₅ π Γ z.Ans := op₅ (.ora z)
variable (i : Party Γ.ρ)
/-- One value for each other party. -/
def others {β : Type} (d : β) (f : Party Γ.ρ → Code₅ π Γ β) : Code₅ π Γ (Party Γ.ρ → β) := forMembers (univ.erase i) d f
/-- Round 1, as the run number `count`. -/
def first (keys : Listed Γ π) (count : ℕ) : Code₅ π Γ (Said₅ π Γ × Option (Run π Γ.ρ)) := do
  let cm ← op₅ .toss; let s ← sample (Common.unif (Box Γ.ρ))
  let e ← others i none fun j => do
    let e ← op₅ (.crypt (.encaps count j (keys j).2)); let box := Box.only i j (s + (← hashed (.pad i j cm e)))
    pure (some (e, (⟨e.1, box, ← hashed (.tag i j cm e box)⟩ : Parcel π Γ.ρ)))
  pure (.one cm fun j => (e j).map (·.2), some { round := 2, cm, sent j := (e j).map (·.1), seeds U := if Deals i U then some (s U) else none })
/-- Rounds 2 to 5. A failed test sends nothing and ends the run. The test of the own place in (G6) is on if `own` holds, and that of the openings in (G7) if `binds` holds. -/
def advance (own binds : Prop) (r : Run π Γ.ρ) (f : Folder) : In₅ π Γ → Code₅ π Γ (Said₅ π Γ × Option (Run π Γ.ρ) × Folder) :=
  let stop := pure (.quiet, none, f)
  fun
  | .two cms parcels => if r.round = 2 ∧ cms i = r.cm then do
      let got ← others i none fun j => do
        let p := parcels j; let e : Capsule π := (p.ct, ← op₅ (.crypt (.decaps p.ct))); let box := Box.only j i p.box
        if p.tag = (← hashed (.tag j i (cms j) e box)) then (fun pad => some (e, box - pad)) <$> hashed (.pad j i (cms j) e) else pure none
      if ∀ j ≠ i, got j ≠ none then
        let seeds : SeedList Γ.ρ := fun U => if i ∈ U.1 then none else r.seeds U <|> (anyOf (Deals · U)).bind fun j => (got j).map (·.2 U)
        let sid ← hashed (.view cms); let roots ← each _ fun j => hashed (.root sid {i, j} (among seeds {i, j}))
        let same ← others i 0 fun j => (got j).elim (pure 0) fun x => hashed (.same sid i j x.1 (roots j))
        let r := { r with round := 3, seeds, cms, sid, roots }
        pure (.two (← op₅ (.coin r)) same, some r, f)
      else stop
    else stop
  | .three coins same => if r.round = 3 then do
      let d ← each _ fun l => hashed (.coin l (coins l))
      let e ← others i none fun j => (r.sent j).elim (pure none) fun x => some <$> hashed (.same r.sid j i x (r.roots j))
      if (∀ l, d l = r.cms l) ∧ ∀ j ≠ i, e j = some (same j) then
        let (rho, salt) ← hashed (.toss r.sid coins); let r := { r with round := 4, salt, a := (rho, ← hashed (.matrix rho)) }
        if ← op₅ (.draw r) then
          let com ← op₅ (.commit r); let agree ← others i 0 fun j => op₅ (.agree r j true)
          pure (.three com agree, some { r with com }, f)
        else stop
      else stop
    else stop
  | .four coms agree => if r.round = 4 then do
      let e ← others i 0 fun j => op₅ (.agree r j false)
      if (own → coms i = r.com) ∧ ∀ j ≠ i, e j = agree j then let r := { r with round := 5, coms }; pure (.four (← op₅ (.open r)), some r, f) else stop
    else stop
  | .five ops => if r.round = 5 then do
      let d ← each _ fun l => hashed (.commit r.sid l (ops l))
      let some (u, t) := if binds → ∀ l, d l = r.coms l then outcome r.a.2 ops else none | stop
      let kid ← hashed (.id ⟨r.sid, ← hashed (.list r.sid r.coms), r.salt, r.a.1, u, t⟩)
      op₅ (.store r kid (r.a, t) u)
      pure (.five (← op₅ (.crypt (.sign (text kid i)))), none, { f with stored := update f.stored kid (some (r.a, t)) })
    else stop
  | _ => stop
/-- The checks of party `i`. It starts a run only if the listed keys differ from place to place (G0). It loads a name that it stored, once, if all signatures verify (G8). -/
def control₅ (own binds : Prop) (x : Command (types₅ Γ) ⊕ In₅ π Γ) (r : Option (Run π Γ.ρ)) (f : Folder) : Code₅ π Γ (Said₅ π Γ × Option (Run π Γ.ρ) × Folder) := do
  let keys ← op₅ .describe
  let inner (kid y) : Code₅ π Γ (Said₅ π Γ × Option (Run π Γ.ρ) × Folder) :=
    if kid ∈ f.loaded then (fun o => (.inner o, r, f)) <$> op₅ (.session kid y) else pure (.quiet, r, f)
  match x with
  | .inl (.keygen ..) => if Injective (keys · |>.1) ∧ Injective (keys · |>.2) then
      (fun y => (y.1, y.2, { f with count := f.count + 1 })) <$> first i keys f.count else pure (.quiet, none, f)
  | .inl (.sign y) => inner y.aux (.inl (.sign (plainRequest y)))
  | .inl _ => pure (.quiet, r, f)
  | .inr (.session kid y) => inner kid (.inr y)
  | .inr (.load kid sigs) => (f.stored kid).elim (pure (.quiet, r, f)) fun k => do
      let ok ← each _ fun l => op₅ (.crypt (.verify l (keys l).1 (text kid l) (sigs l)))
      if (∀ l, ok l) ∧ kid ∉ f.loaded then op₅ (.load kid); pure (.loaded k.pk, r, { f with loaded := insert kid f.loaded }) else pure (.quiet, r, f)
  | .inr y => r.elim (pure (.quiet, none, f)) (advance i own binds · f y)

variable (D : Draws Γ.Δ Γ.R)
/-- The secrets of a run, and the states of a party under the keys that it stored. -/
structure Secrets (ρ : Row) where (coin : Dig := 0) (key : Deal ρ := ⟨0, 0⟩) (op : Opened₅ := 0)
abbrev Stored := Dig → Option (scheme₇ D).State
abbrev Calls₅ (π : Primitives) (Γ : Setting) := Prog ((Hash₅ Γ π ⊕ Ask₅ Γ π) ⊕ Crypt Γ π) (Two (Two (Hashes₅ Γ π) Ask₅.Ans) Crypt.Ans)
def ora₅ (z : Hash₅ Γ π) : Calls₅ π Γ (Hashes₅ Γ π z) := call (R := Two (Two (Hashes₅ Γ π) Ask₅.Ans) Crypt.Ans) (.inl (.inl z))
def ask₅ (x : Ask₅ Γ π) : Calls₅ π Γ x.Ans := call (R := Two (Two (Hashes₅ Γ π) Ask₅.Ans) Crypt.Ans) (.inl (.inr x))
variable {D}
/-- How party `i` answers the operations of the run `run`, with the check `test` of a rest at a row. -/
def operate₅ (test : ℕ → Pair → Prop) (run : ℕ) : (x : Op₅ π Γ) → Secrets Γ.ρ × Stored D → Calls₅ π Γ (x.Ans × Secrets Γ.ρ × Stored D) :=
  let ora (z : Ora₅ π Γ.ρ) : Calls₅ π Γ z.Ans := ora₅ (.inr z)
  fun
  | .ora z, s => (·, s) <$> ora z
  | .crypt x, s => (·, s) <$> call (R := Two (Two (Hashes₅ Γ π) Ask₅.Ans) Crypt.Ans) (.inr x)
  | .describe, s => (·, s) <$> ask₅ .describe
  | .toss, s => do let c ← sample (Common.unif Dig); (·, { coin := c }, s.2) <$> ora (.coin i c)
  | .coin _, s => pure (s.1.coin, s)
  | .draw r, s => do
    let root (G) := ora (.root r.sid G (among r.seeds G))
    let p ← across fun U : PieceSet Γ.ρ => if i ∈ U.1 then pure 0 else do ora (.piece r.salt U (← root U.1ᶜ))
    let e ← across fun G => if i ∉ G ∨ Γ.ρ.noise G = none then pure 0 else do (∑ U with Disjoint U.1 G, p U + ·) <$> ora (.noise r.salt G (← root G))
    pure (Clear Γ.Δ test ⟨p, e⟩ i, { s.1 with key := ⟨p, e⟩ }, s.2)
  | .commit r, s => do
    let ψ ← sample (ownNoise Γ.ρ)
    let m ← forMembers (univ.erase i) 0 fun j => if Γ.ρ.α₀ = none then pure 0 else ora (.mask r.salt {i, j} (r.roots j))
    let v := if Γ.ρ.α₀ = none then 0 else modPair (ψ + ∑ U with Deals i U, s.1.key.piece U) + signed univ i m
    let op : Opened₅ := (v, ∑ U, lagrange U (point i) • image r.a.2 (s.1.key.piece U), ← sample (Common.unif B32))
    (·, { s.1 with op }, s.2) <$> ora (.commit r.sid i op)
  | .agree r j out, s => (·, s) <$> ora (.agree r.salt (if out then i else j) (if out then j else i) (r.roots j) (commonSum s.1.key {i, j}))
  | .open _, s => pure (s.1.op, s)
  | .store r kid k u, s => do
    let pair ← each _ fun j => ora (.pair kid {i, j} (r.roots j))
    pure ((), {}, update s.2 kid (some ((signing D).load (((k, {}, { key := shift s.1.key (centredPair u), pair }), fun _ => none), 0, fun _ => none))))
  | .load _, s => pure ((), s)
  | .session kid y, s => (s.2 kid).elim (pure (.installed none, s)) fun z => (fun r => (r.1.1, s.1, update s.2 kid (some r.2))) <$>
      ((scheme₇ D).step i run y () z).via fun | .inl y => ora₅ (.inl y) | .inr y => ask₅ (.coins kid y)

/-! ## The scheme and the game -/
section Scheme
variable (D) (test : ℕ → Pair → Prop) (own binds : Prop) {O : Type} {RO : O → Type} (ora : (z : Hash₅ Γ π) → Prog O RO (Hashes₅ Γ π z))
  (use : Party Γ.ρ → π.sig.SK × π.kem.DK → (x : Crypt Γ π) → Prog O RO x.Ans) (list : Party Γ.ρ → π.sig.PK × π.kem.EK → π.sig.PK × π.kem.EK)
/-- The scheme, where `ora` answers the oracles, `use` the primitives, and `list` gives the keys that are listed at first. -/
abbrev schemeOn : Scheme (types₅ Γ) O RO where
  In := In₅ π Γ
  Out := Said₅ π Γ
  State := (π.sig.SK × π.kem.DK) × (ℕ → Option (Run π Γ.ρ) × Secrets Γ.ρ) × Folder × Stored D
  Shared := Register Γ π
  Ask := Ask₅ Γ π
  Ans := Ask₅.Ans
  setup := do
    let id ← each _ fun _ => closed π.sig.keygen; let kem ← each _ fun _ => closed π.kem.keygen
    pure ((), fun i => (((id i).2, (kem i).2), fun _ => (none, {}), {}, fun _ => none), { keys i := list i ((id i).1, (kem i).1) })
  card _ i := i
  coins := pure ()
  step i run x _ s := (fun r => ((r.1.1, match r.1.1 with | .loaded k => [.key k] | _ => []), s.1, update s.2.1 run (r.1.2.1, r.2.1), r.1.2.2, r.2.2)) <$>
    ((control₅ i own binds x (s.2.1 run).1 s.2.2.1).serve (operate₅ i test run) ((s.2.1 run).2, s.2.2.2)).via fun
      | .inl (.inl z) => onOracles (ora z) | .inl (.inr y) => call (R := Two RO Ask₅.Ans) (.inr y) | .inr y => onOracles (use i s.1 y)
  ideal := register
  verify _ key M σ := accepts (fun b => ora (.inl (.inl (.inl b)))) 75 key M σ
variable {D test own binds ora use list}
/-- The steps of sessions under the name `kid`. -/
def under (kid : Dig) (w : Log (schemeOn D test own binds ora use list)) : Log (scheme₇ D) := ⟨0, w.events.filterMap fun
  | .step i run (.inr (.session x y)) (.inner o) _ => if x = kid then some (.step i run (.inr y) o []) else none | _ => none⟩
/-- The lists of round 1 on which all honest parties sent their coins. -/
def numbered (w : Log (schemeOn D test own binds ora use list)) : Finset (Party Γ.ρ → Dig) :=
  let opened := w.events.filterMap fun | .step i _ (.inr (.two cms _)) (.two ..) _ => some (i, cms) | _ => none
  {v ∈ (opened.map (·.2)).toFinset | ∀ i, ¬ w.Corrupt i → (i, v) ∈ opened}
variable (D test own binds ora use list) in
/-- Static corruption. An honest party starts at most `R₀` runs, and the caps of `model₇` hold under each name. -/
def modelOn (R₀ Qa Qs Qr : ℕ) : Model (schemeOn D test own binds ora use list) := { Model.static fun c => c.T - 1 with
  allows w i run
    | .inl (.keygen ..) => w.events.countP (fun | .step l _ (.inl (.keygen ..)) _ _ => l = i | _ => false) < R₀
    | .inr (.session x y) => (model₇ D Qa Qs Qr).allows (under x w) i run (.inr y)
    | _ => True }
/-- A record with its certificate, a message and a signature. -/
abbrev Claimed (π : Primitives) (Γ : Setting) := Record × (Party Γ.ρ → π.sig.Sig) × Bytes × Sig
/-- The adversary wins with a stock signature under the key of a certified record, on a message that no honest party approved under this key, if the coins of at most `R` runs opened. -/
def forgedOn (verify : (l : Party Γ.ρ) → π.sig.PK → Bytes → π.sig.Sig → Prog O RO Prop) (R : ℕ) : Goal (schemeOn D test own binds ora use list) (Claimed π Γ) :=
  fun (x, sigs, M, σ) g => do
    let kid ← ora (.inr (.id x)); let k : Public := ((x.rho, ← ora (.inr (.matrix x.rho))), x.t)
    let ok ← each _ fun l => verify l (g.shared.keys l).1 (text kid l) (sigs l)
    pure ((← accepts (fun b => ora (.inl (.inl (.inl b)))) 75 k.pk M σ) ∧ (∀ l, ok l) ∧ #(numbered g.log) ≤ R ∧
      ∀ i run r, g.log.Started i run (.sign r) → (plainRequest r).share = holding k → r.msg ≠ M)
end Scheme
/-- The primitives on the party's own keys. -/
def byKeys {O : Type} {RO : O → Type} (_ : Party Γ.ρ) (k : π.sig.SK × π.kem.DK) : (x : Crypt Γ π) → Prog O RO x.Ans
  | .sign m => closed (π.sig.sign k.1 m) | .verify _ vk m s => pure (π.checks vk m s)
  | .encaps _ _ ek => closed (π.kem.encaps ek) | .decaps c => pure (π.opens k.2 c)
variable (π D) in
/-- **Glaze with key generation, files and names**, over ideal coins. -/
abbrev scheme₅ (test : ℕ → Pair → Prop) (own binds : Prop := True) := schemeOn (π := π) D test own binds call byKeys fun _ k => k
variable {test : ℕ → Pair → Prop} {own binds : Prop} (C : Finset (Party Γ.ρ)) (n : Numbers) (Qr R R₀ : ℕ) (A : Adversary (scheme₅ π D test own binds) (Claimed π Γ))
/-- The chance of a forgery. -/
def generated : ℝ := (Env.random laws₅).Pr ((modelOn D test own binds _ _ _ R₀ n.Qa n.Qs Qr).game C (forgedOn (fun _ vk m s => pure (π.checks vk m s)) R) A)
/-- At most `q` oracle calls, and `qM` steps and calls of the coins. -/
def Counted₅ : Prop := ∀ x, Law.Calls Move.isOracle (A x) n.q ∧ Law.Calls (· matches .step .. | .ideal _ (.coins ..)) (A x) n.qM

end Glaze.Game.Generated

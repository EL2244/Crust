import Ml87.Glaze.Centred.Game.Statement.All
import Ml87.Glaze.Centred.Game.Statement.Honest
-- A copy of `Glaze.Centred.Statement.Names` at the constants of ML-DSA-87.
/-! # The centred row: files, their test and their names

Sections 6 and 7 of specs/glaze-centred.md, and lemma N3 of proofs/glaze-centred.md. In the layers below, the adversary names the file of each pool and the
ideal coins hold it. Here each party installs
files, keeps each under its *steering name*, and finds the file of a pool by the name in the request. Coins carry the row and the name, and no file. All other steps are those of
`Draws.scheme`. The adversary has each party install any string at any time, so approval (B1) is no premise. `unnamed` runs the installs itself and names the files to the game below.

**Ideal here.** The hashes under basis, rate, rate-picks, steer-name and pick-view are random oracles on typed inputs. The stream of a trial answers with the values that Rate reads from it.
**Differences from the specification.** At each install the adversary lets the party run Rate or hands it a digest of picks as a kept pass, true or false. The view at Prove hashes the challenge, where the specification hashes `c̃`, of which it is a function.
Prove also says the challenge. A request that a party refuses counts against the caps. -/
noncomputable section
namespace Glaze.Game.Named
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine
open Finset hiding image
variable {Γ : Setting} {α : Type}

/-! ## The test of a file -/
/-- A steering name: the number of a row and a digest. -/
abbrev Sn := ℕ × Dig
/-- What a trial reads: `μ`, the cells, the values for `t₀'`, and the words of nine noises. -/
abbrev Trial := Dig × Pad 11 × Common.Vec 8 (Fin 8192) × (Fin 9 → Fin 128 → Spec.Words)
inductive Ora₇
  | basis (rho : Rho) (file : Bytes) | trial (bd : Dig) (row : List ℕ) (r : Fin 4096) | picks (l : Fin 4096 → Option Bytes)
  | name (row : Row) (bd pd : Dig) | view (ct : Dig) (c : Chal)
abbrev Ora₇.Ans : Ora₇ → Type | trial .. => Trial | basis .. | picks _ | name .. | view .. => Dig
def Ora₇.law : (z : Ora₇) → PMF z.Ans
  | trial .. => given (Common.unif Trial) fun x => ∀ a j, 2 ^ 28 ≤ (x.2.2.2 a j).1.val
  | basis .. | picks _ | name .. | view .. => Common.unif _
/-- A program that calls the verifier's hash and these oracles. -/
abbrev Public₇ := Prog (Bytes ⊕ Ora₇) (Two (fun _ => Out) Ora₇.Ans)
def ora₇ (z : Ora₇) : Public₇ z.Ans := call (R := Two (fun _ => Out) Ora₇.Ans) (.inr z)
/-- A polynomial of normal values of the deviation `dev`, by the integer programs of the rotation. -/
def noise (dev : ℕ) (w : Fin 128 → Spec.Words) (p : Fin 256) : ℤ :=
  let g := Spec.pair (w ⟨p / 2, by omega⟩); Spec.times dev (if p.val % 2 = 0 then g.1 else g.2)
/-- One trial under the rules `R` and the matrix `a`: whether it passes, and the commitment hash of its pick. The rules read a vector `t` whose low part is `t₀'`. -/
def trial (σ : Row) (R : Rules) (a : Rho × Mat) (x : Trial) : Public₇ (Prop × Option Bytes) := do
  let t₀ : Common.Vec 8 ℤ := fun i => (x.2.2.1 i).val - 4095; let k : Public := (a, modq (t₀ + 8192))
  let some p ← steered R (fun y => call (R := Two (fun _ => Out) Ora₇.Ans) (.inl y)) k (List.ofFn x.1) x.2.1 | pure (False, none)
  let e : Common.Vec 8 ℤ := fun i => noise (if i.val < 256 then σ.dev₀ else σ.dev₂) (x.2.2.2 i.divNat.succ) i.modNat
  let r := R.point k x.2.1 + modq (scale p.c t₀ - e); let h : Common.Vec 8 Bool := fun i => highBits r i ≠ p.high i
  pure ((∀ j : Fin 256, |noise σ.dev₁ (x.2.2.2 0) j + p.offset (j.castLE (by norm_num))| < 524288 - 120) ∧
    (∀ i, useHint (h i) (r i) = p.high i) ∧ Common.weight h ≤ 75, some p.ct)
/-- **Rate.** It passes if at least the bar of 4,096 trials pass, and then it gives the digest of the picks. -/
def rate (σ : Row) (R : Rules) (a : Rho × Mat) (bd : Dig) : Public₇ (Option Dig) := do
  let y ← each 4096 fun r => do trial σ R a (← ora₇ (.trial bd [87, σ.bits, σ.T', σ.dev₁, σ.dev₂, σ.dev₀] r))
  if σ.bar ≤ #{r | (y r).1} then some <$> ora₇ (.picks fun r => (y r).2) else pure none
/-- **Install**: (B2), (B3), (B4), and the steering name. A kept pass takes the place of Rate. -/
def install (Γ : Setting) (a : Rho × Mat) (r : ℕ) (file : Bytes) (kept : Option Dig) : Public₇ (Option Sn) :=
  if file.length = 619072 ∧ (Γ.row r).Centred ∧ ∃ S, Γ.Δ.listed S r then do
    let bd ← ora₇ (.basis a.1 file)
    (← kept.elim (rate (Γ.row r) (Γ.rules r file) a bd) (pure ∘ some)).elim (pure none) fun pd => (fun d => some (r, d)) <$> ora₇ (.name (Γ.row r) bd pd)
  else pure none

/-! ## The steps of a party -/
/-- What a party keeps beside the state below: its files, the pools on centred rows, and for each proved block of such a pool the first field of its view with the content. -/
structure Shelf where
  (files : Sn → Option Bytes := fun _ => none) (centred : Set B32 := ∅) (views : B32 × ℕ → Option (Dig × Dig) := fun _ => none)
inductive In₇ (Γ : Setting)
  | install (row : ℕ) (file : Bytes) (kept : Option Dig) | request (id : B32) (S : Finset (Party Γ.ρ)) (blocks : ℕ) (sn : Option Sn) | other (x : (scheme₃ Γ).In)
inductive Said₇ (Γ : Setting) | installed (sn : Option Sn) | inner (y : (scheme₃ Γ).Out)
/-- The row of a request: the one that the name numbers, or with no name the listed plain row of the size of the set. -/
def rowOf (S : Finset (Party Γ.ρ)) (sn : Option Sn) : Option ℕ :=
  sn.elim (anyOf fun r => ¬ (Γ.row r).Centred ∧ (Γ.row r).T' = #S ∧ ∃ S', Γ.Δ.listed S' r) fun x => some x.1
/-- (B5): the order of a request, with the file that the party installed under the name. -/
def Shelf.order (s : Shelf) (S : Finset (Party Γ.ρ)) (blocks : ℕ) (sn : Option Sn) : Option (Order Γ) := do
  pure ⟨blocks, ← rowOf S sn, sn.map (·.2), ← sn.elim (some []) s.files⟩
/-- The input for the step below, or none if the party refuses. At Answer it compares the first field of each view with its own. -/
def Shelf.inward (s : Shelf) : In₇ Γ → Option (scheme₃ Γ).In
  | .install .. | .other (.pool1 .., _) => none
  | .request id S blocks sn => (s.order S blocks sn).map fun B => (.pool1 id S B, fun _ => none)
  | .other (.answer id b replies, os) => some (.answer id b ((s.views (id, b)).elim replies fun v j =>
      (replies j).bind fun r => if r.1.1 = v.1 then some ((v.2, r.1.2), r.2) else none), os)
  | .other x => some x
/-- The reply to the step below. On a centred row the view at Prove begins with a digest of content and pick. -/
def Shelf.outward (s : Shelf) : In₇ Γ → (scheme₃ Γ).Out → Public₇ ((scheme₃ Γ).Out × Shelf)
  | .request id _ _ (some _), (.line x, o) => pure ((.line x, o), { s with centred := insert id s.centred })
  | .other (.prove id b .., _), (.proved (.proved ct k c e) ℓ, o) => if id ∈ s.centred then
      (fun v => ((.proved (.proved v k c e) ℓ, o), { s with views := update s.views (id, b) (some (v, ct)) })) <$> ora₇ (.view ct c)
    else pure ((.proved (.proved ct k c e) ℓ, o), s)
  | _, y => pure (y, s)
/-- One step, where `pub` runs public programs and `below` runs a step of the layer below. -/
def wrapped {Q σ : Type} {R : Q → Type} (a : Rho × Mat) (pub : {β : Type} → Public₇ β → Prog Q R β)
    (below : Command (types Γ) ⊕ (scheme₃ Γ).In → Prog Q R ((scheme₃ Γ).Out × σ)) (same : σ) (s : Shelf) :
    Command (types Γ) ⊕ In₇ Γ → Prog Q R (Said₇ Γ × σ × Shelf)
  | .inl t => (fun r => (.inner r.1, r.2, s)) <$> below (.inl t)
  | .inr (.install r file kept) => (fun sn => (.installed sn, same, sn.elim s fun x => { s with files := update s.files x (some file) })) <$> pub (install Γ a r file kept)
  | .inr x => (s.inward x).elim (pure (.inner (.inner .refused, none), same, s)) fun y => do
      let r ← below (.inr y); (fun z => (.inner z.1, r.2, z.2)) <$> pub (s.outward x r.1)
abbrev Hash₇ (Γ : Setting) := (Bytes ⊕ (Ora Γ ⊕ Ora₂ Γ) ⊕ Ora₃ Γ) ⊕ Ora₇
abbrev Hashes₇ (Γ : Setting) : Hash₇ Γ → Type := Two (Hashes₃ Γ) Ora₇.Ans
def laws₇ : (z : Hash₇ Γ) → PMF (Hashes₇ Γ z) | .inl z => (glaze Γ).ν z | .inr z => z.law
/-- The order without its file, as coins carry it. -/
def bare (B : Order Γ) : Order Γ := { B with file := [] }
variable (D : Draws Γ.Δ Γ.R)
/-- **Glaze with files and names**, over ideal coins, with the draws `D`. -/
abbrev scheme₇ : Scheme (types Γ) (Hash₇ Γ) (Hashes₇ Γ) where
  In := In₇ Γ
  Out := Said₇ Γ
  State := D.scheme.State × Shelf
  Shared := Ideal Γ
  Ask := Ask₃ Γ
  Ans x := x.1.Ans
  setup := onOracles ((fun r => (r.1, fun i => (r.2.1 i, {}), r.2.2)) <$> D.scheme.setup)
  card _ i := i
  given pub h := h = holding pub.1
  coins := pure ()
  step i run x _ s :=
    let ora (z : Hash₇ Γ) := call (R := Two (Hashes₇ Γ) fun x : Ask₃ Γ => x.1.Ans) (.inl z)
    let ask (x : Ask₃ Γ) := call (R := Two (Hashes₇ Γ) fun x : Ask₃ Γ => x.1.Ans) (.inr x)
    (fun r => ((r.1, []), r.2)) <$> wrapped s.1.1.1.1.1.1 (fun p => p.via fun | .inl y => ora (.inl (.inl y)) | .inr z => ora (.inr z))
      (fun y => (fun r => (r.1.1, r.2)) <$> (D.scheme.step i run y () s.1).via fun
        | .inl z => ora (.inl z) | .inr ⟨.take id S B, _⟩ => ask ⟨.take id S (bare B), rfl⟩ | .inr x => ask x) s.1 s.2 x
  ideal bad c x z := sample (ideal₂ bad c x.1 z)
  verify _ key M σ := onOracles (accepts (world₃ Γ).hash 75 key M σ)
variable {D}
/-- The requests for pools so far, with blocks, row and name, and the blocks in which an honest party sent a response. -/
def requests (w : Log (scheme₇ D)) : List (B32 × ℕ × Option ℕ × Option Sn) :=
  w.events.filterMap fun | .step _ _ (.inr (.request id S b sn)) _ _ => some (id, b, rowOf S sn, sn) | _ => none
def answers (w : Log (scheme₇ D)) : List (B32 × ℕ) :=
  w.events.filterMap fun | .step _ _ (.inr (.other (.answer id b _, _))) (.inner (.inner (.response _), _)) _ => some (id, b) | _ => none
variable (D) in
/-- Static corruption of at most `T - 1` parties, and the caps of `model₂` on attempts, answered blocks and first steps of pools. -/
def model₇ (Qa Qs Qr : ℕ) : Model (scheme₇ D) := { Model.static fun c => c.T - 1 with
  allows w _ _
    | .inr (.request id S b sn) => ∑ p ∈ insert (id, b, rowOf S sn, sn) (requests w).toFinset,
        p.2.1 * p.2.2.1.elim 0 (fun r => (Γ.row r).K) ≤ Qa ∧ (requests w).length < Qr
    | .inr (.other (.answer id b _, _)) => #(insert (id, b) (answers w).toFinset) ≤ Qs
    | _ => True }

/-! ## The reduction -/
/-- Its oracles, the shelves, and the coins that the network made. It names coins to the game below when the first honest party asks for them with a file. -/
structure Clerk (Γ : Setting) where
  (table : (z : Ora₇) → Option z.Ans := fun _ => none) (shelf : Party Γ.ρ → Shelf := fun _ => {}) (ideal : Ideal Γ := {}) (passed : Set B32 := ∅)
/-- Names the coins of a pool to the game below, once, if they fit the first step of a pool. -/
def Clerk.pass (g : Clerk Γ) : Option (scheme₃ Γ).In → Prog (Move D.scheme) Move.Reply (Set B32)
  | some (.pool1 id S B, _) => (g.ideal.coins id).elim (pure g.passed) fun p =>
      if id ∉ g.passed ∧ p.set = S ∧ p.order = bare B then
        (fun _ => insert id g.passed) <$> call (Move.ideal (S := D.scheme) none ⟨.make id S B p.last p.named, rfl⟩)
      else pure g.passed
  | _ => pure g.passed
variable (C : Finset (Party Γ.ρ)) (Qa Qs Qr : ℕ)
/-- How the reduction answers a move, under the matrix `a`. A corrupt member gets the shares that the network named for it. -/
def clerk (a : Rho × Mat) : (x : Move (scheme₇ D)) → Log (scheme₇ D) × Clerk Γ → Prog (Move D.scheme) Move.Reply (x.Reply × Log (scheme₇ D) × Clerk Γ) :=
  let move (x : Move D.scheme) : Prog (Move D.scheme) Move.Reply x.Reply := call x
  let own (z : Ora₇) (T : (z : Ora₇) → Option z.Ans) : Prog (Move D.scheme) Move.Reply (z.Ans × ((z : Ora₇) → Option z.Ans)) :=
    (T z).elim ((fun v => (v, update T z (some v))) <$> sample z.law) fun v => pure (v, T)
  fun
  | .oracle (.inl z), g => (·, g) <$> move (.oracle z)
  | .oracle (.inr z), (w, g) => (fun r => (r.1, w, { g with table := r.2 })) <$> own z g.table
  | .corrupt _, g => pure (none, g)
  | .ideal c x, (w, g) => if ∀ i ∈ c, i ∈ C then (fun r => (some r.1, w, { g with ideal := r.2 })) <$> sample (ideal₂ (· ∈ C) c x.1 g.ideal)
      else pure (none, w, g)
  | .step i run x, (w, g) => if i ∉ C ∧ (model₇ D Qa Qs Qr).allows w i run x ∧ (x.isLeft → ∀ t, ¬ w.Started i run t) then do
      let passed ← g.pass (x.getRight?.bind (g.shelf i).inward)
      let ask (y : Move D.scheme ⊕ Ora₇) := call (R := Two Move.Reply Ora₇.Ans) y
      let (r, T) ← (wrapped a (fun p => p.via fun | .inl y => ask (.inl (.oracle (.inl y))) | .inr z => ask (.inr z))
        (fun y => (fun r => (r.elim (.inner .refused, none) (·.1), ())) <$> ask (.inl (.step i run y))) () (g.shelf i) x).serve
        (fun | .inl y, T => (·, T) <$> move y | .inr z, T => own z T) g.table
      pure (some (r.1, []), w.add (.step i run x r.1 []), { g with table := T, shelf := update g.shelf i r.2.2, passed })
    else pure (none, w, g)
/-- The adversary of the game below. -/
def unnamed (A : Adversary (scheme₇ D) α) : Adversary D.scheme α := fun (pub, st) =>
  Prod.fst <$> (A (pub, fun i => (st i).map (·, {}))).serve (clerk C Qa Qs Qr pub.1.1) (⟨pub, C.toList.map .corrupt⟩, {})

/-! ## The claims -/
variable (D) in
abbrev above : Above Γ := { ν := laws₇, S := scheme₇ D, setup := (scheme₇ D).setup, step := (scheme₇ D).step }
/-- The counts below: an install makes fewer than `2²⁰` calls of the hash, and a request takes two moves. -/
def _root_.Glaze.Game.Numbers.unnamed (n : Numbers) : Numbers := { n with q := n.q + 2 ^ 20 * n.qM, qM := 2 * n.qM }
/-- Two files under one name need a collision under basis or steer-name. -/
def nameLoss (n : Numbers) : ℝ := (n.q + 2 * n.qM) ^ 2 / 2 ^ 512
/-- **Lemma N3 of proofs/glaze-centred.md.** Names cost their collisions. A forger with installs is a forger that names the file of each pool, for all rules, draws and strings as files. -/
def Names : Prop := ∀ (Γ : Setting) (D : Draws Γ.Δ Γ.R) C (n : Numbers) Qr (A : Adversary (scheme₇ D) _), Moves (P := above D) n.q n.qM A →
  OnEngine.advantage (P := above D) (model₇ D n.Qa n.Qs Qr) C A ≤ D.advantage C n.unnamed Qr (unnamed C n.Qa n.Qs Qr A) + nameLoss n ∧
  D.Counted n.unnamed (unnamed C n.Qa n.Qs Qr A)

end Glaze.Game.Named

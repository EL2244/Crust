import MoulinCores.Statement.Wire.Game

/-! # Serac on messages: the first kind

Here as few as `f + 1` signers are online. Check runs by tags (section 2 of proofs/cores.md), and Release takes two rounds, Open and
Answer, on products that the helpers of a *panel* have deposited (section 3 of proofs/serac.md, after steps 9 and 10 of
proofs/pingo-helpers-ahead.md). The model is that of the second kind: ideal batches give points, pair keys, own keys and seeds are ideal,
pads with a corrupt end are left out, and a label holds the view in place of its digest. Further points:

* The signers hold points of the tags `⟨K_v, x⟩` and `⟨K'_v, W⟩`, for the value `x` on cores. In section 2 of proofs/cores.md they hold them less values that the coordinator
  sees, and less the tag of the public move from the core `ξ'` to `x`, which `v` takes off in its test. For an honest `v` a shift of the pads toward `v`
  turns one form into the other, and the adversary adds any error to its reply. For a corrupt `v` the forms differ by known values.
  `sigma i k` holds the points of `-16 ⟨K_i, X^k s₂⟩`, a public linear change of the `σ_v` of proofs/serac.md.
* The keys `(K_v, K'_v)` of a signer are one value of `Weights`. The adversary names those of all signers in `C⁺`, also of honest ones, as in the
  key generation with no dealer (proofs/serac-keys.md). The others are hidden. At least one signer lies outside `C⁺`, and no view
  opens without it. So Check at an honest signer in `C⁺` may give *true* on false values, and the second set of section 3 of that file is not needed.
* A helper may deposit for a pool, a kit or a nonce as soon as the values are drawn, once for each.
* The adversary sees the answer of Check, and a signer that has opened may answer at any later time.
* Check runs on each last reply, also if this lies outside the window. The window then closes the attempt on either answer, and the answer still shows.
* Left out, so that the claims cover more: `T ≤ 2f + 1`, all of `S` as openers, one block a stage, a panel of exactly `2f + 1`, and at most `2^16`
  kits in a pool. A false Check by itself closes and drops nothing, and a restart stops no Answer and no join on a pool.
* `Γ` has 256 places here. The 128 of proofs/serac.md are the case of halved differences of deposits and hand pads, since `c c*` has the symmetry of `Γ`.
* A build deposits 63 products for the cells, and takes the last one from the deposit of `λ'`, so its 64 pads are a linear image of 63 pads and the pad
  of `λ'`. Here they are 64 independent values. `Wire/Built` has the steps from these two forms.
* Not covered: layouts (1) and (5), top bits first, and the variants. Not priced: the PRF on pair keys and seeds, calls that hold an own key,
  repeated salts, collisions of digests and calls that guess a later digest. -/
noncomputable section
namespace MoulinCores.Wire.First
open Common Common.KeyOnly SeedEngine Finset Function Classical
variable {p : Profile} (R : Rings p) (panel : p.Crew → Finset p.Party)

/-- The premises on rings and panels, with the error `ε`. The rings of proofs/serac.md and proofs/cores.md meet them at `ε = 2^-252` (`Witness/Wire/Tags`). -/
structure Ok (ε : ℝ) : Prop where
  panels : ∀ c, p.signers c ⊆ panel c ∧ 2 * p.f + 1 ≤ #(panel c)
  slots : ∀ t s, (R.pts t).Slot (R.slot t s)
  split : Injective R.split
  back : (∀ d, R.prTop (R.upTop d) = d) ∧ (∀ v, R.prLow (R.upLow v) = v) ∧ ∀ v, R.prMask (R.upMask v) = v
  /-- The rings of Release are fields. -/
  fields : IsField (R.Λ .mask) ∧ IsField (R.Λ .pass)
  /-- All rings are large. For the first two this follows from `top` and `low`. -/
  large : ∀ t, 1 / (Fintype.card (R.Λ t) : ℝ) ≤ ε
  /-- The tag of a nonzero difference takes no value with a chance over `ε`. -/
  top : ∀ d d' : Place × Fin R.digits → R.Digit, d ≠ d' → ∀ y,
    mean (unif R.Weights) (fun χ => ind (∑ e, R.weighTop χ e * (R.upTop (d e) - R.upTop (d' e)) = y)) ≤ .ofReal ε
  low : ∀ δ : Vec 6 Fq, δ ≠ 0 → ∀ y, mean (unif R.Weights) (fun χ => ind (∑ i, R.weighLow χ i * R.upLow (δ i) = y)) ≤ .ofReal ε

/-- A value modulo `P` with its twin in the last ring. -/
abbrev Twin := R.Λ .mask × R.Λ .pass
/-- The two tags of Check. -/
abbrev Tag := R.Λ .low × R.Λ .top
/-- What a deposit serves. -/
inductive Lot | pool (n : ℕ) | kit (κ : Name) | nonce (ν : Name)
/-- A deposit: `λ Γ`, `λ` and `λ'` for a pool, `λ r̂`, `λ'` times the cell bits, `f_i a` and `f'_i a'` for a kit, and `λ û` for a nonce. -/
abbrev Lot.Msg : Lot → Type
  | pool _ => (Fin 256 → R.Λ .mask) × Twin R | kit _ => R.Λ .mask × (Fin 64 → R.Λ .pass) × (p.Party → Twin R) | nonce _ => Fin 256 → R.Λ .mask
instance (y : Lot) : AddCommGroup (y.Msg R) := match y with | .pool _ | .kit _ | .nonce _ => inferInstance
/-- The label of a round. `open` and `answer` are the two rounds of Release. The field `e` is the pair of replies `(e, e')` to Open. In comments `e`
alone is the first of them. -/
inductive Label
  | top (a : Name) (msg : Bytes) | stage (a : Name) (s : ℕ) (v : View) | open (a : Name) (v : View) | answer (a : Name) (v : View) (e : Twin R)
variable {R} in
/-- A stage also holds the terms of the tags toward each signer, and an answer the values toward each signer and the response. -/
abbrev Label.Msg : Label R → Type
  | top .. => Place × Fin R.digits → R.Digit | stage .. => Vec 6 Fq × Fp × (p.Party → Tag R) | «open» .. => Twin R
  | answer .. => (p.Party → R.Λ .mask) × (p.Party → R.Λ .pass) × Vec 5 Fq
instance (l : Label R) : AddCommGroup l.Msg := match l with | .top .. | .stage .. | .open .. | .answer .. => inferInstance
/-- The oracle `Hash`: the wrap under one key and the lock under two, each with the view, the reply and the owner. -/
inductive Hash
  | wrap (a : Name) (v : View) (e : Twin R) (j : p.Party) (k : R.Λ .mask) | lock (a : Name) (v : View) (e : Twin R) (j : p.Party) (k : Twin R)
/-- All oracles beside `H`: pads, hand pads from a helper toward a signer, tag keys, the blinds of a pool, the screens and factors of a kit, and
the keys of an answer. -/
inductive Table
  | hash (z : Hash R) | pads (l : Label R) | hands (y : Lot) | tagKeys | blinds (n : ℕ) | screens (κ : Name) | keys (a : Name) (v : View) (e : Twin R)
variable {R} in
abbrev Hash.Val : Hash R → Type | wrap .. => p.Party → R.Λ .pass | lock .. => Vec 5 Fq
variable {R} in
abbrev Table.Val : Table R → Type
  | hash z => z.Val | pads l => Sym2 p.Party → l.Msg | hands y => p.Party → p.Party → y.Msg R | tagKeys => p.Party → R.Weights
  | blinds _ => Twin R | screens _ => Twin R × (p.Party → Twin R) | keys .. => p.Party → Twin R
variable {R} in
def Table.law : (z : Table R) → PMF z.Val
  | hash (.wrap ..) | hash (.lock ..) | pads (.top ..) | pads (.stage ..) | pads (.open ..) | pads (.answer ..) | hands (.pool _)
  | hands (.kit _) | hands (.nonce _) | tagKeys | blinds _ | screens _ | keys .. => unif _

/-! ## Calls and the public record -/
/-- What the adversary names for the key or for one index of a batch. `holds` gives the points of the outputs and of the key. The key reads
`tagKey` and `sigma`, an attempt `tag`, index 0 of a pool `blind` (points in each slot), and a kit `screen` and `factor` (points in the first slot,
`default`). The first pass of a batch, or the first deposit for it, names the points of its outputs. The first of all also names those of the
key, with index 0, after `ρ` and `t` have shown. -/
structure Named where
  holds : R.Holds := default
  tagKey : p.Party → R.Weights := fun _ => Classical.arbitrary _
  sigma : p.Party → Fin 256 → R.Held .low := default
  tag : p.Party → R.Held .low × R.Held .top := default
  blind : R.Slot → p.Party → Twin R := 0
  screen : p.Party → Twin R := 0
  factor : p.Party → p.Party → Twin R := 0
/-- The adversary calls `Hash`, makes a call of the game on ideal steps, has a helper deposit, or has a signer answer on the replies `e`. A call
comes with points, with the pool that a request for nonces names and with the reply of Check. A deposit comes with points. -/
inductive Move
  | hash (z : Hash R) | call (x : Call p) (named : ℕ → Named R) (pool : ℕ) (reply : Tag R)
  | deposit (j : p.Party) (y : Lot) (named : ℕ → Named R) | answer (a : Name) (j : p.Party) (e : Twin R)
variable {R} in
/-- A call also shows the message that it sends and the answer of Check, which is `False` on other calls. -/
abbrev Move.Reply : Move R → Type
  | hash z => z.Val | call x .. => x.Reply × Option ((l : Label R) × l.Msg) × Prop | deposit _ y _ => Option (y.Msg R)
  | answer .. => Option ((p.Party → R.Λ .mask) × (p.Party → R.Λ .pass) × Vec 5 Fq)
abbrev Player (α : Type) := Prog (Bytes ⊕ Move R) (Two (fun _ => Out) Move.Reply) α
/-- The book, with the named points (`none` for the key), the pool that each batch of nonces names, the public part of each top and the
attempts on which a signer has called Release. -/
structure Desk where
  book : Book p := {}
  named : Option ℕ → Option (ℕ → Named R) := fun _ => none
  pool : ℕ → ℕ := 0
  lead : Name → High := 0
  tested : Finset Name := ∅
  /-- The signers at which Check gave *true*, and those that have answered, for each attempt. -/
  (checked answered : Set (Name × p.Party) := ∅)
  deposited : Set (p.Party × Lot) := ∅
def Lot.batch : Lot → ℕ | pool n => n | kit κ => κ.1 | nonce ν => ν.1

namespace Desk
variable {R} (C : Finset p.Party) (N : Counts) (W : Desk R)
def program (n : ℕ) : Option (Program × p.Crew) := W.book.requests[n]?.map fun r => (r.program, r.crew)
/-- The further tests of the first kind. -/
def Admits : Call p → Prop
  | .act n (.join j) => ∀ c, W.program n = some (.nonces, c) → W.program (W.pool n) = some (.kits, c) ∧ W.book.status j (W.pool n) = .passed
  | .act n (.open i j κ) => ∀ v r, W.book.phase j (n, i) = some (.before p.last, v) → W.book.requests[n]? = some r →
      κ.1 = W.pool (r.nonce i).1
  | .act n (.release i j) => ((n, i), j) ∈ W.checked ∧ ((n, i) ∈ W.tested ∨ #W.tested < N.tests)
  | .act _ (.ask _) => False
  | _ => True
/-- An honest helper deposits once, on drawn values. A deposit for a nonce needs the points of its pool, as a helper has passed the pool before. -/
def Deposits (j : p.Party) (y : Lot) (c : p.Crew) : Prop := j ∈ (panel c \ p.signers c) \ C ∧ (j, y) ∉ W.deposited ∧ W.book.key ≠ none ∧
  match y with
  | .pool n => W.program n = some (.kits, c)
  | .kit κ => W.program κ.1 = some (.kits, c) ∧ .kit κ ∈ W.book.made
  | .nonce ν => W.program ν.1 = some (.nonces, c) ∧ .nonce ν ∈ W.book.made ∧ W.program (W.pool ν.1) = some (.kits, c) ∧
      W.named (W.pool ν.1) ≠ none
/-- Only the first naming of the key or of a batch counts. -/
def name (n : Option ℕ) (named : ℕ → Named R) : Desk R := { W with named := update W.named n (some ((W.named n).getD named)) }
/-- The record after a call, and the signer and label of the message that it sends. -/
def note (named : ℕ → Named R) (pool : ℕ) (B : Book p) : (x : Call p) → x.Reply → Desk R × Option (p.Party × Label R)
  | .propose _, _ => ({ W with book := B, pool := update W.pool W.book.requests.length pool }, none)
  | .act n (.pass ..), some _ => ({ (W.name none named).name n named with book := B }, none)
  | .act n (.round i J ..), some _ => ({ W with book := B, lead := update W.lead (n, i) fun l => (J l / 2 ^ (p.r - 4) : ℕ) }, none)
  | .act n (.top i j msg), some _ => ({ W with book := B }, some (j, .top (n, i) msg))
  | .act n (.open i j _), some _ => ({ W with book := B }, match B.phase j (n, i) with
    | some (.after s, v) => some (j, .stage (n, i) s v) | _ => none)
  | .act n (.release i j), some _ => ({ W with book := B, tested := insert (n, i) W.tested }, (B.releases (n, i) j).map fun v => (j, .open (n, i) v))
  | _, _ => ({ W with book := B }, none)
def at' (n : Option ℕ) (i : ℕ) : Named R := (W.named n).elim {} (· i)
/-- All points for an attempt `a` on the nonce `ν` and the kit `κ`. -/
def points (a ν κ : Name) : Named R :=
  let k := W.at' none 0; let t := W.at' a.1 a.2; let m := W.at' κ.1 κ.2
  { k with
    holds := { k.holds with
      top := t.holds.top, point := t.holds.point, product := (W.at' ν.1 ν.2).holds.product, mask := m.holds.mask, cells := m.holds.cells }
    tag := t.tag, blind := (W.at' κ.1 0).blind, screen := m.screen, factor := m.factor }
end Desk
variable {R}
def Label.attempt : Label R → Name | top a _ | stage a .. | «open» a _ | answer a .. => a
def Label.kit : Label R → Name | top .. => 0 | stage _ _ v | «open» _ v | answer _ v _ => v.kit
/-- The crew of a message: that of the attempt, and in Open and Answer that of the pool, which has the same signers and fixes the panel. -/
def Desk.crew (W : Desk R) (r : Request p) : Label R → p.Crew
  | .open _ v | .answer _ v _ => ((W.program v.kit.1).map (·.2)).getD r.crew
  | _ => r.crew

/-! ## Terms -/
variable (C C' : Finset p.Party)
/-- The hidden values that a term reads: tag keys, blinds, screens and factors. -/
structure Hidden (R : Rings p) where (tagKeys : p.Party → R.Weights) (blind screen : Twin R) (factor : p.Party → Twin R)
/-- The tags of a top and a low part under a key. -/
def tagOf (K : R.Weights) (W : Place × Fin R.digits → R.Λ .top) (ψ : Vec 6 (R.Λ .low)) : Tag R :=
  (∑ i, R.weighLow K i * ψ i, ∑ e, R.weighTop K e * W e)
/-- The key of signer `i`: the named one inside `C⁺`, and the hidden one outside. -/
def tagKey (named hidden : p.Party → R.Weights) (i : p.Party) : R.Weights := if i ∈ C' then named i else hidden i
/-- The point of `j` of a twin in the slot `a`, and its weights among `O`. -/
def twinPoint (j : p.Party) (a : R.Slot) (y : p.Party → Twin R) (x : Twin R) : Twin R :=
  (R.pointOf C' j .mask (a, fun l => (y l).1) x.1, R.pointOf C' j .pass (a, fun l => (y l).2) x.2)
def twinWeight (O : Finset p.Party) (j : p.Party) (a : R.Slot) : Twin R :=
  ((R.pts .mask).weight (R.slot .mask a) O j, (R.pts .pass).weight (R.slot .pass a) O j)
/-- One value for each place of a deposit that a view reads: products with outputs, with the constant 1, and of factors with screens. -/
structure Products (R : Rings p) where (outputs : R.Values) (one : Twin R) (screened : p.Party → Twin R)
/-- The weighted products of `j` among the panel `O`. -/
def products (O : Finset p.Party) (m : Named R) (s : Hidden R) (o : R.Values) (j : p.Party) : Products R :=
  let blind (a : R.Slot) := twinWeight O j a * twinPoint C' j a (m.blind a) s.blind
  { outputs := m.holds.zip o fun t h x => match t, h, x with
      | .mask, h, x => (blind h.1).1 * R.pointOf C' j .mask h x | .pass, h, x => (blind h.1).2 * R.pointOf C' j .pass h x | _, _, _ => 0
    one := blind default
    screened i := twinWeight O j default * twinPoint C' j default (m.factor i) (s.factor i) * twinPoint C' j default m.screen s.screen }
/-- The part of the products that a deposit holds. -/
def Products.part (x : Products R) : (y : Lot) → y.Msg R
  | .pool _ => (x.outputs.gamma, x.one) | .kit _ => (x.outputs.mask, x.outputs.cells, x.screened) | .nonce _ => x.outputs.product
/-- The three parts for a pool, a kit and a nonce, joined. -/
def joined (x : (Lot.pool 0).Msg R) (y : (Lot.kit 0).Msg R) (z : (Lot.nonce 0).Msg R) : Products R :=
  ⟨{ (0 : R.Values) with gamma := x.1, mask := y.1, cells := y.2.1, product := z }, x.2, y.2.2⟩
/-- The weights that a view gives, applied to products: `λ Δ₁` and `λ' Δ'`. -/
def Products.weigh (x : Products R) (v : View) : Twin R :=
  (x.outputs.masked v.chal - R.upMask v.mask * x.one.1, x.one.2 - x.outputs.passes v.mask)
/-- The term of `j` among the senders `O`. It reads the values `o`, the noise `y`, the sum `hand` of its hand pads and its keys `ξ`. -/
def term (c : p.Crew) (m : Named R) (s : Hidden R) (o : R.Values) (y : Vec 5 Fq) (hand : Products R) (ξ : Twin R) (j : p.Party) :
    (l : Label R) → Finset p.Party → l.Msg := fun l O =>
  let mine := R.weighted C' O j m.holds o; let own := products C' (panel c) m s o j
  let L (t : Tested) (h : R.Held t) (x : R.Λ t) := (R.pts t).weight (R.slot t h.1) O j * R.pointOf C' j t h x
  match l with
  | .top .. => fun e => R.prTop (mine.top e)
  | .stage _ _ v => (fun i => R.prLow (mine.low v.chal i), R.prMask (mine.masked v.chal), fun i =>
      let K := tagKey C' m.tagKey s.tagKeys i; let τ := tagOf K o.top o.point
      let σ (k : Fin 256) := -16 * (tagOf K 0 (scale (n := 6) (Pi.single k 1) o.s₂)).1
      (L .low (m.tag i).1 τ.1 + ∑ k, v.chal k * L .low (m.sigma i k) (σ k), L .top (m.tag i).2 τ.2))
  | .open _ v => own.weigh v - twinWeight O j default * twinPoint C' j default m.screen s.screen - hand.weigh v
  | .answer _ v e =>
    let toward (i : p.Party) : Twin R := e * twinWeight O j default * twinPoint C' j default (m.factor i) (s.factor i) + own.screened i -
      hand.screened i + if i = j then ξ else 0
    (fun i => (toward i).1, fun i => (toward i).2, y + mine.shift v.chal)
/-- The senders of each entry, as in the second kind. Tags go with the last stage. Tags and answers go toward each signer. -/
def Label.gather (c : p.Crew) (j : p.Party) : (l : Label R) → (Finset p.Party → l.Msg) → l.Msg
  | top .., g => fun e => let O := p.openers c (p.slot e.1); if j ∈ O then g O e else 0
  | stage _ s _, g => (fun i => let O := p.openers c (p.slot i); if p.stage (p.slot i) = s ∧ j ∈ O then (g O).1 i else 0,
      if s = p.last then ((g (p.signers c)).2.1, fun i => if i ∈ p.signers c then (g (p.signers c)).2.2 i else 0) else 0)
  | «open» .., g => g (p.signers c)
  | answer .., g => let S := p.signers c; (fun i => if i ∈ S then (g S).1 i else 0, fun i => if i ∈ S then (g S).2.1 i else 0, (g S).2.2)
/-- A signer keeps the entry of the tags toward itself. -/
def Label.shown (j : p.Party) : (l : Label R) → l.Msg → l.Msg
  | stage .., m => (m.1, m.2.1, update m.2.2 j 0)
  | _, m => m
abbrev With (Q : Type) (A : Q → Type) := Prog (Q ⊕ Table R) (Two A Table.Val)
def look {Q : Type} {A : Q → Type} (z : Table R) : With (R := R) Q A z.Val := call (R := Two A Table.Val) (.inr z)
/-- In Answer each signer adds its wrap to the values in the last ring, and its lock to the response. -/
def cover {Q : Type} {A : Q → Type} (c : p.Crew) (ξ : Twin R) (j : p.Party) : (l : Label R) → l.Msg → With (R := R) Q A l.Msg
  | .answer a v e, m => do
    let wrap : p.Party → R.Λ .pass ← look (.hash (.wrap a v e j ξ.1)); let lock : Vec 5 Fq ← look (.hash (.lock a v e j ξ))
    pure (m.1, m.2.1 + fun i => if i ∈ p.signers c then wrap i else 0, m.2.2 + lock)
  | _, m => pure m

/-! ## The game -/
/-- The desk, the vault, the noises, and the entry of the tags that each signer keeps. -/
structure State (R : Rings p) where
  desk : Desk R := {}
  vault : Vault p := {}
  noise : Name → p.Party → Vec 5 Fq := 0
  kept : Name → p.Party → Tag R := 0
abbrev Code (R : Rings p) := With (R := R) Bytes fun _ => Out
/-- The hidden values for a kit and its pool. -/
def hidden (κ : Name) : Code R (Hidden R) := do
  let s : Twin R × (p.Party → Twin R) ← look (.screens κ)
  pure ⟨← look .tagKeys, ← look (.blinds κ.1), s.1, s.2⟩
/-- The true values for an attempt, a nonce and a kit. -/
def values (key : Key) (s : State R) (a ν κ : Name) : R.Values :=
  { Wire.values key { lead := s.desk.lead } s.vault a κ with product i := R.upMask ((s.vault.nonces ν).product i) }
/-- The message of `j`, before it keeps its own entry. -/
def send (c : p.Crew) (m : Named R) (o : R.Values) (y : Vec 5 Fq) (ν : Name) (j : p.Party) (l : Label R) : Code R l.Msg := do
  let κ := l.kit
  let from' (y : Lot) : Code R (y.Msg R) := (fun h => ∑ i ∈ (panel c \ p.signers c) \ C, h i j) <$> look (.hands y)
  let hand := joined (← from' (.pool κ.1)) (← from' (.kit κ)) (← from' (.nonce ν))
  let ξ : Twin R ← match l with | .answer a v e => (· j) <$> look (.keys a v e) | _ => pure 0
  let t := term panel C' c m (← hidden κ) o y hand ξ j l
  let pads ← look (.pads l)
  cover c ξ j l (l.gather c j fun O => t O + ∑ i ∈ (O \ C).erase j, signed j i (pads s(j, i)))
/-- The deposit of the helper `j`, under its hand pads. The kit `κ` names the pool. -/
def give (c : p.Crew) (m : Named R) (o : R.Values) (κ : Name) (j : p.Party) (y : Lot) : Code R (y.Msg R) := do
  let pads ← look (.hands y)
  pure ((products C' (panel c) m (← hidden κ) o j).part y + ∑ l ∈ p.signers c \ C, pads j l)
/-- `send` on the values of the game. -/
def State.send (s : State R) (key : Key) (r : Request p) (j : p.Party) (l : Label R) : Code R l.Msg :=
  let a := l.attempt; let ν := r.nonce a.2
  First.send panel C C' (s.desk.crew r l) (s.desk.points a ν l.kit) (values key s a ν l.kit) (s.noise a j) ν j l
/-- The view on which `j` tests its tags, if this call brings the last reply. It is the view of the last stage with the reported values, inside the
window or not. A signer that has opened the last stage takes one more reply. -/
def testing (B : Book p) : (x : Call p) → x.Reply → Option (Name × p.Party × View)
  | .act n (.tell i j ψ D), some _ => (B.opens (n, i) p.last j).map fun v =>
      ((n, i), j, { v with low := fun l => if p.stage (p.slot l) = p.last then ψ l else v.low l, mask := D })
  | _, _ => none
variable (N : Counts)
/-- One move under a key. -/
def move (key : Key) : (x : Move R) → State R → Code R (x.Reply × State R)
  | .hash z, s => (·, s) <$> look (.hash z)
  | .deposit j y named, s => if h : ∃ c, s.desk.Deposits panel C j y c then do
      let c := h.choose; let s := { s with desk := { (s.desk.name none named).name y.batch named with deposited := insert (j, y) s.desk.deposited } }
      let (ν, κ) : Name × Name := match y with | .pool n => (0, (n, 0)) | .kit κ => (0, κ) | .nonce ν => (ν, (s.desk.pool ν.1, 0))
      (fun d => (some d, s)) <$> give panel C C' c (s.desk.points 0 ν κ) (values key s 0 ν κ) κ j y
    else pure (none, s)
  | .answer a j e, s => match s.desk.book.releases a j, s.desk.book.requests[a.1]? with
    | some v, some r => if (a, j) ∈ s.desk.answered then pure (none, s) else do
      let m ← s.send panel C C' key r j (.answer a v e)
      pure (some m, { s with desk := { s.desk with answered := insert (a, j) s.desk.answered } })
    | _, _ => pure (none, s)
  | .call x named pool reply, s => if s.desk.Admits N x then do
      let ((r, B), V) ← (Book.step C N x s.desk.book).serve (σ := Vault p) (fun
        | .inl z, V => (·, V) <$> call (R := Two (fun _ => Out) Table.Val) (.inl z)
        | .inr z, V => if Ask.Ahead z then sample (Vault.answer key z V) else pure (z.refuse, V)) s.vault
      let y := match x with
        | .act n (.enter i j ..) => update s.noise (n, i) (update (s.noise (n, i)) j
          (s.noise (n, i) j + modq ((V.tries (n, i)).noise.1 - (s.vault.tries (n, i)).noise.1)))
        | _ => s.noise
      let (W, sends) := s.desk.note named pool B x r
      let s := { s with desk := W, vault := V, noise := y }
      match sends.bind (fun m => (B.requests[m.2.attempt.1]?).map (m, ·)), testing B x r with
      | some ((j, l), req), _ => do
        let m ← s.send panel C C' key req j l
        let kept := match l, m with | .stage a .., m => update s.kept a (update (s.kept a) j (m.2.2 j)) | _, _ => s.kept
        pure ((r, some ⟨l, l.shown j m⟩, False), { s with kept })
      -- Check: the reply and the kept entry sum to the tags of the reported values.
      | none, some (a, j, v) => do
        let K : p.Party → R.Weights ← look .tagKeys
        let ok := reply + s.kept a j = tagOf (tagKey C' (W.at' none 0).tagKey K j) (fun e => R.upTop (R.digitsOf (W.lead a) v.top e))
          fun i => R.upLow (v.low i)
        pure ((r, none, ok), { s with desk := { W with checked := if ok then insert (a, j) W.checked else W.checked } })
      | none, none => pure ((r, none, False), s)
    else pure ((Call.refuse x, none, False), s)
/-- The game of `Statement/Signers` on the messages of the first kind. -/
def game (A : Player R (Bytes × Sig)) : P Prop := do
  let key ← sample (ideal Stock.key)
  let ((msg, σ), s) ← aside Table.law (A.serve (σ := State R) (fun
    | .inl z, s => (·, s) <$> call (R := Two (fun _ => Out) Table.Val) (.inl z) | .inr x, s => move panel C C' N key x s) {})
  pure ((← accepts call 55 key.pub.pk msg σ) ∧ s.desk.book.key ≠ none ∧ msg ∉ s.desk.book.signed)

end MoulinCores.Wire.First

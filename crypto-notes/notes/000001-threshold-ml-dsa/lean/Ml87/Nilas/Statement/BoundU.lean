import Ml87.Nilas.Statement.Bound
import Ml87.Nilas.Statement.Boxed
import Ml87.ShortLived.Statement.Many
-- A copy of `Nilas.Statement.BoundU` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Nilas: Theorem B, with one term of MLWE-G for each Offer

**The claim.** In the game of `Nilas.Bound`, with its win and its adaptive corruption, the chance of a forgery is at most the
forgeries of identity keys and MSIS as there, the terms for the hashes, `U` terms of MLWE with the secret `D_σ₀` (MLWE-G, an
assumption of its own for each `σ₀`; the rows take (6.1, 3.3)), and `R n` terms of ML-DSA-87's own SelfTargetMSIS, in its
two-call form, where the list of the adversary's output holds no key more than `R` times, the adversary's own keys included.
`R = 128` always holds, and `Nilas.Statement.FewU` gives `R = 1` for a verifier that holds a list of distinct keys. Each of
the `R n` terms comes with `U` times the loss of planting a key, `2^-190`, and small terms for equal keys and collisions stand
`128 n` times. A factor `stepFactor^U`, at most `1 + 2^-23` at the rows for `U ≤ 2^40`,
stands on the lattice terms. The places of one key on a list are kept apart since two of its runs may share a session, whose
key then holds two hidden shares. Lean counts calls and not work: each reduction from MLWE-G or SelfTargetMSIS makes `U` signers, and for each ideal one it
reads `cap` challenges ahead and draws `3840 (cap + 1)` exact Gaussians, so its work grows with `U`. The layer's searches (a known pad, a digest or hash that another run had, a rank
on a list) are written as tests of existence, and each is a lookup in a table of what the runs made or a pass over 128 places.

**The reductions.** A run's *rank* counts the places of its list, up to its own, that hold its key. A *group* is an identity
key with a rank. Its runs turn ideal one at a time, the latest first: an ideal run takes a uniform key vector and answers from
a signer of `ShortLived.Many` that holds no share of it. The step at Offer `u` pays MLWE-G once for all groups, since its
reduction plays the game itself up to Offer `u` and takes the group from that Offer. When all runs of a group are ideal, a win
of the group solves SelfTargetMSIS-87.

`toCoreU` is the one layer of all these reductions. It plays every run by the code of `Nilas.Steps.boxHost` on the late box
of `ShortLived.Veiled`, in which each opening is drawn when it is shown, but for the *targets*, the group's runs from
number `start` on: run `ℓ` takes its key and each session's value from signer `ℓ`, and writes the cell of each opening to fit.
The layer judges the game itself, on the key and the digests of the group's first run that finished on the certified
vouch. A flag keeps the first of two events. The game is *lost* with the box, at a corruption of the group's party, if a
target ends on another key than its signer, or if two runs are twins. A *clash*, a target's digest that another run of the
group had, counts as a win, and is paid at the end. -/
noncomputable section
namespace Nilas.U
open Common ShortLived Classical Function Nilas.Plan Nilas.Steps
variable (P : Params) (I : SigScheme Bytes fun _ => Out) (U : ℕ)

/-! ## The calls of the layer -/
/-- The private points: the protocol's own, and the digest of each opening and the pad of each digest. -/
abbrev Local := Point I.PK P.b ⊕ (Label × Seed ⊕ Label × Dig)
abbrev Local.Ans : Local P I → Type := Two Point.Ans (Veiled.Cell Seed Dig (Label.Pd P.b))
def Local.law : (z : Local P I) → PMF (Local.Ans P I z) | .inl x => Point.law x | .inr c => Veiled.Cell.law c
abbrev Low := Prog (Many.Move (Pad P.b) (Mat × Pad P.b) ⊕ Local P I) (Two Many.Move.Reply (Local.Ans P I))
def many (x : Many.Move (Pad P.b) (Mat × Pad P.b)) : Low P I x.Reply := call (R := Two Many.Move.Reply (Local.Ans P I)) (.inl x)
def side (z : Local P I) : Low P I (Local.Ans P I z) := call (R := Two Many.Move.Reply (Local.Ans P I)) (.inr z)
/-- `H` is that of `ShortLived.Many`, and the protocol's other points are private. -/
def point : (x : Point I.PK P.b) → Low P I x.Ans
  | .h y => many P I (.hash y)
  | x => side P I (.inl x)
/-- The state of the late box. -/
abbrev Box := Veiled.Late (Handle P U) Seed Dig Pair (Label.Pd P.b)
/-- Code of the game on the late box, where commitments under the handles `J` draw their secrets when they are shown. -/
def boxed (J : Set (Handle P U)) {α : Type} (p : Steps.Boxed P I U α) (b : Box P U) : Low P I (α × Box P U) :=
  p.serve (fun x b => match x with
    | .inl c => (Veiled.lateHost J c b).via fun z => side P I (.inr z)
    | .inr x => (·, b) <$> point P I x) b

/-! ## What a target reads and writes -/
variable {U}
/-- The pad of a digest under a label: that of a known commitment, or else the table's. -/
def padOf (b : Box P U) (x : Label) (d : Dig) : Low P I (x.Pd P.b) :=
  @dite _ (∃ pad, ⟨x, d, pad⟩ ∈ b.known) (Classical.dec _) (fun h => pure h.choose) fun _ => side P I (.inr (.inr (x, d)))
/-- The sum of the other places' turned pads. -/
def othersShare (b : Box P U) (h : Dig) (S : List ℕ) (ds : List Dig) (g : Fin 128 → ZMod 512) (place : ℕ) : Low P I (Vec 8 Fq) := do
  let pads ← ((S.zip ds).zipIdx).mapM fun x => if x.2 = place then pure 0 else
    (rot (turn g x.2) ·) <$> padOf P I b (.share h x.1.1) x.1.2
  pure pads.sum
def othersNonce (b : Box P U) (kid : Dig) (S : List ℕ) (ds : List Dig) (g : Fin 128 → ZMod 512) (place : ℕ) : Low P I (Pad P.b) := do
  let pads ← ((S.zip ds).zipIdx).mapM fun x => if x.2 = place then pure 0 else
    (rot (turn g x.2) ·) <$> padOf P I b (.nonce kid x.1.1) x.1.2
  pure pads.sum
variable {P}
/-- The body of run `ℓ`'s share, and of its nonce `k`, while they are not shown. -/
def shareBody (b : Box P U) (ℓ : ℕ) : Vec 8 Fq := match (handle P U ℓ 0).bind b.made with
  | some ⟨.share .., _, body, _⟩ => body
  | _ => 0
def nonceBody (b : Box P U) (ℓ k : ℕ) : Pad P.b := match (handle P U ℓ (k + 1)).bind b.made with
  | some ⟨.nonce .., _, body, _⟩ => body
  | _ => 0
variable (P)
/-- A target shows commitment `k` of run `ℓ`: the opening is drawn, and its cell takes the digest `d` with the given pad. -/
def showAs (b : Box P U) (ℓ k : ℕ) (x : Label) (d : Dig) (pad : x.Pd P.b) : Low P I (Seed × Box P U) := do
  let n ← sample (unif Seed)
  let made := (handle P U ℓ k).elim b.made fun h => update b.made h none
  pure (n, ⟨b.used, made, ⟨x, d, pad⟩ :: b.known, b.noted, update b.cells (x, n) (some (d, pad)), b.lost⟩)

/-! ## The runs -/
/-- The rank of place `i`: the places up to `i` that hold its key. -/
def rank {IK : Type} (L : Committee IK) (i : ℕ) : ℕ := ((Finset.Icc 1 i).filter fun j => L.key j = L.key i).card
variable {P I} in
/-- Two runs have one hash for different lists, or one key id under different hashes. A table of the runs' hashes and key ids
finds them. -/
def Twins (G : State P I) : Prop := ∃ ℓ ℓ' r r', G.runs ℓ = some r ∧ G.runs ℓ' = some r' ∧
  ((r.h = r'.h ∧ r.L ≠ r'.L) ∨ ∃ o o', r.opened = some o ∧ r'.opened = some o' ∧ o.kid = o'.kid ∧ r.h ≠ r'.h)
inductive Flag | fair | lost | clash
variable (U) in
/-- The game's state, the box, the group, and for each run its signer's key, the slot of each nonce and the digest of each
slot; and the flag. -/
structure Desk where
  (s : Held P I) (b : Box P U) (grp : Option (ℕ × ℕ)) (keys : ℕ → Option (Vec 8 Fq)) (slots : ℕ → ℕ → ℕ)
  (mus : ℕ → ℕ → Option Bytes) (flag : Flag)
variable {P I}
/-- Run `ℓ` is a run of the group. -/
def Desk.InGroup (d : Desk P I U) (ℓ : ℕ) : Prop := ∃ r, d.s.2.runs ℓ = some r ∧ d.grp = some (r.p, rank r.L r.i)
/-- The first event stands. -/
def Desk.raise (d : Desk P I U) (c : Prop) (f : Flag) : Desk P I U := if d.flag = .fair ∧ c then { d with flag := f } else d
/-- The desk after a step that left the game's state `s` and the box `b`. -/
def Desk.after (d : Desk P I U) (s : Held P I) (b : Box P U) : Desk P I U := 
  Desk.raise { d with s := s, b := b } (b.lost ∨ Twins s.2) .lost
/-- A Reveal of nonce `n` that passed takes slot `k` of run `ℓ`, and its digest is kept. For a target, a digest that another
run of the group had is a clash. -/
def Desk.record (d : Desk P I U) (target : Prop) (ℓ n k : ℕ) : Desk P I U :=
  let mu := (((d.s.2.runs ℓ).bind (·.nonces n)).bind (·.bound)).map (·.mu)
  Desk.raise { d with slots := update d.slots ℓ (update (d.slots ℓ) n k), mus := update d.mus ℓ (update (d.mus ℓ) k mu) }
    (target ∧ ∃ ℓ' k', ℓ' ≠ ℓ ∧ d.InGroup ℓ' ∧ mu.isSome ∧ d.mus ℓ' k' = mu) .clash
variable (P I)
/-- The game's own code for a move. -/
def plain (J : Set (Handle P U)) (x : Move P I) (d : Desk P I U) : Low P I (x.Reply × Desk P I U) :=
  (fun r => (r.1.1, d.after r.1.2 r.2)) <$> boxed P I U J (Steps.boxHost P I U x d.s) d.b
/-- A target's Open: its signer's key is the image of a share plus what the requests and the other places fix. -/
def openTarget (ℓ : ℕ) (S : List ℕ) (ds : List Dig) (salt : Salt) (sum : Vec 8 Fq) (terms : Terms) (r : Run I.PK P.b)
    (d : Desk P I U) : Low P I (Except Abort Seed × Desk P I U) := do
  let y ← boxed P I U ∅ ((«open» P S ds salt sum terms r).via (routeOwn P I U)) d.b
  match y.1.1, y.1.2.opened with
  | .ok _, some o => do
    let b ← (·.2) <$> boxed P I U ∅ (notes P I U (.share r.h) S ds) y.2
    let g := turn o.r (r.place S)
    let off := sum - (← othersShare P I b r.h S ds o.r (r.place S)) - rot g (shareBody b ℓ)
    let t ← many P I (.signer ℓ (.key g off))
    let z ← showAs P I b ℓ 0 (.share r.h r.i) r.cm (shareBody b ℓ - rot (-g) (t.getD 0 - off))
    pure (.ok z.1, Desk.after { d with keys := update d.keys ℓ t } (d.s.put ℓ { y.1.2 with op := z.1 }) z.2)
  | e, _ => pure (e, d.after (d.s.put ℓ y.1.2) y.2)
/-- A target's Reveal: its signer opens the next slot on the message and shows the value of the nonce. -/
def revealTarget (ℓ n : ℕ) (salt : Salt) (ds : List Dig) (sum : Pad P.b) (ctx M : Bytes) (r : Run I.PK P.b)
    (d : Desk P I U) : Low P I (Except Abort Seed × Desk P I U) := do
  let a := d.s.1.1
  let y ← boxed P I U ∅ ((reveal P a n salt ds sum ctx M r).via (routeOwn P I U)) d.b
  match y.1.1, y.1.2.opened, y.1.2.nonces n with
  | .ok _, some o, some ⟨w, _, cm, some β⟩ => do
    let b ← (·.2) <$> boxed P I U ∅ (notes P I U (.nonce o.kid) o.S ds) y.2
    let g := turn β.g (r.place o.S)
    let off := sum - (← othersNonce P I b o.kid o.S ds β.g (r.place o.S)) - rot g (nonceBody b ℓ n)
    let x ← many P I (.signer ℓ (ShortLived.Move.«open» r.count (formatted ctx M) g (a.2, off)))
    let z ← showAs P I b ℓ (n + 1) (.nonce o.kid r.i) cm (nonceBody b ℓ n - rot (-g) (x.getD 0))
    let log := match y.1.2.vouch a with
      | some v => (r.p, v, formatted ctx M) :: d.s.2.log
      | none => d.s.2.log
    let r' : Run I.PK P.b := { y.1.2 with nonces := update y.1.2.nonces n (some ⟨w, z.1, cm, some β⟩) }
    pure (.ok z.1, (d.after (Held.put (d.s.1, { d.s.2 with log := log }) ℓ r') z.2).raise (x = none) .lost)
  | e, _, _ => pure (e, d.after (d.s.put ℓ y.1.2) y.2)
/-- **The host.** If no group is set, Offer number `pick` sets it. The targets are the group's runs from number `start` on.
The other runs defer the handles `J`, which are none in the claim. -/
def host (J : Set (Handle P U)) (pick start : ℕ) : (x : Move P I) → Desk P I U → Low P I (x.Reply × Desk P I U)
  | .point x, d => (fun r => (r.1, d)) <$> boxed P I U ∅ (Steps.route P I U x) d.b
  | .offer p L i, d =>
    let grp := if d.grp = none ∧ d.s.2.next = pick then some (p, rank L i) else d.grp
    (fun r => (r.1, if r.1.isOk then { r.2 with grp := grp } else r.2)) <$>
      plain P I (if start ≤ d.s.2.next ∧ grp = some (p, rank L i) then Set.univ else J) (.offer p L i) d
  | .open ℓ S ds salt sum terms, d => match d.s.2.runs ℓ with
    | some r => if start ≤ ℓ ∧ d.InGroup ℓ ∧ r.p ∉ d.s.2.corrupt then openTarget P I ℓ S ds salt sum terms r d
      else plain P I J (.open ℓ S ds salt sum terms) d
    | none => plain P I J (.open ℓ S ds salt sum terms) d
  | .commit ℓ, d => plain P I (if start ≤ ℓ ∧ d.InGroup ℓ then Set.univ else J) (.commit ℓ) d
  | .finish ℓ ops, d => (fun r => (r.1, r.2.raise (start ≤ ℓ ∧ d.InGroup ℓ ∧
      ∃ t, (r.2.s.2.runs ℓ).bind (·.key) = some t ∧ d.keys ℓ ≠ some t) .lost)) <$> plain P I J (.finish ℓ ops) d
  | .reveal ℓ n salt ds sum ctx M, d => match d.s.2.runs ℓ with
    | some r => (fun y => (y.1, if y.1.isOk then y.2.record (start ≤ ℓ ∧ d.InGroup ℓ) ℓ n r.count else y.2)) <$>
      if start ≤ ℓ ∧ d.InGroup ℓ ∧ r.p ∉ d.s.2.corrupt then revealTarget P I ℓ n salt ds sum ctx M r d
      else plain P I J (.reveal ℓ n salt ds sum ctx M) d
    | none => plain P I J (.reveal ℓ n salt ds sum ctx M) d
  | .answer ℓ n ops, d => do
    let y ← plain P I J (.answer ℓ n ops) d
    if start ≤ ℓ ∧ d.InGroup ℓ ∧ y.1.isOk then do
      let z ← many P I (.signer ℓ (.answer (d.slots ℓ n)))
      pure (z.elim (.error .budget) .ok, y.2)
    else pure y
  | .corrupt p, d => (fun r => (r.1, r.2.raise (d.grp.map (·.1) = some p) .lost)) <$> plain P I J (.corrupt p) d
  | .other p ctx M, d => plain P I J (.other p ctx M) d
/-- The groups: each identity key with each rank, which is at most 128 on a well-formed list. -/
def groups (n : ℕ) : Finset (ℕ × ℕ) := Finset.range n ×ˢ Finset.Icc 1 128
variable {I} in
/-- The output's signatures, if the group's rank stands on the output's list. A run that finished on the certified vouch has
that list, but for a collision of hashes. -/
def shown (o : Output I) (grp : Option (ℕ × ℕ)) : List Sig :=
  if o.L.Ok ∧ ∃ j, (o.L.key j).isSome ∧ grp.map (·.2) = some (rank o.L j) then o.sigs else []
/-- **The verdict**, with the run that it names and the adversary's message and signatures. -/
def last (n : ℕ) (o : Output I) (d : Desk P I U) : Low P I (Prop × ℕ × Bytes × List Sig) := do
  let a := d.s.1.1
  let h ← side P I (.inl (.list o.L))
  let named := (List.range U).find? fun ℓ => d.InGroup ℓ ∧
    (d.s.2.runs ℓ).bind (Run.vouch a) = some ⟨h, o.c.S, o.c.pk a, o.c.terms⟩
  let out := (formatted o.ctx o.M, shown o d.grp)
  let win ← (winsWith (signer P) call a out (named.bind fun ℓ => (d.s.2.runs ℓ).bind (·.key))
    fun k => (d.mus (named.getD 0) k).map (⟨·, 0, 0, 0⟩)).via fun y => many P I (.hash y)
  pure ((∃ g ∈ groups n, d.grp = some g) ∧ (d.flag = .clash ∨ d.flag = .fair ∧ win), named.getD 0, out)
variable (U)
/-- The first step makes one signer for each Offer and draws the identity keys on `H`. -/
def first (n : ℕ) (grp : Option (ℕ × ℕ)) (a : Rho × Mat) : Low P I (((Rho × Mat) × List I.PK) × Desk P I U) := do
  let _ ← each U fun _ => many P I .new
  let keys := List.ofFn (← each n fun _ => I.keygen.via fun y => many P I (.hash y))
  pure ((a, keys.map (·.1)), ⟨((a, keys), ⟨keys, [], fun _ => none, 0, []⟩), ⟨[], fun _ => none, [], [], fun _ => none, False⟩,
    grp, fun _ => none, fun _ _ => 0, fun _ _ => none, .fair⟩)
/-- The layer. -/
def layer (n : ℕ) (J : Set (Handle P U)) (grp : Option (ℕ × ℕ)) (pick start : ℕ) :
    Layer ((Rho × Mat) × List I.PK) (Move.Reply (P := P) (I := I)) (Output I) (Rho × Mat)
      (Many.Move.Reply (X := Pad P.b) (Off := Mat × Pad P.b)) (Prop × ℕ × Bytes × List Sig) :=
  ⟨Desk P I U, Local P I, Local.Ans P I, Local.law P I, first P I U n grp, host P I J pick start, last P I n⟩
/-- **The adversary of `ShortLived.Many`.** With `grp = none`, Offer number `u` sets the group; the targets begin at run `u`. -/
def toCoreU (n : ℕ) (grp : Option (ℕ × ℕ)) (u : ℕ) (𝒜 : Adversary P I) : Many.Judged (signer P) :=
  (layer P I U n ∅ grp u u).run 𝒜

/-! ## The claims -/
variable {P I} in
/-- The list of each output, if well formed, holds no key more than `R` times. This always holds with `R = 128` (`Ranked128`). -/
def Ranked (R : ℕ) (𝒜 : Adversary P I) : Prop := ∀ i, Leaves (fun o => o.L.Ok → ∀ k, o.L.keys.count k ≤ R) (𝒜 i)
def Ranked128 : Prop := ∀ (P : Params) (I : SigScheme Bytes fun _ => Out) (𝒜 : Adversary P I), Ranked 128 𝒜
variable [Inhabited I.Sig] (W : Widths) (σ0 : ℝ × ℝ) (eS μ : ℝ)
/-- The lattice terms, with `set` for the points that one step sets and `hash` for the collisions at the end of one group.
MLWE-G stands once for each Offer, with the factors of the steps before it and of its own step before the swap. SelfTargetMSIS-87 and the term for planting stand
once for each group of rank at most `R`, `R n` times at most; the terms for equal keys and collisions once for each group. -/
def lattices (n R : ℕ) (𝒜 : Adversary P I) (set hash : ℝ) : ℝ :=
  ∑ u ∈ Finset.range U, Many.stepFactor (signer P) eS ^ (U - 1 - u) *
      (set + Many.preFactor (signer P) eS * Many.mlweG σ0 (Many.toKeyT W σ0 U u (toCoreU P I U n none u 𝒜))) +
    Many.stepFactor (signer P) eS ^ U * (∑ g ∈ (groups n).filter (·.2 ≤ R),
      (World.rom.stmsis87 (Many.toSisMany W U (toCoreU P I U n (some g) 0 𝒜).out) + U * Ladder.World.plantLoss World.rom) +
      128 * n * (U ^ 2 / 2 ^ 15357 + hash))
/-- The classical bound, with `N` calls of the oracles in all. -/
def classicalSide (n R q qS w qI : ℕ) (𝒜 : Adversary P I) : ℝ :=
  let N := calls P n q qS w qI
  outside P I n w 𝒜 + N * (2 * N + handles P U) / 2 ^ 512 + handles P U * (N + handles P U) / 2 ^ 384 +
    lattices P I U W σ0 eS n R 𝒜 (P.cap * (2 * Many.calls (signer P) U N 0 + 4 * P.cap + 4) * μ)
      ((Many.calls (signer P) U N w : ℝ) ^ 2 / 2 ^ 512)
/-- The bound under the rules `v` on oracles, in the shape of `Nilas.rulesSide`, with one more use of the rule on collisions, for
twins. The rules `v'` have passed through the layer. The terms of MLWE-G are signed, but their sum with the other terms of `lattices` under
the root bounds a probability, so it is not negative. -/
def rulesSide (n R qS w qI : ℕ) (𝒜 : Adversary P I) (v : Rules) : ℝ :=
  let m := Nilas.own P n qS w qI
  let v' := v.under (fun k => max k 2) m
  outside P I n w 𝒜 + 3 * v.collide 1 m (1 / 2 ^ 512) + handles P U ^ 2 / 2 ^ 385 +
    (√(lattices P I U W σ0 eS n R 𝒜
        (P.cap * (U * P.cap) * μ + v'.set 1 (5 * U * P.cap + 4 * P.cap + 4) P.cap (P.cap * μ))
        (v'.collide 1 (5 * U * P.cap + 2) (1 / 2 ^ 512) + max 0 (v'.search 1 (5 * U * P.cap + 2) (U / 2 ^ 512))) +
      v.hideE 1 m (handles P U / 2 ^ 384) + v.factor 1 m (2 ^ 512) + m * handles P U / 2 ^ 512) +
      v.hideX 1 m (handles P U / 2 ^ 384)) ^ 2
/-- **Theorem B.** Nilas is unforgeable, in the game of `Nilas.Bound`, against classical adversaries. Among the lattice
problems only MLWE-G stands once for each Offer. -/
def Bound : Prop := ∀ (P : Params) (I : SigScheme Bytes fun _ => Out) [Inhabited I.Sig] (W : Widths) (σ0 : ℝ × ℝ)
  (eS μ : ℝ) (n R q qS U w qI : ℕ) (𝒜 : Adversary P I), (signer P).Fit W eS μ → Many.Splits (signer P) W σ0 →
  Bounded I qI → Counted P I 𝒜 q qS U w → Ranked R 𝒜 → chance P I n 𝒜 ≤ classicalSide P I U W σ0 eS μ n R q qS w qI 𝒜
/-- **Theorem B, under the rules on oracles.** -/
def BoundRules : Prop := ∀ (P : Params) (I : SigScheme Bytes fun _ => Out) [Inhabited I.Sig] (W : Widths) (σ0 : ℝ × ℝ)
  (eS μ : ℝ) (n R qS U w qI : ℕ) (𝒜 : Adversary P I) (v : Rules), (signer P).Fit W eS μ → Many.Splits (signer P) W σ0 →
  Bounded I qI → Moves P I 𝒜 qS U w → Ranked R 𝒜 → v.Bounds Move.isOracle 𝒜 →
  chance P I n 𝒜 ≤ rulesSide P I U W σ0 eS μ n R qS w qI 𝒜 v
end Nilas.U

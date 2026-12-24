import Block.Statement.Scheme
import Block.Statement.Wide
import Block.Engine.Statement
import Block.Joined.Layout.Outputs
import Block.Joined.Layout.Placing
import MoulinUnaided.Statement.Outputs
/-! # From the engine's outputs to the shares of the scheme with blocks

The engine ends with rows: for each mask the opened tie `value - mask`, and shares of the mask, of the row's key and of their
product. Each party turns its shares into shares of the values and of their tags by the public linear map of
`MoulinUnaided.Statement.Outputs`. The claim is that the functionality's new draw then gives each honest party what the ideal preprocessing
of `Block.Statement.Prep` gives it, for names that the adversary's account fixes and, in a block, for the public signs that
the program read. Parts that no step reads are set to 0: the key rows in key generation, the test bits and the rows for `t~` in a
resharing, and points at parties that receive none. So are the parts of void attempts, which only the loading message reads. All blocks take one parameter set, whatever the number of signers. -/
noncomputable section
namespace Block.Joined
open Common Common.Threshold Moulin MoulinUnaided Finset Classical
open MoulinBlock.Engine (Outputs Account Secrets Results prior Consistent honestPart)
open MoulinUnaided.Joined (held keyRow auth coefficients attempt rowOf)
open MoulinUnaided.Join (upPlaces upMv)
open MoulinTracked.Signer (Kit lines18)
export MoulinTracked.Signer (Slot)
open Block.Joined.Layout (unlisted opened coinOf entryFrom moveFrom teeFrom blockFrom kindOf placing Lab)

/-! ## The parameter set -/
/-- The scales and lifts, the window and the dithers. -/
class Params where (size : Size) (lo hi : ℕ) (d₁ d₂ : ℕ × ℕ)
/-- Lines in 18 directions with this set. -/
@[reducible] instance kit [p : Params] : Kit := { lines18 with size := p.size, lo := p.lo, hi := p.hi, d₁ := p.d₁, d₂ := p.d₂ }
/-- The two sets of the specification: for up to 40 signers (key set 5), and for up to 128 (key set 6). -/
@[reducible] def Params.small : Params := ⟨lines18.size, lines18.lo, lines18.hi, lines18.d₁, lines18.d₂⟩
@[reducible] def Params.large : Params := ⟨wide18.size, wide18.lo, wide18.hi, wide18.d₁, wide18.d₂⟩
variable [p : Params]

/-! ## Committees that are fixed ahead -/
/-- The engine counts a party once for each committee. Membership `j` belongs to the committee `home j` and to the party `card j`. -/
structure Members where (n : ℕ) (home card : Fin n → ℕ) (T : ℕ → ℕ)
namespace Members
variable (Z : Members) (C : Finset ℕ) (R : ℕ)
def com (ρ : ℕ) : Committee τ := ⟨Z.T ρ, ({j | Z.home j = ρ} : Finset _).image Z.card, ρ⟩
/-- The engine's setup, for the corrupt parties `C` and at most `R` tosses. A point is the rank in the committee. -/
abbrev setup : Engine.Setup :=
  ⟨Z.n, R, 0, 0, 0, {j | Z.card j ∈ C}, Z.home, fun j => rank (Z.com (Z.home j)).parties (Z.card j), Z.T⟩
/-- Memberships of a committee follow the order of the parties, and each committee is fit or empty. -/
def Ok : Prop := (∀ i j, Z.home i = Z.home j → i < j → Z.card i < Z.card j) ∧
  ∀ ρ, Fit (· ∈ C) (Z.com ρ) ∨ (Z.com ρ).parties = ∅ ∧ 2 ≤ Z.T ρ ∧ Z.T ρ ≤ 128
/-- The membership of party `i` in the set `S`. -/
def member (S : Finset (Fin Z.n)) (i : ℕ) : Option (Fin Z.n) := (S.filter (Z.card · = i)).min
end Members
variable {Z : Members} {C : Finset ℕ} {R : ℕ}
abbrev Job (Z : Members) (C : Finset ℕ) (R : ℕ) := MoulinBlock.Engine.Task (Z.setup C R)
/-- The scheme's task for the engine's task, where the coordinator names the key of the stored share and `k` is the coin. -/
def taskOf (key : Key) (k : kit.Pub) (t : Job Z C R) : Task := match t.kind with
  | .make ρ => .keygen (Z.com ρ)
  | .batch S home old _ => .batch old ⟨key, Z.com home⟩ (S.image Z.card) k
  | .hand S home old ρ => .reshare old ⟨key, Z.com home⟩ (S.image Z.card) (Z.com ρ)
/-- The specification's program and placing for each task. Key generation reads the caps of the key test, which both rows share. -/
def layout (t : Job Z C R) : MoulinBlock.Engine.Layout (Z.setup C R) :=
  (placing (kindOf t)).layout (kindOf t) (rowOf (if t.kind matches .batch .. then p.size else .large)) t.to

/-! ## The linear map on a party's shares -/
section
variable (first : Bool) (t : Job Z C R) (sh : Lab → Fp) (f : Layout.Out → Fp)
/-- The shares for key generation or resharing, from the opened values `sh` and the shares `f` of the outputs. -/
def keyingOf : KeyingShare := let m := moveFrom sh f; match t.kind with
  | .make _ => (0, 0, fun g => held first (m.tie g), fun g => held first (m.ω g), held first (teeFrom sh f).bits,
      fun g => held first ((teeFrom sh f).tz g))
  | .hand .. => (auth (entryFrom sh f).k, fun b => keyRow first ((entryFrom sh f).key b), fun g => held first (m.tie g),
      fun g => held first (m.ω g), 0, 0)
  | .batch .. => 0
/-- The attempts of a block that are not void. -/
def attemptsOf (a : Slot) : Option (Box.Attempt Fp) := match t.kind with
  | .batch .. => (blockFrom sh f).attempts a
  | _ => none
def batchOf : BatchShare := match t.kind with
  | .batch .. => (auth (entryFrom sh f).k, fun b => keyRow first ((entryFrom sh f).key b),
      fun a => (attemptsOf t sh f a).elim 0 (attempt first))
  | _ => 0
/-- The attempts that may be used, and the public part of each nonce. -/
def Live (a : Slot) : Prop := (attemptsOf t sh 0 a).isSome
def pubOf (a : Slot) : Vec 5 Fp × Vec 6 Fp := (attemptsOf t sh 0 a).elim 0 fun y =>
  (fun k => coefficients y.test.tie (.inl (.inl k)), fun k => coefficients y.test.tie (.inl (.inr k)))
/-- A receiver's points. In key generation the opened difference of the key vector and the dealt mask is added. -/
def dealtOf (x : Engine.Dealt) : Dealt :=
  (auth fun p => upPlaces x.1 (.inl p) + match t.kind with | .make _ => sh (.Δ p) | _ => 0, upMv x.2)
end

/-! ## What an honest party gets -/
/-- What the coordinator names when a session passes: its number, the key of the stored share, the pads of corrupt parties
and the sum of all pads. -/
structure Entry where (sid : ℕ) (key : Key) (pads : ℕ → Pads) (padSum : Pads)
/-- Sets to 0 what no step reads, and the parts of void attempts, for which the loading message then holds 0. -/
def trim (t : Task) (live : Slot → Prop) (receives : Prop) (x : Fetched) : Fetched :=
  { x with
    keying := match t with
      | .keygen _ => (0, 0, x.keying.2.2)
      | _ => (x.keying.1, x.keying.2.1, x.keying.2.2.1, x.keying.2.2.2.1, 0, 0)
    batch := (x.batch.1, x.batch.2.1, fun a => if live a then x.batch.2.2 a else 0)
    pads := (fun a => if live a then x.pads.1 a else 0, x.pads.2)
    dithers := fun a => if live a then x.dithers a else 0
    pub := fun a => if live a then x.pub a else 0
    dealt := if receives then x.dealt else 0 }
/-- Keeps the parts of the honest parties of a session. -/
def kept (C : Finset ℕ) (t : Task) (live : Slot → Prop) (f : ℕ → Fetched) (i : ℕ) : Fetched :=
  if i ∉ C ∧ (i ∈ t.S ∨ ∃ c ∈ t.receivers, i ∈ c.parties) then trim t live (∃ c ∈ t.receivers, i ∈ c.parties) (f i) else default
/-- The dithers of `i₀`. -/
def dithers : Task → PMF (Slot → Pair)
  | .batch .. => each kit.m fun _ => dither kit.d₁ kit.d₂
  | _ => pure 0
/-- What the parties get from the outputs `e`. Pads are ideal as in `Prep`, and each party draws its dithers. -/
def handed (v : Entry) (e : Outputs (Z.setup C R)) : PMF (ℕ → Fetched) := do
  let t := taskOf v.key (coinOf e.told) e.t; let sh := opened e.told
  let rest := deliver (· ∈ C) t ⟨0, 0, 0, v.pads, v.padSum, 0, 0⟩ ⟨0, 0, 0, ← dithers t⟩ (← Extra.law)
  pure (kept C t (Live e.t sh) fun i => let j := Z.member e.t.old i; let first (j) : Bool := ∀ i ∈ e.t.old, j ≤ i
    ⟨j.elim 0 fun j => keyingOf (first j) e.t sh (unlisted (e.shares j)), j.elim 0 fun j => batchOf (first j) e.t sh (unlisted (e.shares j)),
      if e.t.to.isSome then j.elim 0 fun j => upMv (e.wide j) else 0, (rest i).pads, (rest i).dithers,
      (Z.member e.t.new i).elim 0 fun j => dealtOf e.t sh (e.given j), pubOf e.t sh⟩)

/-! ## The names that an account fixes -/
/-- Each party's shares on the named secrets `u`. The coordinator's part is the true value less all shares, and a receiver's
named point is its point less the part of the value at 0. -/
def names (v : Entry) (a : Account (Z.setup C R)) (u : Secrets) (out : Results) : Named :=
  let e := a.entry u out; let sh := opened out.told; let first (j) : Bool := ∀ i ∈ a.t.old, j ≤ i
  let true' := unlisted (out.held.map fun f => f.on (a.L.exact u.1) + f.2)
  let keying (i) := (Z.member a.t.old i).elim 0 fun j => keyingOf (first j) a.t sh (unlisted (e.shares j))
  let batch (i) := (Z.member a.t.old i).elim 0 fun j => batchOf (first j) a.t sh (unlisted (e.shares j))
  let S := a.t.old.image Z.card
  { keying := fun | some i => keying i | none => keyingOf true a.t sh true' - ∑ i ∈ S, keying i
    batch := fun | some i => batch i | none => batchOf true a.t sh true' - ∑ i ∈ S, batch i
    wide i := if a.t.to.isSome then (Z.member a.t.old i).elim 0 fun j => upMv (e.wide j) else 0
    pads := v.pads, padSum := v.padSum, pub := pubOf a.t sh
    dealt i := a.t.to.elim 0 fun ρ => (Z.member a.t.new i).elim 0 fun j => dealtOf a.t sh (e.given j) -
      (vanish Fp (Z.com ρ) (· ∈ C) i • (dealtOf a.t sh (a.zero u)).1, vanish Fq (Z.com ρ) (· ∈ C) i • (upMv fun l => (u.2.2.2 l : Fq))) }
/-- **The programs on the engine give ideal preprocessing.** On a consistent account, the functionality's new draw gives the
honest parties what `Prep` delivers for these names. In key generation the key has the distribution of FIPS 204, and in a block
the nonces come from uniform secret signs under the public signs in the outputs. -/
def Gives : Prop := ∀ [Params] (Z : Members) (C : Finset ℕ) (R : ℕ) (v : Entry) (coins) (a : Account (Z.setup C R)) u out (s₀ : Pair),
  Z.Ok C → Consistent layout coins a u out → let t := taskOf v.key (coinOf out.told) a.t
  ((given prior (a.Agrees u)).bind fun u' => handed v (honestPart (a.entry u' out))) = do
    let s ← match t with | .keygen _ => Stock.key | _ => pure s₀
    pure (kept C t (Live a.t (opened out.told)) (deliver (· ∈ C) t (names v a u out) (← totals s t) (← Extra.law)))
/-- The right side of `Gives`, as a sampler that needs no conditioning. -/
def redrawn (v : Entry) (a : Account (Z.setup C R)) (u : Secrets) (out : Results) : PMF (ℕ → Fetched) :=
  let t := taskOf v.key (coinOf out.told) a.t; do
  let s ← match t with | .keygen _ => Stock.key | _ => pure 0
  pure (kept C t (Live a.t (opened out.told)) (deliver (· ∈ C) t (names v a u out) (← totals s t) (← Extra.law)))
/-- **Shares add up.** If the coordinator adds nothing, the parties' shares sum to the true values. If it adds no error to
the dealt values, the receivers' points lie on one polynomial of degree below `T` through the dealt value at 0. -/
def AddsUp : Prop := ∀ [Params] (Z : Members) (C : Finset ℕ) (R : ℕ) (v : Entry) (coins) (a : Account (Z.setup C R)) u out,
  Z.Ok C → Consistent layout coins a u out → let sh := opened out.told
  (a.σ none = 0 → (names v a u out).keying none = 0 ∧ (names v a u out).batch none = 0) ∧
  ∀ ρ ∈ a.t.to, ∃ c : ℕ → Dealt, ∀ j, a.off j = 0 → let x := rank (Z.com (Z.home j)).parties (Z.card j)
    dealtOf a.t sh (a.holds u j) = dealtOf a.t sh (a.zero u) +
      ∑ e ∈ range (Z.T ρ - 1), ((x : Fp) ^ (e + 1) • (c e).1, (x : Fq) ^ (e + 1) • (c e).2)
end Block.Joined

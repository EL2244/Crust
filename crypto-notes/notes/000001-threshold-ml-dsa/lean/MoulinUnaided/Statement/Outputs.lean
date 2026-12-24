import MoulinUnaided.Statement.Scheme
import MoulinUnaided.Statement.Engine
import MoulinUnaided.Layout.Outputs
import MoulinUnaided.Layout.Placing
import MoulinUnaided.Layout.Join
/-! # From the engine's outputs to the shares of the scheme

The engine ends with rows: for each mask the opened tie `value - mask`, and shares of the mask, of the row's key and of their
product. Each party turns its shares into shares of the values and of their tags by one public linear map. The claim is that
the functionality's new draw then gives each honest party what the ideal preprocessing of `Prep` gives it, for names that
the adversary's account fixes. Parts that no step reads are set to 0: the key rows in key generation, the test bits and the
rows for `t~` in a resharing, and points at parties that receive none. So are the parts of attempts that are void or lie past the last block, which only the loading message reads.
The claim speaks of the functionality's own draw, wide masks included, where `OnEngine` speaks of its part modulo `P`. A batch
takes the small parameter set up to 40 signers, as the specification does. -/
noncomputable section
namespace MoulinUnaided.Joined
open Common Common.Threshold Moulin Finset Classical
open Moulin.Engine (Outputs Account Secrets Results Layout prior)
open MoulinUnaided.Layout (unlisted entryFrom moveFrom teeFrom batchFrom kindOf placing Lab)
open MoulinUnaided.Join (upPlaces upMv)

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
abbrev Job (Z : Members) (C : Finset ℕ) (R : ℕ) := Engine.Task (Z.setup C R)
/-- The parameter set follows the number of signers. -/
def sizeOf (n : ℕ) : Size := if n ≤ 40 then .small else .large
def rowOf : Size → Proof.Row | .small => Proof.Class.c32.row | .large => Proof.Class.c128.row
/-- The scheme's task for the engine's task, where the coordinator names the key of the stored share. -/
def taskOf (key : Key) (t : Job Z C R) : Task := match t.kind with
  | .make ρ => .keygen (Z.com ρ)
  | .batch S home old _ => .batch old ⟨key, Z.com home⟩ (S.image Z.card) (sizeOf #S)
  | .hand S home old ρ => .reshare old ⟨key, Z.com home⟩ (S.image Z.card) (Z.com ρ)
/-- The specification's program and placing for each task. -/
def layout (t : Job Z C R) : Layout (Z.setup C R) :=
  (placing (kindOf t)).layout (kindOf t) (rowOf (match t.kind with | .batch S .. => sizeOf #S | _ => .large)) t.to

/-! ## The linear map on a party's shares -/
section
variable {ι : Type} (first : Bool)
/-- The share of a row's values. The least party adds the ties. -/
def values (r : Box.Row ι Fp) (k : ι) : Fp := r.mask k + if first then r.tie k else 0
/-- The shares of the key and of the tags of the values. -/
def tags (r : Box.Row ι Fp) : RowShare ι := (coords.symm r.key, fun k => coords.symm (r.prod · k) + r.tie k • coords.symm r.key)
def held (r : Box.Row ι Fp) : Held ι := ((tags r).1, fun k => el (values first r k), (tags r).2)
/-- A key row carries nine values, three to an element. -/
def keyRow (r : Box.Row ((Fin 3 ⊕ Fin 3) ⊕ Fin 3) Fp) : Held (Fin 3) :=
  let join (x : (Fin 3 ⊕ Fin 3) ⊕ Fin 3 → F) : Fin 3 → F :=
    ![∑ a, basis a * x (.inl (.inr a)), ∑ a, basis a * x (.inr a), ∑ a, basis a * x (.inl (.inl a))]
  ((held first r).1, join (held first r).2.1, join (held first r).2.2)
def auth (k : Box.Auth Fp) : Auth := (fun b => coords.symm (k.v b), coords.symm k.tk, fun b => coords.symm (k.tg b))
/-- The test row holds `x` and `u_m` in slots, and the scheme reads their coefficients. -/
def coefficients {S : Type} [AddCommGroup S] [Module Fp S] (v : TestMask → S) : TestMask → S :=
  Sum.elim (Sum.elim (Proof.intts (n := 5) fun k => v (.inl (.inl k))) (Proof.intts (n := 6) fun k => v (.inl (.inr k))))
    (Sum.elim (Proof.intt fun k => v (.inr (.inl k))) fun k => v (.inr (.inr k)))
def attempt (y : Box.Attempt Fp) : Shares AttemptRow.Mask × (TestMask → Fp) × (Fin 768 → Fp) :=
  ((fun | .digit g => tags (y.digit g) | .test => ((tags y.test).1, coefficients (tags y.test).2) | .cell => tags y.cell,
      coords.symm fun l => values first (y.cover (l.castLE (by decide))) (), fun j => ((tags (y.cover j)).1, (tags (y.cover j)).2 ())),
    coefficients (values first y.test), fun i => values first (y.digit ⟨i / 3, by omega⟩) ⟨i % 3, by omega⟩)
variable (t : Job Z C R) (sh : Lab → Fp) (f : Layout.Out → Fp)
/-- The shares for key generation or resharing, from the opened values `sh` and the shares `f` of the outputs. -/
def keyingOf : KeyingShare := let m := moveFrom sh f; match t.kind with
  | .make _ => (0, 0, fun g => held first (m.tie g), fun g => held first (m.ω g), held first (teeFrom sh f).bits,
      fun g => held first ((teeFrom sh f).tz g))
  | .hand .. => (auth (entryFrom sh f).k, fun b => keyRow first ((entryFrom sh f).key b), fun g => held first (m.tie g),
      fun g => held first (m.ω g), 0, 0)
  | .batch .. => 0
/-- The attempts of a batch that are not void. -/
def attemptsOf (a : Slot) : Option (Box.Attempt Fp) := match t.kind with
  | .batch _ _ _ K => (batchFrom sh f (K / 4)).attempts a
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
/-- Sets to 0 what no step reads, and the parts of attempts that are not live, for which the loading message then holds 0. -/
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
  | .batch _ _ _ k => Function.uncurry <$> each 8 fun _ => each 4 fun _ => k.dither
  | _ => pure 0
/-- What the parties get from the outputs `e`. Pads are ideal as in `Prep`, and each party draws its dithers. -/
def handed (v : Entry) (e : Outputs (Z.setup C R)) : PMF (ℕ → Fetched) := do
  let t := taskOf v.key e.t; let sh := unlisted e.told
  let rest := deliver (· ∈ C) t ⟨0, 0, 0, v.pads, v.padSum, 0, 0⟩ ⟨0, 0, 0, ← dithers t⟩ (← Extra.law t.size)
  pure (kept C t (Live e.t sh) fun i => let j := Z.member e.t.old i; let first (j) : Bool := ∀ i ∈ e.t.old, j ≤ i
    ⟨j.elim 0 fun j => keyingOf (first j) e.t sh (unlisted (e.shares j)), j.elim 0 fun j => batchOf (first j) e.t sh (unlisted (e.shares j)),
      if e.t.to.isSome then j.elim 0 fun j => upMv (e.wide j) else 0, (rest i).pads, (rest i).dithers,
      (Z.member e.t.new i).elim 0 fun j => dealtOf e.t sh (e.given j), pubOf e.t sh⟩)

/-! ## The names that an account fixes -/
/-- Each party's shares on the named secrets `u`. The coordinator's part is the true value less all shares, and a receiver's
named point is its point less the part of the value at 0. -/
def names (v : Entry) (a : Account (Z.setup C R)) (u : Secrets) (out : Results) : Named :=
  let e := a.entry u out; let sh := unlisted out.told; let first (j) : Bool := ∀ i ∈ a.t.old, j ≤ i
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
honest parties what `Prep` delivers for these names. In key generation the key has the distribution of FIPS 204. -/
def Gives : Prop := ∀ (Z : Members) (C : Finset ℕ) (R : ℕ) (v : Entry) (coins) (a : Account (Z.setup C R)) u out (s₀ : Pair),
  Z.Ok C → Engine.Consistent layout coins a u out → let t := taskOf v.key a.t
  ((given prior (a.Agrees u)).bind fun u' => handed v (Engine.honestPart (a.entry u' out))) = do
    let s ← match t with | .keygen _ => Stock.key | _ => pure s₀
    pure (kept C t (Live a.t (unlisted out.told)) (deliver (· ∈ C) t (names v a u out) (← totals s t) (← Extra.law t.size)))
/-- The right side of `Gives`, as a sampler that needs no conditioning. -/
def redrawn (v : Entry) (a : Account (Z.setup C R)) (u : Secrets) (out : Results) : PMF (ℕ → Fetched) := let t := taskOf v.key a.t; do
  let s ← match t with | .keygen _ => Stock.key | _ => pure 0
  pure (kept C t (Live a.t (unlisted out.told)) (deliver (· ∈ C) t (names v a u out) (← totals s t) (← Extra.law t.size)))
/-- **Shares add up.** If the coordinator adds nothing, the parties' shares sum to the true values. If it adds no error to
the dealt values, the receivers' points lie on one polynomial of degree below `T` through the dealt value at 0. -/
def AddsUp : Prop := ∀ (Z : Members) (C : Finset ℕ) (R : ℕ) (v : Entry) (coins) (a : Account (Z.setup C R)) u out,
  Z.Ok C → Engine.Consistent layout coins a u out → let sh := unlisted out.told
  (a.σ none = 0 → (names v a u out).keying none = 0 ∧ (names v a u out).batch none = 0) ∧
  ∀ ρ ∈ a.t.to, ∃ c : ℕ → Dealt, ∀ j, a.off j = 0 → let x := rank (Z.com (Z.home j)).parties (Z.card j)
    dealtOf a.t sh (a.holds u j) = dealtOf a.t sh (a.zero u) +
      ∑ e ∈ range (Z.T ρ - 1), ((x : Fp) ^ (e + 1) • (c e).1, (x : Fq) ^ (e + 1) • (c e).2)
end MoulinUnaided.Joined

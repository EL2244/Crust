import MoulinCores.Statement.Engine.Gates
import MoulinCores.Statement.Wire.Game
import SeedEngine.Statement.Wires

/-! # Serac on the engine: rings, roles and names

The engine on seeds (`SeedEngine`) runs programs in a *setting*. This file gives the setting for one key of Serac: the kinds of
values, the places of the three programs, the streams of seeds, and the names of carried wires and outputs. The form is the simplest that
proofs/serac.md allows: the binary top, dithers of `f + 1` or more signers and no outsiders. A frame with tags serves a key of the first kind
(`Engine/First`), and one with none a key of the second. The claims of the second kind also hold on a frame with tags, where no signer passes an
attempt on messages.

Values lie in *slots* (section 2 of proofs/seed-engine-packed.md), which are positions of the sharing and not the slots of blocks in `Profile`.
With one slot at 0 this is plain Shamir sharing. -/
noncomputable section
namespace MoulinCores.Run
open Common Finset Function Classical SeedEngine Circuits

/-- The words of a block at a rounding. Bits that are named then stand for those of a dealer with the same residue. -/
def amend {e : Engine} (v : e.Dealt) (ω : e.Words) : e.Words := fun g d =>
  if d ∈ v.bad g ∧ tie (v.bits g d) = tie (ω g d) then v.bits g d else ω g d
/-- `Engine.onto`, where the rule reads the bits that are named at the rounding, as late as `J`. -/
def ontoLate (e : Engine) (p : Profile) : Profile := { e.onto p with lift := fun v v' J ξ' ω => (e.onto p).lift v v' J ξ' (amend v' ω) }
/-- **The later rule keeps a profile in bounds.** -/
def LateFits : Prop := ∀ (e : Engine) (p : Profile), e.Ok p.r p.r₂ → p.Ok → (ontoLate e p).Ok

/-- Points for values modulo `2^(n + 1)`, as in a Galois ring, with a ring that checks them. -/
structure Words (H σ : Type) (n : ℕ) where
  R : Type
  [ring : CommRing R]
  pts : SeedEngine.Points H R
  slot : σ → R
  isSlot : ∀ s, pts.Slot (slot s)
  alg : ZMod (2 ^ (n + 1)) →+* R
  pr : R →+ ZMod (2 ^ (n + 1))
  linear : ∀ c y, pr (alg c * y) = c * pr y
  one : pr 1 = 1
  check : CheckRing H σ
  emb : R →+* check.Λ
  points : (∀ j, emb (pts.x j) = check.pts.x j) ∧ ∀ s, emb (slot s) = check.slot s
  faithful : Injective fun c => emb (alg c)
attribute [instance] Words.ring
namespace Words
variable {H σ : Type} {n : ℕ} (w : Words H σ n)
theorem pr_alg (c) : w.pr (w.alg c) = c := by simpa [w.one] using w.linear c 1
/-- Values modulo `2^(m + 1)` for `m ≤ n`. Points are held modulo `2^(n + 1)`. -/
@[reducible] def kind (m : Fin (n + 1)) : Kind H σ where
  V := ZMod (2 ^ (m.val + 1))
  P := w.R
  pts := w.pts
  slot := w.slot
  isSlot := w.isSlot
  W := w.alg.range
  pr := (ZMod.castHom (pow_dvd_pow 2 (by omega)) (ZMod (2 ^ (m.val + 1)))).toAddMonoidHom.comp w.pr
  up v := w.alg v.val
  up_mem v := ⟨_, rfl⟩
  pr_up v := by simp [w.pr_alg]
/-- A row of such a value is read times `2^(n - m)`. -/
def into (m : Fin (n + 1)) : (w.kind m).Into w.check where
  emb := w.emb
  point := w.points.1
  slot := w.points.2
  factor := 2 ^ (n - m.val)
  zero := by
    rintro _ ⟨c, rfl⟩
    have e : (2 : w.check.Λ) ^ (n - m.val) * w.emb (w.alg c) = w.emb (w.alg (2 ^ (n - m.val) * c)) := by simp [map_ofNat]
    have z : w.emb (w.alg (2 ^ (n - m.val) * c)) = 0 ↔ 2 ^ (n - m.val) * c = 0 :=
      ⟨fun h => w.faithful (h.trans (by simp)), fun h => by simp [h]⟩
    change _ ↔ ZMod.castHom (pow_dvd_pow 2 (by omega)) (ZMod (2 ^ (m.val + 1))) (w.pr (w.alg c)) = 0
    rw [e, z, w.pr_alg, ← ZMod.natCast_zmod_val c]
    generalize c.val = v
    rw [map_natCast, ZMod.natCast_eq_zero_iff, show (2 : ZMod (2 ^ (n + 1))) ^ (n - m.val) * v = (2 ^ (n - m.val) * v : ℕ) by push_cast; rfl,
      ZMod.natCast_eq_zero_iff, show 2 ^ (n + 1) = 2 ^ (n - m.val) * 2 ^ (m.val + 1) by rw [← pow_add]; congr 1; omega]
    exact Nat.mul_dvd_mul_iff_left (by positivity)
end Words

/-- Whole values in a finite ring. -/
@[reducible] def whole {H σ R : Type} [CommRing R] [Fintype R] (π : SeedEngine.Points H R) (a : σ → R) (h : ∀ s, π.Slot (a s)) : Kind H σ :=
  { V := R, P := R, pts := π, slot := a, isSlot := h, W := ⊤, pr := .id _, up := id, up_mem _ := trivial, pr_up _ := rfl }

/-- The data of the profile beyond `p`. -/
structure Frame (p : Profile) where
  /-- The chain of additions and the circuits. -/
  (e : Engine) (core : CoreCircuit e) (nonce : NonceCircuit) (kit : KitCircuit)
  /-- The largest batch, and the last turn. -/
  (most turns : ℕ)
  /-- The number of rounds before the terms leave, for a batch with a new block (`true`) and with none. -/
  wait : Bool → ℕ
  /-- How `p` names what dealers enter and the coins of a block, and the block of each group of places. -/
  (named : e.Dealt → p.Named) (coins : e.Words → p.Coins) (home : Fin e.groups → p.Slot)
  /-- Roles: preparers, the dealers of a group for a turn and an index, and the signers that hold dithers at a place. -/
  (preparers : p.Crew → Finset p.Party) (dealer : p.Crew → Fin (turns + 1) → Fin most → Fin e.groups → Fin e.dealers ↪ p.Party)
  holder : p.Crew → Place → Fin core.holders ↪ p.Party
  /-- The slots, of which `default` is the first. It holds the residues of all batches, `û` and `r̂` among them. The bits of a group of places lie in one
  slot, which follows from the group and the index of its block in the first batch. All other values of a nonce or a kit lie in one slot, which
  follows from its index. -/
  (Position : Type) [positions : Fintype Position] [firstPosition : Inhabited Position]
  (groupSlot : ℕ → Fin e.groups → Position) (nonceSlot kitSlot : ℕ → Position)
  /-- Bundles of packed places with their rings, and the sets that have keys for covers. -/
  (Bundle : Type) [bundles : Fintype Bundle] (carrier : Bundle → Carrier p.Party Position) (family : Finset (Finset p.Party))
  /-- Points of bits in `E`, checked in `K`. -/
  (E : Type) [ringE : CommRing E] [charE : CharP E 2] (ptsE : SeedEngine.Points p.Party E) (slotE : Position → E) (isSlotE : ∀ s, ptsE.Slot (slotE s))
  (prE : E →+ Bit) (oneE : prE 1 = 1)
  (K F : CheckRing p.Party Position) (embE : E →+* K.Λ) (prK : K.Λ →+ Bit) [proper : Nontrivial K.Λ]
  pointsE : (∀ j, embE (ptsE.x j) = K.pts.x j) ∧ ∀ s, embE (slotE s) = K.slot s
  /-- Points of residues modulo `q` and `P`, and the rings in which Release tests them. -/
  (ptsQ : SeedEngine.Points p.Party Fq) (slotQ : Position → Fq) (isSlotQ : ∀ s, ptsQ.Slot (slotQ s)) (embQ : Fq →+* F.Λ) (prF : F.Λ →+ Fq)
  (ptsP : SeedEngine.Points p.Party Fp) (slotP : Position → Fp) (isSlotP : ∀ s, ptsP.Slot (slotP s))
  (L : Type) [ringL : CommRing L] [finL : Fintype L] (embP : Fp →+* L) (prL : L →+ Fp) (ptsL : SeedEngine.Points p.Party L) (slotL : Position → L)
  (short : Words p.Party Position 16) (long : Words p.Party Position 40)
  /-- The weights and keepers of Release. In the first kind a value of `Weights` is the pair of tag keys of a signer, and keepers are not read. -/
  (Weights : Type) [weights : Fintype Weights] [weights' : Nonempty Weights]
  (weighTop : Weights → Place × Fin 4 → K.Λ) (weighLow : Weights → Place → F.Λ) (keeper : p.Crew → Fin (p.f + 1) ↪ p.Party)
  /-- The sizes and types of the engine's link, check and hash. -/
  (sums : ℕ) (θ : Fin sums → F.Λ) (w : K.Λ) (star : ℕ) [starPos : NeZero star] (deep top : ℕ)
  /-- Tags of the first kind. `keyLow` and `keyTop` read the `lowKeys` elements of `F` and the `topKeys` elements of `K` from a tag key. Element `m` meets the
  sum of residues or bits with the public factors `sumLow m` or `sumTop m`. -/
  (tagged : Bool := false) (lowKeys topKeys : ℕ := 0)
  (keyLow : Weights → Fin lowKeys → F.Λ := 0) (keyTop : Weights → Fin topKeys → K.Λ := 0)
  (sumLow : Fin lowKeys → Place → F.Λ := 0) (sumTop : Fin topKeys → Place × Fin 4 → K.Λ := 0)
  /-- `embQ` keeps points and slots, which the form of a tag needs. -/
  pointsQ : (∀ j, embQ (ptsQ.x j) = F.pts.x j) ∧ ∀ s, embQ (slotQ s) = F.slot s := by exact ⟨fun _ => rfl, fun _ => rfl⟩
  (Dg Mac Str A B : Type) [dg : Fintype Dg] [dg' : Nonempty Dg] [mac : AddCommGroup Mac] [mac' : Fintype Mac] [left : Fintype A] [right : Fintype B]
  /-- The stream in an answer of the engine's hash, from which a program may read its coins. -/
  Tail : Type := Unit
  [tail : Fintype Tail] [tail' : Nonempty Tail]
attribute [instance] Frame.positions Frame.firstPosition Frame.bundles Frame.ringE Frame.charE Frame.proper Frame.ringL Frame.finL Frame.weights Frame.weights' Frame.starPos Frame.dg Frame.dg'
  Frame.mac Frame.mac' Frame.left Frame.right Frame.tail Frame.tail'

namespace Frame
variable {p : Profile} (F : Frame p)
/-- An index in a batch. -/
abbrev Index := Fin F.most
/-- A dealer's value: an attempt, a group and a column. -/
abbrev Column := F.Index × Fin F.e.groups × Fin F.e.dealers
/-- A place of a nonce. -/
abbrev Entry := Fin (5 * 256)

/-- Kinds of values: bits, residues, the terms of an attempt, values modulo `2^(n + 1)` in the two rings, residues modulo `P`, and whole
values of `F` and `K` for tags. -/
inductive Sort' | bit | residue | terms | short (n : Fin 17) | long (n : Fin 41) | wide | low | high
instance : Fintype Sort' := Fintype.ofEquiv _ (proxy_equiv% Sort')
@[reducible] def bits : Kind p.Party F.Position where
  V := Bit
  P := F.E
  pts := F.ptsE
  slot := F.slotE
  isSlot := F.isSlotE
  W := (ZMod.castHom (dvd_refl 2) F.E).range
  pr := F.prE
  up := ZMod.castHom (dvd_refl 2) F.E
  up_mem v := ⟨v, rfl⟩
  pr_up v := by
    rcases (by decide : ∀ v : ZMod 2, v = 0 ∨ v = 1) v with rfl | rfl
    exacts [by simp, by simpa using F.oneE]
/-- The points of a vector of residues. -/
def ptsV : SeedEngine.Points p.Party (Vec 6 Fq) := ⟨fun j _ => F.ptsQ.x j, fun j l h => (F.ptsQ.apart j l h).map (Pi.constRingHom Place Fq)⟩
@[reducible] def kind : Sort' → Kind p.Party F.Position
  | .bit => F.bits | .residue => whole F.ptsQ F.slotQ F.isSlotQ
  | .terms => whole F.ptsV (fun s _ => F.slotQ s) fun s j => (F.isSlotQ s j).map (Pi.constRingHom Place Fq)
  | .short n => F.short.kind n | .long n => F.long.kind n | .wide => whole F.ptsP F.slotP F.isSlotP
  | .low => whole F.F.pts F.F.slot F.F.isSlot | .high => whole F.K.pts F.K.slot F.K.isSlot

/-- The places of the three programs. `input`, `make`, `terms`, `void` and `carry` serve attempts. `gate`, `square` (of `ϱ` for bit `b`), `sign` (the square
for `s`), `lifted` (the bit `m_b ⊕ s` under its lifted mask) and `cover` (`e_u`) serve nonces. `toss` (the coin), `root` (the square for `β_b`),
`difference` and `add` serve kits. `tagLow` and `tagTop` are the tags of an attempt for a signer. -/
inductive Spot
  | input (c : F.Column) (i : Digit) | make (a : F.Index) (g : Fin F.e.groups) (x : F.core.make.Gate)
  | terms (a : F.Index) | void (a : F.Index) (j : p.Party) | carry (a : F.Index) (i : Place) (x : F.core.carry.Gate)
  | gate (a : F.Index) (i : Entry) (x : F.nonce.gates.Gate) | square (a : F.Index) (i : Entry) (b : Fin 5) | sign (a : F.Index) (i : Entry)
  | lifted (a : F.Index) (i : Entry) (b : Fin 5) | cover (a : F.Index) (c : Fin 256)
  | toss (a : F.Index) (x : F.kit.toss.Gate) | root (a : F.Index) (b : Fin 41) | difference (a : F.Index) | add (a : F.Index) (x : F.kit.add.Gate)
  | tagLow (a : F.Index) (v : p.Party) | tagTop (a : F.Index) (v : p.Party)
instance : Fintype F.Spot := Fintype.ofEquiv _ (proxy_equiv% F.Spot)
variable {F} in
@[reducible] def Spot.sort : F.Spot → Sort'
  | terms _ => .terms | square _ _ b => .short ⟨16 - b.val, by omega⟩ | sign .. | cover .. => .short ⟨16, by omega⟩
  | root _ b => .long ⟨40 - b.val, by omega⟩ | difference _ => .long ⟨40, by omega⟩ | tagLow .. => .low | tagTop .. => .high | _ => .bit

/-- The blinds `λ, λ'` of a pool of the first kind, and for each kit the screens `a, a'` and the factors `f_i, f'_i`. It has a factor for each party.
The specification draws one for each signer, in their order, and only in a pool of the first kind. A reading gets the program, so a layout must show
the signers to it, and all other entries come from spare positions. -/
abbrev Pool := (F.L × F.K.Λ) × (F.Index → (F.L × F.K.Λ) × (p.Party → F.L × F.K.Λ))
/-- The pieces of all sources in the stream of one seed. `xi` is `ξ_p`, `roots`, `sign` and `beta` are the values under squares, `r` masks `u`, and `mask`
is `r̂`. No place reads `pool`. The masks of places are the second part of a stream. -/
structure Sources where
  xi : F.Column → Fq
  dither : F.Index → Fin F.core.holders → Place → Fin 4 → Bit
  (bits : F.Index → Entry → Fin F.nonce.drawn → Bit) (roots : F.Index → Entry → Roots 16 5) (sign : F.Index → Entry → Short)
  r : F.Index → Fin 256 → Short
  (coin : F.Index → Fin F.kit.drawn → Bit) (beta : F.Index → Roots 40 41) (mask : F.Index → Fp)
  pool : F.Pool := 0
instance : Fintype (Roots 16 5) := inferInstance
instance : Fintype (Roots 40 41) := inferInstance
set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 400000 in
instance : Fintype F.Sources := Fintype.ofEquiv _ (proxy_equiv% F.Sources)
instance : Inhabited F.Sources := ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
/-- A value for each place. -/
abbrev Values := (x : F.Spot) → (F.kind x.sort).V
/-- Carried wires: the kept bits and the residue `ξ'` of a block, at each place of an attempt. -/
@[reducible] def Car : Sort' → Type | .bit => F.Index × Place × Fin F.core.kept | .residue => F.Index × Place | _ => Empty
/-- Outputs. Bits: kept bits, `W` and cells. Residues: `ξ'` (`false`) and `x` (`true`). Then the nonce, `û` and `r̂` (`none`), and the masks of tags. -/
@[reducible] def Made : Sort' → Type
  | .bit => (F.Index × Place × Fin F.core.kept) ⊕ (F.Index × Place × Fin 4) ⊕ (F.Index × Fin 64) | .residue => Bool × F.Index × Place
  | .short _ => F.Index × Entry | .wide => F.Index × Option (Fin 256) | .low | .high => F.Index × p.Party | _ => Empty
/-- Lasting wires: `s₁` modulo `2^17` in each slot (only `n = 16` is used), and the tag keys of each party, those in `K` in each slot. -/
@[reducible] def Las : Sort' → Type
  | .short _ => F.Position × Entry | .low => p.Party × Fin F.lowKeys | .high => F.Position × p.Party × Fin F.topKeys | _ => Empty

/-- What a request holds. A nonce is named by the last digest of its batch and its index. A carried block is named by the last digest, the
name of its batch and its index. The turn rotates the dealers. In the first kind a batch of nonces names a pool by its last digest. The engine
hashes the names of nonces and of the pool, and tests neither. `head` holds the fields that name the key and the set-up. Nobody tests them here, which
gives the adversary more. The request of the specification names a carried block by the last digest and an index, with no name of its batch, and the step between the two forms is not
covered. -/
structure Order where
  (program : Program) (crew : p.Crew) (size : ℕ) (turn : Fin (F.turns + 1)) (nonce : F.Index → F.Dg × F.Index)
  (carried : F.Index → p.Slot → Option (F.Dg × F.Dg × F.Index)) (salt : p.Party → F.Dg) (pool : Option F.Dg := none) (head : Bytes := [])

set_option linter.unusedVariables false in
/-- The setting, for the corrupt set `C` and the set `C⁺` of the proof. A signer's entries `W_j` are private values that it fixes at Join. `Rest` has
room for a stream and a value at each place. After a first pass a party may read the pieces of `pool` in its own seeds. -/
@[reducible] def setting (C : Finset p.Party) (C' : Sets p.Party p.f) : Setting where
  H := p.Party
  f := p.f
  corrupt := C
  σ := F.Position
  base := default
  S := Sort'
  kind := F.kind
  Mod := Unit
  modulus _ := .large F.sums
  R := Bool
  K := F.K
  F _ := F.F
  more b := if b then F.long.check else F.short.check
  E := F.E
  ptsE := F.ptsE
  slotE := F.slotE
  isSlotE := F.isSlotE
  prE := F.prE
  prE_one := F.oneE
  ptsQ _ := F.ptsQ
  slotQ _ := F.slotQ
  isSlotQ _ := F.isSlotQ
  embE := F.embE
  embQ _ := F.embQ
  θ _ := F.θ
  w := F.w
  star := F.star
  deep := F.deep
  top := F.top
  Place := F.Spot
  Claim := F.Column × Fin 3
  Tie _ := F.Column
  Num := F.Column
  Digit := Fin 23
  sort := Spot.sort
  claimSort _ := .bit
  Car := F.Car
  Las := F.Las
  Out := F.Made
  cars s := by cases s <;> infer_instance
  lass s := by cases s <;> infer_instance
  outs s := by cases s <;> infer_instance
  lasSlot | .short _, l => l.1 | .low, _ => default | .high, l => l.1
  Stream := F.Sources × F.Values
  Priv := F.Index → Vec 6 Fq
  Entry := Unit
  Read := Sets p.Party p.f → Option F.Pool
  Tag := F.Index × Place × Option (Fin F.core.kept)
  Rest := (F.Sources × F.Values) × F.Values
  Dg := F.Dg
  Mac := F.Mac
  Name := F.Order ⊕ Bytes
  Str := F.Str
  A := F.A
  B := F.B
  Bundle := F.Bundle
  carrier := F.carrier
  family := F.family
  Tail := F.Tail

/-- The set of the proof. The setting itself does not read `C'`, so the set follows from how the setting is written. -/
instance (C : Finset p.Party) (C' : Sets p.Party p.f) : (F.setting C C').Chosen := ⟨C'⟩

@[simp] theorem plus_eq (C : Finset p.Party) (C' : Sets p.Party p.f) : (F.setting C C').plus = C' := rfl

/-- The rings of the steps after the message, with the top in bits. -/
@[reducible] def rings : Wire.Rings p where
  Slot := F.Position
  Digit := Bit
  Weights := F.Weights
  digits := 4
  Λ | .top | .pass => F.K.Λ | .low => F.F.Λ | .mask => F.L
  ring | .top | .pass | .low | .mask => inferInstance
  fin | .top | .pass | .low | .mask => inferInstance
  pts | .top | .pass => F.K.pts | .low => F.F.pts | .mask => F.ptsL
  slot | .top | .pass => F.K.slot | .low => F.F.slot | .mask => F.slotL
  split v i := bitAt v.val i
  upTop b := b.val
  prTop := F.prK
  upLow := F.embQ
  prLow := F.prF
  upMask := F.embP
  prMask := F.prL
  weighTop := F.weighTop
  weighLow := F.weighLow
  keeper := F.keeper

/-- The premises on the frame. -/
structure Ok : Prop where
  engine : F.e.Ok p.r p.r₂ ∧ p.f ≤ F.e.f ∧ ∀ i, p.slot i = F.home (F.e.seat i).1
  circuits : F.core.Ok p.r p.r₂ ∧ F.nonce.Ok ∧ F.kit.Ok p.k
  /-- The coins and the lift of the profile are those of `ontoLate`. -/
  coins : ∀ v ξ, p.coins (F.named v) ξ = F.coins <$> F.e.coins v ξ
  lift : ∀ v v' J ω i, p.lift v (F.named v') J (F.e.residues ω) (F.coins ω) i =
    F.e.liftOf p.r p.r₂ (amend v' ω (F.e.seat i).1) (F.e.seat i).2 (J i) (F.e.residues ω i + 16 * p.moved J i)
  roles : ∀ c, p.signers c ⊆ F.preparers c ∧ 2 * p.f + 1 ≤ #(F.preparers c) ∧ (∀ t a g d, F.dealer c t a g d ∈ F.preparers c) ∧
    ∀ i h, F.holder c i h ∈ p.signers c
  holders : p.f + 1 ≤ F.core.holders
  /-- The embeddings keep points and slots. -/
  points : (∀ j, F.embQ (F.ptsQ.x j) = F.F.pts.x j) ∧ ∀ j, F.embP (F.ptsP.x j) = F.ptsL.x j
  slots : (∀ s, F.embQ (F.slotQ s) = F.F.slot s) ∧ ∀ s, F.embP (F.slotP s) = F.slotL s
  /-- At most `2^23` seeds, and at most `2^20` numbers for a dealer. -/
  sizes : p.N.choose p.f ≤ 2 ^ 23 ∧ F.most * F.e.groups ≤ 2 ^ 20
  /-- With tags, the weights are sums over the elements of a key. -/
  tags : F.tagged → (∀ χ i, F.weighLow χ i = ∑ m, F.keyLow χ m * F.sumLow m i) ∧ ∀ χ e, F.weighTop χ e = ∑ m, F.keyTop χ m * F.sumTop m e := by nofun
end Frame

end MoulinCores.Run

import RobustTables.Statement.Parties
import RobustTools.Statement.Tallies
import SeedEngine.Statement.Chain

/-! # Robust Frazil, the run for `u`: rings, layout and messages

The run for `u` (section 2 of proofs/frazil-robust.md) opens `e_u = u - r` for all attempts of a batch, and checks the reply. This file gives its
data and all messages as functions of a view and of the values under the points. Round 1 is packed under words on the slots of the batch. One check follows
in a local ring over the values modulo `2^17`: with folds it has levels and Open under words, and among `3f + 1` preparers it may have none. A tally ends
it.

The check joins the products that share a place of the key. So a slot has 2,816 products, each of a weighted sum of points of `x` over the nonces of this
slot and a point of the key. This is the second form of proofs/frazil-robust.md: the key is held modulo `2^17` in both parts and stands in the right factors, beside `x₁`
and `2 x₂`, which reads the points of `x₂` modulo `2^16` alone. The first form, with the key in the left factors and `s₂` modulo `2^16` read times 2, is not
covered.

**From proofs/frazil-robust.md to the names.** The set `O` of the run is the set `X.crew b` of preparers of the batch `b`. `Course` holds the check ring `Λ` and the
layout. `Under` holds the values `x`, `s` and `r`, and `Masks` the masks of levels and `x₀`. `Known` and `Offer` hold the points of `C⁺` and the known
streams, and `Ground` joins all these. A `Sight` is the view of a party, with the name of the run, the last digest, `e_u`, `K` and the later replies.
`terms` and `sending` give a message, `tested` the wires `Δ` of the tally and `entering` the entry. `Track` in `Game` keeps the views of all parties. -/
noncomputable section
namespace RobustTables
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open RobustTools (Wording Tallying Shape Coeffs holding only word basis entry factor)
namespace Firm
variable {p : Profile} (X : Firm p)

/-- The data of the run, for finite types of slots and of points modulo `2^17`: slots, the map `twice`, the check ring with its nodes, the layout of attempts on
slots and groups, block counts, pairs of weights and digests. `most` and `deep` bound groups and levels, and `least` bounds the residue field from below. -/
structure Course where
  apart : ∀ s t, s ≠ t → IsUnit (X.R.slot₁ s - X.R.slot₁ t)
  isSlot : ∀ s, X.R.pts₁.Slot (X.R.slot₁ s)
  twice : X.R.R₂ →+ X.R.R₁
  (Λ : Type) [ring : CommRing Λ] [isLocal : IsLocalRing Λ] [fin : Fintype Λ] (emb : X.R.R₁ →+* Λ) (node : ℕ → Λ)
  /-- The slots of a batch, the slot and the group of an attempt, and the number of groups of a batch. One element carries one group. -/
  (most deep : ℕ) (zone : Name → Finset X.R.Slot) (slotOf : Name → X.R.Slot) (group : Name → Fin most) (width : Name → ℕ)
  /-- The block counts of a batch, or none if its check has no fold. -/
  blocks : Name → Option (List ℕ)
  (A B : Type) [left : Fintype A] [right : Fintype B] (pair : Fin most × X.R.Slot × Fin 256 → A × B)
  (Dg : Type) [dg : Fintype Dg] [dg' : Nonempty Dg]
  (least : ℕ) (large : least ≤ Fintype.card Λ)
attribute [instance] Course.ring Course.isLocal Course.fin Course.left Course.right Course.dg Course.dg'

namespace Course
variable {X} (Y : X.Course) [Fintype X.R.Slot] [Fintype X.R.R₁]
/-- The premises. -/
structure Ok : Prop where
  twice : (∀ j y, Y.twice (X.R.pts₂.x j * y) = X.R.pts₁.x j * Y.twice y) ∧ (∀ s y, Y.twice (X.R.slot₂ s * y) = X.R.slot₁ s * Y.twice y) ∧
    ∀ n : ℤ, Y.twice n = 2 * n
  /-- Values modulo `2^17` keep their differences in the check ring, whose residue field is large. -/
  ring : (Injective fun c => Y.emb (X.R.up₁ c)) ∧ Nodes Y.node ∧ Y.least ≤ residues Y.Λ
  /-- A batch among `M` has `M - 2f` slots or fewer, and a group has one attempt in a slot. -/
  layout : ∀ b, #(Y.zone b) + 2 * p.f ≤ #(X.crew b) ∧ ∀ a ∈ X.attempts b, Y.slotOf a ∈ Y.zone b ∧ (Y.group a).val < Y.width b ∧
    ∀ a' ∈ X.attempts b, Y.group a = Y.group a' → Y.slotOf a = Y.slotOf a' → a = a'
  blocks : ∀ b, match Y.blocks b with
    | some l => l.length ≤ Y.deep ∧ (∀ n ∈ l, 1 ≤ n ∧ n ≤ 8) ∧ 2816 < l.prod
    | none => 3 * p.f + 1 ≤ #(X.crew b)
  pair : Injective Y.pair
def slots₁ : Slots X.R.pts₁ X.R.Slot := ⟨X.R.slot₁, Y.isSlot, Y.apart⟩
/-- Points and slots in the check ring. -/
def pts : Points p.Party Y.Λ := ⟨fun j => Y.emb (X.R.pts₁.x j), fun j l h => by simpa using (X.R.pts₁.apart j l h).map Y.emb⟩
def slotsΛ : Slots Y.pts X.R.Slot :=
  ⟨fun s => Y.emb (X.R.slot₁ s), fun s j => by simpa [pts] using (Y.isSlot s j).map Y.emb, fun s t h => by simpa using (Y.apart s t h).map Y.emb⟩

/-! ## The tools -/
/-- The positions of a message: an element of round 1 for each group and coefficient, a node of a level, and a slot at Open. -/
abbrev Pos := (Fin Y.most × Fin 256) ⊕ Fin 15 ⊕ X.R.Slot
@[reducible] def ringAt : Y.Pos → Type | .inl _ => X.R.R₁ | .inr _ => Y.Λ
/-- Words, under a label that holds the round and the last digest. The streams of the sets in `hid` count. -/
@[reducible] def wording (C : Finset p.Party) (hid : Finset (Sets p.Party p.f)) : Wording p.Party p.f where
  Label := Fin (Y.deep + 2) × Y.Dg
  Pos := Y.Pos
  S := X.R.Slot
  R := Y.ringAt
  ring | .inl _ | .inr _ => inferInstance
  fin | .inl _ | .inr _ => inferInstance
  pts | .inl _ => X.R.pts₁ | .inr _ => Y.pts
  slots | .inl _ => Y.slots₁ | .inr _ => Y.slotsΛ
  corrupt := C
  hidden := hid
/-- Tallies, under the last digest, with blinds under the name of the run and a tested wire for each slot and one more. -/
@[reducible] def tallying (C : Finset p.Party) : Tallying p.Party p.f :=
  { Key := Y.Dg, Blind := Y.Dg, Rg := Unit, Salt := Salt, Dg := Y.Dg, S := X.R.Slot, K _ := Y.Λ, I _ := Option X.R.Slot, pts _ := Y.pts
    slots _ := Y.slotsΛ, base := default, corrupt := C, hidden := holding p.f C, least := Y.least, large _ := Y.large, plain := False }
/-- A message. -/
abbrev Msg := (x : Y.Pos) → Y.ringAt x
/-- The replies: all `e_u` with the set `K`, the values of a level, and those of Open. The first reply holds a function on all names. The steps read it on the
attempts of the batch alone, but the chain hashes it whole (see `Game`, on where the terms have content). -/
inductive Reply | first (e : Name → Fin 256 → Short) (K : Finset Name) | level (g : Fin 15 → Y.Λ) | opened (x : X.R.Slot → Y.Λ)
/-- Two vectors of weights, whose products weigh the rows, and the coin of a level. The specification weighs rows along a basis, with one weight for each group
of 256 lanes, which is not covered. -/
abbrev Coins := ((Y.A → Y.Λ) × (Y.B → Y.Λ)) × Y.Λ
/-- The view of a party: the name of the run, the last digest, and the replies with their coins. -/
structure Sight where (name last : Y.Dg) (said : List (Y.Reply × Y.Coins) := [])

/-! ## What stands under the points -/
/-- The values: nonces, the key and the masks `r`. -/
structure Under where (x : Name → Pair) (s : Pair) (r : Name → Fin 256 → Short)
/-- The hidden masks of a check: for each level and node, and `x₀` for each slot. -/
abbrev Masks := (Fin Y.deep × Fin 15 → Y.Λ) × (X.R.Slot → Y.Λ)
/-- What the adversary names once: the points of `C⁺` on the key in each slot, and streams of words for all sets, of which those of the sets that do not
hold `C` count. The streams are tables on all labels and digests, handed over in one move and read by lookup. -/
structure Known where
  (s₁ : X.R.Slot → p.Party → Vec 5 X.R.R₁) (s₂ : X.R.Slot → p.Party → Vec 6 X.R.R₁)
  (words : (Y.wording ∅ ∅).Table) (tally : Y.Dg → Sets p.Party p.f → Coeffs p.Party Y.Λ)
/-- What it names for a batch: the points of `C⁺` on `r` and on the masks, and the known pieces of the blinds. -/
structure Offer where (r : Name → Fin 256 → p.Party → X.R.R₁) (masks : p.Party → Y.Masks) (blinds : Option X.R.Slot → Sets p.Party p.f → Y.Λ)
/-- All that the steps of a run read. -/
structure Ground where (under : Under) (known : Y.Known) (offer : Y.Offer) (masks : Y.Masks) (named : Name → Named X.R)

variable {Y} (C C' : Finset p.Party) (G : Y.Ground) (b : Name) (j : p.Party)
/-- The factors of `s` in coefficient `c` of `x s*`, for `s* = s(1/X)`. The product `x_(k + c) s_k` has the sign `+` if `k + c < 256`. -/
def raised {n : ℕ} {S : Type} [Neg S] (c : Fin 256) (x : Vec n S) : Vec n S := fun i =>
  let y := x (finProdFinEquiv (i.divNat, i.modNat + c)); if i.modNat.val + c.val < 256 then y else -y
namespace Ground
/-- The points of `j` on the key in a slot, on `x₁` and `2 x₂`, and on `r`. -/
def key (s : X.R.Slot) : Vec 5 X.R.R₁ × Vec 6 X.R.R₁ :=
  (fun i => X.R.pts₁.fill (X.R.slot₁ s) C' (G.under.s.1 i) (G.known.s₁ s · i) j, fun i => X.R.pts₁.fill (X.R.slot₁ s) C' (G.under.s.2 i) (G.known.s₂ s · i) j)
def nonce (a : Name) : Vec 5 X.R.R₁ × Vec 6 X.R.R₁ := let s := Y.slotOf a
  (fun i => X.R.pts₁.fill (X.R.slot₁ s) C' ((G.under.x a).1 i) ((G.named a).x₁ i) j,
    fun i => Y.twice (X.R.pts₂.fill (X.R.slot₂ s) C' ((G.under.x a).2 i) ((G.named a).x₂ i) j))
def cover (a : Name) (c : Fin 256) : X.R.R₁ := X.R.pts₁.fill (X.R.slot₁ (Y.slotOf a)) C' (X.R.up₁ (G.under.r a c)) (G.offer.r a c) j
/-- The form `u - r` on the points of `j`. -/
def form (a : Name) (c : Fin 256) : X.R.R₁ :=
  ∑ i, raised c (G.nonce C' j a).1 i * (G.key C' j (Y.slotOf a)).1 i + ∑ i, raised c (G.nonce C' j a).2 i * (G.key C' j (Y.slotOf a)).2 i - G.cover C' j a c
/-- The point of a mask of a level, in the first slot. -/
def mask (n m : ℕ) : Y.Λ := if h : n < Y.deep ∧ m < 15 then
  let x : Fin Y.deep × Fin 15 := (⟨n, h.1⟩, ⟨m, h.2⟩); Y.pts.fill (Y.slotsΛ.a default) C' (G.masks.1 x) (fun l => (G.offer.masks l).1 x) j else 0
end Ground
namespace Sight
variable (u : Y.Sight)
def first : (Name → Fin 256 → Short) × Finset Name := match u.said.head? with | some (.first e K, _) => (e, K) | _ => (0, ∅)
def weight (a : Name) (c : Fin 256) : Y.Λ := let y := Y.pair (Y.group a, Y.slotOf a, c); (u.said.head?.map fun t => t.2.1.1 y.1 * t.2.1.2 y.2).getD 0
def kept (n m : ℕ) : Y.Λ := match u.said[n + 1]? with | some (.level g, _) => if h : m < 15 then g ⟨m, h⟩ else 0 | _ => 0
def coin (n : ℕ) : Y.Λ := (u.said[n + 1]?.map (·.2.2)).getD 0
def opened (s : X.R.Slot) : Y.Λ := match u.said.getLast? with | some (.opened x, _) => if s ∈ Y.zone b then x s else 0 | _ => 0
/-- The weighted sum of the nonces of a slot, place by place of the key. -/
def joined {n : ℕ} (g : Name → Vec n X.R.R₁) (s : X.R.Slot) : Vec n Y.Λ := fun i =>
  ∑ a ∈ (X.attempts b).toFinset with Y.slotOf a = s, ∑ c, u.weight a c * Y.emb (raised c (g a) i)
/-- The first claim, on the points of `j`: the nonces under the weights and then `x₀`, the key, and `r + e_u` under the weights. -/
def start : Triple X.R.Slot Y.Λ where
  X s k := (List.ofFn (u.joined b (fun a => (G.nonce C' j a).1) s) ++ List.ofFn (u.joined b (fun a => (G.nonce C' j a).2) s) ++
    [if s ∈ Y.zone b then Y.pts.fill (Y.slotsΛ.a s) C' (G.masks.2 s) (fun l => (G.offer.masks l).2 s) j else 0]).getD k 0
  Y s k := (List.ofFn (Y.emb ∘ (G.key C' j s).1) ++ List.ofFn (Y.emb ∘ (G.key C' j s).2)).getD k 0
  Z s := ∑ a ∈ (X.attempts b).toFinset with Y.slotOf a = s, ∑ c, u.weight a c * Y.emb (G.cover C' j a c + X.R.up₁ (u.first.1 a c))
/-- The claim after `n` levels with the block counts `l`. A kept value is its mask plus its reply. -/
def folded (l : List ℕ) : ℕ → Triple X.R.Slot Y.Λ
  | 0 => u.start C' G b j
  | n + 1 => (folded l n).next Y.node (l.getD n 0) (l.drop (n + 1)).prod default (fun m => G.mask C' j n m + u.kept n m) (u.coin n)
/-- The number of rounds before the tally. -/
def rounds (Y : X.Course) (b : Name) : ℕ := (Y.blocks b).elim 1 (·.length + 2)
/-- The places of the round after the replies so far. -/
def frame : Y.Pos → Shape p.Party X.R.Slot := let n := u.said.length; let l := (Y.blocks b).getD []
  fun
  | .inl x => ⟨if n = 0 ∧ x.1.val < Y.width b then X.crew b else ∅, .inl (Y.zone b)⟩
  | .inr (.inl m) => ⟨if 1 ≤ n ∧ n ≤ l.length ∧ 1 ≤ m.val ∧ m.val + 1 < 2 * l.getD (n - 1) 0 then X.crew b else ∅, .inr default⟩
  | .inr (.inr s) => ⟨if n = l.length + 1 ∧ s ∈ Y.zone b then X.crew b else ∅, .inr default⟩
/-- The terms of `j` in this round, without words. -/
def terms : Y.Msg := let n := u.said.length; let l := (Y.blocks b).getD []; let L (s : X.R.Slot) := Y.pts.weight (Y.slotsΛ.a s) (X.crew b) j
  fun
  | .inl x => ∑ a ∈ (X.attempts b).toFinset with Y.group a = x.1, basis Y.slots₁ (Y.zone b) (Y.slotOf a) (X.R.pts₁.x j) * G.form C' j a x.2
  | .inr (.inl m) => ∑ s, L s * (u.folded C' G b j l (n - 1)).part Y.node (l.getD (n - 1) 0) (l.drop n).prod (Y.node m) s - L default * G.mask C' j (n - 1) m
  | .inr (.inr s) => L s * (u.folded C' G b j l l.length).X s 0
def label : Fin (Y.deep + 2) × Y.Dg := (.ofNat _ u.said.length, u.last)
/-- The call on words: the terms with the known part of the word. -/
def sending : (Y.wording C (holding p.f C)).Send := ⟨u.label, j, u.frame b,
  Wording.real (G := Y.wording C (holding p.f C)ᶜ) G.known.words ⟨u.label, j, u.frame b, u.terms C' G b j⟩⟩
/-- The points of `j` on the parts of the tested wires. -/
def tested : Option X.R.Slot → X.R.Slot → Y.Λ := match Y.blocks b with
  | some l => (u.folded C' G b j l l.length).tested (u.opened b)
  | none => let c := u.start C' G b j; fun | none, s => SeedEngine.inner 2816 (c.X s) (c.Y s) - c.Z s | some _, _ => 0
/-- The entry of `j` in the tally, in the form of `RobustTools.EntryForm` for the set `U = C⁺`. -/
def entering (U : Sets p.Party p.f) : (Y.tallying C).Own :=
  ⟨fun _ => entry Y.slotsΛ default (X.crew b) (fun i => update (G.offer.blinds i) U 0) (u.tested U.1 G b j) (only (holding p.f C)ᶜ (G.known.tally u.last)) j,
    fun _ i => factor Y.slotsΛ (X.crew b) U (u.tested U.1 G b j i) j⟩
/-- The reply has the form that is due. -/
def Takes : Y.Reply → Prop := let n := u.said.length; let l := (Y.blocks b).getD []
  fun
  | .first _ K => n = 0 ∧ K ⊆ (X.attempts b).toFinset
  | .level _ => 1 ≤ n ∧ n ≤ l.length
  | .opened _ => n = l.length + 1 ∧ n < rounds Y b
/-- The reply is what the terms of all preparers decode or add to. -/
def TrueAt : Y.Reply → Prop
  | .first e _ => ∀ a ∈ X.attempts b, ∀ c, X.R.up₁ (e a c) = Y.slots₁.decode (X.crew b) (fun j => u.terms C' G b j (.inl (Y.group a, c))) (Y.slotOf a)
  | .level g => ∀ m, (u.frame b (.inr (.inl m))).P ≠ ∅ → g m = ∑ j ∈ X.crew b, u.terms C' G b j (.inr (.inl m))
  | .opened x => ∀ s ∈ Y.zone b, x s = ∑ j ∈ X.crew b, u.terms C' G b j (.inr (.inr s))
/-- Each reply of the view had the form that was due, and was true. -/
def AllTrue : Prop := ∀ n (h : n < u.said.length), let v : Y.Sight := { u with said := u.said.take n }; v.Takes b u.said[n].1 ∧ v.TrueAt C' G b u.said[n].1
end Sight
end Course
end Firm

end RobustTables

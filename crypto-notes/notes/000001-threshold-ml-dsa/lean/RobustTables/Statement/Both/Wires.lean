import RobustTables.Statement.Sworn.Game
import RobustTables.Statement.Run.Game

/-! # Robust Frazil with accounts and the run for `u` together: wires and the account of a run

`Sworn` has accounts as messages beside an ideal run, and `Run` has the run as messages with no account. Here an account also reads the wires of the run: the key modulo `2^17` in
each slot, the masks `r`, the masks of levels, `x₀`, the blinds, and each word read at its owner. This file gives the points of a holder on them, and the statement that a preparer
proves after a check (section 4 of proofs/exact-robust.md, "Accounts of a run"): one row for each element that it has sent, and one for its entry once it is revealed. With no fold
the entry has degree three, and takes an input for the part of the tested wire in each slot.

**Departures.** This account is not the account in section 2 of proofs/frazil-robust.md. Each element of round 1 carries one value for each slot and has a word
and a row of its own, where that section has one row for a bundle. Each row
lists its products one by one, 2,816 for each value, where that file joins the products that share a place of the key and prices the account in this form. The honest account on
bundles or on joined products is another statement, and is not covered (`Game`, less for the adversary).
Rows run over all slots of the profile. The weights `ω_g ζ^i` of the first shortcut in section 5 of proofs/frazil-robust.md are not modelled. -/
noncomputable section
namespace RobustTables
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open RobustTools (Quad Claim Checks Accounting Shape holding wordPoint basis)
namespace Firm
variable {p : Profile} (X : Firm p)

/-- The data of accounts and of the run, with the way from the check ring of the run into the ring of words. In proofs/frazil-robust.md the two rings are one. -/
structure Joint where (Y : X.Ledger) (R : X.Course) (ι : R.Λ →+* Y.Λ)
namespace Joint
variable {X} (J : X.Joint) [Fintype X.R.Slot] [Fintype X.R.R₁] (C : Finset p.Party)

/-! ## Wires -/
/-- The key in a slot, a mask `r` (`cover`), a mask of a level, `x₀` (`last`), a blind under the name `g` in a slot, and the word of a round or of a tally (`entry`), for any senders and
slots, read at `j`. -/
inductive RunWire
  | key₁ (s : X.R.Slot) (i : Fin (5 * 256)) | key₂ (s : X.R.Slot) (i : Fin (6 * 256)) | cover (a : Name) (c : Fin 256)
  | mask (b : Name) (n m : ℕ) | last (b : Name) (s : X.R.Slot) | blind (b : Name) (g : J.R.Dg) (i : Option X.R.Slot) (s : X.R.Slot)
  | word (g : Fin (J.R.deep + 2) × J.R.Dg) (x : J.R.Pos) (a : Shape p.Party X.R.Slot) (j : p.Party) | entry (g : J.R.Dg) (P : Finset p.Party) (j : p.Party)
@[reducible] def WireOf : Ring → Type | .key => X.KeyWire | .wide => X.WideWire | .lane => LaneWire p | .word => WordWire ⊕ J.RunWire
/-- The wires of `Sworn/Wires` among them. -/
def old : (c : Ring) → X.WireOf c → J.WireOf c | .key, y | .wide, y | .lane, y => y | .word, y => .inl y
/-- What the points of these wires read: the key and the masks `r`, what the adversary has named, the hidden masks of each run, and the hidden streams of words and tallies. -/
structure Stage where
  (under : Course.Under := ⟨0, 0, 0⟩) (known : Option J.R.Known := none) (offers : Name → Option (J.R.Offer × J.R.Masks) := fun _ => none)
  (words : (J.R.words C).Table := fun _ x _ _ => letI := (J.R.words C).ring x; 0) (tally : (J.R.tallying C).Table := (fun _ _ _ _ => 0, fun _ _ _ => 0))
variable {J C} (U : Sets p.Party p.f)
/-- An element of a message, in the check ring. -/
def lifted : (x : J.R.Pos) → J.R.ringAt x → J.R.Λ | .inl _, y => J.R.emb y | .inr _, y => y
/-- The point of holder `l` on a wire of the run. Streams of the sets that hold `C` are hidden, and so is the piece of `C⁺` in a blind. The key and the words of
rounds and tallies are read whatever runs the summary lists. A mask `r`, a mask of a level, `x₀` or a blind of a run that it does not list
is zero, and the mask `r` of an attempt that is no source has the value zero. -/
def Stage.point (S : J.Stage C) (l : p.Party) (y : J.RunWire) : J.R.Λ := S.known.elim 0 fun k =>
  let within (b : Name) (f : J.R.Ground → J.R.Λ) : J.R.Λ := (S.offers b).elim 0 fun o => f ⟨S.under, k, o.1, o.2, fun _ => {}⟩
  let mix {β : Type} (hid known : Sets p.Party p.f → β) (V : Sets p.Party p.f) : β := if V ∈ holding p.f C then hid V else known V
  match y with
  | .key₁ s i => J.R.emb (X.R.pts₁.fill (X.R.slot₁ s) U.1 (S.under.s.1 i) (k.s₁ s · i) l)
  | .key₂ s i => J.R.emb (X.R.pts₁.fill (X.R.slot₁ s) U.1 (S.under.s.2 i) (k.s₂ s · i) l)
  | .cover a c => within (X.batch (.attempt a)) fun G => J.R.emb (G.cover U.1 l a c)
  | .mask b n m => within b fun G => G.mask U.1 l n m
  | .last b s => within b fun G => J.R.pts.fill (J.R.slotsΛ.a s) U.1 (G.masks.2 s) (fun i => (G.offer.masks i).2 s) l
  | .blind b g i s => within b fun G => J.R.pts.point (J.R.slotsΛ.a s) (update (G.offer.blinds i) U (S.tally.2 g () i)) l
  | .word g x a j => letI := (J.R.words C).ring x; lifted x (wordPoint ((J.R.words C).slots x) a.P a.σ (mix (S.words g x) (k.words g x)) j l)
  | .entry g P j => wordPoint J.R.slotsΛ P {default} (mix (S.tally.1 g ()) (k.tally g)) j l
/-- The points of holder `l` on all wires. -/
def hand (W : X.World × J.Stage C) (l : p.Party) : (c : Ring) → J.WireOf c → J.Y.carrier c
  | .key, y => W.1.hand U.1 J.Y.away J.Y.toWords l .key y
  | .wide, y => W.1.hand U.1 J.Y.away J.Y.toWords l .wide y
  | .lane, y => W.1.hand U.1 J.Y.away J.Y.toWords l .lane y
  | .word, .inl y => W.1.hand U.1 J.Y.away J.Y.toWords l .word y
  | .word, .inr y => J.ι (W.2.point U l y)
variable (J) in
/-- The setting of `RobustTools.Accounts` on these wires. -/
@[reducible] def accountingOn (C : Finset p.Party) (hid : Finset (Sets p.Party p.f)) : Accounting p.Party p.f :=
  { J.Y.accountingOn C hid with η c := J.WireOf c → J.Y.carrier c, forms _ := Submodule.span _ (insert 1 (Set.range fun y u => u y)) }
variable (J) in
abbrev accounting (C : Finset p.Party) := J.accountingOn C (holding p.f C)
variable (J) in
/-- The premises of both parts, and the tie between their rings. They put no room for the account of a run under the caps. -/
structure Ok (C : Finset p.Party) : Prop where
  (ledger : J.Y.Ok C) (course : J.R.Ok) (least : 0 < J.R.least)
  rings : (∀ y, J.ι (J.R.emb y) = J.Y.in₁ y) ∧ (∀ y, J.Y.in₂ y = J.Y.in₁ (J.R.twice y)) ∧ Injective J.ι

/-! ## Statements -/
abbrev Statement (J : X.Joint) := (c : Ring) → Claim (J.WireOf c → J.Y.carrier c) (J.Y.carrier c)
/-- A statement of `Sworn/Wires`, on the larger hand. -/
def wider (S : J.Y.Statement) : J.Statement := fun c =>
  let f (u : J.WireOf c → J.Y.carrier c) := u ∘ J.old c
  let g (v : (J.WireOf c → J.Y.carrier c) × (ℕ → J.Y.carrier c)) := (f v.1, v.2)
  ⟨(S c).inner.map fun q => ⟨q.prods.map fun y => (y.1 ∘ f, y.2 ∘ f), q.rest ∘ f⟩, (S c).small,
    (S c).rows.map fun q => ⟨q.prods.map fun y => (y.1 ∘ g, y.2 ∘ g), q.rest ∘ g⟩, (S c).blocks⟩
variable (J) in
/-- What a party keeps of its run: its view, each message with the view on which it was sent, and its entry once it is revealed. -/
structure Record where (now : J.R.Sight) (said : List (J.R.Sight × J.R.Msg)) (entry : Option J.R.Λ := none)
/-- The points of one holder in the ring of words. -/
abbrev Held (J : X.Joint) := J.WireOf .word → J.Y.Λ
section OnHand
variable (b : Name) (j : p.Party) (u : J.R.Sight)
def nonce₁ (v : J.Held) (a : Name) : Vec 5 J.Y.Λ := fun i => v (.inl (.first a i))
def nonce₂ (v : J.Held) (a : Name) : Vec 6 J.Y.Λ := fun i => v (.inl (.second a i))
/-- The first claim of the check, as in `Run/Forms`, on a hand. -/
def startOn (v : J.Held) : Triple X.R.Slot J.Y.Λ :=
  let joined {n : ℕ} (g : Name → Vec n J.Y.Λ) (s : X.R.Slot) : Vec n J.Y.Λ := fun i =>
    ∑ a ∈ (X.attempts b).toFinset with J.R.slotOf a = s, ∑ c, J.ι (u.weight a c) * Course.raised c (g a) i
  { X s k := (List.ofFn (joined (nonce₁ v) s) ++ List.ofFn (joined (nonce₂ v) s) ++ [if s ∈ J.R.zone b then v (.inr (.last b s)) else 0]).getD k 0
    Y s k := (List.ofFn (fun i => v (.inr (.key₁ s i))) ++ List.ofFn fun i => v (.inr (.key₂ s i))).getD k 0
    Z s := ∑ a ∈ (X.attempts b).toFinset with J.R.slotOf a = s, ∑ c, J.ι (u.weight a c) * (v (.inr (.cover a c)) + J.Y.in₁ (X.R.up₁ (u.first.1 a c))) }
/-- The claim after `n` levels. -/
def foldedOn (v : J.Held) (l : List ℕ) : ℕ → Triple X.R.Slot J.Y.Λ
  | 0 => startOn b u v
  | n + 1 => (foldedOn v l n).next (J.ι ∘ J.R.node) (l.getD n 0) (l.drop (n + 1)).prod default
      (fun m => v (.inr (.mask b n m)) + J.ι (u.kept n m)) (J.ι (u.coin n))
/-- The weight of `j` at a slot, among the preparers. -/
def weightAt (s : X.R.Slot) : J.Y.Λ := J.ι (J.R.pts.weight (J.R.slotsΛ.a s) (X.crew b) j)
/-- The row for the element at position `x` of the message `m`: the form, plus the word, less the element. -/
def onElement (m : J.R.Msg) (x : J.R.Pos) : Quad J.Held J.Y.Λ :=
  let n := u.said.length; let l := (J.R.blocks b).getD []; let L := weightAt (J := J) b j
  let word (v : J.Held) := v (.inr (.word u.label x (u.frame b x) j)); let told := J.ι (lifted x (m x))
  match x with
  | .inl x => let here := (X.attempts b).filter fun a => decide (J.R.group a = x.1)
    let I (a : Name) := J.Y.in₁ (basis J.R.slots₁ (J.R.zone b) (J.R.slotOf a) (X.R.pts₁.x j))
    let ofFn {n : ℕ} (g : Fin n → (J.Held → J.Y.Λ) × (J.Held → J.Y.Λ)) := List.ofFn g
    ⟨here.flatMap fun a => (ofFn fun i => (fun v => I a * Course.raised x.2 (nonce₁ v a) i, fun v => v (.inr (.key₁ (J.R.slotOf a) i)))) ++
        ofFn fun i => (fun v => I a * Course.raised x.2 (nonce₂ v a) i, fun v => v (.inr (.key₂ (J.R.slotOf a) i))),
      fun v => word v - (here.map fun a => I a * v (.inr (.cover a x.2))).sum - told⟩
  | .inr (.inl i) => let c v := foldedOn b u v l (n - 1); let at' := fold (J.ι ∘ J.R.node) (l.getD (n - 1) 0) (l.drop n).prod; let z := J.ι (J.R.node i)
    ⟨univ.toList.flatMap fun s => (List.range (l.drop n).prod).map fun k => (fun v => L s * at' ((c v).X s) z k, fun v => at' ((c v).Y s) z k),
      fun v => L default * (word v - v (.inr (.mask b (n - 1) i))) - told⟩
  | .inr (.inr s) => ⟨[], fun v => L s * (foldedOn b u v l l.length).X s 0 + L default * word v - told⟩
/-- The inputs and the row for the entry `e`. -/
def onEntry (e : J.R.Λ) : List (Quad J.Held J.Y.Λ) × Quad (J.Held × (ℕ → J.Y.Λ)) J.Y.Λ :=
  let L := weightAt (J := J) b j; let slots := (univ : Finset X.R.Slot).toList
  let rest (v : J.Held × (ℕ → J.Y.Λ)) := L default * v.1 (.inr (.entry u.last (X.crew b) j)) - J.ι e
  match J.R.blocks b with
  | some l => ([], ⟨slots.flatMap fun s => univ.toList.map fun i => (fun v => L s * v.1 (.inr (.blind b u.name i s)),
      fun v => (foldedOn b u v.1 l l.length).tested (fun t => J.ι (u.opened b t)) i s), rest⟩)
  | none => (slots.map fun s => ⟨(List.range 2816).map fun k => (fun v => (startOn b u v).X s k, fun v => (startOn b u v).Y s k), fun v => -(startOn b u v).Z s⟩,
      ⟨slots.zipIdx.map fun y => (fun v => L y.1 * v.1 (.inr (.blind b u.name none y.1)), fun v => v.2 y.2), rest⟩)
end OnHand
/-- The account of a run. -/
def onRun (b : Name) (j : p.Party) (r : J.Record) : J.Statement
  | .word =>
    let sent := r.said.flatMap fun y => (univ.toList.filter fun x => decide (j ∈ (y.1.frame b x).P)).map (onElement b j y.1 y.2)
    let last := r.entry.map (onEntry b j r.now)
    let inner := (last.map (·.1)).getD []
    let rows := (sent.map fun q => ⟨q.prods.map fun y => (y.1 ∘ Prod.fst, y.2 ∘ Prod.fst), q.rest ∘ Prod.fst⟩) ++ (last.map (·.2)).toList
    let n := (inner.map (·.prods.length)).sum + (rows.map (·.prods.length)).sum
    ⟨inner, 0, rows, if n = 0 then [] else J.Y.blocks n⟩
  | .key => ⟨[], 0, [], []⟩ | .wide => ⟨[], 0, [], []⟩ | .lane => ⟨[], 0, [], []⟩
end Joint
end Firm

end RobustTables

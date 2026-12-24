import MoulinCores.Proof.Engine.Wired.Values
import MoulinCores.Proof.Engine.Depth

/-! # The places in use, their roles and rounds, and the bits that the wires hold -/
noncomputable section
namespace MoulinCores.Run.Wired
open Common Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Proof.Plain Circuits Frame Frame.Order
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} (o : F.Order) (L : F.Layout C C')

/-- The place is in use. -/
def Uses : F.Spot → Prop
  | .input c _ => o.New c.1 (F.home c.2.1) | .make a g _ => o.New a (F.home g) | .terms a | .carry a .. => o.Has .attempts a
  | .void a j => o.Has .attempts a ∧ j ∈ p.signers o.crew
  | .gate a .. | .square a .. | .sign a _ | .lifted a .. | .cover a _ => o.Has .nonces a
  | .toss a _ | .root a _ | .difference a | .add a _ => o.Has .kits a
  | .tagLow a v | .tagTop a v => o.Tags a v
variable {o L}
theorem role_idle {x} (hx : ¬ Uses o x) : (o.program' L).role x = .idle := by cases x <;> exact if_neg hx
theorem role_input {c i} (hx : o.New c.1 (F.home c.2.1)) : (o.program' L).role (.input c i) =
    .input (o.dealer c) fun x _ => spell (larger (mine x (·.xi c))) i := if_pos hx
theorem role_make {a g x} (hx : o.New a (F.home g)) : (o.program' L).role (.make a g x) =
    .kept (L.panel (.make a g x)) (quad (G := F.setting C C') (F.groupSlot a g) (F.core.make.form x) (fun _ => ()) (o.makeWire a g)) := if_pos hx
theorem role_terms {a} (hx : o.Has .attempts a) : (o.program' L).role (.terms a) = .sum (p.signers o.crew) (fun j x _ _ => o.ownTerm a j x)
    ((List.finRange _).map fun i => (o.coreWire a i).map fun _ => place i) (cells (p := p)) true := if_pos hx
theorem role_void {a j} (hx : o.Has .attempts a ∧ j ∈ p.signers o.crew) : (o.program' L).role (.void a j) =
    .note j fun _ _ d => if Void (d (.terms a)) then 1 else 0 := if_pos hx
theorem role_carry {a i x} (hx : o.Has .attempts a) : (o.program' L).role (.carry a i x) =
    .kept (L.panel (.carry a i x)) (quad (G := F.setting C C') (o.bitSlot a i) (F.core.carry.form x) (reply a · i) (o.carryWire a i)) := if_pos hx
theorem role_gate {a i x} (hx : o.Has .nonces a) : (o.program' L).role (.gate a i x) =
    .kept (L.panel (.gate a i x)) (quad (G := F.setting C C') (F.nonceSlot a) (F.nonce.gates.form x) (fun _ => ()) (gateWire a i)) := if_pos hx
theorem role_square {a i b} (hx : o.Has .nonces a) : (o.program' L).role (.square a i b) =
    .opened (L.panel (.square a i b)) (squared (draw (F.nonceSlot a) (Spot.square (F := F) a i b).sort (·.roots a i b))) .fixed := if_pos hx
theorem role_sign {a i} (hx : o.Has .nonces a) : (o.program' L).role (.sign a i) =
    .opened (L.panel (.sign a i)) (squared (draw (F.nonceSlot a) (Spot.sign (F := F) a i).sort (·.sign a i))) .fixed := if_pos hx
theorem role_lifted {a i b} (hx : o.Has .nonces a) : (o.program' L).role (.lifted a i b) = .opened (L.panel (.lifted a i b))
    ⟨(quad (G := F.setting C C') (F.nonceSlot a) (F.nonce.out b) (fun _ => ()) (gateWire a i)).prods, draw (F.nonceSlot a) .bit (fun t => parity (t.roots a i b)) ::
      (quad (G := F.setting C C') (F.nonceSlot a) (F.nonce.out b) (fun _ => ()) (gateWire a i)).lin⟩ .covered := if_pos hx
theorem role_cover {a c} (hx : o.Has .nonces a) : (o.program' L).role (.cover a c) =
    .opened (L.panel (.cover a c)) (coverForm a c) .covered := if_pos hx
theorem role_toss {a x} (hx : o.Has .kits a) : (o.program' L).role (.toss a x) =
    .kept (L.panel (.toss a x)) (quad (G := F.setting C C') (F.kitSlot a) (F.kit.toss.form x) (fun _ => ()) (tossWire a)) := if_pos hx
theorem role_root {a b} (hx : o.Has .kits a) : (o.program' L).role (.root a b) =
    .opened (L.panel (.root a b)) (squared (draw (F.kitSlot a) (Spot.root (F := F) a b).sort (·.beta a b))) .fixed := if_pos hx
theorem role_difference {a} (hx : o.Has .kits a) : (o.program' L).role (.difference a) =
    .opened (L.panel (.difference a)) (differenceForm a) .covered := if_pos hx
theorem role_add {a x} (hx : o.Has .kits a) : (o.program' L).role (.add a x) =
    .kept (L.panel (.add a x)) (quad (G := F.setting C C') (F.kitSlot a) (F.kit.add.form x) (· (.difference a)) (addWire a)) := if_pos hx
theorem role_tagLow {a v} (hx : o.Tags a v) : (o.program' L).role (.tagLow a v) = .loose (L.panel (.tagLow a v)) (o.lowForm a v) (some v) := if_pos hx
theorem role_tagTop {a v} (hx : o.Tags a v) : (o.program' L).role (.tagTop a v) = .loose (L.panel (.tagTop a v)) (o.topForm a v) (some v) := if_pos hx

/-- The class of a place. -/
inductive Class | input | note | kept | fixed | covered | sum | loose
  deriving DecidableEq
def cls : F.Spot → Class
  | .input .. => .input | .void .. => .note | .terms _ => .sum | .square .. | .sign .. | .root .. => .fixed
  | .lifted .. | .cover .. | .difference _ => .covered | .tagLow .. | .tagTop .. => .loose | _ => .kept
/-- The class of a role. -/
def roleClass {G : Setting} {k : Kind G.H G.σ} : G.Role k → Option Class
  | .input .. => some .input | .note .. => some .note | .kept .. => some .kept | .opened _ _ .fixed => some .fixed
  | .opened _ _ .covered => some .covered | .sum _ _ _ _ true => some .sum | .loose .. => some .loose | _ => none
theorem class_role {x} (hx : Uses o x) : roleClass ((o.program' L).role x) = some (cls x) := by
  cases x
  all_goals first
    | rw [role_input hx] | rw [role_make hx] | rw [role_terms hx] | rw [role_void hx] | rw [role_carry hx] | rw [role_gate hx]
    | rw [role_square hx] | rw [role_sign hx] | rw [role_lifted hx] | rw [role_cover hx] | rw [role_toss hx] | rw [role_root hx]
    | rw [role_difference hx] | rw [role_add hx] | rw [role_tagLow hx] | rw [role_tagTop hx]
  all_goals rfl
theorem uses_of_role {x} (hx : (o.program' L).role x ≠ .idle) : Uses o x := by_contra fun h => hx (role_idle h)
theorem round_uses {x} (hx : Uses o x) : (o.program' L).round x = o.round x := by
  have := class_role (L := L) hx
  change (match (o.program' L).role x with | .idle => 0 | _ => o.round x) = _
  split
  · rename_i e; rw [e] at this; cases this
  · rfl
theorem sends_pos : 1 ≤ o.sends := Nat.succ_pos _
theorem sends_le_ready : o.sends ≤ o.ready := le_max_right _ _
theorem fresh_of {a b} (h : o.New a b) : o.Fresh := ⟨a, b, h⟩
theorem make_le_ready {a b} (h : o.New a b) : F.core.make.depth + 1 ≤ o.ready := (if_pos (fresh_of h)).ge.trans (le_max_left _ _)
theorem ready_le_depth (h : o.program = .attempts) : o.ready + F.core.carry.depth ≤ o.depth := by
  unfold Order.depth; rw [h]; exact (Nat.le_add_right _ _).trans (le_max_right _ _)
theorem tag_le_depth {a v} (h : o.Tags a v) : o.ready + F.core.carry.depth + 1 ≤ o.depth := by
  unfold Order.depth; rw [h.2.1.1, h.1]; exact le_max_right _ _
theorem round_idle {x} (hx : ¬ Uses o x) : (o.program' L).round x = 0 := by
  change (match (o.program' L).role x with | .idle => 0 | _ => o.round x) = _
  rw [role_idle hx]
section Classes
variable {G : Setting} [G.Chosen] {P : G.Program} {x : G.Place} {c : Class} (hc : roleClass (P.role x) = some c)
include hc
theorem class_masked : P.Masked x ↔ c = .input ∨ c = .kept ∨ c = .loose := by
  unfold Program.Masked
  rcases e : P.role x with _ | _ | _ | _ | ⟨_, _, _ | _ | _⟩ | _ | ⟨_, _, _, _, _ | _⟩ <;> rw [e] at hc <;> cases hc <;> simp
theorem class_opens {how} : P.Opens x how ↔ (how = .fixed ∧ c = .fixed) ∨ (how = .covered ∧ c = .covered) := by
  unfold Program.Opens
  rcases e : P.role x with _ | _ | _ | _ | ⟨_, _, _ | _ | _⟩ | _ | ⟨_, _, _, _, _ | _⟩ <;> rw [e] at hc <;> cases hc <;> cases how <;> simp
theorem class_matched (hi : c ≠ .input) : P.Matched x ↔ c = .kept ∨ c = .covered ∨ c = .loose := by
  unfold Program.Matched
  rcases e : P.role x with _ | _ | _ | _ | ⟨_, _, _ | _ | _⟩ | _ | ⟨_, _, _, _, _ | _⟩ <;> rw [e] at hc <;> cases hc <;>
    first | exact absurd rfl hi | simp
theorem class_pub (hi : c ≠ .input ∧ c ≠ .kept ∧ c ≠ .loose) (e) : P.pub e x = e x := by
  unfold Program.pub
  rcases h : P.role x with _ | _ | _ | _ | ⟨_, _, _ | _ | _⟩ | _ | ⟨_, _, _, _, _ | _⟩ <;> rw [h] at hc <;> cases hc <;>
    first | rfl | exact absurd rfl hi.1 | exact absurd rfl hi.2.1 | exact absurd rfl hi.2.2
theorem class_formed (hi : c ≠ .input) : P.Formed x ↔ c = .kept ∨ c = .fixed ∨ c = .covered := by
  unfold Program.Formed
  rcases e : P.role x with _ | _ | _ | _ | ⟨_, _, _ | _ | _⟩ | _ | ⟨_, _, _, _, _ | _⟩ <;> rw [e] at hc <;> cases hc <;>
    first | exact absurd rfl hi | simp
end Classes
theorem masked_iff {x} : (o.program' L).Masked x ↔ Uses o x ∧ (cls x = .input ∨ cls x = .kept ∨ cls x = .loose) := by
  by_cases hx : Uses o x
  · exact (class_masked (class_role hx)).trans (and_iff_right hx).symm
  · exact iff_of_false (by unfold Program.Masked; rw [role_idle hx]; exact id) fun h => hx h.1
theorem opens_iff {x how} : (o.program' L).Opens x how ↔
    Uses o x ∧ ((how = .fixed ∧ cls x = .fixed) ∨ (how = .covered ∧ cls x = .covered)) := by
  by_cases hx : Uses o x
  · exact (class_opens (class_role hx)).trans (and_iff_right hx).symm
  · exact iff_of_false (by unfold Program.Opens; rw [role_idle hx]; nofun) fun h => hx h.1
theorem opens_covered {x} : (o.program' L).Opens x .covered ↔ Uses o x ∧ cls x = .covered :=
  opens_iff.trans (and_congr_right fun _ => ⟨fun h => h.elim (nomatch ·.1) (·.2), fun h => .inr ⟨rfl, h⟩⟩)
theorem opens_fixed {x} : (o.program' L).Opens x .fixed ↔ Uses o x ∧ cls x = .fixed :=
  opens_iff.trans (and_congr_right fun _ => ⟨fun h => h.elim (·.2) (nomatch ·.1), fun h => .inl ⟨rfl, h⟩⟩)
theorem matched_input {c i} : (o.program' L).Matched (.input c i) ↔ o.New c.1 (F.home c.2.1) ∧ o.dealer c ∉ C'.1 := by
  unfold Program.Matched
  by_cases hx : o.New c.1 (F.home c.2.1)
  · rw [role_input hx]; exact (and_iff_right hx).symm
  · rw [role_idle (x := .input c i) hx]; exact iff_of_false id fun h => hx h.1
theorem matched_iff {x} (hc : cls x ≠ .input) : (o.program' L).Matched x ↔ Uses o x ∧ (cls x = .kept ∨ cls x = .covered ∨ cls x = .loose) := by
  by_cases hx : Uses o x
  · exact (class_matched (class_role hx) hc).trans (and_iff_right hx).symm
  · exact iff_of_false (by unfold Program.Matched; rw [role_idle hx]; exact id) fun h => hx h.1
theorem formed_input {c i} : (o.program' L).Formed (.input c i) ↔ o.New c.1 (F.home c.2.1) ∧ o.dealer c ∉ C'.1 := by
  unfold Program.Formed
  by_cases hx : o.New c.1 (F.home c.2.1)
  · rw [role_input hx]; exact (and_iff_right hx).symm
  · rw [role_idle (x := .input c i) hx]; exact iff_of_false id fun h => hx h.1
theorem formed_iff {x} (hc : cls x ≠ .input) : (o.program' L).Formed x ↔ Uses o x ∧ (cls x = .kept ∨ cls x = .fixed ∨ cls x = .covered) := by
  by_cases hx : Uses o x
  · exact (class_formed (class_role hx) hc).trans (and_iff_right hx).symm
  · exact iff_of_false (by unfold Program.Formed; rw [role_idle hx]; exact id) fun h => hx h.1
theorem loose_iff {x} : (o.program' L).Loose x ↔ Uses o x ∧ cls x = .loose := by
  refine ⟨fun ⟨_, _, _, e⟩ => ?_, fun ⟨u, c⟩ => ?_⟩
  · have u := uses_of_role (o := o) (L := L) (x := x) (by rw [e]; nofun)
    have := class_role (L := L) u
    rw [e] at this; exact ⟨u, (Option.some.inj this).symm⟩
  · cases x <;> first | exact ⟨_, _, _, role_tagLow u⟩ | exact ⟨_, _, _, role_tagTop u⟩ | cases c
theorem not_loose (h : F.tagged = false) (x) : ¬ (o.program' L).Loose x := fun z => by
  obtain ⟨u, c⟩ := loose_iff.1 z
  cases x <;> first | cases h.symm.trans u.1 | cases c
theorem sealed : (o.program' L).Sealed := fun x => by
  by_cases hx : Uses o x
  · have := class_role (L := L) hx
    rcases e : (o.program' L).role x with _ | _ | _ | _ | ⟨_, _, _ | _ | _⟩ | _ | ⟨_, _, _, _, _ | _⟩ <;> rw [e] at this <;>
      first | trivial | cases this
  · rw [role_idle hx]; trivial
/-- Public values are the replies at notes, open places and the terms. -/
theorem pub_uses {x} (hx : Uses o x) (hc : cls x ≠ .input ∧ cls x ≠ .kept ∧ cls x ≠ .loose) (e) : (o.program' L).pub e x = e x :=
  class_pub (class_role hx) hc e
theorem before_uses {x r} (hx : Uses o x) (hr : o.round x < r) (e) : (o.program' L).before r e x = e x :=
  before_apply _ e ((round_uses hx).trans_lt hr)

/-! ## Sums of pieces, and the bits on the wires -/
section Bits
variable {β : Type} [AddCommMonoid β] (t : Sets p.Party p.f → F.Sources × F.Values) (e : F.Values)
/-- The sum of the pieces of all sets. -/
def tot (g : F.Sources × F.Values → β) : β := ∑ U, g (t U)
/-- The sum of the pieces of the sets without `j`. -/
def part (j : p.Party) (g : F.Sources × F.Values → β) : β := ∑ U : Sets p.Party p.f with j ∉ U.1, g (t U)
/-- The value of the wire of a kept place. -/
def keptAt (x : F.Spot) : (F.kind x.sort).V := tot t (·.2 x) + e x
variable (o)
def inputBit (c : F.Column) (i : Digit) : Bit := part t (o.dealer c) (·.2 (.input c i)) + e (.input c i)
def makeBits (a : F.Index) (g : Fin F.e.groups) : Fin F.e.dealers × Digit ⊕ F.core.make.Gate → Bit
  | .inl y => inputBit o t e (a, g, y.1) y.2 | .inr x => keptAt t e (.make a g x)
/-- Here `car` holds the carried values. -/
def keptBit (car : (F.setting C C').Cars) (a : F.Index) (i : Place) (n : Fin F.core.kept) : Bit :=
  if o.New a (p.slot i) then (F.core.keep (F.e.seat i).2 n).value () (makeBits o t e a (F.e.seat i).1) else F.prE (car .bit (a, i, n))
def carryBits (car : (F.setting C C').Cars) (a : F.Index) (i : Place) :
    (Fin F.core.kept ⊕ Fin F.core.holders × Fin 4) ⊕ F.core.carry.Gate → Bit
  | .inl (.inl n) => keptBit o t e car a i n | .inl (.inr y) => part t (F.holder o.crew i y.1) (·.1.dither a y.1 i y.2)
  | .inr x => keptAt t e (.carry a i x)
/-- `ξ'` at a place. -/
def coreValue (car : (F.setting C C').Cars) (a : F.Index) (i : Place) : Fq :=
  if o.New a (p.slot i) then ∑ d, (F.e.matrix (F.e.seat i).2 d : Fq) * part t (o.dealer (a, (F.e.seat i).1, d)) (·.1.xi (a, (F.e.seat i).1, d))
  else car .residue (a, i)
def gateBits (a : F.Index) (i : Entry) : Option (Fin F.nonce.drawn) ⊕ F.nonce.gates.Gate → Bit
  | .inl none => parity (n := 16) (tot t (·.1.sign a i)) | .inl (some b) => tot t (·.1.bits a i b) | .inr x => keptAt t e (.gate a i x)
def tossBits (a : F.Index) : Fin F.kit.drawn ⊕ F.kit.toss.Gate → Bit
  | .inl b => tot t (·.1.coin a b) | .inr x => keptAt t e (.toss a x)
def addBits (a : F.Index) : (Fin 41 ⊕ Fin 41) ⊕ F.kit.add.Gate → Bit
  | .inl (.inl b) => parity (tot t (·.1.beta a b)) | .inl (.inr b) => (F.kit.coinBit b).value () (tossBits t e a)
  | .inr x => keptAt t e (.add a x)
/-- `x` at a place of a nonce, modulo `2^17`. -/
def nonceValue (a : F.Index) (i : Entry) : Short :=
  weighed (n := 16) (fun b : Fin 5 => (ZMod.val (n := 2) (e (.lifted a i b)) : ZMod (2 ^ (16 - b.val + 1))) +
    (1 - 2 * (ZMod.val (n := 2) (e (.lifted a i b)) : ZMod (2 ^ (16 - b.val + 1)))) * lifted (tot t (·.1.roots a i b)) (e (.square a i b))) -
    31 * lifted (n := 16) (tot t (·.1.sign a i)) (e (.sign a i))
end Bits

section Wires
variable (P : (F.setting C C').Program) (h : (F.setting C C').Hand) (e : F.Values)
/-- A bit, as a point. -/
abbrev upE (F : Frame p) : Bit →+* F.E := ZMod.castHom (dvd_refl 2) F.E
theorem prE_up (b : Bit) : F.prE (upE F b) = b := F.bits.pr_up b
theorem sum_without {β : Type} [AddCommMonoid β] (j : p.Party) (g : Sets p.Party p.f → β) :
    (∑ U : Sets p.Party p.f, if j ∈ U.1 then 0 else g U) = ∑ U : Sets p.Party p.f with j ∉ U.1, g U := by
  rw [sum_filter]; exact sum_congr rfl fun U _ => by simp
theorem wire_drawBit {s} (g : F.Sources → Bit) : P.wire (draw s .bit g) none h e = upE F (tot h.t (g ·.1)) := by
  rw [tot, map_sum]; exact wire_draw_none P h e _
theorem wire_knownBit {s} (j) (g : F.Sources → Bit) :
    P.wire (Wire.known (k := F.kind .bit) s j fun t => val _ (g t.1)) none h e = upE F (part h.t j (g ·.1)) := by
  rw [part, map_sum, wire_known_none, sum_without]; rfl
theorem wire_inputWire (c i) : P.wire (o.inputWire c i) none h e = upE F (inputBit o h.t e c i) := by
  rw [inputBit, part, map_add, map_sum, inputWire, held, wire_held, wire_mask_some_none, sum_without]
theorem wire_heldBit {s} (x : F.Spot) : P.wire (held s x none) none h e = (∑ U, (F.kind x.sort).up ((h.t U).2 x)) + (F.kind x.sort).up (e x) := by
  rw [held, wire_held, wire_mask_none]
theorem wire_makeWire (a g v) : P.wire (o.makeWire a g v) none h e = upE F (makeBits o h.t e a g v) := by
  rcases v with y | x
  · exact wire_inputWire P h e _ _
  · exact (wire_heldBit P h e _).trans (by rw [makeBits, keptAt, tot, map_add, map_sum])
theorem up_prE {y : F.E} (hy : y ∈ (F.kind .bit).W) : upE F (F.prE y) = y := by obtain ⟨b, rfl⟩ := hy; rw [prE_up]
theorem wire_keptWire (hc : ∀ c, h.car .bit c ∈ (F.kind .bit).W) (a i n) :
    P.wire (o.keptWire a i n) none h e = upE F (keptBit o h.t e h.car a i n) := by
  unfold keptWire keptBit
  split_ifs
  · exact lin_value P h e _ _ _ _ (Lin.reads_all _) fun v _ => wire_makeWire P h e a _ v
  · rw [wire_carry, up_prE (hc _)]
theorem wire_carryWire (hc : ∀ c, h.car .bit c ∈ (F.kind .bit).W) (a i v) :
    P.wire (o.carryWire a i v) none h e = upE F (carryBits o h.t e h.car a i v) := by
  rcases v with (n | y) | x
  · exact wire_keptWire P h e hc a i n
  · exact wire_knownBit P h e (F.holder o.crew i y.1) (·.dither a y.1 i y.2)
  · exact (wire_heldBit P h e _).trans (by rw [carryBits, keptAt, tot, map_add, map_sum])
theorem wire_gateWire (a i v) : P.wire (gateWire a i v) none h e = upE F (gateBits h.t e a i v) := by
  rcases v with (_ | b) | x
  · exact (wire_drawBit P h e _).trans (by rw [gateBits, tot, tot, parity_sum])
  · exact wire_drawBit P h e _
  · exact (wire_heldBit P h e _).trans (by rw [gateBits, keptAt, tot, map_add, map_sum])
theorem wire_tossWire (a v) : P.wire (tossWire a v) none h e = upE F (tossBits h.t e a v) := by
  rcases v with b | x
  · exact wire_drawBit P h e _
  · exact (wire_heldBit P h e _).trans (by rw [tossBits, keptAt, tot, map_add, map_sum])
theorem wire_addWire (a v) : P.wire (addWire a v) none h e = upE F (addBits h.t e a v) := by
  rcases v with (b | b) | x
  · exact (wire_drawBit P h e _).trans (by rw [addBits, tot, tot, parity_sum])
  · exact lin_value P h e _ _ _ _ (Lin.reads_all _) fun v _ => wire_tossWire P h e a v
  · exact (wire_heldBit P h e _).trans (by rw [addBits, keptAt, tot, map_add, map_sum])
theorem wire_dealtWire (c) : P.wire (o.dealtWire c) none h e = part h.t (o.dealer c) (·.1.xi c) := by
  rw [dealtWire, wire_known_none, sum_without]; rfl
theorem wire_coreWire (a i) : P.wire (o.coreWire a i) none h e = coreValue o h.t h.car a i := by
  unfold coreWire coreValue
  split_ifs
  · rw [wire_total, List.map_map, Fin.sum_univ_def]
    exact congrArg _ (List.map_congr_left fun d _ => by rw [comp_apply, wire_times, wire_dealtWire]; rfl)
  · exact wire_carry P none h e _ _ _
end Wires

end MoulinCores.Run.Wired

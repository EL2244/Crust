import MoulinTables.Statement.Two.Engine.Program
import MoulinCores.Proof.Engine.Gates
import MoulinCores.Proof.Engine.Wired
import MoulinCores.Proof.Circuits.Kit

/-! # The places of a batch: roles, rounds, the bits on the wires and the true replies -/
noncomputable section
namespace MoulinTables.Two.Run.Wired
open Common Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Proof.Plain _root_.MoulinTables.Two.Run.Frame _root_.MoulinTables.Two.Run.Frame.Order
open MoulinCores.Run (Lin Quad Circuit val total drawn const times lin quad squared)
open MoulinCores.Circuits (Bit number square root lifted Roots weighed)
open MoulinCores.Run.Wired (roleClass class_masked class_opens class_matched class_pub class_formed rd rd_mul rd_up rd_scale
  wire_const wire_times wire_draw_none wire_plus wire_total lin_value quad_value parity_sum truth_kept truth_opened two_dvd)
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {o : F.Order} {L : F.Layout C C'}

/-- The ring of the wide part, in the form that the program names. -/
def word (r : Row) : Ring r ≃+* ZMod (2 ^ (r.wideTop.val + 1)) := ZMod.ringEquivCongr (by cases r <;> rfl)
theorem word_apply (r : Row) (v : Ring r) : word r v = (v.val : ZMod (2 ^ (r.wideTop.val + 1))) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val v, map_natCast]
/-- The value belongs to the nonce (`true`) or to the kit of an attempt. -/
def _root_.MoulinTables.Two.Run.Frame.Lifted.part : F.Lifted → Bool × F.Index | .wide a .. | .narrow a .. => (true, a) | .low a _ => (false, a)
@[inherit_doc Lifted.part] def _root_.MoulinTables.Two.Run.Frame.Root.part : F.Root → Bool × F.Index
  | .mask l => l.part | .sign a _ => (true, a) | .cell a _ => (false, a)
theorem lifted_part {l : F.Lifted} {b a} (e : l.part = (b, a)) : l.index = a := by cases l <;> cases e <;> rfl
theorem root_part {r : F.Root} {b a} (e : r.part = (b, a)) : r.index = a := by
  rcases r with l | _ | _
  exacts [lifted_part e, by cases e; rfl, by cases e; rfl]

theorem role_idle {x} (hx : ¬ o.Has x.index) : (o.program L).role x = .idle := if_neg hx
theorem role_square {r} (hx : o.Has (Root.index r)) : (o.program L).role (.square r) =
    .opened (L.panel (.square r)) (squared (rootWire r)) .fixed := if_pos hx
theorem role_wide {a i x} (hx : o.Has (Spot.index (.wide a i x))) : (o.program L).role (.wide a i x) = .kept (L.panel (.wide a i x))
    (quad (G := F.setting C C') (F.slot a) (F.wide.gates.form x) (fun _ => ()) (wideWire a i)) := if_pos hx
theorem role_narrow {a i x} (hx : o.Has (Spot.index (.narrow a i x))) : (o.program L).role (.narrow a i x) = .kept (L.panel (.narrow a i x))
    (quad (G := F.setting C C') (F.slot a) (F.narrow.gates.form x) (fun _ => ()) (narrowWire a i)) := if_pos hx
theorem role_toss {a x} (hx : o.Has (Spot.index (.toss a x))) : (o.program L).role (.toss a x) = .kept (L.panel (.toss a x))
    (quad (G := F.setting C C') (F.slot a) (F.kit.toss.form x) (fun _ => ()) (tossWire a)) := if_pos hx
theorem role_cells {a x} (hx : o.Has (Spot.index (.cells a x))) : (o.program L).role (.cells a x) = .kept (L.panel (.cells a x))
    (quad (G := F.setting C C') (F.slot a) (F.kit.cells.form x) (fun _ => ()) (cellsWire a)) := if_pos hx
theorem role_lifted {l} (hx : o.Has (Lifted.index l)) : (o.program L).role (.lifted l) = .opened (L.panel (.lifted l))
    ⟨(liftedForm l).prods, parityWire (.mask l) :: (liftedForm l).lin⟩ .covered := if_pos hx
theorem role_cover {a c} (hx : o.Has (Spot.index (.cover a c))) : (o.program L).role (.cover a c) =
    .opened (L.panel (.cover a c)) (coverForm a c) .covered := if_pos hx
theorem role_difference {a} (hx : o.Has (Spot.index (.difference a))) : (o.program L).role (.difference a) =
    .opened (L.panel (.difference a)) (differenceForm a) .covered := if_pos hx

theorem role_gram {a i} (hx : o.Has (Spot.index (.gram a i))) : (o.program L).role (.gram a i) =
    .opened (L.panel (.gram a i)) (gramForm a i) .covered := if_pos hx

/-- The class of a place. -/
def cls : F.Spot → MoulinCores.Run.Wired.Class
  | .square _ => .fixed | .lifted _ | .cover .. | .difference _ | .gram .. => .covered | _ => .kept
theorem cls_ne (x : F.Spot) : cls x ≠ .input := by cases x <;> nofun
theorem class_role {x} (hx : o.Has x.index) : roleClass ((o.program L).role x) = some (cls x) := by
  cases x
  all_goals first
    | rw [role_square hx] | rw [role_wide hx] | rw [role_narrow hx] | rw [role_toss hx] | rw [role_cells hx] | rw [role_lifted hx]
    | rw [role_cover hx] | rw [role_difference hx] | rw [role_gram hx]
  all_goals rfl
theorem has_of_role {x} (hx : (o.program L).role x ≠ .idle) : o.Has x.index := by_contra fun h => hx (role_idle h)
theorem round_has {x} (hx : o.Has x.index) : (o.program L).round x = x.round := if_pos hx
theorem round_idle {x} (hx : ¬ o.Has x.index) : (o.program L).round x = 0 := if_neg hx
theorem opens_iff {x how} : (o.program L).Opens x how ↔
    o.Has x.index ∧ ((how = .fixed ∧ cls x = .fixed) ∨ (how = .covered ∧ cls x = .covered)) := by
  by_cases hx : o.Has x.index
  · exact (class_opens (class_role hx)).trans (and_iff_right hx).symm
  · exact iff_of_false (by unfold Program.Opens; rw [role_idle hx]; nofun) fun h => hx h.1
theorem opens_covered {x} : (o.program L).Opens x .covered ↔ o.Has x.index ∧ cls x = .covered :=
  opens_iff.trans (and_congr_right fun _ => ⟨fun h => h.elim (nomatch ·.1) (·.2), fun h => .inr ⟨rfl, h⟩⟩)
theorem opens_fixed {x} : (o.program L).Opens x .fixed ↔ o.Has x.index ∧ cls x = .fixed :=
  opens_iff.trans (and_congr_right fun _ => ⟨fun h => h.elim (·.2) (nomatch ·.1), fun h => .inl ⟨rfl, h⟩⟩)
theorem matched_iff {x} : (o.program L).Matched x ↔ o.Has x.index ∧ (cls x = .kept ∨ cls x = .covered) := by
  by_cases hx : o.Has x.index
  · exact (class_matched (class_role hx) (cls_ne x)).trans (by cases x <;> simp [cls, hx])
  · exact iff_of_false (by unfold Program.Matched; rw [role_idle hx]; exact id) fun h => hx h.1
theorem formed_has {x} (hx : o.Has x.index) : (o.program L).Formed x :=
  (class_formed (class_role hx) (cls_ne x)).2 (by cases x <;> simp [cls])
theorem sealed : (o.program L).Sealed := fun x => by
  by_cases hx : o.Has x.index
  · have := class_role (L := L) hx
    rcases e : (o.program L).role x with _ | _ | _ | _ | ⟨_, _, _ | _ | _⟩ | _ | ⟨_, _, _, _, _ | _⟩ <;> rw [e] at this <;>
      first | trivial | cases this
  · rw [role_idle hx]; trivial
theorem not_linked : ¬ (o.program L).Linked := Finset.not_nonempty_empty
/-- No place is a sum place or a note. -/
theorem not_sum {x S a ws c b} : (o.program L).role x ≠ .sum S a ws c b := fun e => by
  have := class_role (L := L) (has_of_role (x := x) (by rw [e]; nofun))
  rw [e] at this
  cases b <;> cases x <;> cases this
theorem not_note {x j v} : (o.program L).role x ≠ .note j v := fun e => by
  have := class_role (L := L) (has_of_role (x := x) (by rw [e]; nofun))
  rw [e] at this
  cases x <;> cases this
theorem pub_has {x} (hx : o.Has x.index) (hc : cls x ≠ .kept) (e) : (o.program L).pub e x = e x := class_pub (class_role hx) (by cases x <;> simp_all [cls]) e
theorem before_has {x r} (hx : o.Has x.index) (hr : x.round < r) (e) : (o.program L).before r e x = e x :=
  before_apply _ e ((round_has hx).trans_lt hr)

/-! ## Sums of pieces, and the bits on the wires -/
section Bits
variable {β : Type} [AddCommMonoid β] (t : Sets p.Party p.f → F.Sources × F.Values) (e : F.Values)
/-- The sum of the pieces of all sets. -/
def tot (g : F.Sources × F.Values → β) : β := ∑ U, g (t U)
/-- The value under a square. -/
def rootAt (r : F.Root) : ZMod (2 ^ (r.size.val + 1)) := tot t (·.1.root r)
/-- The value of the wire of a kept place. -/
def keptAt (x : F.Spot) : (F.kind x.sort).V := tot t (·.2 x) + e x
def wideBits (a : F.Index) (i : Fin (5 * 256)) : Option (Fin F.wide.drawn) ⊕ F.wide.gates.Gate → Bit
  | .inl none => parity (rootAt t (.sign a (.inl i))) | .inl (some b) => tot t (·.1.wide a i b) | .inr x => keptAt t e (.wide a i x)
def narrowBits (a : F.Index) (i : Fin (6 * 256)) : Option (Fin F.narrow.drawn) ⊕ F.narrow.gates.Gate → Bit
  | .inl none => parity (rootAt t (.sign a (.inr i))) | .inl (some b) => tot t (·.1.narrow a i b) | .inr x => keptAt t e (.narrow a i x)
def tossBits (a : F.Index) : Fin F.kit.drawn ⊕ F.kit.toss.Gate → Bit
  | .inl b => tot t (·.1.coin a b) | .inr x => keptAt t e (.toss a x)
def cellsBits (a : F.Index) : (Fin p.row.cellBits ⊕ Fin p.row.top) ⊕ F.kit.cells.Gate → Bit
  | .inl (.inl b) => parity (rootAt t (.cell a (p.row.topBit b))) | .inl (.inr i) => (F.kit.above i).value () (tossBits t e a)
  | .inr x => keptAt t e (.cells a x)
/-- The bit that opens under a lifted mask. -/
def liftedBit : F.Lifted → Bit
  | .wide a i b => (F.wide.out b).value () (wideBits t e a i) | .narrow a i b => (F.narrow.out b).value () (narrowBits t e a i)
  | .low a b => (F.kit.low b).value () (tossBits t e a)
end Bits

section Wires
variable (P : (F.setting C C').Program) (h : (F.setting C C').Hand) (e : F.Values)
/-- A bit, as a point. -/
abbrev upE (F : Frame p) : Bit →+* F.E := ZMod.castHom (dvd_refl 2) F.E
theorem prE_up (b : Bit) : F.prE (upE F b) = b := F.bits.pr_up b
theorem wire_drawBit {s} (g : F.Sources → Bit) : P.wire (draw s .bit g) none h e = upE F (tot h.t (g ·.1)) := by
  rw [tot, map_sum]; exact wire_draw_none P h e _
theorem wire_parity (r) : P.wire (parityWire r) none h e = upE F (parity (rootAt h.t r)) :=
  (wire_drawBit P h e _).trans (by rw [rootAt, tot, tot, parity_sum])
theorem wire_heldAt (x : F.Spot) : P.wire (held x) none h e = (∑ U, (F.kind x.sort).up ((h.t U).2 x)) + (F.kind x.sort).up (e x) := by
  rw [held, wire_held, wire_mask_none]
theorem wire_wideWire (a i v) : P.wire (wideWire a i v) none h e = upE F (wideBits h.t e a i v) := by
  rcases v with (_ | b) | x
  exacts [wire_parity P h e _, wire_drawBit P h e _, (wire_heldAt P h e _).trans (by rw [wideBits, keptAt, tot, map_add, map_sum])]
theorem wire_narrowWire (a i v) : P.wire (narrowWire a i v) none h e = upE F (narrowBits h.t e a i v) := by
  rcases v with (_ | b) | x
  exacts [wire_parity P h e _, wire_drawBit P h e _, (wire_heldAt P h e _).trans (by rw [narrowBits, keptAt, tot, map_add, map_sum])]
theorem wire_tossWire (a v) : P.wire (tossWire a v) none h e = upE F (tossBits h.t e a v) := by
  rcases v with b | x
  exacts [wire_drawBit P h e _, (wire_heldAt P h e _).trans (by rw [tossBits, keptAt, tot, map_add, map_sum])]
theorem wire_cellsWire (a v) : P.wire (cellsWire a v) none h e = upE F (cellsBits h.t e a v) := by
  rcases v with (b | b) | x
  exacts [wire_parity P h e _, lin_value P h e _ _ _ _ (Lin.reads_all _) fun v _ => wire_tossWire P h e a v,
    (wire_heldAt P h e _).trans (by rw [cellsBits, keptAt, tot, map_add, map_sum])]
theorem form_lifted (l) : P.form (liftedForm l) 1 none h e = upE F (liftedBit h.t e l) := by
  rcases l with ⟨a, i, b⟩ | ⟨a, i, b⟩ | ⟨a, b⟩
  exacts [quad_value P h e _ _ _ _ (Quad.reads_all _) fun v _ => wire_wideWire P h e a i v,
    quad_value P h e _ _ _ _ (Quad.reads_all _) fun v _ => wire_narrowWire P h e a i v,
    quad_value P h e _ _ _ _ (Quad.reads_all _) fun v _ => wire_tossWire P h e a v]
theorem wire_verdict (a : F.Index) (j) : P.wire (lin (G := F.setting C C') (F.slot a) (F.kit.verdict j) (fun _ => ()) (cellsWire a)) none h e =
    upE F ((F.kit.verdict j).value () (cellsBits h.t e a)) := lin_value P h e _ _ _ _ (Lin.reads_all _) fun v _ => wire_cellsWire P h e a v
theorem rd_draw {s} (n : Fin 22) (g : F.Sources → ZMod (2 ^ (n.val + 1))) :
    rd F.words n (P.wire (draw s (.ring n) g) none h e) = tot h.t (g ·.1) := by
  rw [draw, wire_draw_none, rd, map_sum]; exact sum_congr rfl fun U _ => rd_up F.words n _
theorem rd_root (r) : rd F.words r.size (P.wire (rootWire r) none h e) = rootAt h.t r := rd_draw P h e _ _
theorem rd_squared (r) : rd F.words r.size (P.form (squared (rootWire r)) 1 none h e) = square (rootAt h.t r) := by
  have k : P.wire (rootWire (C := C) (C' := C') r) none h e ∈ F.words.alg.range := by
    rw [rootWire, draw, wire_draw_none]; exact sum_mem fun U _ => (F.words.kind r.size).up_mem _
  rw [form_one]
  simp only [squared, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [rd, map_add]
  exact congrArg₂ (· + ·) ((rd_mul F.words _ k k).trans (by rw [rd_root, sq])) (rd_root P h e r)
variable {h} (hV : P.Values h)
include hV
theorem mem {k : Kind p.Party F.R.Slot} (y : (F.setting C C').Wire k) : P.wire y none h e ∈ k.W := wire_mem P h e (fun s c => (hV.1 s c).1) hV.2 y
theorem rd_times {n : Fin 22} (c : F.Values → ZMod (2 ^ (n.val + 1))) (y : F.Line C C' (.ring n)) :
    rd F.words n (P.wire (times c y) none h e) = c e * rd F.words n (P.wire y none h e) := by
  rw [wire_times, rd_mul F.words n ((F.words.kind n).up_mem _) (mem P e hV y), rd_up]
theorem rd_upWire (r) : rd F.words r.size (P.wire (upWire r) none h e) = lifted (rootAt h.t r) (e (.square r)) := by
  rw [upWire, rd_times P e hV, wire_plus, wire_const, rd, map_add, (F.words.kind _).pr_up, lifted, mul_comm, sub_eq_add_neg (_ : ZMod _) (root _)]
  exact congrArg (fun y => (y + _) * _) (rd_root P h e r)
theorem rd_scaleTo {m : Fin 22} (n : Fin 22) {c : ℤ} (hc : (2 : ℤ) ^ (n.val + 1) ∣ c * 2 ^ (m.val + 1)) (y : F.Line C C' (.ring m)) :
    rd F.words n (P.wire (scaleTo n c y) none h e) = c * ((rd F.words m (P.wire y none h e)).val : ZMod (2 ^ (n.val + 1))) := by
  rw [scaleTo, wire_map]; exact rd_scale F.words m n hc (mem P e hV y)
/-- The 22 lifted bits of the cell `a`, each at its weight. -/
theorem rd_cells (a : F.Index) : rd F.words 21 (((List.finRange 22).map fun b => P.wire (scaleTo 21 (2 ^ b.val) (upWire (.cell a b))) none h e).sum) =
    weighed (n := 21) fun b : Fin 22 => lifted (rootAt h.t (.cell a b)) (e (.square (.cell a b))) := by
  rw [rd, map_list_sum, List.map_map, weighed, Fin.sum_univ_def]
  refine congrArg _ (List.map_congr_left fun b _ => ?_)
  refine (rd_scaleTo P e hV (m := (Root.cell a b).size) 21 (by simpa using two_dvd 21 b (by omega) 1) _).trans ?_
  rw [rd_upWire P e hV]
  exact congrArg₂ (· * ·) (by push_cast; rfl) rfl
end Wires

/-! ## True replies -/
variable (h : (F.setting C C').Hand) (x : p.Party → Unit) (e : F.Values)
/-- The replies that a place reads. -/
abbrev prior (o : F.Order) (L : F.Layout C C') (y : F.Spot) (e : F.Values) : F.Values := (o.program L).before y.round e
theorem truth_square {r} (hx : o.Has (Root.index r)) : (o.program L).truth h x e (.square r) = square (rootAt h.t r) :=
  (truth_opened (role_square hx)).trans (rd_squared _ h _ r)
theorem truth_wide {a i y} (hx : o.Has (Spot.index (.wide a i y))) : (o.program L).truth h x e (.wide a i y) =
    (F.wide.gates.form y).value () (wideBits h.t (prior o L (.wide a i y) e) a i) - tot h.t (·.2 (.wide a i y)) := by
  rw [truth_kept (role_wide hx), round_has (x := .wide a i y) hx,
    quad_value _ h _ _ _ _ _ (Quad.reads_all _) fun v _ => wire_wideWire _ h _ a i v]
  exact congrArg (· - _) (prE_up _)
theorem truth_narrow {a i y} (hx : o.Has (Spot.index (.narrow a i y))) : (o.program L).truth h x e (.narrow a i y) =
    (F.narrow.gates.form y).value () (narrowBits h.t (prior o L (.narrow a i y) e) a i) - tot h.t (·.2 (.narrow a i y)) := by
  rw [truth_kept (role_narrow hx), round_has (x := .narrow a i y) hx,
    quad_value _ h _ _ _ _ _ (Quad.reads_all _) fun v _ => wire_narrowWire _ h _ a i v]
  exact congrArg (· - _) (prE_up _)
theorem truth_toss {a y} (hx : o.Has (Spot.index (.toss a y))) : (o.program L).truth h x e (.toss a y) =
    (F.kit.toss.form y).value () (tossBits h.t (prior o L (.toss a y) e) a) - tot h.t (·.2 (.toss a y)) := by
  rw [truth_kept (role_toss hx), round_has (x := .toss a y) hx,
    quad_value _ h _ _ _ _ _ (Quad.reads_all _) fun v _ => wire_tossWire _ h _ a v]
  exact congrArg (· - _) (prE_up _)
theorem truth_cells {a y} (hx : o.Has (Spot.index (.cells a y))) : (o.program L).truth h x e (.cells a y) =
    (F.kit.cells.form y).value () (cellsBits h.t (prior o L (.cells a y) e) a) - tot h.t (·.2 (.cells a y)) := by
  rw [truth_kept (role_cells hx), round_has (x := .cells a y) hx,
    quad_value _ h _ _ _ _ _ (Quad.reads_all _) fun v _ => wire_cellsWire _ h _ a v]
  exact congrArg (· - _) (prE_up _)
theorem truth_lifted {l} (hx : o.Has (Lifted.index l)) : (o.program L).truth h x e (.lifted l) =
    liftedBit h.t (prior o L (.lifted l) e) l + parity (rootAt h.t (.mask l)) := by
  have := form_lifted (o.program L) h (prior o L (.lifted l) e) l
  rw [form_one] at this
  rw [truth_opened (role_lifted hx), round_has (x := .lifted l) hx, form_one, List.map_cons, List.sum_cons, add_left_comm, this,
    wire_parity, add_comm]
  exact (map_add F.prE _ _).trans (congrArg₂ (· + ·) (prE_up _) (prE_up _))
/-- What `pr` reads, modulo `2^n` and `2^22`. -/
def rdShort (F : Frame p) : F.words.R →+ ZMod (2 ^ (p.row.wideTop.val + 1)) := (F.words.kind p.row.wideTop).pr
def rdDial (F : Frame p) : F.words.R →+ Dial := (F.words.kind 21).pr
theorem truth_gram {a i} (hx : o.Has (Spot.index (.gram a i))) : (o.program L).truth h x e (.gram a i) = F.pr (h.las .wide i) - tot h.t fun t => (t.1.piece a).2.1 i := by
  rw [truth_opened (role_gram hx), form_one]
  simp only [gramForm, List.map_nil, List.sum_nil, zero_add, List.map_cons, List.sum_cons, add_zero]
  rw [wire_last, draw, wire_draw_none, sub_eq_add_neg, tot, ← sum_neg_distrib]
  exact (map_add F.pr _ _).trans (congrArg _ ((map_sum F.pr _ _).trans (sum_congr rfl fun U _ => F.back _)))
variable {h} (hV : (o.program L).Values h)
include hV
theorem truth_cover {a c} (hx : o.Has (Spot.index (.cover a c))) : (o.program L).truth h x e (.cover a c) =
    rdShort F (((coverForm a c).prods.map fun t => (o.program L).wire t.1 none h (prior o L (.cover a c) e) *
      (o.program L).wire t.2 none h (prior o L (.cover a c) e)).sum) - tot h.t fun t => word p.row ((t.1.piece a).1 c) := by
  have l : (coverForm (C := C) (C' := C') a c).lin = [times (fun _ => -1) (draw (F.slot a) (.ring p.row.wideTop) fun t => ((t.piece a).1 c).val)] := rfl
  rw [truth_opened (role_cover hx), round_has (x := .cover a c) hx, form_one, l]
  generalize (coverForm (C := C) (C' := C') a c).prods = ps
  rw [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, sub_eq_add_neg]
  refine (map_add (rdShort F) _ _).trans (congrArg (_ + ·) ?_)
  simp only [word_apply]
  exact (rd_times _ _ hV (n := p.row.wideTop) _ _).trans ((congrArg _ (rd_draw _ h _ p.row.wideTop _)).trans (neg_one_mul _))
theorem truth_difference {a} (hx : o.Has (Spot.index (.difference a))) : (o.program L).truth h x e (.difference a) =
    tot h.t (fun t => (-(t.1.piece a).turn (t.1.round a) : Dial)) +
      ((weighed (n := 21) fun b : Fin 22 => lifted (rootAt h.t (.cell a b)) (prior o L (.difference a) e (.square (.cell a b))) : Dial) +
      rdDial F (((List.finRange p.row.lowBits).map fun b =>
        (o.program L).wire (scaleTo 21 (-2 ^ b.val) (bitWire (.low a b))) none h (prior o L (.difference a) e)).sum)) := by
  rw [truth_opened (role_difference hx), round_has (x := .difference a) hx, form_one]
  have d := rd_draw (s := F.slot a) (o.program L) h (prior o L (.difference a) e) 21 fun t => (-(t.piece a).turn (t.round a) : Dial)
  have c := rd_cells (o.program L) (prior o L (.difference a) e) hV a
  simp only [differenceForm, List.map_nil, List.sum_nil, zero_add, List.map_cons, List.sum_cons, List.map_append, List.sum_append, List.map_map]
  refine (map_add (rdDial F) _ _).trans ?_
  rw [map_add, add_assoc]
  exact congrArg₂ (· + ·) d (congrArg₂ (· + ·) c rfl)

end MoulinTables.Two.Run.Wired

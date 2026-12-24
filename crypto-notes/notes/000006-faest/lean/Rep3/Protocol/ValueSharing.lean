import Rep3.Protocol.ValueAlgebra
import Rep3.Protocol.Strings
import Rep3.Protocol.Lengths
import Rep3.Protocol.Paths
/-! Before an equivocation, the honest shares form a sharing, and each step acts on its values. -/
namespace Faest.Rep3.Three.Val
open Paths

section
variable (F : Full) (r : Nat)
def s0 : Hand := (F.left r).nxt
def s1 : Hand := (F.right r).own
def s2 : Hand := (F.left r).own
def w0 : Bits := F.got (F.c + 2) r
def w1 : Bits := (F.right r).toPrev (F.op r)
def w2 : Bits := (F.left r).toPrev (F.op r)
def pv : Bits := (F.left r).value (F.op r) ((F.right r).toNext (F.op r)) (w0 F r)
def pv' : Bits := (F.right r).value (F.op r)
  (if ((F.op r).shows (F.c + 1)).isSome then (F.nominal r).toNext (F.op r) else F.got (F.c + 1) r) (w2 F r)

theorem next0 : (s0 F (r + 1)).toShare = (s0 F r).update (w0 F r) (pv F r) (F.op r) := rfl
theorem next2 : (s2 F (r + 1)).toShare = (s2 F r).update (w2 F r) (pv F r) (F.op r) := rfl
theorem left_eq : F.left r = ⟨s2 F r, s0 F r, F.input (F.c + 2)⟩ := rfl
theorem nominal_eq : F.nominal r = ⟨s0 F r, s1 F r, []⟩ := rfl
@[simp] theorem j0 : (s0 F r).j = F.c := rfl
@[simp] theorem j1 : (s1 F r).j = F.c + 1 := rfl
@[simp] theorem j2 : (s2 F r).j = F.c + 2 := rfl
@[simp] theorem f0 : (s0 F r).fixed = F.fixed := rfl
@[simp] theorem f1 : (s1 F r).fixed = F.fixed := rfl
@[simp] theorem f2 : (s2 F r).fixed = F.fixed := rfl
@[simp] theorem d0 : (s0 F r).drawn = F.blocks F.c r := rfl
@[simp] theorem d1 : (s1 F r).drawn = F.blocks (F.c + 1) r := rfl
@[simp] theorem d2 : (s2 F r).drawn = F.blocks (F.c + 2) r := rfl

/-- The values of the wires. -/
def clear : State := ⟨fun w => (s0 F r).state.val w + (s1 F r).state.val w + (s2 F r).state.val w, (s2 F r).state.pub⟩
theorem memory_eq (c) : F.memory r c = (s0 F r).memory c + (s1 F r).memory c + (s2 F r).memory c := rfl
theorem tosses_eq : F.tosses r = (s2 F r).tosses := rfl
end

variable {F : Full} {C : Choice} {P : Program} {B r : Nat}

theorem agreed_iff : F.agreed r = true ↔ ∀ s, s < r → ∀ ps sh, F.op s = .layer ps sh → F.got (F.c + 1) s = maskedPart ps (F.got (F.c + 2) s) := by
  simp only [Full.agreed, List.all_eq_true, List.mem_range]
  refine forall_congr' fun s => forall_congr' fun _ => ?_
  cases F.op s <;> simp

theorem agreed_le {s} (a : F.agreed r = true) (l : s ≤ r := by omega) : F.agreed s = true :=
  agreed_iff.2 fun t h => agreed_iff.1 a t (by omega)

variable (g : F.Good C P B)
include g

theorem pv_toss {p s} (e : F.op r = .toss p s) : pv F r = F.drawn r ∧ pv' F r = F.drawn r := by
  have l (j) : (F.blocks j r .main).length = 128 * p.tossed s := by rw [g.blocks, e]; rfl
  simp only [pv, pv', e, Me.value, Me.toNext, Op.shows, Option.isSome_some, ite_true, Hand.secret, Option.getD_some, Full.drawn,
    Full.nominal, Full.left, Full.right, Full.leftOf, Full.rightOf, Full.hand, List.take_left' (l _)]
  constructor <;> ac_rfl

theorem same_value (a : F.agreed (r + 1) = true) (h : Hand) (w) : h.update w (pv' F r) (F.op r) = h.update w (pv F r) (F.op r) := by
  cases e : F.op r with
  | toss p s => rw [(pv_toss g e).1, (pv_toss g e).2]
  | layer ps sh =>
    suffices pv' F r = pv F r by rw [this]
    simp only [pv, pv', e, Me.value, Me.toNext, Op.shows, Option.isSome_none, Bool.false_eq_true, ite_false, w0, w2,
      agreed_iff.1 a r (by omega) ps sh e]
    ac_rfl
  | _ => simp only [Hand.update]

theorem next1 (a : F.agreed (r + 1) = true) : (s1 F (r + 1)).toShare = (s1 F r).update (w1 F r) (pv F r) (F.op r) := same_value g a _ _

theorem hidden (a : F.agreed r = true) : (F.right r).nxt = s2 F r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    refine congrArg (F.hand (r + 1) (F.c + 2)) ?_
    show (F.right r).nxt.update (w2 F r) (pv' F r) (F.op r) = (s2 F r).update (w2 F r) (pv F r) (F.op r)
    rw [same_value g a, ih (agreed_le a)]

theorem right_eq (a : F.agreed r = true) : F.right r = ⟨s1 F r, s2 F r, F.input (F.c + 1)⟩ := by rw [← hidden g a]; rfl

theorem commons (a : F.agreed r = true) :
    common (s0 F r).toShare = common (s2 F r).toShare ∧ common (s1 F r).toShare = common (s2 F r).toShare := by
  induction r with
  | zero => exact ⟨rfl, rfl⟩
  | succ r ih =>
    rw [next0, next1 g a, next2]
    exact ⟨common_update (ih (agreed_le a)).1 .., common_update (ih (agreed_le a)).2 ..⟩

theorem pub0 (a : F.agreed r = true) : (s0 F r).state.pub = (s2 F r).state.pub := (Prod.mk.inj (commons g a).1).1
theorem pub1 (a : F.agreed r = true) : (s1 F r).state.pub = (s2 F r).state.pub := (Prod.mk.inj (commons g a).2).1
theorem toss0 (a : F.agreed r = true) : (s0 F r).tosses = (s2 F r).tosses := (Prod.mk.inj (commons g a).1).2
theorem toss1 (a : F.agreed r = true) : (s1 F r).tosses = (s2 F r).tosses := (Prod.mk.inj (commons g a).2).2

theorem get_sum (a : F.agreed r = true) {l : Lin} (h : l.Affine) : (s0 F r).get l + (s1 F r).get l + (s2 F r).get l = l (clear F r) := by
  have st (x : Hand) : x.get l = l ⟨x.state.val, x.state.pub⟩ + if x.j = x.fixed then 0 else l ⟨fun _ => 0, x.state.pub⟩ := rfl
  rw [clear, h, h]
  simp only [st, pub0 g a, pub1 g a, j0, j1, j2, f0, f1, f2]
  clear st h a g
  rcases party_cases F.c F.fixed with e | e | e <;>
    simp only [e, ite_true, ite_false, ne01, ne02, ne10, ne20, ne12, ne21] <;> clear e <;> grind

theorem operand_sum (a : F.agreed r = true) {l : Lin} (h : l.Affine) (p) :
    (s0 F r).operand p l + (s1 F r).operand p l + (s2 F r).operand p l = p.field.proj (l (clear F r)) := by
  simp only [Hand.operand, ← Subfield.proj_add, get_sum g a h]

/-! ## The wires -/

theorem clear_quiet (a : F.agreed (r + 1) = true) (q : Quiet (F.op r)) : clear F (r + 1) = clear F r ∧ (F.slips (r + 1)).1 = (F.slips r).1 := by
  constructor
  · simp only [clear, next0, next1 g a, next2, state_quiet _ _ _ q]
  · rw [Full.slips]; revert q; cases F.op r <;> first | exact False.elim | exact fun _ => rfl

theorem clear_input (a : F.agreed 1 = true) (i j) : (clear F 1).val (.input i j) = .ofBool ((F.inputs P i).getLsbD j) := by
  have e : F.op 0 = _ := g.shape.first
  have l (j) : (F.blocks j 0 .main).length = P.inputs (j + 2) := by rw [g.blocks, e]; rfl
  have l0 : (F.got (F.c + 2) 0).length = P.inputs F.c := by
    rw [g.length_gotLeft, e, Op.sizeToPrev]; split <;> simp [*]
  simp only [clear, next0, next1 g a, next2, e, Hand.update, State.start, ← GF.ofBool_xor, Full.inputs, getLsbD_ofBits, getD_eq_bitAt,
    w0, w1, w2, left_eq, right_eq g (agreed_le (s := 0) a), Me.toPrev, Me.i]
  congr 1
  rcases party_cases F.c i with rfl | rfl | rfl <;>
    simp only [j0, j1, j2, d0, d1, d2, p11, p21, ite_true, ite_false, ne01, ne02, ne10, ne20, ne12, ne21, bitAt_nil] <;>
    rw [bitAt_xor (by simp [l, l0])]
  · by_cases h : j < P.inputs F.c
    · simp [h]
    · rw [bitAt_of_le (by omega), bitAt_of_le (by simp [l]; omega)]; simp
  · simp
  · cases bitAt (F.blocks F.c 0 .main) j <;> simp

theorem clear_random (a : F.agreed (r + 1) = true) {w G} (e : F.op r = .random w G) :
    clear F (r + 1) = (clear F r).set w (G.decode (F.drawn r)) := by
  have l (j) : (F.blocks j r .main).length = G.size := by rw [g.blocks, e]; rfl
  rw [Full.drawn, decode_xorBits _ (by simp [l]), decode_xorBits _ (by simp [l])]
  simp only [clear, next0, next1 g a, next2, e, Hand.update, State.set, d0, d1, d2]
  congr 1; funext x; split <;> rfl

theorem layer_other (a : F.agreed (r + 1) = true) {ps sh} (e : F.op r = .layer ps sh) :
    (∀ w, (∀ p ∈ ps, w ≠ .result p.name) → (clear F (r + 1)).val w = (clear F r).val w) ∧
    ∀ n, (∀ p ∈ ps, n ≠ p.name) → (clear F (r + 1)).pub n = (clear F r).pub n := by
  simp only [clear, next0, next1 g a, next2, e, state_layer]
  exact ⟨fun w h => by simp only [put_val_other h], fun n h => put_pub_other h⟩

omit g in
theorem pads (e t0 t1 t2 a b c : K) : e + (t1 + b + c) + (t2 + c + a) = t0 + t1 + t2 + (e + (t0 + a + b)) := by grind

theorem layer_sum (a : F.agreed r = true) {ps sh} (e : F.op r = .layer ps sh) {p} (m : p ∈ ps) (af : ∀ l ∈ p.operands, l.Affine) :
    unpack ps (w0 F r) p.name + unpack ps (w1 F r) p.name + unpack ps (w2 F r) p.name =
      p.value (clear F r) + p.field.proj ((s0 F r).mask p + (s1 F r).mask p + (s2 F r).mask p) + unpack ps (F.errors r) p.name := by
  have nd := g.shape.layerNames e
  have l (j) : (F.blocks j r .main).length = packedSize ps := by rw [g.blocks, e]; rfl
  have msg (f j k) : unpack ps (pack ps f ⊻ F.blocks j r .main ⊻ F.blocks k r .main) p.name =
      p.field.proj (f p) + unpack ps (F.blocks j r .main) p.name + unpack ps (F.blocks k r .main) p.name := by
    rw [unpack_xor (by simp [l]), unpack_xor (by simp [l]), unpack_pack nd m]
  simp only [Product.operands, List.forall_mem_cons] at af
  rw [Full.errors, unpack_xor (by rw [g.length_gotLeft, g.length_nominalPrev])]
  simp only [w0, w1, w2, e, left_eq, right_eq g a, nominal_eq, Me.toPrev, d0, d1, d2, msg, Me.operand]
  refine (pads ..).trans (congrArg (· + _) ?_)
  have sort (x y z a b c u v w : K) : x + a + u + (y + b + v) + (z + c + w) = x + y + z + (a + b + c) + (u + v + w) := by
    clear msg l nd af m e g; grind
  rw [← Subfield.proj_add, ← Subfield.proj_add, sort, cross_sum, operand_sum g a af.1, operand_sum g a af.2.1, operand_sum g a af.2.2.1,
    Subfield.proj_add, Subfield.proj_add, Subfield.proj_mul, Subfield.proj_proj, Product.value]

theorem layer_new (a : F.agreed (r + 1) = true) {ps sh} (e : F.op r = .layer ps sh) {p} (m : p ∈ ps) (af : ∀ l ∈ p.operands, l.Affine)
    (hm : p.masked = true → p.field.proj ((clear F r).val (.mask p.name)) = (clear F r).val (.mask p.name)) :
    (clear F (r + 1)).val (.result p.name) = p.value (clear F r) + unpack ps (F.errors r) p.name ∧
    (p.masked = true → (clear F (r + 1)).pub p.name = p.value (clear F r) + unpack ps (F.errors r) p.name + (clear F r).val (.mask p.name)) := by
  have nd := g.shape.layerNames e
  have sum := layer_sum g (agreed_le a) e m af
  have mk : (s0 F r).mask p + (s1 F r).mask p + (s2 F r).mask p = if p.masked then (clear F r).val (.mask p.name) else 0 := by
    unfold Hand.mask; split <;> simp [clear]
  rw [show p.field.proj (_ + _) = (s0 F r).mask p + (s1 F r).mask p + (s2 F r).mask p by rw [mk]; split; exact hm ‹_›; simp] at sum
  generalize clear F r = s at *
  simp only [clear, next0, next1 g a, next2, e, state_layer, (put_mem nd m).1]
  refine ⟨by clear mk hm af nd m e a g; grind, fun k => ?_⟩
  rw [mk, ite_eq_left k] at sum
  have : pv F r = maskedPart ps (w2 F r) ⊻ maskedPart ps (w1 F r) ⊻ maskedPart ps (w0 F r) := by
    simp only [pv, w1, w2, e, Me.value, Me.toNext]
  rw [(put_mem nd m).2 k, this, unpack_xor (by simp), unpack_xor (by simp)]
  simp only [unpack_maskedPart nd m k]
  clear this mk hm af nd m e a g; grind

/-! ## The values of a check -/

omit g in
theorem shares_sum {f : Secret} (h : f.Additive) : f (s0 F r).memory + f (s1 F r).memory + f (s2 F r).memory = f (F.memory r) := by
  rw [← h, ← h]; rfl

theorem memory_load (a : F.agreed (r + 1) = true) {ps} (e : F.op r = .load ps) (af : ∀ p ∈ ps, ∀ l ∈ p.operands, l.Affine) :
    F.memory (r + 1) = .load ps (· (clear F r)) := by
  have a' : F.agreed r = true := agreed_le a
  funext c
  simp only [memory_eq, next0, next1 g a, next2, e, Hand.update]
  simp only [Product.operands, List.forall_mem_cons] at af
  rcases c with t | t | t | _ | _ <;> simp only [Memory.load, K.add_zero] <;> rcases h : ps[t]? with _ | p <;> simp only [Option.elim, K.add_zero] <;>
    have af := af _ (List.mem_of_getElem? h)
  · exact operand_sum g a' af.1 _
  · exact operand_sum g a' af.2.1 _
  · rw [← operand_sum g a' af.2.2.1, ← get_sum g a' (l := (·.val (.result p.name))) fun _ _ _ => (K.add_zero _).symm]
    exact (by clear af; grind : ∀ a b c x y z : K, a + x + (b + y) + (c + z) = a + b + c + (x + y + z)) _ _ _ _ _ _

theorem memory_reshare (a : F.agreed (r + 1) = true) {p s} (e : F.op r = .reshare p s) {slot} (m : slot ∈ p.slots s)
    (ad : ∀ q ∈ p.sum (F.tosses r) s slot, q.1.Additive ∧ q.2.Additive) :
    F.memory (r + 1) (.reshared s slot) = inner (p.sum (F.tosses r) s slot) (F.memory r) + (F.slips (r + 1)).2 (.reshared s slot) := by
  have a' : F.agreed r = true := agreed_le a
  have l (j) : (F.blocks j r .main).length = 128 * (p.slots s).length := by rw [g.blocks, e]; rfl
  have msg (f j k) : element (elements ((p.slots s).map f) ⊻ F.blocks j r .main ⊻ F.blocks k r .main) ((p.slots s).idxOf slot) =
      f slot + element (F.blocks j r .main) ((p.slots s).idxOf slot) + element (F.blocks k r .main) ((p.slots s).idxOf slot) := by
    rw [element_xor (by simp [l]), element_xor (by simp [l]), element_elements]
    have := List.idxOf_lt_length_of_mem m
    simp [this]
  simp only [memory_eq, next0, next1 g a, next2, Full.slips, e, Hand.update, ite_true]
  rw [Full.errors, element_xor (by rw [g.length_gotLeft, g.length_nominalPrev])]
  simp only [w0, w1, w2, e, left_eq, right_eq g a', nominal_eq, Me.toPrev, d0, d1, d2, msg, Me.shares, toss0 g a', toss1 g a', ← tosses_eq]
  refine (pads ..).trans (congrArg (· + _) ?_)
  rw [← total_add, ← total_add]
  exact total_congr fun q h => by rw [cross_sum, shares_sum (ad q h).1, shares_sum (ad q h).2]

end Faest.Rep3.Three.Val

import Rep3.Protocol.Defs
/-! The lengths of a party's messages and values. -/
namespace Faest.Rep3.Three

namespace Len
theorem xor (a b : Bits) : (a ⊻ b).length = min a.length b.length := List.length_zipWith
theorem fit (n l) : (fit n l).length = n := by simp [Three.fit]
theorem elements (l : List K) : (elements l).length = 128 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [Three.elements, List.flatMap_cons, List.length_append, toBits_length, List.length_cons] at ih ⊢; omega
theorem pack (ps f) : (pack ps f).length = packedSize ps := by simp [Three.pack, packedSize]
theorem maskedPart (ps w) : (maskedPart ps w).length = packedSize (maskedOf ps) := pack ..
theorem tag (h : Hand) (b x) : (h.tag b x).length = 128 := elements _
theorem draw (op : Op) (j σ n u) : (op.draw j σ n u).length = op.need j u := by simp [Op.draw]
theorem p11 : ∀ i : Party, i + 1 + 1 = i + 2 := by decide
theorem p12 : ∀ i : Party, i + 1 + 2 = i := by decide
theorem p21 : ∀ i : Party, i + 2 + 1 = i := by decide
theorem p22 : ∀ i : Party, i + 2 + 2 = i + 1 := by decide

theorem revealed {p : Plan} (h : 1 ≤ p.folds.length) (T) : (p.revealed T).length = 2 * p.length + 1 := by
  obtain ⟨n, e⟩ : ∃ n, p.folds.length = n + 1 := ⟨p.folds.length - 1, by omega⟩
  simp only [Plan.revealed, Plan.length, e, Plan.claim, List.length_append, List.length_map, List.length_range, List.length_singleton,
    Nat.add_sub_cancel]
  omega

theorem layerNext (ps sh i) : ((Op.layer ps sh).sizeToNext i).getD 0 = packedSize (maskedOf ps) := by
  simp only [Op.sizeToNext]; cases maskedOf ps <;> rfl

theorem size_prev (op : Op) (i : Party) : op.size i (i + 2) = op.sizeToPrev i := ite_eq_left rfl
theorem size_next (op : Op) (i : Party) : op.size i (i + 1) = op.sizeToNext i := by
  rw [Op.size, ite_eq_right ((by decide : ∀ i : Party, i + 1 ≠ i + 2) i), ite_eq_left rfl]
theorem size_self (op : Op) (i : Party) : op.size i i = none := by
  rw [Op.size, ite_eq_right ((by decide : ∀ i : Party, i ≠ i + 2) i), ite_eq_right ((by decide : ∀ i : Party, i ≠ i + 1) i)]
theorem size_fromNext (op : Op) (i : Party) : op.size (i + 1) i = op.sizeToPrev (i + 1) := by rw [← size_prev, p12]
theorem size_fromPrev (op : Op) (i : Party) : op.size (i + 2) i = op.sizeToNext (i + 2) := by rw [← size_next, p21]
theorem size_RL (op : Op) (c : Party) : op.size (c + 1) (c + 2) = op.sizeToNext (c + 1) := by rw [← size_next, p11]
theorem size_LR (op : Op) (c : Party) : op.size (c + 2) (c + 1) = op.sizeToPrev (c + 2) := by rw [← size_prev, p22]

theorem branch (L : Listing) (o) : L.Branch (follow L o) := by
  induction L generalizing o with
  | done => exact .done
  | step i next ih => exact .step _ (fit ..) (ih ..)

theorem verify_mem {S : Settings} {p rest before} (h : Op.verify p ∈ S.opsFrom before rest) :
    ∃ a b, before ++ rest = a ++ .check :: b ∧ p = S.plan a := by
  induction rest generalizing before with
  | nil => cases h
  | cons i rest ih =>
    rcases List.mem_append.1 h with h | h
    · cases i <;> simp [Settings.ops, Plan.ops, syncOps] at h
      exact ⟨_, _, rfl, h⟩
    · simpa using ih h

theorem folds {C : Choice} {P B} (v : C.Valid P B) {o r p} (h : opAt (C.path P.inputs o) r = .verify p) : 1 ≤ p.folds.length := by
  have : Op.verify p ∈ C.path P.inputs o := by
    rw [opAt, List.getD_eq_getElem?_getD] at h
    cases e : (C.path P.inputs o)[r]? <;> rw [e] at h <;> cases h
    exact List.mem_of_getElem? e
  obtain ⟨a, b, e, rfl⟩ := verify_mem ((List.mem_cons.1 this).resolve_left nofun)
  exact (v.plans a b (e ▸ branch ..)).folds.1
end Len

def Hand.Sized (h : Hand) (op : Op) : Prop := ∀ u, (h.drawn u).length = op.need h.j u

theorem Hand.Sized.secret {h : Hand} {op} (s : h.Sized op) (i) : (h.secret i op).length = (op.shows i).getD 0 := by
  cases op <;> try rfl
  · exact s .main
  · rename_i x; simp only [Hand.secret, Op.shows]; cases x i <;> simp

theorem Hand.Sized.pad {h : Hand} {op} (s : h.Sized op) : (h.drawn .pad).length = (op.shows (h.j + 1)).elim 0 fun _ => 128 := by
  rw [s]; cases op <;> rfl

structure Me.Sized (me : Me) (op : Op) : Prop where
  j : me.nxt.j = me.own.j + 1
  own : me.own.Sized op
  nxt : me.nxt.Sized op
  folds : ∀ p, op = .verify p → 1 ≤ p.folds.length

namespace Me.Sized
variable {me : Me} {op : Op}

theorem toPrev (s : me.Sized op) : (me.toPrev op).length = (op.sizeToPrev me.own.j).getD 0 := by
  have a := s.own .main
  have b := s.nxt .main
  cases op with
  | input z =>
    simp only [Op.need, s.j, Len.p12] at b
    simp only [Me.toPrev, Len.xor, Len.fit, b, Op.sizeToPrev, Me.i]; split <;> simp [*]
  | layer ps sh => simp only [Me.toPrev, Len.xor, Len.pack, a, b, Op.need, Op.sizeToPrev, Nat.min_self, Option.getD_some]
  | reshare p k =>
    simp only [Me.toPrev, Len.xor, Len.elements, List.length_map, a, b, Op.need, Op.sizeToPrev, Nat.min_self, Option.getD_some]
  | verify p => simp only [Me.toPrev, Len.elements, List.length_map, Len.revealed (s.folds p rfl), Op.sizeToPrev, Option.getD_some]
  | toss p k => simp [Me.toPrev, Op.shows, Len.tag, Op.sizeToPrev]
  | opening all x => cases e : x (me.own.j + 2) <;> simp [Me.toPrev, Op.shows, Op.sizeToPrev, Me.i, Len.tag, e]
  | _ => rfl

theorem toNext (s : me.Sized op) : (me.toNext op).length = (op.sizeToNext me.own.j).getD 0 := by
  have a := s.own.secret (me.own.j + 1)
  have b := s.own.pad
  cases op with
  | layer ps sh => rw [Len.layerNext]; exact Len.maskedPart ..
  | verify p => exact s.toPrev
  | opening all x =>
    simp only [Me.toNext, List.length_append, Me.i, a, b, Op.sizeToNext]; cases (Op.opening all x).shows (me.own.j + 1) <;> rfl
  | _ => simp only [Me.toNext, List.length_append, Me.i, a, b]; rfl

theorem value_opening {all x a} (s : me.Sized (.opening all x)) (b) (ha : ((Op.opening all x).shows me.own.j).getD 0 ≤ a.length) :
    (me.value (.opening all x) a b).length = ((Op.opening all x).shows me.own.j).getD 0 := by
  simp only [Me.value, Len.xor, s.own.secret, s.nxt.secret, List.length_take, Me.i]; omega

end Me.Sized

namespace Full.Good
variable {F : Full} {C P B} (g : F.Good C P B) (r : Nat)
include g

theorem someFolds (p) (h : F.op r = .verify p) : 1 ≤ p.folds.length := Len.folds g.valid (o := F.out.1) (r := r) (g.path ▸ h)

theorem leftSized : (F.left r).Sized (F.op r) := ⟨(Len.p21 _).symm, g.blocks _ r, g.blocks _ r, g.someFolds r⟩
theorem rightSized : (F.right r).Sized (F.op r) := ⟨(Len.p11 _).symm, g.blocks _ r, g.blocks _ r, g.someFolds r⟩
theorem nominalSized : (F.nominal r).Sized (F.op r) := ⟨rfl, g.blocks _ r, g.blocks _ r, g.someFolds r⟩

theorem length_leftPrev : ((F.left r).toPrev (F.op r)).length = ((F.op r).sizeToPrev (F.c + 2)).getD 0 := (g.leftSized r).toPrev
theorem length_rightPrev : ((F.right r).toPrev (F.op r)).length = ((F.op r).sizeToPrev (F.c + 1)).getD 0 := (g.rightSized r).toPrev
theorem length_rightNext : ((F.right r).toNext (F.op r)).length = ((F.op r).sizeToNext (F.c + 1)).getD 0 := (g.rightSized r).toNext
theorem length_nominalPrev : ((F.nominal r).toPrev (F.op r)).length = ((F.op r).sizeToPrev F.c).getD 0 := (g.nominalSized r).toPrev
theorem length_gotLeft : (F.got (F.c + 2) r).length = ((F.op r).sizeToPrev F.c).getD 0 := by rw [g.got, Len.size_prev]
theorem length_gotRight : (F.got (F.c + 1) r).length = ((F.op r).sizeToNext F.c).getD 0 := by rw [g.got, Len.size_next]

end Full.Good
end Faest.Rep3.Three

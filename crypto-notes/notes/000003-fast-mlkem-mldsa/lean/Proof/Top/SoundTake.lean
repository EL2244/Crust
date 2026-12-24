import Proof.Top.SoundEnds
/-! # The arguments of a call by signature -/
namespace PQ.Top
open NistP.Edge
open Isa.Sym (Trie)

variable {E : Env} {P : Program} {Γ : Ctx} {m0 m : Mem} {σ σ' : List Bytes} {s : S} {v : Array Val} {st : Bool}

def full (p : Place) (o : Obj) : Place := { p with lo := 0, hi := o.size }

theorem place_plus (p : Place) (n : Nat) : Γ.place σ (p.plus n) = plus (Γ.place σ p) n := by
  simp only [Ctx.place, Place.plus, plus]
  split <;> simp only [Ptr.mk.injEq, true_and] <;> omega

theorem place_shift {p : Place} (h : shift σ p.ix = shift σ' p.ix) : Γ.place σ p = Γ.place σ' p := by simp only [Ctx.place, h]

theorem accessBy_full {p : Place} {n al o} (e : accessBy E s st p n al = some o) : access E s (full p o) n al = some o := by
  cases st <;> simp only [accessBy, Bool.cond_true, Bool.cond_false] at e
  · split at e
    · rename_i o' h
      cases h.symm.trans (access_spec e).1; exact e
    · cases e
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := access_spec e
    simp only [access, full, h1]
    rw [show (Nat.blt 0 o.size && Nat.ble 0 p.off && Nat.ble (p.off + reach p.ix + n) o.size && Nat.ble o.size o.size &&
      (Nat.beq al 1 || p.ix.isNone && Nat.beq (o.align % al) 0 && Nat.beq (p.off % al) 0)) = true by
        simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq, Option.isNone_iff_eq_none]
        exact ⟨⟨⟨⟨h2, Nat.zero_le _⟩, by omega⟩, Nat.le_refl _⟩, h6.imp_right fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩]
    rfl

theorem accessBy_fine (hg : Globs E P) (h : Rel E P Γ m0 σ s v m) {p : Place} {n al o} (k : p.Known Γ σ) (e : accessBy E s st p n al = some o) :
    objOf E s p.r = some o ∧ 0 < o.size ∧ Lies Γ σ m p.r o ∧ p.off + reach p.ix + n ≤ o.size ∧
      m.ok (widen (!st) m (Γ.place σ p)) n al = true ∧ (writable p o = true → m.room (widen (!st) m (Γ.place σ p)) n al = true) := by
  have f := accessBy_full e
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := access_ok hg h (p := full p o) k f
  have ok : m.ok (widen (!st) m (Γ.place σ p)) n al = true := by
    cases st
    · have := (Mem.ok_iff ..).1 a5
      have ps := place_spec (Γ := Γ) (σ := σ) p
      rw [a6, a7] at this
      simp only [full] at this a3 a4
      have room := a2.room
      simp only [full] at room
      refine (Mem.ok_iff ..).2 ?_
      simp only [widen, Bool.not_false, ite_true, ps.1, ps.2]
      exact ⟨this.1, Nat.zero_le _, by show _ ≤ m.extent _; omega, Nat.le_refl _, this.2.2.2.2⟩
    · exact (access_ok hg h k e).2.2.2.2.1
  refine ⟨a1, (access_spec f).2.1, a2, a3, ok, fun w => (Mem.room_iff ..).2 ⟨ok, ?_⟩⟩
  have : (widen (!st) m (Γ.place σ p)).blk = Γ.blk p.r := by
    rw [← (place_spec (Γ := Γ) (σ := σ) p).1]; unfold widen; split <;> rfl
  rw [this]; exact a2.out (writable_spec w).1

/-! ## Inputs -/

def All2 {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | [], [] => True
  | a :: l, b :: r => R a b ∧ All2 R l r
  | _, _ => False

theorem All2.append {α β : Type} {R : α → β → Prop} : ∀ {a b c d}, All2 R a b → All2 R c d → All2 R (a ++ c) (b ++ d)
  | [], [], _, _, _, k => k
  | _ :: _, _ :: _, _, _, h, k => ⟨h.1, h.2.append k⟩

theorem All2.get {α β : Type} {R : α → β → Prop} : ∀ {l r}, All2 R l r → l.length = r.length ∧
    ∀ (i : Nat) a b, l[i]? = some a → r[i]? = some b → R a b
  | [], [], _ => ⟨rfl, fun _ _ _ e => nomatch e⟩
  | _ :: _, _ :: _, h => ⟨by simp [h.2.get.1], fun i a b h1 h2 => by
      cases i with
      | zero => cases h1; cases h2; exact h.1
      | succ i => exact h.2.get.2 i a b h1 h2⟩

def Match (σ : List Bytes) (st : Bool) (i : In) (c : List Cell) : Prop :=
  (∀ b, Fill c b → i.Is σ b) ∧ (∃ b, Fill c b) ∧ (st = true → ∃ b, c = cells b)

theorem fill_cells (b : Bytes) : Fill (cells b) b := ⟨by simp [cells], fun i h => .inl (by simp [cells, h])⟩

theorem fill_eq {a b : Bytes} (h : Fill (cells a) b) : b = a := by
  have hl : a.length = b.length := by simpa [cells] using h.1
  refine List.ext_getElem hl.symm fun i h1 h2 => ?_
  have := h.2 i h1
  simp only [cells, List.getElem?_map, List.getElem?_eq_getElem h2, Option.map_some, Option.some.injEq, reduceCtorEq, or_false] at this
  injection this with k; injection k with k; exact k.symm

def byteOf : Cell → Spec.Byte
  | .byte x => x.toBitVec
  | _ => 0

theorem match_read {r o} (L : Lies Γ σ m r o) {q : Ptr} {a n : Nat} {ix : Option Ix} (b1 : q.blk = Γ.blk r)
    (b2 : q.off = Γ.off r + a + shift σ ix) (le : shift σ ix ≤ reach ix) (h : a + (reach ix + n) ≤ o.size)
    (d : (o.l.mid a (reach ix + n)).all (readable st) = true) : Match σ st (.part (o.l.mid a (reach ix + n)) ix n) (m.read q n) := by
  have hl : (o.l.mid a (reach ix + n)).len = reach ix + n := len_mid (L.len ▸ h)
  have is : ∀ i, i < n → (o.l.mid a (reach ix + n)).Is Γ σ (shift σ ix + i) (m.cell q.blk (q.off + i)) := fun i hi => by
    rw [b1, b2, Nat.add_assoc, Nat.add_assoc]
    exact Is_mid (by omega) (L.cells _ (by omega))
  have dat : st = true → ∀ i, i < n → ∃ x, m.cell q.blk (q.off + i) = .byte x := fun e i hi => by
    subst e
    obtain ⟨x, -, k⟩ := Is_data d (by omega) (is i hi)
    exact ⟨_, k⟩
  have pl : ∀ i, i < n → plainCell (m.cell q.blk (q.off + i)) := fun i hi => by
    cases st
    · exact Is_plain d (by omega) (is i hi)
    · exact .inr (dat rfl i hi)
  refine ⟨fun b f => ?_, ⟨(m.read q n).map byteOf, by simp, fun i hi => ?_⟩, fun e => ⟨(m.read q n).map byteOf, ?_⟩⟩
  · have hb : b.length = n := by simpa using f.1.symm
    refine ⟨hb, fun i x hi e => ?_⟩
    have := f.2 i (by omega)
    rw [read_get hi, Is_byte (by omega) (is i hi) e] at this
    simp only [Option.some.injEq, reduceCtorEq, or_false] at this
    cases this; simp
  · have hi' : i < n := by simpa using hi
    rw [read_get hi']
    rcases pl i hi' with k | ⟨x, k⟩
    · exact .inr (by rw [k])
    · exact .inl (by simp [Mem.read, k, byteOf])
  · refine List.ext_getElem (by simp [cells]) fun i h1 _ => ?_
    obtain ⟨x, k⟩ := dat e i (by simpa using h1)
    simp [Mem.read, cells, k, byteOf]

theorem inputs_sound {o : Obj} {p : Place} {size : Nat} (L : Lies Γ σ m p.r o) (ix : p.ix = none) (h : p.off + size ≤ o.size) :
    ∀ {l : List Span} {i}, inputs o p size (readable st) l = some i → All2 (Match σ st) i (l.map (spanCells m (Γ.place σ p)))
  | [], _, e => by cases e; trivial
  | x :: r, i, e => by
    obtain ⟨c, e⟩ := bif_some e
    obtain ⟨t, et, rfl⟩ := Option.map_eq_some_iff.1 e
    simp only [Bool.and_eq_true, Nat.ble_eq] at c
    have ps := place_spec (Γ := Γ) (σ := σ) p
    have := match_read (st := st) L (q := plus (Γ.place σ p) x.1) (a := p.off + x.1) (n := x.2 - x.1) (ix := none) ps.1
      (by simp only [plus, ps.2, ix, shift]; omega) (Nat.le_refl _) (by simp only [reach]; omega) (by simpa [reach] using c.2)
    simp only [reach, Nat.zero_add] at this
    exact ⟨this, inputs_sound L ix h et⟩

theorem inputs_view {o : Obj} {p : Place} {size ok} : ∀ {l : List Span} {i}, inputs o p size ok l = some i → i.length = l.length
  | [], _, e => by cases e; rfl
  | x :: r, i, e => by
    obtain ⟨t, et, rfl⟩ := Option.map_eq_some_iff.1 (bif_some e).2
    simp [inputs_view (l := r) et]

/-- The area may be accessed. -/
def Area.Fine (E : Env) (Γ : Ctx) (σ : List Bytes) (s : S) (_m : Mem) (st : Bool) (b : Area) (c : PQ.Area) : Prop :=
  c.at' = Γ.place σ b.p ∧ c.size = b.n ∧ c.written = b.written ∧ b.p.Known Γ σ ∧
    ∃ o, accessBy E s st b.p b.n c.align = some o ∧ (b.written = true → writable b.p o = true)

theorem read_link {r o} (L : Lies Γ σ m r o) {q : Ptr} {a : Nat} {x : Place} (b1 : q.blk = Γ.blk r) (b2 : q.off = Γ.off r + a)
    (h : a + 8 ≤ o.size) (e : o.l.mid a 8 = [.link (.near x) 0 8]) : x.Known Γ σ ∧ decode (m.read q 8) = some (.ptr (Γ.place σ x)) := by
  have is : ∀ i, i < 8 → Piece.Is Γ σ i (m.cell q.blk (q.off + i)) (.link (.near x) 0 8) := fun i hi => by
    have := Is_mid (n := 8) hi (L.cells (a + i) (by omega))
    rw [e] at this
    simp only [Str.Is, Piece.len, hi, ite_true] at this
    rwa [b1, b2, Nat.add_assoc]
  refine ⟨(is 0 (by omega)).1 x rfl, ?_⟩
  have : m.read q 8 = (List.range 8).map (.part (.ptr (Γ.place σ x))) := by
    refine List.map_congr_left fun i hi => ?_
    have hi := List.mem_range.1 hi
    have := (is i hi).2.2
    simpa [encode, Ctx.link, hi] using this.symm
  rw [this]; simp [decode, List.range_succ]

theorem back_back : ∀ (l : Str) (a : Nat) {b : Nat}, 0 < b → (l.back a).back b = l.back (a + b)
  | [], _, _, _ => rfl
  | p :: r, a, b, h => by
    by_cases z : a = 0
    · subst z; rw [Nat.zero_add]; rfl
    have e : ∀ k, (p.back k).back b = p.back (k + b) := fun k => by
      cases p <;> simp only [Piece.back, Nat.add_assoc, Nat.sub_sub, ← Nat.shiftRight_add, ← Nat.mul_add]
    simp only [Str.back, Bool.cond_eq_ite, Nat.beq_eq, Nat.ble_eq, z, ite_false, show ¬ a + b = 0 by omega]
    split
    · rw [back_back r _ h, ite_eq_left (by omega)]; congr 1; omega
    · simp only [Str.back, Bool.cond_eq_ite, Nat.beq_eq, Nat.ble_eq, show ¬ b = 0 by omega, ite_false, Piece.len_back, e]
      split
      · rw [ite_eq_left (by omega)]; congr 1; omega
      · rw [ite_eq_right (by omega)]

theorem behindIn_eq {o : Obj} {x} : ∀ n at', behindIn E s x st n (o.l.back at') = behind E s o x st n at'
  | 0, _ => rfl
  | n + 1, a => by rw [behindIn, behind, back_back _ _ (by decide), behindIn_eq n]; rfl

theorem behind_sound (hg : Globs E P) (h : Rel E P Γ m0 σ s v m) {r o} (L : Lies Γ σ m r o) {x : Span} : ∀ {n at' i ar} {q : Ptr},
    behind E s o x st n at' = some (i, ar) → q.blk = Γ.blk r → q.off = Γ.off r + at' → at' + 8 * n ≤ o.size →
    All2 (Match σ st) i ((List.range n).map fun j => spanCells m (pointerAt m q j) x) ∧
      All2 (Area.Fine E Γ σ s m st) ar ((List.range n).map fun j => ⟨plus (pointerAt m q j) x.1, x.2 - x.1, 1, false⟩)
  | 0, _, _, _, _, e, _, _, _ => by cases e; exact ⟨trivial, trivial⟩
  | n + 1, at', i, ar, q, e, b1, b2, le => by
    simp only [behind] at e
    split at e
    · rename_i y ey
      split at e
      · rename_i o' t e1 e2
        obtain ⟨c, e⟩ := bif_some e
        cases e
        obtain ⟨k, d⟩ := read_link L b1 b2 (by omega) ey
        have p0 : pointerAt m q 0 = Γ.place σ y := by simp only [pointerAt, plus, Nat.mul_zero, Nat.add_zero, d]
        obtain ⟨i1, i2⟩ := behind_sound hg h L (q := plus q 8) (i := t.1) (ar := t.2) e2 b1 (by simp only [plus]; omega) (by omega)
        have ps : ∀ j, pointerAt m (plus q 8) j = pointerAt m q (j + 1) := fun j => by
          simp only [pointerAt, plus, Nat.mul_add, Nat.add_assoc, Nat.add_comm 8]
        obtain ⟨-, -, a3, a4, -⟩ := accessBy_fine hg h (p := y.plus x.1) k e1
        simp only [List.range_succ_eq_map, List.map_cons, List.map_map, Function.comp_def, ← ps, p0]
        have py := place_spec (Γ := Γ) (σ := σ) y
        refine ⟨⟨match_read a3 py.1 (by simp only [plus, py.2, Place.plus]; omega) (shift_le k) (by simp only [Place.plus] at a4; omega) c, i1⟩,
          ⟨(place_plus ..).symm, rfl, rfl, k, o', e1, fun w => nomatch w⟩, i2⟩
      · cases e
    · cases e

theorem behind_view {o x} : ∀ {n at' i ar}, behind E s o x st n at' = some (i, ar) → i.length = n ∧
    ((i.zip (List.replicate n false)).map (In.view σ) = (i.zip (List.replicate n false)).map (In.view σ') →
      ∀ b ∈ ar, Γ.place σ b.p = Γ.place σ' b.p)
  | 0, _, _, _, e => by cases e; exact ⟨rfl, fun _ _ h => nomatch h⟩
  | n + 1, at', i, ar, e => by
    simp only [behind] at e
    split at e
    · split at e
      · rename_i o' t e1 e2
        cases (bif_some e).2
        obtain ⟨i1, i2⟩ := behind_view (i := t.1) (ar := t.2) e2
        refine ⟨by simp [i1], fun w b hb => ?_⟩
        simp only [List.replicate_succ, List.zip_cons_cons, List.map_cons, List.cons.injEq, In.view, Bool.false_eq_true, ite_false] at w
        rcases List.mem_cons.1 hb with rfl | hb
        · exact place_shift w.1
        · exact i2 w.2 b hb
      · cases e
    · cases e

/-! ## One argument -/

def instP (Γ : Ctx) (a : Param) : V → Param
  | .far i => .input (((Γ.far i).map (·.2)).getD 0)
  | _ => a

def spansP (all : Bool) : Param → V → List (Place × Nat)
  | .buffer _ _ _ outs junk _, .ptr p => (if all then outs ++ junk else outs).map fun x => (p.plus x.1, x.2 - x.1)
  | _, _ => []

/-- `n` bytes at `p` may be written. -/
def Slot (E : Env) (s : S) (p : Place) (n : Nat) : Prop :=
  ∃ o, objOf E s p.r = some o ∧ 0 < o.size ∧ writable p o = true ∧ p.off + n ≤ o.size

def wordP : Param → List Bool
  | .word _ => [true]
  | .const _ => []
  | .buffer _ _ l _ _ _ => l.map fun _ => false
  | .pointers _ _ l _ _ n _ => (l.map fun _ => false) ++ List.replicate n false

def FarArea (Γ : Ctx) (c : PQ.Area) : Prop := c.written = false ∧ c.align = 1 ∧ ∃ a, Γ.far a = some (c.at', c.size)

structure Took (E : Env) (Γ : Ctx) (σ : List Bytes) (s : S) (m : Mem) (st : Bool) (a : Param) (w : V) (x : Val) (i : List In)
    (ar : List Area) : Prop where
  areas : ∃ A, (instP Γ a w).areas m x = some A ∧ (All2 (Area.Fine E Γ σ s m st) ar A ∨ isFree a = true ∧ ar = [] ∧ ∀ c ∈ A, FarArea Γ c) ∧
    A.Pairwise fun c d => (c.written || d.written) = true → c.at'.apart c.size d.at' d.size = true
  ins : All2 (Match σ st) i (inOf m (instP Γ a w, x))
  like : if isFree a then ∃ n, instP Γ a w = .input n else instP Γ a w = a
  slots : ∀ y ∈ spansP true a w, y.1.Known Γ σ ∧ Slot E s y.1 y.2
  outs : ∀ m', outOf m' (instP Γ a w, x) = (spansP false a w).map fun y => m'.read (Γ.place σ y.1) y.2
  writes : ∀ n al i' l j pub p y, (instP Γ a w, x) = (.buffer n al i' l j pub, .ptr p) → y ∈ l ++ j →
    ∃ z ∈ spansP true a w, Γ.place σ z.1 = plus p y.1 ∧ z.2 = y.2 - y.1
  plain : st = true → ∀ n al i' l j pub p, (instP Γ a w, x) = (.buffer n al i' l j pub, .ptr p) → ∀ k, k < n → plainCell (m.cell p.blk (p.off + k))

theorem far_read (h : Rel E P Γ m0 σ s v m) {a p n} (e : Γ.far a = some (p, n)) :
    m.ok p n 1 = true ∧ m.read p n = cells (σ.getD a []) := by
  obtain ⟨ok, ap⟩ := h.ok.far a p n e
  obtain ⟨b, b1, b2⟩ := h.far a p n e
  have o := (Mem.ok_iff ..).1 ok
  have lt : p.blk < Γ.size := h.ok.size ▸ o.1
  obtain ⟨f, c⟩ := h.frame _ lt
  have := h.size.2
  refine ⟨(Mem.ok_iff ..).2 ⟨by omega, o.2.1, o.2.2.1, (form_eq f).1 ▸ o.2.2.2.1, ((form_eq f).2.2 _ _).trans o.2.2.2.2⟩, ?_⟩
  rw [List.getD_eq_getElem?_getD, b1, Option.getD_some, ← b2]
  refine List.map_congr_left fun i hi => (c _).resolve_right fun ⟨⟨j, hj, w, k1, k2, k3⟩, _⟩ => ?_
  have := ap j hj w
  have hi := List.mem_range.1 hi
  simp only [Ptr.apart, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at this
  omega

theorem takes_sound (hg : Globs E P) (h : Rel E P Γ m0 σ s v m) {a w x i ar} (is : V.Is Γ σ w x) (e : takes E s st a w = some (i, ar)) :
    Took E Γ σ s m st a w x i ar := by
  have word : ∀ {pub}, instP Γ (.word pub) w = .word pub → (w.str.map fun l => ([In.part (fit l 8) none 8], ([] : List Area))) = some (i, ar) →
      Took E Γ σ s m st (.word pub) w x i ar := fun hi e => by
    obtain ⟨l, hl, e⟩ := Option.map_eq_some_iff.1 e
    cases e
    obtain ⟨rfl, h2, h3, h4⟩ := V.str_is is hl
    obtain ⟨f1, f2, f3, -⟩ := fit_is 8 h2 h4
    have lt : l.nat σ < 2 ^ 64 := Nat.lt_of_lt_of_le (nat_lt _) (Nat.le_trans (Nat.pow_le_pow_right (by decide) h3) (by decide))
    refine ⟨⟨[], by simp [hi, Param.areas, lt], .inl trivial, .nil⟩, ?_, by simp [isFree, hi], fun _ k => (nomatch k), fun _ => by rw [hi]; rfl,
      fun _ _ _ _ _ _ _ _ k => (by rw [hi] at k; cases k), fun _ _ _ _ _ _ _ _ k => by rw [hi] at k; cases k⟩
    simp only [hi, inOf, f3, Option.getD_some]
    refine ⟨⟨fun b f => ?_, ⟨_, fill_cells _⟩, fun _ => ⟨_, rfl⟩⟩, trivial⟩
    cases fill_eq f
    refine ⟨by simp [Str.bytes, len_fit], fun i y hi k => ?_⟩
    simp only [shift, Nat.zero_add] at k
    simp [Str.bytes, len_fit, hi, k]
  unfold takes at e
  split at e
  · exact word rfl e
  · exact word rfl e
  · obtain ⟨c, e⟩ := bif_some e
    cases e; cases is
    exact ⟨⟨[], by simp [instP, Param.areas, Nat.eq_of_beq_eq_true c], .inl trivial, .nil⟩, trivial, rfl, fun _ k => (nomatch k), fun _ => rfl,
      fun _ _ _ _ _ _ _ _ k => (nomatch k), fun _ _ _ _ _ _ _ _ k => nomatch k⟩
  · rename_i size al ins outs junk pub p
    split at e
    · rename_i o eo
      obtain ⟨c, e⟩ := bif_some e
      obtain ⟨t, et, k⟩ := Option.map_eq_some_iff.1 e
      cases k
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.or_eq_true, List.all_eq_true, Nat.ble_eq] at c
      obtain ⟨rfl, k⟩ := is
      obtain ⟨a1, a2, a3, a4, -⟩ := accessBy_fine hg h k eo
      refine ⟨⟨_, rfl, .inl ⟨⟨rfl, rfl, rfl, k, o, eo, fun w => c.1.2.resolve_left (by simpa using w)⟩, trivial⟩, List.pairwise_singleton ..⟩,
        inputs_sound a3 c.1.1.1 (by omega) et, ?_, fun y hy => ?_, fun m' => ?_, fun _ _ _ _ _ _ _ y k hy => ?_, fun t _ _ _ _ _ _ _ u i hi => ?_⟩
      · split
        · exact ⟨0, free_eq ‹_›⟩
        · rfl
      · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
        have := c.2 z hz
        exact ⟨k, o, a1, a2, c.1.2.resolve_left (by intro k; rw [List.isEmpty_iff] at k; simp [k] at hz), by simp only [Place.plus]; omega⟩
      · simp [instP, outOf, spansP, spanCells, place_plus]
      · cases k
        exact ⟨_, List.mem_map.2 ⟨y, hy, rfl⟩, place_plus .., rfl⟩
      · cases u
        have ps := place_spec (Γ := Γ) (σ := σ) p
        rw [ps.1, ps.2, c.1.1.1, shift, Nat.add_zero, Nat.add_assoc]
        exact Is_plain (List.all_eq_true.2 (c.1.1.2.resolve_left (by simp [t]))) (by rw [len_mid (a3.len ▸ (by omega))]; exact hi)
          (Is_mid hi (a3.cells _ (by omega)))
    · cases e
  · rename_i size al ins pub first n y p
    split at e
    · rename_i o eo
      obtain ⟨c, e⟩ := bif_some e
      split at e
      · rename_i i1 r e1 e2
        cases e
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, Nat.ble_eq] at c
        obtain ⟨rfl, k⟩ := is
        obtain ⟨a1, a2, a3, a4, -⟩ := accessBy_fine hg h k eo
        have ps := place_spec (Γ := Γ) (σ := σ) p
        obtain ⟨b1, b2⟩ := behind_sound hg h a3 (q := plus (Γ.place σ p) first) (i := r.1) (ar := r.2) (behindIn_eq .. ▸ e2) ps.1
          (by simp only [plus, ps.2, c.1, shift]; omega) (by omega)
        refine ⟨⟨_, rfl, .inl ⟨⟨rfl, rfl, rfl, k, o, eo, fun w => nomatch w⟩, b2⟩, ?_⟩, (inputs_sound a3 c.1 (by omega) e1).append b1, rfl,
          fun _ k => (nomatch k), fun _ => rfl, fun _ _ _ _ _ _ _ _ k => (nomatch k), fun _ _ _ _ _ _ _ _ k => nomatch k⟩
        refine List.pairwise_of_forall_mem_list fun c hc d hd w => ?_
        have un : ∀ c ∈ (⟨Γ.place σ p, size, al, false⟩ :: (List.range n).map fun j =>
            (⟨plus (pointerAt m (plus (Γ.place σ p) first) j) y.1, y.2 - y.1, 1, false⟩ : PQ.Area)), c.written = false := fun c hc => by
          rcases List.mem_cons.1 hc with rfl | hc
          · rfl
          · obtain ⟨_, _, rfl⟩ := List.mem_map.1 hc; rfl
        simp [un c hc, un d hd] at w
      · cases e
    · cases e
  · rename_i j
    obtain ⟨c, e⟩ := bif_some e
    cases e; cases free_eq c
    obtain ⟨⟨p, n⟩, hp⟩ := Option.isSome_iff_exists.1 is.2
    have hx : x = .ptr p := by simpa [Ctx.link, hp] using is.1
    subst hx
    have hi : instP Γ .free (.far j) = .input n := by simp [instP, hp]
    refine ⟨⟨[⟨p, n, 1, false⟩], by rw [hi]; rfl, .inr ⟨rfl, rfl, fun c hc => ?_⟩, List.pairwise_singleton ..⟩, ?_, ⟨n, hi⟩,
      fun _ k => (nomatch k), fun _ => by rw [hi]; rfl, fun _ _ _ _ _ _ _ _ k hy => (by rw [hi] at k; cases k; cases hy), fun _ _ _ _ _ _ _ _ u k hk => ?_⟩
    · cases List.mem_singleton.1 hc; exact ⟨rfl, rfl, j, hp⟩
    · rw [hi]
      show Match σ st (.whole j) (m.read p n) ∧ True
      rw [(far_read h hp).2]
      exact ⟨⟨fun b f => fill_eq f, ⟨_, fill_cells _⟩, fun _ => ⟨_, rfl⟩⟩, trivial⟩
    · rw [hi] at u; cases u
      have e := (far_read h hp).2
      have hl : (σ.getD j []).length = n := by simpa [cells] using (congrArg List.length e).symm
      have := congrArg (·[k]?) e
      simp only [read_get hk, cells_get (hl ▸ hk), Option.some.injEq] at this
      exact .inr ⟨_, this⟩
  · cases e

theorem takes_view {a w x x' i ar} (is : V.Is Γ σ w x) (is' : V.Is Γ σ' w x') (e : takes E s st a w = some (i, ar)) :
    i.length = (wordP a).length ∧ ((i.zip (wordP a)).map (In.view σ) = (i.zip (wordP a)).map (In.view σ') →
      x = x' ∧ ∀ b ∈ ar, Γ.place σ b.p = Γ.place σ' b.p) := by
  have word : ∀ {pub}, (w.str.map fun l => ([In.part (fit l 8) none 8], ([] : List Area))) = some (i, ar) →
      i.length = (wordP (.word pub)).length ∧ ((i.zip (wordP (.word pub))).map (In.view σ) = (i.zip (wordP (.word pub))).map (In.view σ') →
      x = x' ∧ ∀ b ∈ ar, Γ.place σ b.p = Γ.place σ' b.p) := fun e => by
    obtain ⟨l, hl, e⟩ := Option.map_eq_some_iff.1 e
    cases e
    obtain ⟨rfl, h2, h3, h4⟩ := V.str_is is hl
    obtain ⟨rfl, -, -, k4⟩ := V.str_is is' hl
    refine ⟨rfl, fun k => ⟨?_, fun _ k => nomatch k⟩⟩
    simpa [wordP, In.view, (fit_is 8 h2 h4).2.2.2 h3, (fit_is 8 h2 k4).2.2.2 h3] using k
  unfold takes at e
  split at e
  · exact word e
  · exact word e
  · cases (bif_some e).2; exact ⟨rfl, fun _ => ⟨is.trans is'.symm, fun _ k => nomatch k⟩⟩
  · rename_i p
    split at e
    · obtain ⟨c, e⟩ := bif_some e
      obtain ⟨t, et, k⟩ := Option.map_eq_some_iff.1 e
      cases k
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at c
      have : Γ.place σ p = Γ.place σ' p := place_shift (by rw [c.1.1.1]; rfl)
      exact ⟨by simp [wordP, inputs_view et], fun _ => ⟨by rw [is.1, is'.1, this], fun b hb => by cases List.mem_singleton.1 hb; exact this⟩⟩
    · cases e
  · rename_i p
    split at e
    · obtain ⟨c, e⟩ := bif_some e
      split at e
      · rename_i i1 r e1 e2
        cases e
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at c
        have : Γ.place σ p = Γ.place σ' p := place_shift (by rw [c.1]; rfl)
        obtain ⟨b1, b2⟩ := behind_view (Γ := Γ) (σ := σ) (σ' := σ') (i := r.1) (ar := r.2) (behindIn_eq .. ▸ e2)
        refine ⟨by simp [wordP, inputs_view e1, b1], fun k => ⟨by rw [is.1, is'.1, this], fun b hb => ?_⟩⟩
        rcases List.mem_cons.1 hb with rfl | hb
        · exact this
        · rw [wordP, List.zip_append (by simp [inputs_view e1]), List.map_append, List.map_append] at k
          exact b2 (List.append_inj k (by simp)).2 b hb
      · cases e
    · cases e
  · obtain ⟨c, e⟩ := bif_some e
    cases e; cases free_eq c
    exact ⟨rfl, fun _ => ⟨is.1.trans is'.1.symm, fun _ k => nomatch k⟩⟩
  · cases e

end PQ.Top

import NistP.Arith.Lanes
/-! # Soundness of `Lanes.lift` -/
namespace NistP.Arith.Lanes
open Isa

/-- The low `k` bits agree. -/
def Cong (k : Nat) (a b : W) : Prop := ∀ i, i < k → a.getLsbD i = b.getLsbD i

theorem Cong.mono {k j a b} (h : Cong k a b) (hj : j ≤ k) : Cong j a b := fun i hi => h i (by omega)
theorem Cong.eq {a b} (h : Cong 64 a b) : a = b := BitVec.eq_of_getLsbD_eq h
theorem Cong.refl (k a) : Cong k a a := fun _ _ => rfl
theorem Cong.trans {k a b c} (h : Cong k a b) (g : Cong k b c) : Cong k a c := fun i hi => (h i hi).trans (g i hi)

theorem cong_iff {k : Nat} {a b : W} : Cong k a b ↔ a.setWidth k = b.setWidth k := by
  constructor
  · intro h; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi, h i hi]
  · intro h i hi
    have := congrArg (·.getLsbD i) h
    simpa [hi] using this

theorem Cong.mod {k : Nat} {a b : W} (h : Cong k a b) : a.toNat % 2 ^ k = b.toNat % 2 ^ k := by
  have := congrArg BitVec.toNat (cong_iff.1 h)
  simpa using this

theorem Cong.of_mod {k : Nat} {a b : W} (h : a.toNat % 2 ^ k = b.toNat % 2 ^ k) : Cong k a b :=
  cong_iff.2 (BitVec.eq_of_toNat_eq (by simpa using h))

theorem ring_cong {o : Op} (ho : ring o = true) {k a a' b b'} (c c' : W) (hk : k ≤ 64) (h : Cong k a a') (g : Cong k b b') :
    Cong k (o.eval a b c) (o.eval a' b' c') := by
  have h' := cong_iff.1 h
  have g' := cong_iff.1 g
  cases o <;> simp [ring] at ho <;> simp only [Op.eval]
  · exact cong_iff.2 (by rw [BitVec.setWidth_add _ _ hk, BitVec.setWidth_add _ _ hk, h', g'])
  · exact cong_iff.2 (by
      rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.setWidth_add _ _ hk, BitVec.setWidth_add _ _ hk,
        BitVec.setWidth_neg_of_le hk, BitVec.setWidth_neg_of_le hk, h', g'])
  · exact cong_iff.2 (by rw [BitVec.setWidth_mul _ _ hk, BitVec.setWidth_mul _ _ hk, h', g'])
  · intro i hi; simp [h i hi, g i hi]
  · intro i hi; simp [h i hi, g i hi]
  · intro i hi; simp [h i hi, g i hi]

theorem sval_congr {w a b} (h : Cong w a b) : W.sval a w = W.sval b w := by
  simp only [W.sval, h.mod]

theorem sext_cong (w : Nat) (a : W) (k : Nat) (hk : k ≤ w) (h64 : k ≤ 64) : Cong k (BitVec.ofInt 64 (W.sval a w)) a := by
  apply Cong.of_mod
  have d1 : (2 : Int) ^ k ∣ 2 ^ w := by exact_mod_cast Nat.pow_dvd_pow 2 hk
  have d2 : (2 : Int) ^ k ∣ 2 ^ 64 := by exact_mod_cast Nat.pow_dvd_pow 2 h64
  have key : W.sval a w % 2 ^ k = (a.toNat : Int) % 2 ^ k := by
    have e : ((a.toNat % 2 ^ w : Nat) : Int) % 2 ^ k = (a.toNat : Int) % 2 ^ k := by
      rw [Int.natCast_emod, Int.natCast_pow]; exact Int.emod_emod_of_dvd _ d1
    simp only [W.sval]
    split
    · exact e
    · rw [Int.sub_emod, e]
      have : ((2 ^ w : Nat) : Int) % 2 ^ k = 0 := by rw [Int.natCast_pow]; exact Int.emod_eq_zero_of_dvd d1
      simp [Int.emod_eq_zero_of_dvd d1]
  apply Int.ofNat_inj.1
  rw [BitVec.toNat_ofInt, Int.natCast_emod, Int.natCast_emod, Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]
  simp only [Int.natCast_pow]
  rw [show ((2 : Nat) : Int) = 2 from rfl, Int.emod_emod_of_dvd _ d2, key]

theorem catNat_bit (σ : Nat → W) (s : Slice) (r : List Slice) (j : Nat) :
    (catNat σ (s :: r)).testBit j = if j < s.len then (s.src.eval σ).getLsbD (s.lo + j) else (catNat σ r).testBit (j - s.len) := by
  rw [catNat, Nat.add_comm, Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (Nat.two_pow_pos _))]
  split
  · rename_i h; simp [Nat.testBit_mod_two_pow, h, Nat.testBit_shiftRight, BitVec.getLsbD]
  · rfl

theorem cat_bit (σ : Nat → W) (l : List Slice) (j : Nat) (hj : j < 64) : (catEval σ l).getLsbD j = (catNat σ l).testBit j := by
  rw [catEval, BitVec.getLsbD_ofNat]; simp [hj]

section
variable (fn : Nat → List W → List W) (nIn : Nat) (y : List W)

def vals (out : Out) : Array W := out.body.toList.foldl (Stmt.exec fn) ((List.range nIn).map (y.getD · 0)).toArray
def sig (out : Out) : Nat → W := fun j => (vals fn nIn y out).getD j 0
def WF (out : Out) : Prop := (vals fn nIn y out).size = out.n

/-- `out'` goes on from `out`. -/
def Ext (out out' : Out) : Prop :=
  WF fn nIn y out' ∧ out.n ≤ out'.n ∧ ∀ j, j < out.n → sig fn nIn y out' j = sig fn nIn y out j

variable {fn nIn y}

theorem Ext.refl {out} (h : WF fn nIn y out) : Ext fn nIn y out out := ⟨h, Nat.le_refl _, fun _ _ => rfl⟩
theorem Ext.trans {a b c} (h : Ext fn nIn y a b) (g : Ext fn nIn y b c) : Ext fn nIn y a c :=
  ⟨g.1, Nat.le_trans h.2.1 g.2.1, fun j hj => (g.2.2 j (by have := h.2.1; omega)).trans (h.2.2 j hj)⟩

theorem lt_mono {a : Atom} {k j : Nat} (h : a.lt k = true) (hj : k ≤ j) : a.lt j = true := by
  cases a <;> simp_all [Atom.lt]; omega

theorem Ext.atom {out out'} (h : Ext fn nIn y out out') {a : Atom} (ha : a.lt out.n = true) :
    a.lt out'.n = true ∧ a.eval (sig fn nIn y out') = a.eval (sig fn nIn y out) :=
  ⟨lt_mono ha (by have := h.2.1; omega), Atom.eval_congr h.2.2 ha⟩

theorem vals_emit (out : Out) (s : Stmt) : vals fn nIn y (emit out s).1 = s.exec fn (vals fn nIn y out) := by
  simp [vals, emit, Array.toList_push, List.foldl_append]

theorem emit_ext {out} (h : WF fn nIn y out) (s : Stmt) : Ext fn nIn y out (emit out s).1 := by
  unfold WF at h
  refine ⟨?_, by simp [emit], fun j hj => ?_⟩
  · rw [WF, vals_emit, Stmt.exec_size, h]; rfl
  · simp only [sig, vals_emit]; exact Stmt.exec_old _ _ _ _ (by omega)

theorem emit_spec {out} (h : WF fn nIn y out) (s : Stmt) (v : W) (hs : s.exec fn (vals fn nIn y out) = (vals fn nIn y out).push v) :
    Ext fn nIn y out (emit out s).1 ∧ (emit out s).2.lt (emit out s).1.n = true ∧
      (emit out s).2.eval (sig fn nIn y (emit out s).1) = v := by
  have e := emit_ext h s
  have w := e.1
  rw [WF, vals_emit, hs, Array.size_push, h] at w
  refine ⟨e, by rw [← w]; simp [emit, Atom.lt], ?_⟩
  show (vals fn nIn y (emit out s).1).getD out.n 0 = v
  unfold WF at h
  rw [vals_emit, hs, ← h]
  simp [Array.getD_eq_getD_getElem?]

theorem emit_op {out} (h : WF fn nIn y out) (o : Op) (a b c : Atom) :
    let r := emit out (.op o a b c)
    Ext fn nIn y out r.1 ∧ r.2.lt r.1.n = true ∧ r.2.eval (sig fn nIn y r.1) =
      o.eval (a.eval (sig fn nIn y out)) (b.eval (sig fn nIn y out)) (c.eval (sig fn nIn y out)) := emit_spec h _ _ rfl

theorem emit_cat {out} (h : WF fn nIn y out) (l : List Slice) :
    let r := emit out (.cat l)
    Ext fn nIn y out r.1 ∧ r.2.lt r.1.n = true ∧ r.2.eval (sig fn nIn y r.1) = catEval (sig fn nIn y out) l :=
  emit_spec h _ _ rfl

def Half (out : Out) (v : W) (hi : Option Atom) : Prop :=
  ∀ h, hi = some h → h.lt out.n = true ∧ ∀ i, i < 32 → v.getLsbD (32 + i) = (h.eval (sig fn nIn y out)).getLsbD i

variable (fn nIn y) in
/-- The entry `e` is true of the value `v`. -/
def Good (out : Out) (v : W) (e : Ent) : Prop :=
  e.k ≤ 64 ∧ e.a.lt out.n = true ∧ Cong e.k v (e.a.eval (sig fn nIn y out)) ∧ Half (fn := fn) (nIn := nIn) (y := y) out v e.hi

theorem Half.none {out v} : Half (fn := fn) (nIn := nIn) (y := y) out v none := fun _ h => nomatch h

theorem Half.mono {out out' v hi} (x : Ext fn nIn y out out') (h : Half (fn := fn) (nIn := nIn) (y := y) out v hi) :
    Half (fn := fn) (nIn := nIn) (y := y) out' v hi := fun a e => by
  obtain ⟨h1, h2⟩ := h a e
  obtain ⟨g1, g2⟩ := x.atom h1
  exact ⟨g1, by rw [g2]; exact h2⟩

theorem Good.mono {out out' v e} (x : Ext fn nIn y out out') (h : Good fn nIn y out v e) : Good fn nIn y out' v e := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨g1, g2⟩ := x.atom h2
  exact ⟨h1, g1, by rw [g2]; exact h3, h4.mono x⟩

theorem Good.blank' {out v hi b l h'} (h : Half (fn := fn) (nIn := nIn) (y := y) out v hi) : Good fn nIn y out v ⟨.c 0, 0, hi, b, l, h'⟩ :=
  ⟨Nat.zero_le _, rfl, fun _ hi => absurd hi (Nat.not_lt_zero _), h⟩

theorem Good.blank {out v hi} (h : Half (fn := fn) (nIn := nIn) (y := y) out v hi) : Good fn nIn y out v ⟨.c 0, 0, hi, none, none, none⟩ :=
  ⟨Nat.zero_le _, rfl, fun _ hi => absurd hi (Nat.not_lt_zero _), h⟩

def bit : Op → Bool → Bool → Bool
  | .or, a, b => a || b
  | .xor, a, b => a ^^ b
  | _, a, b => a && b

theorem bit_eval {o : Op} (ho : bitwise o = true) (a b c : W) (i : Nat) : (o.eval a b c).getLsbD i = bit o (a.getLsbD i) (b.getLsbD i) := by
  cases o <;> simp [bitwise] at ho <;> simp [Op.eval, bit]

variable (fn nIn y) in
def IsByte (out : Out) (v : W) (b : Option Byte) : Prop :=
  ∀ x, b = some x → x.a.lt out.n = true ∧ x.b.lt out.n = true ∧ ∀ t, t < 8 →
    v.getLsbD t = bit x.o ((x.a.eval (sig fn nIn y out)).getLsbD (x.i + t)) ((x.b.eval (sig fn nIn y out)).getLsbD (x.j + t))

theorem IsByte.none {out v} : IsByte fn nIn y out v none := fun _ h => nomatch h

theorem IsByte.mono {out out' v b} (x : Ext fn nIn y out out') (h : IsByte fn nIn y out v b) : IsByte fn nIn y out' v b := fun a e => by
  obtain ⟨h1, h2, h3⟩ := h a e
  exact ⟨(x.atom h1).1, (x.atom h2).1, by rw [(x.atom h1).2, (x.atom h2).2]; exact h3⟩

variable (fn nIn y) in
def Is (out : Out) (v : W) (a : Option Atom) : Prop := ∀ x, a = some x → x.lt out.n = true ∧ x.eval (sig fn nIn y out) = v

theorem Is.none {out v} : Is fn nIn y out v none := fun _ h => nomatch h

theorem Is.mono {out out' v a} (x : Ext fn nIn y out out') (h : Is fn nIn y out v a) : Is fn nIn y out' v a := fun b e =>
  ⟨(x.atom (h b e).1).1, (x.atom (h b e).1).2.trans (h b e).2⟩

variable (fn nIn y) in
def Known (out : Out) (v : W) (e : Ent) : Prop :=
  Good fn nIn y out v e ∧ IsByte fn nIn y out v e.byte ∧ Is fn nIn y out (Part.lo.get v) e.lo' ∧ Is fn nIn y out (Part.hi.get v) e.hi'

theorem Known.blank {out v} : Known fn nIn y out v {} := ⟨Good.blank Half.none, IsByte.none, Is.none, Is.none⟩

theorem Known.mono {out out' v e} (x : Ext fn nIn y out out') (h : Known fn nIn y out v e) : Known fn nIn y out' v e :=
  ⟨h.1.mono x, h.2.1.mono x, h.2.2.1.mono x, h.2.2.2.mono x⟩

variable (fn nIn y) in
def Env (out : Out) (m : Array Ent) (τ : Nat → W) : Prop := ∀ i, Known fn nIn y out (τ i) (m.getD i {})

theorem Env.mono {out out' m τ} (x : Ext fn nIn y out out') (h : Env fn nIn y out m τ) : Env fn nIn y out' m τ :=
  fun i => (h i).mono x

theorem Env.byte {out m τ} (h : Env fn nIn y out m τ) (a : Atom) : IsByte fn nIn y out (a.eval τ) (Ent.ofAtom m false a).byte := by
  cases a with
  | n i => exact (h i).2.1
  | c v => exact IsByte.none

theorem Env.atom {out m τ} (h : Env fn nIn y out m τ) (narrow : Bool) (a : Atom) :
    Good fn nIn y out (a.eval τ) (Ent.ofAtom m narrow a) := by
  cases a with
  | n i => exact (h i).1
  | c v =>
    cases narrow
    · refine ⟨Nat.le_refl _, rfl, Cong.refl _ _, fun a e => ?_⟩
      cases e; exact ⟨rfl, fun i _ => by simp [Atom.eval]⟩
    · exact ⟨(by decide : 32 ≤ 64), rfl, fun i hi => (sext_cong 32 v 32 (Nat.le_refl _) (by decide) i hi).symm, Half.none⟩

theorem piece_spec {out m τ} (h : Env fn nIn y out m τ) {s : Slice} {p} (e : piece m s = some p) :
    p.1.lt out.n = true ∧ p.2 + s.len ≤ 64 ∧
      ∀ i, i < s.len → (s.src.eval τ).getLsbD (s.lo + i) = (p.1.eval (sig fn nIn y out)).getLsbD (p.2 + i) := by
  obtain ⟨h1, h2, h3, h4⟩ := h.atom false s.src
  simp only [piece] at e
  split at e
  · cases e; exact ⟨h2, by dsimp only; omega, fun i hi => h3 _ (by omega)⟩
  · split at e
    · rename_i c
      simp only [Bool.and_eq_true, decide_eq_true_eq] at c
      obtain ⟨a, ea, rfl⟩ := Option.map_eq_some_iff.1 e
      obtain ⟨g1, g2⟩ := h4 a ea
      refine ⟨g1, by dsimp only; omega, fun i hi => ?_⟩
      rw [← g2 _ (by dsimp only; omega)]; congr 1; dsimp only; omega
    · cases e

theorem shifted_spec {out} (h : WF fn nIn y out) (p : Atom × Nat) (hp : p.1.lt out.n = true) (h64 : p.2 < 64) :
    let r := shifted out p
    Ext fn nIn y out r.1 ∧ r.2.lt r.1.n = true ∧
      ∀ i, p.2 + i < 64 → (r.2.eval (sig fn nIn y r.1)).getLsbD i = (p.1.eval (sig fn nIn y out)).getLsbD (p.2 + i) := by
  simp only [shifted]
  split
  · rename_i e; exact ⟨Ext.refl h, hp, fun i _ => by simp [e]⟩
  · obtain ⟨g1, g2, g3⟩ := emit_op h .sar p.1 (.c (BitVec.ofNat 64 p.2)) (.c 0)
    refine ⟨g1, g2, fun i hi => ?_⟩
    have : min (BitVec.ofNat 64 p.2).toNat 63 = p.2 := by rw [BitVec.toNat_ofNat]; omega
    rw [g3]; simp only [Op.eval, Atom.eval, this, BitVec.getLsbD_sshiftRight]
    simp [hi, show ¬ 64 ≤ i by omega]

theorem stepOp_spec {out m τ} (w : WF fn nIn y out) (h : Env fn nIn y out m τ) (narrow o a b c) :
    let r := stepOp m out narrow o a b c
    Ext fn nIn y out r.1 ∧ Good fn nIn y r.1 (o.eval (a.eval τ) (b.eval τ) (c.eval τ)) r.2 := by
  simp only [stepOp]
  split
  · rename_i ho
    obtain ⟨a1, -, a3, -⟩ := h.atom narrow a
    obtain ⟨b1, -, b3, -⟩ := h.atom narrow b
    obtain ⟨g1, g2, g3⟩ := emit_op w o (Ent.ofAtom m narrow a).a (Ent.ofAtom m narrow b).a (.c 0)
    refine ⟨g1, by dsimp only; omega, g2, ?_, Half.none⟩
    dsimp only; rw [g3]
    exact ring_cong ho _ _ (by omega) (a3.mono (Nat.min_le_left ..)) (b3.mono (Nat.min_le_right ..))
  · obtain ⟨a1, a2, a3, -⟩ := h.atom false a
    obtain ⟨-, -, b3, -⟩ := h.atom false b
    obtain ⟨-, -, c3, -⟩ := h.atom false c
    split
    · split
      · rename_i hk
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
        obtain ⟨g1, g2, g3⟩ := emit_op w .mul32s (Ent.ofAtom m false a).a (Ent.ofAtom m false b).a (.c 0)
        refine ⟨g1, Nat.le_refl _, g2, ?_, Half.none⟩
        dsimp only; rw [g3]; simp only [Op.eval, sval_congr (a3.mono hk.1), sval_congr (b3.mono hk.2)]; exact Cong.refl _ _
      · exact ⟨Ext.refl w, Good.blank Half.none⟩
    · rename_i k _
      split
      · rename_i hk
        obtain ⟨g1, g2, g3⟩ := emit_op w (.sext k) (Ent.ofAtom m false a).a (.c 0) (.c 0)
        refine ⟨g1, Nat.le_refl _, g2, ?_, Half.none⟩
        dsimp only; rw [g3]; simp only [Op.eval, sval_congr (a3.mono hk)]; exact Cong.refl _ _
      · exact ⟨Ext.refl w, a1, a2, (sext_cong k _ _ (by omega) a1).trans a3, Half.none⟩
    · split
      · rename_i hk
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
        obtain ⟨g1, g2, g3⟩ := emit_op w o (Ent.ofAtom m false a).a (Ent.ofAtom m false b).a (Ent.ofAtom m false c).a
        refine ⟨g1, Nat.le_refl _, g2, ?_, Half.none⟩
        rw [hk.1.1] at a3; rw [hk.1.2] at b3; rw [hk.2] at c3
        dsimp only; rw [g3, a3.eq, b3.eq, c3.eq]; exact Cong.refl _ _
      · exact ⟨Ext.refl w, Good.blank Half.none⟩

theorem halves_spec {out m τ} (w : WF fn nIn y out) (h : Env fn nIn y out m τ) {o : Op} (ho : bitwise o = true) (a b c : Atom) :
    let r := halves m out o a b
    Ext fn nIn y out r.1 ∧ Good fn nIn y r.1 (o.eval (a.eval τ) (b.eval τ) (c.eval τ)) r.2 := by
  have hr : ring o = true := by cases o <;> first | rfl | cases ho
  obtain ⟨a1, -, a3, -⟩ := h.atom true a
  obtain ⟨b1, -, b3, -⟩ := h.atom true b
  obtain ⟨g1, g2, g3⟩ := emit_op w o (Ent.ofAtom m true a).a (Ent.ofAtom m true b).a (.c 0)
  have low : Good fn nIn y (emit out (.op o (Ent.ofAtom m true a).a (Ent.ofAtom m true b).a (.c 0))).1 (o.eval (a.eval τ) (b.eval τ) (c.eval τ))
      ⟨(emit out (.op o (Ent.ofAtom m true a).a (Ent.ofAtom m true b).a (.c 0))).2, min (Ent.ofAtom m true a).k (Ent.ofAtom m true b).k, none, none, none, none⟩ := by
    refine ⟨by dsimp only; omega, g2, ?_, Half.none⟩
    dsimp only; rw [g3]
    exact ring_cong hr _ _ (by omega) (a3.mono (Nat.min_le_left ..)) (b3.mono (Nat.min_le_right ..))
  simp only [halves]
  split
  · rename_i p q ep eq
    obtain ⟨p1, p2, p3⟩ := piece_spec (h.mono g1) ep
    obtain ⟨u1, u2, u3⟩ := shifted_spec g1.1 p p1 (by dsimp only at p2; omega)
    obtain ⟨q1, q2, q3⟩ := piece_spec (h.mono (g1.trans u1)) eq
    obtain ⟨v1, v2, v3⟩ := shifted_spec u1.1 q q1 (by dsimp only at q2; omega)
    obtain ⟨k1, k2, k3⟩ := emit_op v1.1 o _ _ (.c 0)
    obtain ⟨l1, l2, l3, -⟩ := low.mono (u1.trans (v1.trans k1))
    refine ⟨g1.trans (u1.trans (v1.trans k1)), l1, l2, l3, fun x e => ?_⟩
    cases e
    refine ⟨k2, fun i hi => ?_⟩
    dsimp only at p2 p3 q2 q3
    have ea := (p3 i hi).trans (u3 i (by omega)).symm
    have eb := (q3 i hi).trans (v3 i (by omega)).symm
    rw [← (v1.atom u2).2] at ea
    rw [k3]
    cases o <;> simp [bitwise] at ho <;> simp only [Op.eval, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_xor, ea, eb]
  · exact ⟨g1, low⟩

theorem pieces_spec {out m τ} (h : Env fn nIn y out m τ) : ∀ (l l' : List Slice),
    (l.mapM fun s => (piece m s).map fun p => (⟨p.1, p.2, s.len⟩ : Slice)) = some l' → catNat τ l = catNat (sig fn nIn y out) l'
  | [], l', e => by cases e; rfl
  | s :: r, l', e => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.pure_def, Option.some.injEq] at e
    obtain ⟨_, ⟨p, ep, rfl⟩, r', er, rfl⟩ := e
    obtain ⟨-, -, p3⟩ := piece_spec h ep
    apply Nat.eq_of_testBit_eq; intro j
    rw [catNat_bit, catNat_bit, pieces_spec h r r' er]
    dsimp only
    split
    · rename_i hj; exact p3 j hj
    · rfl

theorem whole_spec {out m τ} (w : WF fn nIn y out) (h : Env fn nIn y out m τ) (l : List Slice) :
    let r := whole m out l
    Ext fn nIn y out r.1 ∧ Good fn nIn y r.1 (catEval τ l) r.2 := by
  simp only [whole]
  split
  · rename_i l' e
    obtain ⟨g1, g2, g3⟩ := emit_cat w l'
    refine ⟨g1, Nat.le_refl _, g2, ?_, Half.none⟩
    dsimp only; rw [g3, catEval, catEval, pieces_spec h l l' e]; exact Cong.refl _ _
  · exact ⟨Ext.refl w, Good.blank Half.none⟩

theorem narrowCat_spec {out m τ} (w : WF fn nIn y out) (h : Env fn nIn y out m τ) (l : List Slice) :
    let r := narrowCat m out l
    Ext fn nIn y out r.1 ∧ Good fn nIn y r.1 (catEval τ l) r.2 := by
  have all := whole_spec w h l
  simp only [narrowCat]
  split
  · rename_i s r
    split
    · rename_i c
      split
      · rename_i p e
        obtain ⟨p1, p2, p3⟩ := piece_spec h e
        dsimp only at p2 p3
        obtain ⟨g1, g2, g3⟩ := shifted_spec w p p1 (by omega)
        refine ⟨g1, by dsimp only; omega, g2, fun i hi => ?_, Half.none⟩
        dsimp only at hi ⊢
        rw [g3 i (by omega), ← p3 i hi, cat_bit _ _ _ (by omega), catNat_bit, ite_eq_left (by omega)]
      · exact ⟨Ext.refl w, Good.blank Half.none⟩
    · rename_i c0
      split
      · rename_i t r'
        split
        · rename_i c
          simp only [Bool.and_eq_true, decide_eq_true_eq] at c
          split
          · rename_i p e
            obtain ⟨p1, p2, p3⟩ := piece_spec h e
            dsimp only at p2 p3
            obtain ⟨g1, g2, g3⟩ := shifted_spec w p p1 (by omega)
            obtain ⟨k1, k2, k3⟩ := emit_op g1.1 .shl (shifted out p).2 (.c (BitVec.ofNat 64 s.len)) (.c 0)
            refine ⟨g1.trans k1, by dsimp only; omega, k2, fun i hi => ?_, Half.none⟩
            dsimp only at hi ⊢
            have e1 : (BitVec.ofNat 64 s.len).toNat = s.len := by rw [BitVec.toNat_ofNat]; omega
            rw [k3, cat_bit _ _ _ (by omega), catNat_bit]
            simp only [Op.eval, show (Atom.c (BitVec.ofNat 64 s.len)).eval _ = BitVec.ofNat 64 s.len from rfl, e1,
              ite_eq_left (show s.len < 64 by omega), BitVec.getLsbD_shiftLeft]
            split
            · rename_i hs; rw [c.1]; simp [Atom.eval, hs]
            · rename_i hs
              rw [catNat_bit, ite_eq_left (by omega), p3 _ (by omega), g3 _ (by omega)]
              simp [hs, show i < 64 by omega]
          · exact ⟨Ext.refl w, Good.blank Half.none⟩
        · exact all
      · exact all
  · exact ⟨Ext.refl w, Nat.le_refl _, rfl, Cong.refl _ _, Half.none⟩

theorem low_bit (σ : Nat → W) : ∀ (l : List Slice) (n j : Nat), j < n → (catNat σ (low l n)).testBit j = (catNat σ l).testBit j
  | [], _, _, _ => rfl
  | s :: r, n, j, h => by
    rw [low, ite_eq_right (by omega)]
    split
    · rw [catNat_bit, catNat_bit]
      split
      · rfl
      · exact low_bit σ r _ _ (by omega)
    · rw [catNat_bit, catNat_bit, ite_eq_left h, ite_eq_left (by omega)]

theorem high_bit (σ : Nat → W) : ∀ (l : List Slice) (n j : Nat), (catNat σ (high l n)).testBit j = (catNat σ l).testBit (n + j)
  | [], _, _ => by simp [high, catNat]
  | s :: r, n, j => by
    rw [high]
    split
    · rename_i e; rw [e, Nat.zero_add]
    · split
      · rw [high_bit σ r, catNat_bit, ite_eq_right (by omega)]; congr 1; omega
      · rw [catNat_bit, catNat_bit]
        dsimp only
        split
        · rw [ite_eq_left (by omega), Nat.add_assoc]
        · rw [ite_eq_right (by omega)]; congr 1; omega

theorem byteOf_cat {out m τ} (h : Env fn nIn y out m τ) (l : List Slice) : IsByte fn nIn y out (catEval τ l) (byteOf m (.cat l)) := by
  intro x e
  unfold byteOf at e
  split at e
  · rename_i s es
    cases es
    split at e
    · rename_i c
      obtain ⟨p, ep, rfl⟩ := Option.map_eq_some_iff.1 e
      obtain ⟨p1, -, p3⟩ := piece_spec h ep
      refine ⟨p1, p1, fun t ht => ?_⟩
      rw [cat_bit _ _ _ (by omega), catNat_bit, ite_eq_left (by omega), p3 t (by omega)]; simp [bit]
    · cases e
  · rename_i es; cases es
  · cases e

theorem byteOf_op {out m τ} (h : Env fn nIn y out m τ) (o : Op) (a b c : Atom) :
    IsByte fn nIn y out (o.eval (a.eval τ) (b.eval τ) (c.eval τ)) (byteOf m (.op o a b c)) := by
  intro x e
  simp only [byteOf] at e
  split at e
  · rename_i ho
    split at e
    · rename_i p q ep eq
      split at e
      · rename_i c'
        simp only [Bool.and_eq_true, decide_eq_true_eq] at c'
        cases e
        obtain ⟨a1, -, a3⟩ := h.byte a p ep
        obtain ⟨b1, -, b3⟩ := h.byte b q eq
        refine ⟨a1, b1, fun t ht => ?_⟩
        rw [bit_eval ho, a3 t ht, b3 t ht, c'.1, c'.2]; simp [bit]
      · cases e
    · cases e
  · cases e

theorem isByte_spec {out m τ x k s} (h : Env fn nIn y out m τ) (e : isByte m x k s = true) :
    s.len = 8 ∧ ∀ t, t < 8 → (s.src.eval τ).getLsbD (s.lo + t) =
      bit x.o ((x.a.eval (sig fn nIn y out)).getLsbD (x.i + (k + t))) ((x.b.eval (sig fn nIn y out)).getLsbD (x.j + (k + t))) := by
  simp only [isByte, Bool.and_eq_true, decide_eq_true_eq] at e
  obtain ⟨-, -, g⟩ := h.byte _ _ e.2
  exact ⟨e.1.2, fun t ht => by rw [e.1.1, Nat.zero_add, g t ht]; simp only [Nat.add_assoc]⟩

theorem fourBytes_spec {out m τ} (w : WF fn nIn y out) (h : Env fn nIn y out m τ) {l : List Slice} {r} (e : fourBytes m out l = some r) :
    Ext fn nIn y out r.1 ∧ Good fn nIn y r.1 (catEval τ l) r.2 := by
  unfold fourBytes at e
  split at e
  · rename_i s t u v
    obtain ⟨x, ex, e⟩ := Option.bind_eq_some_iff.1 e
    split at e
    · rename_i c
      simp only [Bool.and_eq_true, decide_eq_true_eq] at c
      obtain ⟨⟨⟨⟨⟨⟨ho, hi⟩, hj⟩, c0⟩, c1⟩, c2⟩, c3⟩ := c
      cases e
      obtain ⟨x1, x2, -⟩ := h.byte _ _ ex
      obtain ⟨p1, p2, p3⟩ := shifted_spec w (x.a, x.i) x1 (by dsimp only; omega)
      obtain ⟨q1, q2, q3⟩ := shifted_spec p1.1 (x.b, x.j) (p1.atom x2).1 (by dsimp only; omega)
      obtain ⟨k1, k2, k3⟩ := emit_op q1.1 x.o (shifted out (x.a, x.i)).2 (shifted (shifted out (x.a, x.i)).1 (x.b, x.j)).2 (.c 0)
      refine ⟨p1.trans (q1.trans k1), (by decide : 32 ≤ 64), k2, fun i hi' => ?_, Half.none⟩
      dsimp only at hi' p3 q3 ⊢
      obtain ⟨l0, b0⟩ := isByte_spec h c0
      obtain ⟨l1, b1⟩ := isByte_spec h c1
      obtain ⟨l2, b2⟩ := isByte_spec h c2
      obtain ⟨l3, b3⟩ := isByte_spec h c3
      rw [k3, bit_eval ho, (q1.atom p2).2, p3 i (by omega), q3 i (by omega), (p1.atom x2).2, cat_bit _ _ _ (by omega)]
      simp only [catNat_bit, l0, l1, l2, l3]
      split
      · rw [b0 _ (by omega)]; simp
      · split
        · rw [b1 _ (by omega), show 8 + (i - 8) = i by omega]
        · split
          · rw [b2 _ (by omega), show 16 + (i - 8 - 8) = i by omega]
          · rw [ite_eq_left (by omega), b3 _ (by omega), show 24 + (i - 8 - 8 - 8) = i by omega]
    · cases e
  · cases e

theorem half_spec {out m τ} (w : WF fn nIn y out) (h : Env fn nIn y out m τ) (l : List Slice) :
    let r := half m out l
    Ext fn nIn y out r.1 ∧ Good fn nIn y r.1 (catEval τ l) r.2 := by
  simp only [half]
  cases e : fourBytes m out l with
  | none => exact narrowCat_spec w h l
  | some r => exact fourBytes_spec w h e

theorem low_cong (τ) (l : List Slice) : Cong 32 (catEval τ l) (catEval τ (low l 32)) := fun i hi => by
  rw [cat_bit _ _ _ (by omega), cat_bit _ _ _ (by omega), low_bit _ _ _ _ hi]

theorem stepCat_spec {out m τ} (w : WF fn nIn y out) (h : Env fn nIn y out m τ) (d) (l : List Slice) :
    let r := stepCat m out d l
    Ext fn nIn y out r.1 ∧ Good fn nIn y r.1 (catEval τ l) r.2 := by
  obtain ⟨a0, a1, a2, a3, -⟩ := half_spec w h (low l 32)
  have lo : Cong (min (half m out (low l 32)).2.k 32) (catEval τ l) _ :=
    ((low_cong τ l).mono (Nat.min_le_right ..)).trans (a3.mono (Nat.min_le_left ..))
  simp only [stepCat]
  split
  · exact ⟨a0, by dsimp only; omega, a2, lo, Half.none⟩
  · split
    · obtain ⟨b0, -, b2, b3, -⟩ := half_spec a0.1 (h.mono a0) (low (high l 32) 32)
      refine ⟨a0.trans b0, by dsimp only; omega, (b0.atom a2).1, by dsimp only; rw [(b0.atom a2).2]; exact lo, fun x e => ?_⟩
      dsimp only at e
      split at e
      · rename_i c
        cases e
        refine ⟨b2, fun i hi => ?_⟩
        rw [← b3 i (by omega), cat_bit _ _ _ (by omega), cat_bit _ _ _ (by omega), low_bit _ _ _ _ hi, high_bit]
      · cases e
    · exact whole_spec w h l

theorem exact_spec {out m τ} (h : Env fn nIn y out m τ) (p : Part) (a : Atom) : Is fn nIn y out (p.get (a.eval τ)) (exact m p a) := by
  cases a with
  | c v => intro x e; cases e; exact ⟨rfl, rfl⟩
  | n i =>
    obtain ⟨⟨-, g2, g3, -⟩, -, g5, g6⟩ := h i
    cases p
    · intro x e
      simp only [exact] at e
      split at e
      · rename_i c; cases e; rw [c] at g3; exact ⟨g2, g3.eq.symm⟩
      · cases e
    · exact g5
    · exact g6

theorem made_spec {out m τ} (w : WF fn nIn y out) (h : Env fn nIn y out m τ) (a : Atom) (p : Part) {r}
    (e : made m out a p = some r) :
    Ext fn nIn y out r.1 ∧ r.2.lt r.1.n = true ∧ r.2.eval (sig fn nIn y r.1) = p.get (a.eval τ) := by
  obtain ⟨a1, a2, a3, a4⟩ := h.atom false a
  cases p <;> simp only [made] at e
  · cases e
  · split at e
    · rename_i c; cases e
      obtain ⟨g1, g2, g3⟩ := emit_op w (.sext 32) (Ent.ofAtom m false a).a (.c 0) (.c 0)
      exact ⟨g1, g2, by rw [g3]; simp only [Op.eval, Part.get, sval_congr (a3.mono c)]⟩
    · cases e
  · obtain ⟨p, ep, rfl⟩ := Option.map_eq_some_iff.1 e
    have hp : p.1.lt out.n = true ∧ p.2 + 32 ≤ 64 ∧
        ∀ i, i < 32 → (a.eval τ).getLsbD (32 + i) = (p.1.eval (sig fn nIn y out)).getLsbD (p.2 + i) := by
      cases eh : (Ent.ofAtom m false a).hi with
      | none => rw [eh] at ep; exact piece_spec (s := ⟨a, 32, 32⟩) h ep
      | some x =>
        rw [eh] at ep; cases ep
        obtain ⟨x1, x2⟩ := a4 x eh
        exact ⟨x1, by dsimp only; omega, fun i hi => by rw [x2 i hi]; simp⟩
    obtain ⟨g1, g2, g3⟩ := shifted_spec w p hp.1 (by omega)
    obtain ⟨k1, k2, k3⟩ := emit_op g1.1 (.sext 32) (shifted out p).2 (.c 0) (.c 0)
    refine ⟨g1.trans k1, k2, ?_⟩
    rw [k3]; simp only [Op.eval, Part.get]
    rw [sval_congr (w := 32) (b := a.eval τ >>> 32) fun i hi => by rw [g3 i (by omega), ← hp.2.2 i hi]; simp]

theorem result_spec {out m τ} (w : WF fn nIn y out) (h : Env fn nIn y out m τ) (a : Atom) (p : Part) {r}
    (e : result m out a p = some r) :
    Ext fn nIn y out r.1 ∧ r.2.lt r.1.n = true ∧ r.2.eval (sig fn nIn y r.1) = p.get (a.eval τ) := by
  unfold result at e
  cases ex : exact m p a with
  | none => rw [ex] at e; exact made_spec w h a p e
  | some x => rw [ex] at e; cases e; exact ⟨Ext.refl w, exact_spec h p a x ex⟩

theorem results_spec {m τ as} : ∀ (l : List (Nat × Part)) (out : Out) {r}, WF fn nIn y out → Env fn nIn y out m τ →
    results m as l out = some r →
    Ext fn nIn y out r.1 ∧ r.2.map (·.eval (sig fn nIn y r.1)) = pick l (as.map (·.eval τ))
  | [], out, r, w, _, e => by cases e; exact ⟨Ext.refl w, rfl⟩
  | x :: l, out, r, w, h, e => by
    simp only [results, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
    obtain ⟨p, ep, q, eq, rfl⟩ := e
    obtain ⟨g1, g2, g3⟩ := result_spec w h _ _ ep
    obtain ⟨k1, k2⟩ := results_spec l p.1 g1.1 (h.mono g1) eq
    refine ⟨g1.trans k1, ?_⟩
    simp only [pick, List.map_cons] at k2 ⊢
    rw [k2, (k1.atom g2).2, g3]
    congr 2
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases as[x.1]? <;> rfl

theorem exacts_spec {out m τ} (h : Env fn nIn y out m τ) (p : Part) : ∀ (l l' : List Atom), l.mapM (exact m p) = some l' →
    l'.map (·.eval (sig fn nIn y out)) = (l.map (·.eval τ)).map p.get
  | [], l', e => by cases e; rfl
  | a :: r, l', e => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
    obtain ⟨x, ex, r', er, rfl⟩ := e
    simp only [List.map_cons, (exact_spec h p a x ex).2, exacts_spec h p r r' er]

theorem choose_spec {out m τ} (w : WF fn nIn y out) (h : Env fn nIn y out m τ) (x : Atom) (alts : List Atom) (p : Part) :
    let r := choose m out x alts p
    Ext fn nIn y out r.1 ∧ Is fn nIn y r.1 (p.get ((alts.getD (x.eval τ).toNat (.c 0)).eval τ)) r.2 := by
  simp only [choose]
  split
  · rename_i i l ei el
    obtain ⟨g1, g2, g3⟩ := emit_spec w (.sel i l) _ rfl
    refine ⟨g1, fun a e => ?_⟩
    cases e
    refine ⟨g2, g3.trans ?_⟩
    have := (exact_spec h .word x i ei).2
    show (l.getD (i.eval (sig fn nIn y out)).toNat (.c 0)).eval (sig fn nIn y out) = _
    have e := congrArg (·[(x.eval τ).toNat]?) (exacts_spec h p alts l el)
    rw [this]
    simp only [Part.get, List.getD_eq_getElem?_getD, List.getElem?_map] at e ⊢
    cases e1 : alts[(x.eval τ).toNat]? <;> cases e2 : l[(x.eval τ).toNat]? <;> rw [e1, e2] at e
    · show (0 : W) = _
      cases p <;> simp only [Option.getD, Atom.eval] <;> decide
    · cases e
    · cases e
    · exact Option.some.inj e
  · exact ⟨Ext.refl w, Is.none⟩

theorem lo_cong (v : W) : Cong 32 v (Part.lo.get v) := fun j hj => (sext_cong 32 _ 32 (Nat.le_refl _) (by decide) j hj).symm

theorem Is.half {out v a} (h : Is fn nIn y out (Part.hi.get v) a) : Half (fn := fn) (nIn := nIn) (y := y) out v a := fun x e => by
  refine ⟨(h x e).1, fun j hj => ?_⟩
  rw [(h x e).2, Part.get, sext_cong 32 _ 32 (Nat.le_refl _) (by decide) j hj]; simp

theorem stepSel_spec {out m τ} (w : WF fn nIn y out) (h : Env fn nIn y out m τ) (narrow) (x : Atom) (alts : List Atom) :
    let r := stepSel m out narrow x alts
    Ext fn nIn y out r.1 ∧ Known fn nIn y r.1 ((alts.getD (x.eval τ).toNat (.c 0)).eval τ) { r.2 with byte := none } := by
  simp only [stepSel]
  split
  · obtain ⟨l1, l2⟩ := choose_spec w h x alts .lo
    obtain ⟨h1, h2⟩ := choose_spec l1.1 (h.mono l1) x alts .hi
    refine ⟨l1.trans h1, ?_, IsByte.none, l2.mono h1, h2⟩
    cases e : (choose m out x alts .lo).2 with
    | none => exact ⟨Nat.zero_le _, rfl, fun _ hi => absurd hi (Nat.not_lt_zero _), h2.half⟩
    | some a =>
      obtain ⟨a1, a2⟩ := l2.mono h1 a e
      exact ⟨(by decide : 32 ≤ 64), a1, by dsimp only [Option.getD]; rw [a2]; exact lo_cong _, h2.half⟩
  · obtain ⟨l1, l2⟩ := choose_spec w h x alts .word
    refine ⟨l1, ?_, IsByte.none, Is.none, Is.none⟩
    cases e : (choose m out x alts .word).2 with
    | none => exact Good.blank Half.none
    | some a =>
      obtain ⟨a1, a2⟩ := l2 a e
      exact ⟨Nat.le_refl _, a1, by dsimp only [Option.getD]; rw [a2]; exact Cong.refl _ _, Half.none⟩

theorem start_spec {out base l x} (hn : base + l.length ≤ out.n)
    (hv : ∀ j, j < l.length → sig fn nIn y out (base + j) = (pick l x).getD j 0) (i : Nat) :
    Known fn nIn y out (x.getD i 0) (start base l i) := by
  have f : ∀ p, Is fn nIn y out (p.get (x.getD i 0)) (find base l i p) := fun p a e => by
    obtain ⟨j, ej, rfl⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨hj, e1, -⟩ := List.idxOf?_eq_some_iff.1 ej
    refine ⟨by simp only [Atom.lt, decide_eq_true_eq]; omega, ?_⟩
    rw [Atom.eval, hv j hj]; simp [pick, hj, e1]
  unfold start
  split
  · rename_i _ _ a e
    exact ⟨⟨Nat.le_refl _, (f _ a e).1, by dsimp only; rw [(f _ a e).2]; exact Cong.refl _ _, (f .hi).half⟩, IsByte.none, f .lo, f .hi⟩
  · rename_i a _ e
    exact ⟨⟨(by decide : 32 ≤ 64), (f _ a e).1, by dsimp only; rw [(f _ a e).2]; exact lo_cong _, (f .hi).half⟩, IsByte.none, e ▸ f .lo, f .hi⟩
  · exact ⟨Good.blank' (f .hi).half, IsByte.none, Is.none, f .hi⟩

structure Inv (v : Array W) (s : Out × Array Ent) : Prop where
  wf : WF fn nIn y s.1
  size : s.2.size = v.size
  env : Env fn nIn y s.1 s.2 fun i => v.getD i 0

theorem append_list (v : Array W) (l : List W) : v ++ l = v ++ l.toArray := by
  cases v; simp

theorem Inv.append {v s out} {l : List W} {es : Array Ent} (h : Inv (fn := fn) (nIn := nIn) (y := y) v s) (hx : Ext fn nIn y s.1 out)
    (hl : es.size = l.length) (he : ∀ j, j < l.length → Known fn nIn y out (l.getD j 0) (es.getD j {})) :
    Inv (fn := fn) (nIn := nIn) (y := y) (v ++ l.toArray) (out, s.2 ++ es) := by
  have hs := h.size
  refine ⟨hx.1, by simp [hs, hl], fun i => ?_⟩
  dsimp only
  by_cases c : i < v.size
  · have e1 : (s.2 ++ es).getD i {} = s.2.getD i {} := by
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_append_left (show i < s.2.size by omega)]
    have e2 : (v ++ l.toArray).getD i 0 = v.getD i 0 := by simp [Array.getD_eq_getD_getElem?, Array.getElem?_append_left c]
    rw [e1, e2]; exact h.env.mono hx i
  · have e1 : (s.2 ++ es).getD i {} = es.getD (i - v.size) {} := by
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_append_right (show s.2.size ≤ i by omega), hs]
    have e2 : (v ++ l.toArray).getD i 0 = l.getD (i - v.size) 0 := by
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_append_right (show v.size ≤ i by omega), List.getElem?_toArray,
        List.getD_eq_getElem?_getD]
    rw [e1, e2]
    by_cases d : i - v.size < l.length
    · exact he _ d
    · have : es.getD (i - v.size) {} = {} := by simp [Array.getD_eq_getD_getElem?, show es.size ≤ i - v.size by omega]
      rw [this]; exact Known.blank

theorem Inv.push {v s out e x} (h : Inv (fn := fn) (nIn := nIn) (y := y) v s) (hx : Ext fn nIn y s.1 out) (he : Known fn nIn y out x e) :
    Inv (fn := fn) (nIn := nIn) (y := y) (v.push x) (out, s.2.push e) := by
  have := h.append (l := [x]) (es := #[e]) hx rfl fun j hj => by
    obtain rfl : j = 0 := by simpa using hj
    exact he
  simpa using this

theorem Inv.plain {v s out e x b} (h : Inv (fn := fn) (nIn := nIn) (y := y) v s) (hx : Ext fn nIn y s.1 out) (he : Good fn nIn y out x e)
    (hb : IsByte fn nIn y s.1 x b) :
    Inv (fn := fn) (nIn := nIn) (y := y) (v.push x) (out, s.2.push { e with byte := b, lo' := none, hi' := none }) :=
  h.push hx ⟨he, hb.mono hx, Is.none, Is.none⟩

/-- The functions `fn` give the named parts of what the functions `fo` give. -/
def Lifts (sigs : Sigs) (fo fn : Nat → List W → List W) (f : Nat) : Prop :=
  ∀ g, sigs.getD f none = some g → ∀ x, fn f (pick g.1 x) = pick g.2 (fo f x)

theorem step_inv {fo v s sigs} (h : Inv (fn := fn) (nIn := nIn) (y := y) v s) (need) (st : Stmt)
    (hl : ∀ f a k, st = .app f a k → Lifts sigs fo fn f) :
    Inv (fn := fn) (nIn := nIn) (y := y) (st.exec fo v) (step sigs need s st) := by
  cases st with
  | op o a b c =>
    have hb := byteOf_op h.env o a b c
    simp only [step, Stmt.exec]
    split
    · exact h.plain (Ext.refl h.wf) (Good.blank Half.none) hb
    · split
      · rename_i c'
        simp only [Bool.and_eq_true] at c'
        obtain ⟨g1, g2⟩ := halves_spec h.wf h.env c'.2 a b c
        exact h.plain g1 g2 hb
      · obtain ⟨g1, g2⟩ := stepOp_spec h.wf h.env (decide (need.getD s.2.size 64 ≤ 32)) o a b c
        exact h.plain g1 g2 hb
  | cat l =>
    have hb := byteOf_cat h.env l
    simp only [step, Stmt.exec]
    split
    · exact h.plain (Ext.refl h.wf) (Good.blank Half.none) hb
    · obtain ⟨g1, g2⟩ := stepCat_spec h.wf h.env (need.getD s.2.size 64) l
      exact h.plain g1 g2 hb
  | sel x alts =>
    simp only [step, Stmt.exec]
    split
    · exact h.push (Ext.refl h.wf) Known.blank
    · obtain ⟨g1, g2⟩ := stepSel_spec h.wf h.env (decide (need.getD s.2.size 64 ≤ 33)) x alts
      exact h.push g1 g2
  | app f args k =>
    simp only [step, Stmt.exec]
    split
    · rename_i o r e
      obtain ⟨g, eg, e⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨r', er, e⟩ := Option.map_eq_some_iff.1 e
      cases e
      obtain ⟨g1, g2⟩ := results_spec g.1 s.1 h.wf h.env er
      have x1 := emit_ext g1.1 (.app f r.2 g.2.length)
      rw [append_list]
      refine h.append (g1.trans x1) (by simp) fun j hj => ?_
      have hj' : j < k := by simpa using hj
      have e1 : ((List.range k).map (start r.1.n g.2)).toArray.getD j {} = start r.1.n g.2 j := by simp [Array.getD_eq_getD_getElem?, hj']
      have e2 : ∀ z : List W, ((List.range k).map (z.getD · 0)).getD j 0 = z.getD j 0 := fun z => by simp [hj']
      rw [e1, e2]
      refine start_spec (Nat.le_refl _) (fun i hi => ?_) j
      have w := g1.1
      unfold WF at w
      rw [← hl f args k rfl g eg, ← g2]
      show (vals fn nIn y (emit r.1 (.app f r.2 g.2.length)).1).getD (r.1.n + i) 0 = (fn f (r.2.map (·.eval (sig fn nIn y r.1)))).getD i 0
      rw [vals_emit, ← w]
      show (vals fn nIn y r.1 ++ (List.range g.2.length).map ((fn f (r.2.map (·.eval (sig fn nIn y r.1)))).getD · 0)).getD _ 0 = _
      generalize fn f _ = z
      rw [append_list]
      simp [Array.getD_eq_getD_getElem?, hi]
    · rw [append_list]
      refine h.append (Ext.refl h.wf) (by simp) fun j hj => ?_
      have : (Array.replicate k ({} : Ent)).getD j {} = {} := by
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]; split <;> rfl
      rw [this]; exact Known.blank
  | assert a => exact h

theorem foldl_inv {fo need sigs} : ∀ (l : List Stmt) (v s), (∀ f a k, .app f a k ∈ l → Lifts sigs fo fn f) →
    Inv (fn := fn) (nIn := nIn) (y := y) v s →
    Inv (fn := fn) (nIn := nIn) (y := y) (l.foldl (Stmt.exec fo) v) (l.foldl (step sigs need) s)
  | [], _, _, _, h => h
  | st :: r, _, _, hl, h => foldl_inv r _ _ (fun f a k m => hl f a k (List.mem_cons_of_mem _ m))
      (step_inv h need st fun f a k e => hl f a k (e ▸ List.mem_cons_self))

end

theorem start_inv (fn) (n : Nat) (ins x) : Inv (fn := fn) (nIn := ins.length) (y := pick ins x)
    ((List.range n).map (x.getD · 0)).toArray (⟨#[], ins.length⟩, ((List.range n).map (start 0 ins)).toArray) := by
  refine ⟨by simp [WF, vals], by simp, fun i => ?_⟩
  by_cases c : i < n
  · have e1 : ((List.range n).map (start 0 ins)).toArray.getD i {} = start 0 ins i := by simp [Array.getD_eq_getD_getElem?, c]
    have e2 : ((List.range n).map (x.getD · 0)).toArray.getD i 0 = x.getD i 0 := by simp [Array.getD_eq_getD_getElem?, c]
    dsimp only; rw [e1, e2]
    exact start_spec (by simp) (fun j hj => by simp [sig, vals, Array.getD_eq_getD_getElem?, hj]) i
  · have e1 : ((List.range n).map (start 0 ins)).toArray.getD i {} = {} := by simp [Array.getD_eq_getD_getElem?, c]
    dsimp only; rw [e1]; exact Known.blank

/-- STATUS: the lifted function maps the named parts of the inputs to the named parts of the results, if the functions that
it calls do. -/
theorem liftFor_eval {sigs need} {f g : Fn} {ins outs} (h : liftFor sigs need f ins outs = some g) {F G : Calls}
    (hl : ∀ i a k, .app i a k ∈ f.body → Lifts sigs F.fn G.fn i) (x : List W) :
    g.eval G (pick ins x) = pick outs (f.eval F x) := by
  obtain ⟨r, er, rfl⟩ := Option.map_eq_some_iff.1 h
  have i := foldl_inv (fo := F.fn) (need := need) f.body _ _ hl (start_inv G.fn f.nIn ins x)
  exact (results_spec outs _ i.wf i.env er).2

theorem liftWith_eval {sigs} {f g : Fn} {ins outs} (h : liftWith sigs f ins outs = some g) {F G : Calls}
    (hl : ∀ i a k, .app i a k ∈ f.body → Lifts sigs F.fn G.fn i) (x : List W) : g.eval G (pick ins x) = pick outs (f.eval F x) := liftFor_eval h hl x

theorem lift_eval {f g : Fn} {ins outs} (h : lift f ins outs = some g) (F G : Calls) (x : List W) :
    g.eval G (pick ins x) = pick outs (f.eval F x) :=
  liftWith_eval h (fun _ _ _ _ _ e => nomatch e) x

end NistP.Arith.Lanes

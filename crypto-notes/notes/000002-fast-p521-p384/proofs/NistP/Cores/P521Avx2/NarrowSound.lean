import NistP.Cores.P521Avx2.Narrow
import NistP.Word.NormSound
/-! # `narrow` keeps the function -/
namespace NistP.Halves
open Isa Isa.Sym

def Lo (w v : W) : Prop := ∀ i, i < 32 → w.getLsbD i = v.getLsbD i
def Hi (w v : W) : Prop := ∀ i, i < 32 → w.getLsbD (32 + i) = v.getLsbD i

theorem Lo.rfl {w : W} : Lo w w := fun _ _ => Eq.refl _
theorem Lo.trans {a b c : W} (h : Lo a b) (k : Lo b c) : Lo a c := fun i hi => (h i hi).trans (k i hi)

theorem lo_iff {w v : W} : Lo w v ↔ w.toNat % 2 ^ 32 = v.toNat % 2 ^ 32 := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_mod_two_pow]
    by_cases hi : i < 32
    · have := h i hi
      simp only [BitVec.getLsbD] at this
      rw [this]
    · simp [hi]
  · intro h i hi
    have := congrArg (·.testBit i) h
    simp only [Nat.testBit_mod_two_pow, hi, decide_true, Bool.true_and] at this
    exact this

theorem Lo.add {a a' b b' : W} (h : Lo a a') (k : Lo b b') : Lo (a + b) (a' + b') := by
  rw [lo_iff] at *
  simp only [BitVec.toNat_add]
  omega

theorem Lo.sub {a a' b b' : W} (h : Lo a a') (k : Lo b b') : Lo (a - b) (a' - b') := by
  rw [lo_iff] at *
  have := b.isLt
  have := b'.isLt
  simp only [BitVec.toNat_sub]
  omega

theorem Lo.sval {a a' : W} (h : Lo a a') : a.sval 32 = a'.sval 32 := by
  simp only [W.sval, lo_iff.1 h]

theorem lo_sext (a : W) : Lo (BitVec.ofInt 64 (a.sval 32)) a := by
  rw [lo_iff, BitVec.toNat_ofInt]
  simp only [W.sval]
  split <;> omega

def Pick.val (τ : Nat → W) (p : Pick) : W := (p.alts.getD (catNat τ p.idx) (.c 0)).eval τ
def Pick.Ok (p : Pick) : Prop := p.alts.length = 2 ^ bits p.idx

structure Info.Is (τ : Nat → W) (x : Info) (w : W) : Prop where
  full : x.full.eval τ = w
  lo : ∀ a, x.lo = some a → Lo w (a.eval τ)
  hi : ∀ a, x.hi = some a → Hi w (a.eval τ)
  cat : ∀ l, x.cat = some l → catEval τ l = w
  pl : ∀ p, x.pl = some p → p.Ok ∧ Lo w (p.val τ)
  ph : ∀ p, x.ph = some p → p.Ok ∧ Hi w (p.val τ)

variable {F : Calls} {σ τ : Nat → W}

theorem Info.Is.low {x : Info} {w} (h : x.Is τ w) : Lo w (x.low.eval τ) := by
  unfold Info.low
  cases e : x.lo with
  | none => simp only [Option.getD_none, h.full]; exact Lo.rfl
  | some a => exact h.lo a e

theorem is_node {j : Nat} {w} (h : τ j = w) : Info.Is τ { full := .n j } w :=
  ⟨h, nofun, nofun, nofun, nofun, nofun⟩

def Rel (σ τ : Nat → W) (e : Env) (i : Nat) : Prop := ∀ k, k < i → (info e (.n k)).Is τ (σ k)

theorem Rel.atom {e i} (h : Rel σ τ e i) : ∀ {a : Atom}, a.lt i = true → (info e a).Is τ (a.eval σ)
  | .c v, _ => ⟨Eq.refl _, nofun, fun a e => by
      cases e; intro i hi
      have h1 : ¬ 64 ≤ i := by omega
      have h2 : 32 + i < 64 := by omega
      simp [Atom.eval, BitVec.getLsbD_sshiftRight, h1, h2], nofun, nofun, nofun⟩
  | .n k, l => h k (by simpa [Atom.lt] using l)

theorem Rel.set {e i x} (h : Rel σ τ e i) (hx : x.Is τ (σ i)) : Rel σ τ (e.set i x) (i + 1) := by
  intro k hk
  simp only [info, Trie.get_set]
  split
  · subst k; exact hx
  · exact h k (by omega)

theorem Rel.setRun : ∀ {k e i j}, Rel σ τ e i → (∀ t, t < k → τ (j + t) = σ (i + t)) → Rel σ τ (setRun e i j k) (i + k)
  | 0, _, _, _, h, _ => h
  | k + 1, e, i, j, h, t => by
    have := Rel.setRun (k := k) (j := j + 1) (h.set (is_node (t 0 (by omega)))) fun u hu => by
      have := t (u + 1) (by omega)
      rwa [show j + 1 + u = j + (u + 1) by omega, show i + 1 + u = i + (u + 1) by omega]
    rwa [show i + 1 + k = i + (k + 1) by omega] at this

theorem catNat_lt : ∀ l : List Slice, catNat τ l < 2 ^ bits l
  | [] => by simp [catNat, bits]
  | s :: r => by
    have := catNat_lt r
    have h : ((s.src.eval τ).toNat >>> s.lo) % 2 ^ s.len < 2 ^ s.len := Nat.mod_lt _ (Nat.two_pow_pos _)
    simp only [catNat, bits, Nat.pow_add]
    calc _ < 2 ^ s.len + 2 ^ s.len * _ := Nat.add_lt_add_right h _
      _ = 2 ^ s.len * (_ + 1) := by rw [Nat.mul_succ, Nat.add_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ this

theorem catNat_append : ∀ l r : List Slice, catNat τ (l ++ r) = catNat τ l + 2 ^ bits l * catNat τ r
  | [], r => by simp [catNat, bits]
  | s :: l, r => by
    simp only [List.cons_append, catNat, bits, catNat_append l r, Nat.pow_add, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

theorem bits_append : ∀ l r : List Slice, bits (l ++ r) = bits l + bits r
  | [], r => by simp [bits]
  | s :: l, r => by simp [bits, bits_append l r, Nat.add_assoc]

theorem catEval_toNat {l : List Slice} (h : bits l ≤ 64) : (catEval τ l).toNat = catNat τ l := by
  simp only [catEval, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (catNat_lt l) (Nat.pow_le_pow_right (by omega) h))

theorem oneBit_sound {x : Info} {w z s} (h : x.Is τ w) (e : oneBit x.cat = some (z, s)) :
    s.len = 1 ∧ w.toNat = 2 ^ z * catNat τ [s] := by
  unfold oneBit at e
  split at e
  · rename_i y p c
    cases e
    refine ⟨Eq.refl _, ?_⟩
    rw [← h.cat _ c, catEval_toNat (by simp [bits])]
    simp
  · rename_i v z' y p c
    cases k : Nat.beq v.toNat 0 && Nat.blt z' 64 <;> rw [k] at e <;> cases e
    simp only [Bool.and_eq_true, beq_eq, blt_eq, decide_eq_true_eq] at k
    refine ⟨Eq.refl _, ?_⟩
    rw [← h.cat _ c, catEval_toNat (by simp only [bits]; omega)]
    simp only [catNat, Atom.eval, k.1]
    simp
  · cases e

theorem isOdd_sound {x : Info} {w} (h : x.Is τ w) (e : isOdd x.cat = true) : w ≠ 0 := by
  unfold isOdd at e
  split at e
  · rename_i v z r c
    simp only [Bool.and_eq_true, blt_eq, decide_eq_true_eq] at e
    intro w0
    have := congrArg (·.getLsbD 0) ((h.cat _ c).trans w0)
    simp only [catEval_bit, bit, e.1, Atom.eval, e.2] at this
    simp at this
  · cases e

theorem join_sound {s : Slice} {oa ob : Option Pick} {p} (e : join s oa ob = some p) (hs : s.len = 1) :
    ∃ a b, oa = some a ∧ ob = some b ∧ (a.Ok → b.Ok → p.Ok ∧ bits p.idx ≤ 64 ∧
      (catNat τ [s] = 0 ∧ p.val τ = a.val τ ∨ catNat τ [s] = 1 ∧ p.val τ = b.val τ)) := by
  unfold join at e
  split at e
  · rename_i a b
    split at e <;> cases e
    rename_i c
    refine ⟨a, b, Eq.refl _, Eq.refl _, fun ha hb => ?_⟩
    have hb' : b.alts.length = 2 ^ bits a.idx := c.1 ▸ hb
    have b1 : bits [s] = 1 := by simp [bits, hs]
    have l1 := catNat_lt (τ := τ) [s]
    have l0 := catNat_lt (τ := τ) a.idx
    rw [b1] at l1
    refine ⟨?_, ?_, ?_⟩
    · simp only [Pick.Ok, List.length_append, bits_append, b1, hb', show a.alts.length = _ from ha]; omega
    · simp only [bits_append, b1]; omega
    · simp only [Pick.val, catNat_append, List.getD]
      rw [← show a.alts.length = _ from ha] at l0 ⊢
      by_cases z : catNat τ [s] = 0
      · left; rw [z]; exact ⟨Eq.refl _, by rw [Nat.mul_zero, Nat.add_zero, List.getElem?_append_left l0]⟩
      · right
        have : catNat τ [s] = 1 := by omega
        rw [this]
        exact ⟨Eq.refl _, by rw [Nat.mul_one, List.getElem?_append_right (by omega), Nat.add_sub_cancel, c.1]⟩
  · cases e

theorem withPick_sound {s : Stmt} {j p w} (hw : s.width = 1) (h : Sat F τ j (withPick s j p).1) (hj : s.Sat F τ j → τ j = w)
    (ok : p.Ok) (b : bits p.idx ≤ 64) (v : Lo w (p.val τ)) : (withPick s j p).2.Is τ w := by
  simp only [withPick, Sat, hw] at h
  obtain ⟨h0, h1, h2, _⟩ := h
  refine ⟨hj h0, fun a e => ?_, nofun, nofun, fun q e => by cases e; exact ⟨ok, v⟩, nofun⟩
  cases e
  have : τ (j + 2) = p.val τ := by
    simp only [Stmt.Sat] at h1 h2
    rw [show τ (j + 2) = _ from h2]
    simp only [Atom.eval, h1, catEval_toNat b, Pick.val]
  simp only [Atom.eval, this]
  exact v

theorem sat_append : ∀ (a b : List Stmt) (j : Nat), Sat F τ j (a ++ b) ↔ Sat F τ j a ∧ Sat F τ (j + width a) b
  | [], b, j => by simp [Sat, width]
  | s :: a, b, j => by simp only [List.cons_append, Sat, width, sat_append a b, Nat.add_assoc, and_assoc]

theorem nodes_length : ∀ k j, (nodes j k).length = k
  | 0, _ => Eq.refl _
  | k + 1, j => by simp [nodes, nodes_length k]

theorem nodes_getD : ∀ k j t, t < k → (nodes j k).getD t (.c 0) = .n (j + t)
  | k + 1, j, 0, _ => Eq.refl _
  | k + 1, j, t + 1, h => by
    simp only [nodes, List.getD_cons_succ, nodes_getD k (j + 1) t (by omega)]
    congr 1; omega

theorem sat_negs : ∀ (l : List Atom) (j t : Nat), Sat F τ j (l.map neg) → t < l.length →
    τ (j + t) = 0 - (l.getD t (.c 0)).eval τ
  | a :: l, j, 0, h, _ => h.1
  | a :: l, j, t + 1, h, k => by
    have := sat_negs l (j + 1) t h.2 (by simpa using k)
    rw [List.getD_cons_succ, ← this]; congr 1; omega

theorem eval_n (i : Nat) : (Atom.n i).eval τ = τ i := Eq.refl _

theorem addSub_sound {o on j} {a b : Info} {u v z} (ho : o = .add ∨ o = .sub) (ha : a.Is τ u) (hb : b.Is τ v)
    (h : Sat F τ j (addSub o on j a b).1) : (addSub o on j a b).2.Is τ (o.eval u v z) := by
  obtain ⟨h0, h1, _⟩ := h
  have h0 : τ j = o.eval (a.full.eval τ) (b.full.eval τ) 0 := h0
  have h1 : τ (j + 1) = o.eval (a.low.eval τ) (b.low.eval τ) 0 := h1
  rw [ha.full, hb.full] at h0
  refine ⟨by rcases ho with rfl | rfl <;> exact h0, fun x e => ?_, nofun, nofun, nofun, nofun⟩
  simp only [addSub] at e
  cases k : on && a.short && b.short && (a.lo.isSome || b.lo.isSome) <;> rw [k] at e <;> cases e
  simp only [eval_n, h1]
  rcases ho with rfl | rfl
  · exact ha.low.add hb.low
  · exact ha.low.sub hb.low

theorem bitwise_sound {o on j} {a b : Info} {u v z} (ho : o = .and ∨ o = .or ∨ o = .xor) (ha : a.Is τ u) (hb : b.Is τ v)
    (h : Sat F τ j (bitwise o on j a b).1) : (bitwise o on j a b).2.Is τ (o.eval u v z) := by
  have full : τ j = o.eval (a.full.eval τ) (b.full.eval τ) 0 → τ j = o.eval u v z := fun h0 => by
    rw [ha.full, hb.full] at h0
    rcases ho with rfl | rfl | rfl <;> exact h0
  revert h
  unfold bitwise
  split
  · rename_i x y hx hy
    cases on && (a.packed || b.packed)
    · exact fun h => is_node (full h.1)
    · intro h
      obtain ⟨h0, h1, h2, _⟩ := h
      have h1 : τ (j + 1) = o.eval (a.low.eval τ) (b.low.eval τ) 0 := h1
      have h2 : τ (j + 2) = o.eval (x.eval τ) (y.eval τ) 0 := h2
      refine ⟨full h0, fun t e => ?_, fun t e => ?_, nofun, nofun, nofun⟩
      · cases e
        intro i hi
        simp only [eval_n, h1]
        rcases ho with rfl | rfl | rfl <;> simp [Op.eval, ha.low i hi, hb.low i hi]
      · cases e
        intro i hi
        simp only [eval_n, h2]
        rcases ho with rfl | rfl | rfl <;> simp [Op.eval, ha.hi x hx i hi, hb.hi y hy i hi]
  · exact fun h => is_node (full h.1)

theorem shr_sound {on j} {a b c : Info} {u v z} (ha : a.Is τ u) (hb : b.Is τ v)
    (h : Sat F τ j (stepOp on j .shr a b c).1) : (stepOp on j .shr a b c).2.Is τ (Op.shr.eval u v z) := by
  have full : (Stmt.op .shr a.full b.full (.c 0)).Sat F τ j → τ j = Op.shr.eval u v z := fun h0 => by
    have h0 : τ j = Op.shr.eval (a.full.eval τ) (b.full.eval τ) 0 := h0
    rw [ha.full, hb.full] at h0
    exact h0
  revert h
  simp only [stepOp]
  split
  · rename_i s e
    split
    · rename_i p e2
      intro h
      obtain ⟨l1, tv⟩ := oneBit_sound hb e
      obtain ⟨x, y, hx, hy, k⟩ := join_sound (τ := τ) e2 l1
      obtain ⟨ok, bt, k⟩ := k (ha.pl x hx).1 (ha.ph y hy).1
      refine withPick_sound (Eq.refl _) h full ok bt ?_
      rcases k with ⟨k0, k1⟩ | ⟨k0, k1⟩ <;> rw [k0] at tv <;> rw [k1] <;> simp only [Op.eval, tv]
      · simpa using (ha.pl x hx).2
      · intro i hi
        simpa [BitVec.getLsbD_ushiftRight] using (ha.ph y hy).2 i hi
    · exact fun h => is_node (full h.1)
  · exact fun h => is_node (full h.1)

theorem mux_sound {on j} {a b c : Info} {u v z} (ha : a.Is τ u) (hb : b.Is τ v) (hc : c.Is τ z)
    (h : Sat F τ j (stepOp on j .mux a b c).1) : (stepOp on j .mux a b c).2.Is τ (Op.mux.eval u v z) := by
  have full : (Stmt.op .mux a.full b.full c.full).Sat F τ j → τ j = Op.mux.eval u v z := fun h0 => by
    have h0 : τ j = Op.mux.eval (a.full.eval τ) (b.full.eval τ) (c.full.eval τ) := h0
    rw [ha.full, hb.full, hc.full] at h0
    exact h0
  revert h
  simp only [stepOp]
  cases o : isOdd a.cat
  case true =>
    intro _
    simp only [Op.eval, isOdd_sound ha o]
    exact hb
  simp only [Bool.cond_false]
  split
  · rename_i p e
    intro h
    obtain ⟨⟨m, s⟩, e1, e2⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨l1, tv⟩ := oneBit_sound ha e1
    obtain ⟨x, y, hx, hy, k⟩ := join_sound (τ := τ) e2 l1
    obtain ⟨ok, bt, k⟩ := k (hc.pl x hx).1 (hb.pl y hy).1
    refine withPick_sound (Eq.refl _) h full ok bt ?_
    rcases k with ⟨k0, k1⟩ | ⟨k0, k1⟩ <;> rw [k0] at tv <;> rw [k1]
    · have : u = 0 := BitVec.eq_of_toNat_eq (by simpa using tv)
      simp only [Op.eval, this, ite_true]
      exact (hc.pl x hx).2
    · have : u ≠ 0 := fun u0 => by
        rw [u0] at tv
        have := Nat.two_pow_pos m
        simp at tv
        omega
      simp only [Op.eval, this, ite_false]
      exact (hb.pl y hy).2
  · intro h
    obtain ⟨h0, h1, _⟩ := h
    have h1 : τ (j + 1) = Op.mux.eval (a.full.eval τ) (b.low.eval τ) (c.low.eval τ) := h1
    refine ⟨full h0, fun x e => ?_, nofun, nofun, nofun, nofun⟩
    cases k : on && b.short && c.short <;> simp only [k] at e <;> cases e
    simp only [eval_n, h1, ha.full, Op.eval]
    split
    · exact hc.low
    · exact hb.low

theorem sub_sound {on j} {a b c : Info} {u v z} (ha : a.Is τ u) (hb : b.Is τ v)
    (h : Sat F τ j (stepOp on j .sub a b c).1) : (stepOp on j .sub a b c).2.Is τ (Op.sub.eval u v z) := by
  revert h
  simp only [stepOp]
  split
  · rename_i w p e1 e2
    cases k : Nat.beq w.toNat 0
    · exact addSub_sound (.inr (Eq.refl _)) ha hb
    intro h
    have u0 : u = 0 := by
      rw [← ha.full, e1]
      exact BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true k)
    obtain ⟨h0, h1, h2⟩ := h
    have h0 : τ j = 0 - b.full.eval τ := h0
    have h1 : τ (j + 1) = 0 - b.low.eval τ := h1
    obtain ⟨ok, pv⟩ := hb.pl p e2
    subst u0
    refine ⟨by rw [hb.full] at h0; exact h0, fun x e => ?_, nofun, nofun, fun q e => ?_, nofun⟩
    · cases e
      simp only [eval_n, h1]
      exact Lo.rfl.sub hb.low
    · cases e
      have lt : catNat τ p.idx < p.alts.length := ok ▸ catNat_lt _
      refine ⟨(nodes_length ..).trans ok, ?_⟩
      simp only [Pick.val, nodes_getD _ _ _ lt, eval_n]
      rw [sat_negs p.alts (j + 2) _ h2 lt]
      exact Lo.rfl.sub pv
  · exact addSub_sound (.inr (Eq.refl _)) ha hb

theorem stepOp_sound {on j o} {a b c : Info} {u v z} (ha : a.Is τ u) (hb : b.Is τ v) (hc : c.Is τ z)
    (h : Sat F τ j (stepOp on j o a b c).1) : (stepOp on j o a b c).2.Is τ (o.eval u v z) := by
  have gen : Sat F τ j [.op o a.full b.full c.full] → Info.Is τ { full := .n j } (o.eval u v z) := fun h => by
    have h0 : τ j = o.eval (a.full.eval τ) (b.full.eval τ) (c.full.eval τ) := h.1
    rw [ha.full, hb.full, hc.full] at h0
    exact is_node h0
  cases o
  case shr => exact shr_sound ha hb h
  case mux => exact mux_sound ha hb hc h
  case sub => exact sub_sound ha hb h
  case add => exact addSub_sound (.inl (Eq.refl _)) ha hb h
  case and => exact bitwise_sound (.inl (Eq.refl _)) ha hb h
  case or => exact bitwise_sound (.inr (.inl (Eq.refl _))) ha hb h
  case xor => exact bitwise_sound (.inr (.inr (Eq.refl _))) ha hb h
  case mul32u =>
    have h0 : τ j = Op.mul32u.eval (a.low.eval τ) (b.low.eval τ) 0 := h.1
    refine is_node (h0.trans ?_)
    simp only [Op.eval, lo_iff.1 ha.low, lo_iff.1 hb.low]
  case mul32s =>
    have h0 : τ j = Op.mul32s.eval (a.low.eval τ) (b.low.eval τ) 0 := h.1
    refine is_node (h0.trans ?_)
    simp only [Op.eval, ha.low.sval, hb.low.sval]
  case sext w =>
    by_cases e : w = 32
    · subst e
      have h0 : τ j = BitVec.ofInt 64 ((a.low.eval τ).sval 32) := h.1
      have l : Lo (Op.eval (.sext 32) u v z) u := lo_sext u
      refine ⟨h0.trans (by simp only [Op.eval, ha.low.sval]), fun x e => ?_, nofun, nofun, fun p e => ?_, nofun⟩
      · cases e; exact l.trans ha.low
      · exact ⟨(ha.pl p e).1, l.trans (ha.pl p e).2⟩
    · have : stepOp on j (.sext w) a b c = ([.op (.sext w) a.full b.full c.full], { full := .n j }) := by
        unfold stepOp
        split <;> first | rfl | (rename_i h; cases h; exact absurd (Eq.refl _) e) | (rename_i h; cases h)
      rw [this] at h ⊢
      exact gen h
  all_goals exact gen h

theorem slice_bit {e i} (h : Rel σ τ e i) {s : Slice} (hs : s.src.lt i = true) :
    (slice e s).len = s.len ∧ ∀ k, k < s.len →
      ((slice e s).src.eval τ).getLsbD ((slice e s).lo + k) = (s.src.eval σ).getLsbD (s.lo + k) := by
  have x := h.atom hs
  unfold slice
  dsimp only
  cases a : Nat.ble (s.lo + s.len) 32
  case true =>
    rw [ble_eq, decide_eq_true_eq] at a
    exact ⟨Eq.refl _, fun k hk => (x.low (s.lo + k) (by omega)).symm⟩
  simp only [Bool.cond_false]
  split
  · rename_i t e
    cases b : Nat.ble 32 s.lo && Nat.ble (s.lo + s.len) 64
    · exact ⟨Eq.refl _, fun k _ => by simp only [Bool.cond_false, x.full]⟩
    · simp only [Bool.and_eq_true, ble_eq, decide_eq_true_eq] at b
      refine ⟨Eq.refl _, fun k hk => ?_⟩
      have := x.hi t e (s.lo - 32 + k) (by omega)
      rw [show 32 + (s.lo - 32 + k) = s.lo + k by omega] at this
      exact this.symm
  · exact ⟨Eq.refl _, fun k _ => by simp only [x.full]⟩

theorem slices_bit {e i} (h : Rel σ τ e i) : ∀ (l : List Slice), (l.map (·.src)).all (·.lt i) = true →
    ∀ k, bit τ (l.map (slice e)) k = bit σ l k
  | [], _, _ => Eq.refl _
  | s :: r, a, k => by
    simp only [List.map_cons, List.all_cons, Bool.and_eq_true] at a
    obtain ⟨l, b⟩ := slice_bit h a.1
    simp only [List.map_cons, bit, l]
    split
    · exact b k (by assumption)
    · exact slices_bit h r a.2 _

theorem uncut_bit {on t} (k : Nat) (hk : k < 32) : bit τ ((uncut on t).getD (fit t 32)) k = bit τ t k := by
  cases e : uncut on t with
  | none => simp [bit_fit, hk]
  | some l =>
    unfold uncut at e
    split at e
    · rename_i v z x m r
      cases c : on && Nat.beq v.toNat 0 && Nat.beq (z + m) 32 && (Nat.blt 0 z && Nat.blt z 16) <;> rw [c] at e <;> cases e
      simp only [Bool.and_eq_true, beq_eq, blt_eq, decide_eq_true_eq] at c
      have : v = 0 := BitVec.eq_of_toNat_eq c.1.1.2
      subst this
      simp only [Option.getD_some, bit]
      split
      · rfl
      · simp only [show k - z < 64 - z by omega, show k - z < m by omega, ite_true]
    · cases e

theorem shifted_sat {on j} {t u : List Slice} (hu : ∀ k, k < 32 → (catEval τ u).getLsbD k = (catEval τ t).getLsbD k) :
    ((shifted on t).getD (.cat u)).width = 1 ∧
      (((shifted on t).getD (.cat u)).Sat F τ j → ∀ k, k < 32 → (catEval τ t).getLsbD k = (τ j).getLsbD k) := by
  have plain : (Stmt.cat u).width = 1 ∧ ((Stmt.cat u).Sat F τ j → ∀ k, k < 32 → (catEval τ t).getLsbD k = (τ j).getLsbD k) :=
    ⟨Eq.refl _, fun h k hk => by rw [show τ j = _ from h, hu k hk]⟩
  unfold shifted
  split
  · rename_i x n
    cases c : on && Nat.blt 0 n && Nat.ble n 32
    · exact plain
    simp only [Bool.and_eq_true, ble_eq, decide_eq_true_eq] at c
    refine ⟨Eq.refl _, fun h k hk => ?_⟩
    have h : τ j = (x.eval τ).sshiftRight (min (BitVec.ofNat 64 n).toNat 63) := h
    have e : min (BitVec.ofNat 64 n).toNat 63 = n := by rw [BitVec.toNat_ofNat]; omega
    rw [h, e, catEval_bit, BitVec.getLsbD_sshiftRight]
    simp [bit, hk, show k < 64 by omega, show ¬ 64 ≤ k by omega, show n + k < 64 by omega]
  · exact plain

theorem stepCat_sound {on e i j l} (h : Rel σ τ e i) (hl : (l.map (·.src)).all (·.lt i) = true)
    (s : Sat F τ j (stepCat on e j l).1) : (stepCat on e j l).2.Is τ (catEval σ l) := by
  have b := slices_bit h l hl
  have c : catEval τ (l.map (slice e)) = catEval σ l := catEval_ext fun k hk => by rw [b, catEval_bit]; simp [hk]
  have pk : ∀ p, catPick e l = some p → p.Ok ∧ Lo (catEval σ l) (p.val τ) := fun p ep => by
    unfold catPick at ep
    split at ep
    · rename_i x r
      simp only [List.map_cons, List.all_cons, Bool.and_eq_true] at hl
      obtain ⟨ok, v⟩ := (h.atom hl.1).pl p ep
      refine ⟨ok, Lo.trans (fun k hk => ?_) v⟩
      rw [catEval_bit]; simp [bit, hk, show k < 64 by omega]
    · cases ep
  simp only [stepCat] at s ⊢
  generalize l.map (slice e) = t at *
  obtain ⟨h0, h1, h2, _⟩ := s
  have h0 : τ j = catEval τ t := h0
  obtain ⟨w1, s1⟩ := shifted_sat (F := F) (τ := τ) (on := on) (j := j + 1) (t := t) (u := (uncut on t).getD (fit t 32))
    fun k hk => by simp only [catEval_bit, uncut_bit k hk]
  rw [w1] at h2
  have h1 := s1 h1
  have h2 : τ (j + 2) = catEval τ _ := h2
  refine ⟨h0.trans c, fun a ea => ?_, fun a ea => ?_, fun _ ec => by cases ec; exact c, pk, nofun⟩
  · rw [← c]
    intro k hk
    unfold catLo at ea
    dsimp only at ea
    split at ea
    · cases ea
      rw [catEval_bit]; simp [bit, hk, show k < 64 by omega]
    · cases q : Nat.ble (bits t) 32 && (uncut on t).isNone && (shifted on t).isNone <;> rw [q] at ea <;> cases ea
      exact h1 k hk
  · rw [← c]
    intro k hk
    unfold catHi at ea
    dsimp only at ea
    split at ea <;> cases ea
    · rw [catEval_bit]; simp [bit, hk, show 32 + k < 64 by omega, show ¬ 32 + k < 32 by omega]
    · rw [eval_n, h2, catEval_bit, catEval_bit, bit_skip]; simp [show k < 64 by omega, show 32 + k < 64 by omega]

theorem downUp_sound {on e i j l} (h : Rel σ τ e i) (hl : (l.map (·.src)).all (·.lt i) = true)
    (s : Sat F τ j ((downUp on e j l).getD (stepCat on e j l)).1) :
    ((downUp on e j l).getD (stepCat on e j l)).2.Is τ (catEval σ l) := by
  revert s
  unfold downUp
  split
  case h_2 => exact stepCat_sound h hl
  rename_i v x n
  cases c : on && Nat.beq v.toNat 0 && Nat.blt 0 n && Nat.ble n 32
  · exact stepCat_sound h hl
  simp only [Bool.and_eq_true, ble_eq, beq_eq, decide_eq_true_eq] at c
  obtain rfl : v = 0 := BitVec.eq_of_toNat_eq c.1.1.2
  simp only [List.map_cons, List.all_cons, Bool.and_eq_true] at hl
  have X := (h.atom hl.2.1).full
  intro ⟨h0, h1, h2, _⟩
  have h0 : τ j = catEval τ _ := h0
  have h1 : τ (j + 1) = ((info e x).full.eval τ).sshiftRight (min (BitVec.ofNat 64 n).toNat 63) := h1
  have h2 : τ (j + 2) = τ (j + 1) + τ (j + 1) := h2
  have q : min (BitVec.ofNat 64 n).toNat 63 = n := by rw [BitVec.toNat_ofNat]; omega
  have d : τ (j + 1) + τ (j + 1) = τ (j + 1) <<< 1 := by rw [BitVec.shiftLeft_eq_mul_twoPow, ← BitVec.mul_two]; rfl
  refine ⟨h0.trans (catEval_ext fun k hk => ?_), fun a ea k hk => ?_, nofun, nofun, nofun, nofun⟩
  · rw [catEval_bit]; simp only [bit, X, hk, decide_true, Bool.true_and]; rfl
  · cases ea
    rw [eval_n, h2, d, h1, q, X, catEval_bit, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_sshiftRight]
    by_cases z : k < 1
    · simp [bit, z, Atom.eval]
    · simp [bit, z, show k < 64 by omega, show k - 1 < 31 by omega, show ¬ 64 ≤ k - 1 by omega, show n + (k - 1) < 64 by omega]

theorem allHi_get : ∀ {l : List Info} {h}, allHi l = some h → h.length = l.length ∧
    ∀ k x, l[k]? = some x → x.hi = some (h.getD k (.c 0))
  | [], _, e => by cases e; exact ⟨Eq.refl _, by simp⟩
  | y :: r, _, e => by
    unfold allHi at e
    split at e <;> cases e
    rename_i a t e1 e2
    obtain ⟨n, g⟩ := allHi_get e2
    refine ⟨by simp [n], fun k x hx => ?_⟩
    cases k with
    | zero => cases hx; exact e1
    | succ k => exact g k x hx

theorem stepSel_sound {on e i j x} {alts : List Atom} (h : Rel σ τ e i) (hx : x.lt i = true) (ha : alts.all (·.lt i) = true)
    (s : Sat F τ j (stepSel on j (info e x) (alts.map (info e))).1) :
    (stepSel on j (info e x) (alts.map (info e))).2.Is τ ((alts.getD (x.eval σ).toNat (.c 0)).eval σ) := by
  have X := h.atom hx
  have A : ∀ k a, alts[k]? = some a → (info e a).Is τ (a.eval σ) := fun k a q =>
    h.atom (List.all_eq_true.1 ha a (List.mem_of_getElem? q))
  have full : (Stmt.sel (info e x).full ((alts.map (info e)).map (·.full))).Sat F τ j →
      τ j = (alts.getD (x.eval σ).toNat (.c 0)).eval σ := fun q => by
    have q : τ j = _ := q
    rw [q, X.full]
    simp only [List.getD, List.getElem?_map]
    cases g : alts[(x.eval σ).toNat]? with
    | none => rfl
    | some a => exact (A _ a g).full
  revert s
  unfold stepSel
  split
  · rename_i l t e1 e2
    cases c : on && Nat.blt (bits l) 63 && Nat.beq (alts.map (info e)).length (2 ^ bits l)
    · exact fun s => is_node (full s.1)
    simp only [Bool.and_eq_true, beq_eq, blt_eq, decide_eq_true_eq, List.length_map] at c
    intro s
    have ix : (x.eval σ).toNat = catNat τ l := by rw [← X.cat l e1, catEval_toNat (by omega)]
    have lt : catNat τ l < alts.length := c.2 ▸ catNat_lt l
    have g : alts[catNat τ l]? = some alts[catNat τ l] := List.getElem?_eq_getElem lt
    obtain ⟨n, gh⟩ := allHi_get e2
    refine ⟨full s.1, nofun, nofun, nofun, fun p q => ?_, fun p q => ?_⟩ <;> cases q
    · refine ⟨by simpa [Pick.Ok] using c.2, ?_⟩
      simp only [Pick.val, ix, List.getD, List.getElem?_map, g, Option.map_some, Option.getD_some]
      exact (A _ _ g).low
    · refine ⟨by simpa [Pick.Ok, n] using c.2, ?_⟩
      have := (A _ _ g).hi _ (gh (catNat τ l) _ (by simp only [List.getElem?_map, g, Option.map_some]))
      simp only [Pick.val, ix]
      rwa [List.getD_eq_getElem?_getD, g, Option.getD_some]
  · exact fun s => is_node (full s.1)

theorem fulls {e i} (h : Rel σ τ e i) {l : List Atom} (hl : l.all (·.lt i) = true) :
    (l.map fun a => (info e a).full).map (·.eval τ) = l.map (·.eval σ) := by
  rw [List.map_map]
  exact List.map_congr_left fun a m => (h.atom (List.all_eq_true.1 hl a m)).full

theorem step_sound {on e i j s} (h : Rel σ τ e i) (w : s.atoms.all (·.lt i) = true) (o : s.Sat F σ i)
    (n : Sat F τ j (step on e i j s).1) : Rel σ τ (step on e i j s).2 (i + s.width) := by
  cases s with
  | op p a b c =>
    simp only [Stmt.atoms, List.all_cons, Bool.and_eq_true] at w
    refine h.set ?_
    rw [show σ i = _ from o]
    exact stepOp_sound (h.atom w.1) (h.atom w.2.1) (h.atom w.2.2.1) n
  | cat l =>
    refine h.set ?_
    rw [show σ i = _ from o]
    exact downUp_sound h w n
  | sel x alts =>
    simp only [Stmt.atoms, List.all_cons, Bool.and_eq_true] at w
    refine h.set ?_
    rw [show σ i = _ from o]
    exact stepSel_sound h w.1 w.2 n
  | app f args k =>
    refine h.setRun fun t ht => ?_
    rw [o t ht, n.1 t ht, fulls (l := args) h w]
  | assert a => exact h

theorem body_sound {on} : ∀ (l : List Stmt) (e : Env) (i j : Nat) (acc : List (List Stmt)),
    ∃ n, (body on l e i j acc).1.reverse.flatten = acc.reverse.flatten ++ n ∧
      (Rel σ τ e i → wfBody i l = true → Sat F σ i l → Sat F τ j n → Rel σ τ (body on l e i j acc).2 (i + width l))
  | [], _, _, _, _ => ⟨[], by simp [body], fun h _ _ _ => h⟩
  | s :: r, e, i, j, acc => by
    obtain ⟨n, e1, e2⟩ := body_sound (on := on) r (step on e i j s).2 (i + s.width) (j + width (step on e i j s).1)
      ((step on e i j s).1 :: acc)
    refine ⟨(step on e i j s).1 ++ n, by simpa [body] using e1, fun h w o q => ?_⟩
    simp only [wfBody, Bool.and_eq_true] at w
    rw [sat_append] at q
    have := e2 (step_sound h w.1 o.1 q.1) w.2 o.2 q.2
    rwa [Nat.add_assoc] at this

/-- STATUS: Rewriting a word function so that 32-bit halves are nodes of their own does not change the function. -/
theorem narrow_sound {F on f g} (e : narrow on f = some g) (x : List W) : g.eval F x = f.eval F x := by
  unfold narrow at e
  dsimp only at e
  obtain ⟨n, e1, e2⟩ := body_sound (F := F) (σ := f.nodes F.fn x) (τ := g.nodes F.fn x) (on := on) f.body
    (setRun .nil 0 0 f.nIn) f.nIn f.nIn []
  generalize body on f.body (setRun .nil 0 0 f.nIn) f.nIn f.nIn [] = r at *
  simp only [List.reverse_nil, List.flatten_nil, List.nil_append] at e1
  rw [e1] at e
  cases c : wfBody f.nIn f.body && wfBody f.nIn n && f.outs.all (·.lt (f.nIn + width f.body)) <;> rw [c] at e
  · cases e
  simp only [Bool.and_eq_true] at c
  have hg : g = ⟨f.nIn, n, f.outs.map fun a => (info r.2 a).full⟩ := by cases e; rfl
  have r0 : Rel (f.nodes F.fn x) (g.nodes F.fn x) (setRun .nil 0 0 f.nIn) (0 + f.nIn) :=
    Rel.setRun (fun _ h => by omega) fun t ht => by
      rw [Nat.zero_add, f.nodes_in F x t ht, g.nodes_in F x t (hg ▸ ht)]
  rw [Nat.zero_add] at r0
  have sg : Sat F (g.nodes F.fn x) f.nIn n := by
    have := g.nodes_sat F x (by rw [hg]; exact c.1.2)
    rwa [show g.nIn = f.nIn by rw [hg], show g.body = n by rw [hg]] at this
  have := fulls (e2 r0 c.1.1 (f.nodes_sat F x c.1.1) sg) c.2
  simp only [Fn.eval]
  rw [← this, show g.outs = _ by rw [hg]]

/-! ## Spreading -/

theorem atom_agree {i} (h : ∀ k, k < i → σ k = τ k) {a : Atom} (ha : a.lt i = true) : a.eval σ = a.eval τ := by
  cases a with
  | c v => rfl
  | n k => exact h k (by simpa [Atom.lt] using ha)

theorem catNat_agree {i} (h : ∀ k, k < i → σ k = τ k) : ∀ {l : List Slice}, (l.map (·.src)).all (·.lt i) = true →
    catNat σ l = catNat τ l
  | [], _ => Eq.refl _
  | s :: r, hl => by
    simp only [List.map_cons, List.all_cons, Bool.and_eq_true] at hl
    simp only [catNat, atom_agree h hl.1, catNat_agree h hl.2]

theorem stmt_agree {i} {s : Stmt} (h : ∀ k, k < i → σ k = τ k) (w : s.atoms.all (·.lt i) = true)
    (a : s.Sat F σ i) (b : s.Sat F τ i) : ∀ k, k < i + s.width → σ k = τ k := by
  intro k hk
  by_cases lt : k < i
  · exact h k lt
  cases s with
  | op o x y z =>
    simp only [Stmt.atoms, List.all_cons, Bool.and_eq_true] at w
    have : k = i := by simp only [Stmt.width] at hk; omega
    subst this
    rw [show σ k = _ from a, show τ k = _ from b, atom_agree h w.1, atom_agree h w.2.1, atom_agree h w.2.2.1]
  | cat l =>
    have : k = i := by simp only [Stmt.width] at hk; omega
    subst this
    rw [show σ k = _ from a, show τ k = _ from b, catEval, catEval, catNat_agree h w]
  | sel x alts =>
    simp only [Stmt.atoms, List.all_cons, Bool.and_eq_true] at w
    have : k = i := by simp only [Stmt.width] at hk; omega
    subst this
    rw [show σ k = _ from a, show τ k = _ from b, atom_agree h w.1]
    simp only [List.getD]
    cases g : alts[(x.eval τ).toNat]? with
    | none => rfl
    | some y => exact atom_agree h (List.all_eq_true.1 w.2 y (List.mem_of_getElem? g))
  | app f args n =>
    simp only [Stmt.width] at hk
    have e : args.map (·.eval σ) = args.map (·.eval τ) :=
      List.map_congr_left fun y hy => atom_agree h (List.all_eq_true.1 w y hy)
    have := (a (k - i) (by omega)).trans (e ▸ (b (k - i) (by omega)).symm)
    rwa [show i + (k - i) = k by omega] at this
  | assert x => simp only [Stmt.width] at hk; omega

/-- A well-formed body determines its nodes. -/
theorem sat_agree : ∀ (l : List Stmt) (i : Nat), wfBody i l = true → Sat F σ i l → Sat F τ i l →
    (∀ k, k < i → σ k = τ k) → ∀ k, k < i + width l → σ k = τ k
  | [], _, _, _, _, h => h
  | s :: r, i, w, a, b, h => by
    simp only [wfBody, Bool.and_eq_true] at w
    have := sat_agree r (i + s.width) w.2 a.2 b.2 (stmt_agree h w.1 a.1 b.1)
    rwa [Nat.add_assoc] at this

def Mark.Is (σ : Nat → W) (w : W) : Mark → Prop
  | .cat l => w = catEval σ l
  | .seven l => w = catEval σ l * 7
  | .spread => True
  | .plus l => ∃ v : W, (∀ i, bit σ l i = v.getLsbD i) ∧ w = v + catEval σ (eight l)

def Marks (σ : Nat → W) (m : Trie Mark) : Prop := ∀ k x, m.get k = some x → x.Is σ (σ k)

theorem Marks.atom {m a x} (h : Marks σ m) (e : mark m a = some x) : x.Is σ (a.eval σ) := by
  cases a with
  | c v => cases e
  | n k => exact h k x e

theorem slicesOf_bit {m} (h : Marks σ m) (a : Atom) (i : Nat) : bit σ (slicesOf m a) i = (a.eval σ).getLsbD i := by
  unfold slicesOf
  split
  · rename_i l e
    have t : a.eval σ = catEval σ l := h.atom e
    rw [t, bit_fit, catEval_bit]
  · by_cases q : i < 64
    · simp [whole, bit, q]
    · simp [whole, bit, q, BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_lt q)]

theorem spread_word (w : W) : w + catEval σ [⟨.c 0, 0, 29⟩, ⟨.c w, 29, 35⟩] * 7 =
    catEval σ [⟨.c w, 0, 29⟩, ⟨.c 0, 0, 3⟩, ⟨.c w, 29, 32⟩] := by
  apply BitVec.eq_of_toNat_eq
  have lt := w.isLt
  have s : (7 : W).toNat = 7 := rfl
  have z : (0 : W).toNat = 0 := rfl
  simp only [catEval, catNat, Atom.eval, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow, s, z]
  generalize w.toNat = v at *
  omega

theorem spread_val {l : List Slice} {w : W} (h : ∀ i, bit σ l i = w.getLsbD i) :
    w + catEval σ (upper l) * 7 = catEval σ (fit l 29 ++ zeros 3 :: fit (Sym.skip l 29) 32) := by
  have u : catEval σ (upper l) = catEval σ [⟨.c 0, 0, 29⟩, ⟨.c w, 29, 35⟩] := catEval_congr fun i hi => by
    rw [upper, bit_norm, bit_zeros, bit_skip, h]
    by_cases q : i < 29
    · simp [bit, q, Atom.eval, show ¬ 29 ≤ i by omega]
    · simp [bit, q, Atom.eval, show 29 ≤ i by omega, show i - 29 < 35 by omega]
  rw [u, spread_word]
  refine catEval_congr fun i hi => ?_
  rw [bit_append, total_fit, bit_fit, bit_zeros, bit_fit, bit_skip, h, h]
  by_cases q : i < 29
  · simp [bit, q, Atom.eval]
  · by_cases r : i - 29 < 3
    · simp [bit, q, r, Atom.eval, show ¬ 3 ≤ i - 29 by omega]
    · simp [bit, q, r, Atom.eval, show 3 ≤ i - 29 by omega, show i - 29 - 3 < 32 by omega]

theorem eight_val {l : List Slice} {w : W} (h : ∀ i, bit σ l i = w.getLsbD i) :
    w + catEval σ (eight l) - catEval σ (upper l) = w + catEval σ (upper l) * 7 := by
  have u : catEval σ (upper l) = catEval σ [⟨.c 0, 0, 29⟩, ⟨.c w, 29, 35⟩] := catEval_congr fun i hi => by
    rw [upper, bit_norm, bit_zeros, bit_skip, h]
    by_cases q : i < 29
    · simp [bit, q, Atom.eval, show ¬ 29 ≤ i by omega]
    · simp [bit, q, Atom.eval, show 29 ≤ i by omega, show i - 29 < 35 by omega]
  have e : catEval σ (eight l) = catEval σ [⟨.c 0, 0, 32⟩, ⟨.c w, 29, 32⟩] := catEval_congr fun i hi => by
    rw [eight, bit_norm, bit_zeros, bit_fit, bit_skip, h]
    by_cases q : i < 32
    · simp [bit, q, Atom.eval, show ¬ 32 ≤ i by omega]
    · simp [bit, q, Atom.eval, show 32 ≤ i by omega, show i - 32 < 32 by omega]
  have k : catEval σ [⟨.c 0, 0, 32⟩, ⟨.c w, 29, 32⟩] = catEval σ [⟨.c 0, 0, 29⟩, ⟨.c w, 29, 35⟩] * 8 := by
    apply BitVec.eq_of_toNat_eq
    have lt := w.isLt
    simp only [catEval, catNat, Atom.eval, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
      show (8 : W).toNat = 8 from rfl, show (0 : W).toNat = 0 from rfl]
    generalize w.toNat = v at *
    omega
  rw [e, k, ← u]
  generalize catEval σ (upper l) = t
  bv_omega

theorem double_val (x : Atom) : x.eval σ + x.eval σ = catEval σ [⟨.c 0, 0, 1⟩, ⟨x, 0, 63⟩] := by
  apply BitVec.eq_of_toNat_eq
  have z : (Atom.c 0).eval σ = 0 := rfl
  simp only [catEval, catNat, z, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    show (0 : W).toNat = 0 from rfl]
  generalize (x.eval σ).toNat = v
  omega

theorem spreadStmt_sound {m s i} (h : Marks σ m) (a : s.Sat F σ i) :
    (spreadStmt m s).1.Sat F σ i ∧ (spreadStmt m s).1.width = s.width ∧
      ∀ k, (spreadStmt m s).2 = some k → k.Is σ (σ i) := by
  unfold spreadStmt
  split
  · exact ⟨a, Eq.refl _, fun k e => by cases e; exact a⟩
  · rename_i y v z
    split
    · rename_i l e1
      refine ⟨a, Eq.refl _, fun k e => ?_⟩
      dsimp only at e
      split at e <;> cases e
      subst v
      have t : y.eval σ = catEval σ l := h.atom e1
      have a : σ i = y.eval σ * 7 := a
      rw [Mark.Is, a, t]
    · exact ⟨a, Eq.refl _, nofun⟩
  · rename_i x y z
    have a' : σ i = x.eval σ + y.eval σ := a
    split
    · rename_i e
      have t : y.eval σ = _ := h.atom e
      exact ⟨a'.trans (t ▸ spread_val (slicesOf_bit h x)), Eq.refl _, fun k e => by cases e; trivial⟩
    split
    · rename_i e
      have t : x.eval σ = _ := h.atom e
      exact ⟨(a'.trans (BitVec.add_comm ..)).trans (t ▸ spread_val (slicesOf_bit h y)), Eq.refl _, fun k e => by cases e; trivial⟩
    split
    · rename_i e
      obtain ⟨rfl, _⟩ := e
      exact ⟨a'.trans (double_val x), Eq.refl _, nofun⟩
    split
    · rename_i e
      have t : y.eval σ = _ := h.atom e
      exact ⟨a, Eq.refl _, fun k e => by cases e; exact ⟨_, slicesOf_bit h x, t ▸ a'⟩⟩
    split
    · rename_i e
      have t : x.eval σ = _ := h.atom e
      exact ⟨a, Eq.refl _, fun k e => by cases e; exact ⟨_, slicesOf_bit h y, t ▸ a'.trans (BitVec.add_comm ..)⟩⟩
    · exact ⟨a, Eq.refl _, nofun⟩
  · rename_i x y z
    have a' : σ i = x.eval σ - y.eval σ := a
    split
    · rename_i l e1
      split
      · rename_i e2
        obtain ⟨v, hv, t⟩ := h.atom e1
        have u : y.eval σ = _ := h.atom e2
        exact ⟨a'.trans (by rw [t, u, eight_val hv, spread_val hv]), Eq.refl _, fun k e => by cases e; trivial⟩
      · exact ⟨a, Eq.refl _, nofun⟩
    · exact ⟨a, Eq.refl _, nofun⟩
  · exact ⟨a, Eq.refl _, nofun⟩

theorem spreadBody_sound : ∀ (l : List Stmt) (m : Trie Mark) (i : Nat) (acc : List Stmt), Marks σ m → Sat F σ i l →
    ∃ n, spreadBody l m i acc = acc.reverse ++ n ∧ Sat F σ i n ∧ width n = width l
  | [], _, _, _, _, _ => ⟨[], by simp [spreadBody], trivial, Eq.refl _⟩
  | s :: r, m, i, acc, h, a => by
    obtain ⟨h1, h2, h3⟩ := spreadStmt_sound h a.1
    have hm : Marks σ (match (spreadStmt m s).2 with | some k => m.set i k | none => m) := by
      split
      · rename_i k e
        intro j x g
        rw [Trie.get_set] at g
        split at g
        · cases g; subst j; exact h3 _ e
        · exact h j x g
      · exact h
    obtain ⟨n, e, t, w⟩ := spreadBody_sound r _ (i + s.width) ((spreadStmt m s).1 :: acc) hm a.2
    refine ⟨(spreadStmt m s).1 :: n, e.trans (by simp), ⟨h1, h2 ▸ t⟩, ?_⟩
    simp only [width, h2, w]

theorem spread_sound {F f g} (e : spread f = some g) (x : List W) : g.eval F x = f.eval F x := by
  unfold spread at e
  dsimp only at e
  cases c : wfBody f.nIn f.body && wfBody f.nIn (spreadBody f.body .nil f.nIn []) &&
    f.outs.all (·.lt (f.nIn + width f.body)) <;> rw [c] at e
  · cases e
  simp only [Bool.and_eq_true] at c
  obtain ⟨n, e1, s, w⟩ := spreadBody_sound (F := F) (σ := f.nodes F.fn x) f.body .nil f.nIn []
    (fun _ _ h => by simp at h) (f.nodes_sat F x c.1.1)
  simp only [List.reverse_nil, List.nil_append] at e1
  rw [e1] at e c
  have hg : g = ⟨f.nIn, n, f.outs⟩ := by cases e; rfl
  subst hg
  have ag := sat_agree n f.nIn c.1.2 s (Fn.nodes_sat F ⟨f.nIn, n, f.outs⟩ x c.1.2) fun k hk => by
    rw [f.nodes_in F x k hk, Fn.nodes_in F ⟨f.nIn, n, f.outs⟩ x k hk]
  rw [w] at ag
  exact List.map_congr_left fun a ha => (atom_agree ag (List.all_eq_true.1 c.2 a ha)).symm

open NistP.Word

theorem clean_sound {F on t d f g} (ht : Inlines F t) (e : clean on t d f = some g) (x : List W) :
    g.eval F x = f.eval F x := by
  simp only [clean, Option.bind_eq_some_iff] at e
  obtain ⟨b, ⟨a, ⟨c, ⟨d, h1, h2⟩, h3⟩, h4⟩, h5⟩ := e
  rw [flatten_sound (Inlines.nil F) h5, narrow_sound h4, flatten_sound (Inlines.nil F) h3, spread_sound h2,
    flatten_sound ht h1]

theorem nodes_map : ∀ (k j : Nat), (nodes j k).map (·.eval σ) = (List.range k).map fun t => σ (j + t)
  | 0, _ => Eq.refl _
  | k + 1, j => by
    simp only [nodes, List.map_cons, nodes_map k, List.range_succ_eq_map, List.map_map, eval_n, Nat.add_zero]
    congr 1
    exact List.map_congr_left fun t _ => by simp only [Function.comp]; congr 1; omega

theorem nodes_lt {m} : ∀ (k j : Nat), j + k ≤ m → (nodes j k).all (·.lt m) = true
  | 0, _, _ => Eq.refl _
  | k + 1, j, h => by
    rw [nodes, List.all_cons, nodes_lt k (j + 1) (by omega)]
    simp only [Atom.lt, Bool.and_true, decide_eq_true_eq]; omega

theorem justCall_eval (F : Calls) (f n k : Nat) (x : List W) : (justCall f n k).eval F x =
    (List.range k).map ((F.fn f ((List.range n).map (x.getD · 0))).getD · 0) := by
  have s := (Fn.nodes_sat F (justCall f n k) x (by
    simp only [justCall, wfBody, Stmt.atoms, nodes_lt (m := n) n 0 (by omega), Bool.and_self])).1
  have a : (nodes 0 n).map (·.eval ((justCall f n k).nodes F.fn x)) = (List.range n).map (x.getD · 0) := by
    rw [nodes_map]
    exact List.map_congr_left fun t m => by
      rw [Nat.zero_add]; exact Fn.nodes_in F _ x t (List.mem_range.1 m)
  show (nodes n k).map _ = _
  rw [nodes_map, ← a]
  exact List.map_congr_left fun t m => s t (List.mem_range.1 m)

theorem roundTrip_sound {F f g si so} (hg : ∀ x, F.fn g x = (onHalves f si so).eval F x)
    (hf : ∀ x, (F.fn f x).length = so.length ∧ F.fn f ((List.range si.length).map (x.getD · 0)) = F.fn f x)
    (e : roundTrip f g si so = true) (x : List W) : F.fn f x = (onWords g si so).eval F x := by
  unfold roundTrip at e
  split at e
  case h_2 => cases e
  rename_i h c
  have I : Inlines F (Trie.nil.set g (onHalves f si so)) := fun i u q => by
    rw [Trie.get_set] at q
    split at q
    · cases q; subst i; exact hg
    · simp at q
  rw [← clean_sound I c, sameFn_sound (Inlines.nil F) e, justCall_eval, (hf x).2, ← (hf x).1]
  apply List.ext_getElem (by simp)
  intro i h1 _
  simp [List.getD, h1]

/-- The same for a function that is given by its body. -/
theorem roundTrip_fn {F f g si so} {fn : Fn} (hg : ∀ x, F.fn g x = (onHalves f si so).eval F x)
    (hf : ∀ x, F.fn f x = fn.eval F x) (hi : fn.nIn = si.length) (ho : fn.outs.length = so.length)
    (e : roundTrip f g si so = true) (x : List W) : F.fn f x = (onWords g si so).eval F x := by
  refine roundTrip_sound hg (fun x => ⟨by rw [hf, Fn.eval, List.length_map, ho], ?_⟩) e x
  have : (List.range fn.nIn).map (((List.range fn.nIn).map (x.getD · 0)).getD · 0) = (List.range fn.nIn).map (x.getD · 0) :=
    List.map_congr_left fun t m => by simp [List.getD, List.mem_range.1 m]
  rw [hf, hf, ← hi]
  simp only [Fn.eval, Fn.nodes, this]

end NistP.Halves

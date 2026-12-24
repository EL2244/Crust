import NistP.Word.Norm
import NistP.Word.Table
import NistP.Word.Embed
import Isa.Sym.ValueSound
/-! # Soundness of the normaliser -/
namespace NistP.Word
open Isa Isa.Sym

def cxOf (σ : Nat → W) : Ctx := ⟨⟨fun _ => none, fun _ => 0⟩, fun _ => 0, σ, fun _ => 0⟩

/-- The environment describes the valuation `τ` of the source function. -/
def SEnv.Rel (σ : Nat → W) (e : SEnv) (τ : Nat → W) : Prop := ∀ i v, e.get i = some v → v.Is (cxOf σ) (τ i)

def Vals (σ : Nat → W) (l : List SV) (xs : List W) : Prop := ∀ (i : Nat) (v : SV), l[i]? = some v → v.Is (cxOf σ) (xs.getD i 0)

theorem SEnv.Rel.atom {σ τ} {e : SEnv} (h : e.Rel σ τ) (a : Atom) : (e.atom a).Is (cxOf σ) (a.eval τ) := by
  cases a with
  | c v => rfl
  | n i =>
    simp only [SEnv.atom, Atom.eval]
    cases hi : e.get i with
    | none => trivial
    | some v => exact h i v hi

theorem SEnv.Rel.set {σ τ} {e : SEnv} (h : e.Rel σ τ) {i v} (hv : v.Is (cxOf σ) (τ i)) : SEnv.Rel σ (e.set i v) τ := by
  intro j w hj
  rw [Trie.get_set] at hj
  split at hj
  · cases hj; subst j; exact hv
  · exact h j w hj

theorem SEnv.Rel.setAll {σ τ} : ∀ (l : List SV) (k i : Nat) (e : SEnv), e.Rel σ τ →
    (∀ j v, j < k → l[j]? = some v → v.Is (cxOf σ) (τ (i + j))) → (e.setAll i k l).Rel σ τ
  | _, 0, _, _, h, _ => by simpa [SEnv.setAll] using h
  | [], _ + 1, _, _, h, _ => h
  | v :: r, k + 1, i, e, h, hl => by
    refine SEnv.Rel.setAll r k (i + 1) _ (h.set (hl 0 v (by omega) rfl)) fun j w hj hw => ?_
    have := hl (j + 1) w (by omega) (by simpa using hw)
    rwa [show i + (j + 1) = i + 1 + j by omega] at this

theorem Vals.map {σ τ} {e : SEnv} (h : e.Rel σ τ) (l : List Atom) : Vals σ (l.map e.atom) (l.map (·.eval τ)) := by
  intro i v hv
  simp only [List.getElem?_map, Option.map_eq_some_iff] at hv
  obtain ⟨a, ha, rfl⟩ := hv
  have : (l.map (·.eval τ)).getD i 0 = a.eval τ := by simp [List.getD, ha]
  rw [this]
  exact h.atom a

theorem symCat_sound {e : SEnv} : ∀ (l : List Slice) (b : Bld) {t b'}, symCat e l b = some (t, b') →
    b.le b' ∧ ∀ F σ τ, b'.Holds F σ → e.Rel σ τ → ∀ i, bit σ t i = bit τ l i
  | [], b, t, b', h => by cases h; exact ⟨b.le_refl, fun _ _ _ _ _ _ => rfl⟩
  | s :: r, b, t, b', h => by
    simp only [symCat] at h
    split at h
    · cases h
    rename_i l b1 h1
    split at h
    · cases h
    rename_i t1 b2 h2
    cases h
    obtain ⟨l1, s1⟩ := slices_sound h1
    obtain ⟨l2, s2⟩ := symCat_sound r b1 h2
    refine ⟨Bld.le_trans l1 l2, fun F σ τ hb he i => ?_⟩
    have e1 := s1 F (cxOf σ) _ (hb.mono l2) (he.atom s.src)
    rw [bit_append, total_fit, bit_fit, bit_skip, bit_fit, s2 F σ τ hb he, bit, ← e1]
    split
    · rename_i hi
      rw [catEval_bit]; simp [hi, cxOf]
    · rfl

theorem bit_between (σ : Nat → W) : ∀ (l : List Slice) (i : Nat),
    (bit (fun _ => 0) l i = true → bit σ l i = true) ∧ (bit σ l i = true → i < 64 → bit (fun _ => -1) l i = true)
  | [], _ => by simp [bit]
  | s :: r, i => by
    simp only [bit]
    split
    · cases s.src with
      | c v => exact ⟨id, fun h _ => h⟩
      | n j =>
        simp only [Atom.eval]
        refine ⟨by simp, fun h _ => ?_⟩
        have := BitVec.lt_of_getLsbD h
        show (BitVec.allOnes 64).getLsbD _ = true
        rw [BitVec.getLsbD_allOnes]
        exact decide_eq_true this
    · exact ⟨(bit_between σ r _).1, fun h hi => (bit_between σ r _).2 h (by omega)⟩

/-- Every bit of `a` is a bit of `b`. -/
def Sub (a b : W) : Prop := ∀ i, a.getLsbD i = true → b.getLsbD i = true

theorem between (σ : Nat → W) (l : List Slice) : Sub (minV l) (catEval σ l) ∧ Sub (catEval σ l) (maxV l) := by
  constructor <;> intro i <;> simp only [minV, maxV, catEval_bit, Bool.and_eq_true, decide_eq_true_eq]
  · exact fun h => ⟨h.1, (bit_between σ l i).1 h.2⟩
  · exact fun h => ⟨h.1, (bit_between σ l i).2 h.2 h.1⟩

theorem Sub.not {a b : W} (h : Sub a b) : Sub (~~~b) (~~~a) := by
  intro i
  have := h i
  simp only [BitVec.getLsbD_not, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  cases ha : a.getLsbD i <;> simp_all

theorem carry_mono {a a' b b' : W} (ha : Sub a a') (hb : Sub b b') (c : Bool) :
    ∀ i, BitVec.carry i a b c = true → BitVec.carry i a' b' c = true
  | 0 => by simp
  | i + 1 => by
    have h1 := ha i
    have h2 := hb i
    have h3 := carry_mono ha hb c i
    simp only [BitVec.carry_succ]
    revert h1 h2 h3
    cases a.getLsbD i <;> cases b.getLsbD i <;> cases BitVec.carry i a b c <;>
      cases a'.getLsbD i <;> cases b'.getLsbD i <;> cases BitVec.carry i a' b' c <;> simp

theorem known_adc {a0 a a1 b0 b b1 : W} (h1 : Sub a0 a) (h2 : Sub a a1) (h3 : Sub b0 b) (h4 : Sub b b1) (c : Bool)
    (i : Nat) (hi : i < 64) (ea : a0.getLsbD i = a1.getLsbD i) (eb : b0.getLsbD i = b1.getLsbD i)
    (es : (a0 + b0 + (BitVec.ofBool c).setWidth 64).getLsbD i = (a1 + b1 + (BitVec.ofBool c).setWidth 64).getLsbD i) :
    (a + b + (BitVec.ofBool c).setWidth 64).getLsbD i = (a0 + b0 + (BitVec.ofBool c).setWidth 64).getLsbD i := by
  have c1 := carry_mono h1 h3 c i
  have c2 := carry_mono h2 h4 c i
  have k1 := h1 i; have k2 := h2 i; have k3 := h3 i; have k4 := h4 i
  simp only [BitVec.getLsbD_add_add_bool hi] at es ⊢
  revert c1 c2 es ea eb k1 k2 k3 k4
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases BitVec.carry i a b c <;>
    cases a0.getLsbD i <;> cases b0.getLsbD i <;> cases BitVec.carry i a0 b0 c <;>
    cases a1.getLsbD i <;> cases b1.getLsbD i <;> cases BitVec.carry i a1 b1 c <;> simp

theorem sub_as_adc (a b : W) : a - b = a + ~~~b + (BitVec.ofBool true).setWidth 64 := by
  rw [BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add, BitVec.add_assoc]; rfl

theorem add_as_adc (a b : W) : a + b = a + b + (BitVec.ofBool false).setWidth 64 := by simp

theorem knownBits_sound (σ : Nat → W) (o : Op) (x y : List Slice) (z : W) (i : Nat) (hi : i < 64)
    (h : (knownBits o x y).1.getLsbD i = true) :
    (o.eval (catEval σ x) (catEval σ y) z).getLsbD i = (knownBits o x y).2.getLsbD i := by
  obtain ⟨x0, x1⟩ := between σ x
  obtain ⟨y0, y1⟩ := between σ y
  unfold knownBits at h ⊢
  cases o <;> try (simp at h; done)
  all_goals
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_xor, hi, decide_true, Bool.true_and,
      Bool.and_eq_true, Bool.not_eq_true', bne_eq_false_iff_eq, Op.eval] at h ⊢
  · rw [add_as_adc, add_as_adc (minV x)]
    exact known_adc x0 x1 y0 y1 false i hi h.1.1 h.1.2 (by rw [← add_as_adc, ← add_as_adc]; exact h.2)
  · rw [sub_as_adc, sub_as_adc (minV x)]
    exact known_adc x0 x1 y1.not y0.not true i hi h.1.1 (by simp [h.1.2]) (by rw [← sub_as_adc, ← sub_as_adc]; exact h.2)
  · cases e : (minV y == maxV y) <;> rw [e] at h <;> simp only [Bool.cond_true, Bool.cond_false] at h ⊢
    · simp at h
    have e : minV y = maxV y := by simpa using e
    have hy : catEval σ y = minV y := BitVec.eq_of_getLsbD_eq fun j _ => by
      have a := y0 j
      have b := y1 j
      rw [← e] at b
      revert a b
      cases (catEval σ y).getLsbD j <;> cases (minV y).getLsbD j <;> simp
    have key : ∀ j, j < 64 → (~~~(minV x ^^^ maxV x)).getLsbD j = true → (catEval σ x).getLsbD j = (minV x).getLsbD j := fun j hj => by
      have a := x0 j
      have b := x1 j
      simp only [BitVec.getLsbD_not, BitVec.getLsbD_xor, hj, decide_true, Bool.true_and]
      revert a b
      cases (catEval σ x).getLsbD j <;> cases (minV x).getLsbD j <;> cases (maxV x).getLsbD j <;> simp
    rw [hy]
    simp only [BitVec.getLsbD_sshiftRight, BitVec.msb_eq_getLsbD_last] at h ⊢
    split at h
    · rename_i c; simp only [c, ite_true]; rw [key _ c (by simpa [Nat.not_le.2 hi] using h)]
    · rename_i c; simp only [c, ite_false]; rw [key 63 (by omega) (by simpa [Nat.not_le.2 hi] using h)]

theorem pureSlices_sound {σ} {v : SV} {l w} (e : pureSlices v = some l) (h : v.Is (cxOf σ) w) : w = catEval σ l := by
  cases v <;> cases e
  · exact h.trans (catEval_whole (.c _)).symm
  · exact h.trans (catEval_whole (.n _)).symm
  · exact h

theorem mkOpA_le (kb o x y z) (b : Bld) : b.le (mkOpA kb o x y z b).2 := by
  unfold mkOpA
  cases kb && (o == .add || o == .sub || o == .sar)
  · exact mkOp_le ..
  · simp only [Bool.cond_true]
    split
    · rw [Bool.cond_eq_ite]
      split
      · exact mkOp_le ..
      · exact Bld.le_trans (mkOp_le ..) (mkOp_le ..)
    · exact mkOp_le ..

theorem mkOpA_sound {kb o x y z b F σ u v w} (h : (mkOpA kb o x y z b).2.Holds F σ)
    (hx : x.Is (cxOf σ) u) (hy : y.Is (cxOf σ) v) (hz : z.Is (cxOf σ) w) :
    (mkOpA kb o x y z b).1.Is (cxOf σ) (o.eval u v w) := by
  have nil : Aligns.Ok [] (cxOf σ).β := fun _ h => by cases h
  revert h
  unfold mkOpA
  cases kb && (o == .add || o == .sub || o == .sar)
  · exact fun h => mkOp_sound nil h hx hy hz
  · simp only [Bool.cond_true]
    split
    · rename_i l m hl hm
      rw [Bool.cond_eq_ite]
      split
      · exact fun h => mkOp_sound nil h hx hy hz
      · intro h
        have r := mkOp_sound (cx := cxOf σ) nil (h.mono (mkOp_le ..)) hx hy hz
        have t := mkOp_sound (cx := cxOf σ) (x := .c (knownBits o l m).1) (y := .c (knownBits o l m).2) nil h rfl rfl r
        have : Op.eval (.tern 202) (knownBits o l m).1 (knownBits o l m).2 (o.eval u v w) = o.eval u v w := by
          apply BitVec.eq_of_getLsbD_eq
          intro i hi
          rw [tern_bit _ _ _ _ _ hi]
          have k := knownBits_sound σ o l m w i hi
          rw [← pureSlices_sound hl hx, ← pureSlices_sound hm hy] at k
          revert k
          cases (knownBits o l m).1.getLsbD i <;> cases (knownBits o l m).2.getLsbD i <;>
            cases (o.eval u v w).getLsbD i <;> simp <;> decide
        rwa [this] at t
    · exact fun h => mkOp_sound nil h hx hy hz

theorem bitImm_bit {o : Op} {imm : Nat} (h : bitImm o = some imm) (a b c : W) (i : Nat) (hi : i < 64) :
    (o.eval a b c).getLsbD i = ternAt imm (a.getLsbD i) (b.getLsbD i) (c.getLsbD i) := by
  cases o <;> cases h
  case tern => exact tern_bit _ _ _ _ _ hi
  all_goals
    simp only [Op.eval, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_xor]
    cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> decide

theorem corner (σ : Nat → W) (l : List Slice) (i : Nat) :
    (catEval σ l).getLsbD i = (minV l).getLsbD i ∨ (catEval σ l).getLsbD i = (maxV l).getLsbD i := by
  have h1 := (between σ l).1 i
  have h2 := (between σ l).2 i
  revert h1 h2
  cases (catEval σ l).getLsbD i <;> cases (minV l).getLsbD i <;> cases (maxV l).getLsbD i <;> simp

theorem mkBit_le (o x y z) (b : Bld) : b.le (mkBit o x y z b).2 := Bld.le_trans (mkOp_le ..) (mkOp_le ..)

theorem mkBit_sound {o : Op} {imm : Nat} (ho : bitImm o = some imm) {x y z b F σ} (h : (mkBit o x y z b).2.Holds F σ) :
    (mkBit o x y z b).1.Is (cxOf σ) (o.eval (catEval σ x) (catEval σ y) (catEval σ z)) := by
  have nil : Aligns.Ok [] (cxOf σ).β := fun _ h => by cases h
  have r := mkOp_sound (cx := cxOf σ) nil (Bld.Holds.mono (mkOp_le ..) h) (ofSlices_sound _ x) (ofSlices_sound _ y)
    (ofSlices_sound _ z)
  have t := mkOp_sound (cx := cxOf σ) (x := .c (unknownBits o x y z)) (z := .c (o.eval (minV x) (minV y) (minV z)))
    nil h rfl r rfl
  have : Op.eval (.tern 202) (unknownBits o x y z) (o.eval (catEval σ x) (catEval σ y) (catEval σ z))
      (o.eval (minV x) (minV y) (minV z)) = o.eval (catEval σ x) (catEval σ y) (catEval σ z) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [tern_bit _ _ _ _ _ hi]
    cases e : (unknownBits o x y z).getLsbD i
    · have : (o.eval (catEval σ x) (catEval σ y) (catEval σ z)).getLsbD i =
          (o.eval (minV x) (minV y) (minV z)).getLsbD i := by
        simp only [unknownBits, BitVec.getLsbD_or, BitVec.getLsbD_xor, Bool.or_eq_false_iff, bne_eq_false_iff_eq,
          bitImm_bit ho _ _ _ i hi] at e ⊢
        obtain ⟨⟨⟨⟨⟨⟨e1, e2⟩, e3⟩, e4⟩, e5⟩, e6⟩, e7⟩ := e
        rcases corner σ x i with a | a <;> rcases corner σ y i with b | b <;> rcases corner σ z i with c | c <;>
          rw [a, b, c] <;>
          first | exact e1.symm | exact e2.symm | exact e3.symm | exact e4.symm | exact e5.symm | exact e6.symm | exact e7.symm
      rw [this]
      cases (o.eval (minV x) (minV y) (minV z)).getLsbD i <;> decide
    · cases (o.eval (minV x) (minV y) (minV z)).getLsbD i <;>
        cases (o.eval (catEval σ x) (catEval σ y) (catEval σ z)).getLsbD i <;> decide
  exact this ▸ t

theorem mkBytes_sound {o : Op} {imm : Nat} (ho : bitImm o = some imm) (x y z : List Slice) :
    ∀ (k p : Nat) (b : Bld) {t b'}, mkBytes o x y z k p b = some (t, b') → b.le b' ∧ ∀ F σ, b'.Holds F σ →
      ∀ i, i < 8 * k → p + i < 64 →
        bit σ t i = (o.eval (catEval σ x) (catEval σ y) (catEval σ z)).getLsbD (p + i)
  | 0, _, b, _, _, h => by cases h; exact ⟨b.le_refl, fun _ _ _ _ h => by omega⟩
  | k + 1, p, b, t, b', h => by
    simp only [mkBytes] at h
    split at h
    · cases h
    rename_i l b1 h1
    split at h
    · cases h
    rename_i t1 b2 h2
    cases h
    obtain ⟨l1, s1⟩ := slices_sound h1
    obtain ⟨l2, s2⟩ := mkBytes_sound ho x y z k (p + 8) b1 h2
    refine ⟨Bld.le_trans (mkBit_le ..) (Bld.le_trans l1 l2), fun F σ hb i hi hp => ?_⟩
    have e := s1 F (cxOf σ) _ (hb.mono l2) (mkBit_sound ho ((hb.mono l2).mono l1))
    rw [bit_append, total_fit, bit_fit]
    split
    · rename_i h8
      have e2 := congrArg (·.getLsbD i) e
      simp only [cxOf, catEval_bit, bitImm_bit ho _ _ _ i (by omega), bit_extS _ _ _ _ (show i < 64 by omega),
        show i < 64 by omega, h8, decide_true, Bool.true_and] at e2
      rw [bitImm_bit ho _ _ _ _ hp]
      simp only [h8, decide_true, Bool.true_and, e2, catEval_bit]
    · rw [s2 F σ hb _ (by omega) (by omega)]
      congr 1; omega

theorem imm_of {kb : Bool} {o : Op} {imm : Nat} (h : (bif kb then bitImm o else none) = some imm) : bitImm o = some imm := by
  cases kb
  · cases h
  · exact h

theorem mkOpK_le (kb o x y z) (b : Bld) : b.le (mkOpK kb o x y z b).2 := by
  unfold mkOpK
  split
  · rename_i imm c
    split
    · rw [Bool.cond_eq_ite]
      split
      · exact mkOp_le ..
      · split
        · exact b.le_refl
        · split
          · rename_i h; exact (mkBytes_sound (imm_of c) _ _ _ _ _ _ h).1
          · exact b.le_refl
    · exact mkOp_le ..
  · exact mkOpA_le ..

theorem mkOpK_sound {kb o x y z b F σ u v w} (h : (mkOpK kb o x y z b).2.Holds F σ)
    (hx : x.Is (cxOf σ) u) (hy : y.Is (cxOf σ) v) (hz : z.Is (cxOf σ) w) :
    (mkOpK kb o x y z b).1.Is (cxOf σ) (o.eval u v w) := by
  revert h
  unfold mkOpK
  split
  · rename_i imm c
    have ho := imm_of c
    split
    · rename_i l m n hl hm hn
      rw [Bool.cond_eq_ite]
      split
      · exact fun h => mkOp_sound (fun _ h => by cases h) h hx hy hz
      rw [pureSlices_sound hl hx, pureSlices_sound hm hy, pureSlices_sound hn hz]
      split
      · rename_i t e
        intro _
        rw [← catEval_ext (l := t) fun i hi => (ternSlices_bit e i hi).trans (bitImm_bit ho _ _ _ i hi).symm]
        exact ofSlices_sound (cxOf σ) t
      · split
        · rename_i t b1 e
          intro h
          have : catEval σ t = o.eval (catEval σ l) (catEval σ m) (catEval σ n) := catEval_ext fun i hi => by
            simpa using (mkBytes_sound ho _ _ _ _ _ _ e).2 F σ h i (by omega) (by omega)
          rw [← this]
          exact ofSlices_sound (cxOf σ) t
        · exact fun _ => trivial
    · exact fun h => mkOp_sound (fun _ h => by cases h) h hx hy hz
  · exact fun h => mkOpA_sound h hx hy hz

def CallOk (F : Calls) (call : Call) : Prop :=
  ∀ f args k b, b.le (call f args k b).2 ∧
    ∀ σ xs, (call f args k b).2.Holds F σ → args.length = xs.length → Vals σ args xs →
      ∀ j v, j < k → (call f args k b).1[j]? = some v → v.Is (cxOf σ) ((F.fn f xs).getD j 0)

theorem nodesFrom_get : ∀ (k i j : Nat) (v : SV), (nodesFrom i k)[j]? = some v → v = .n (i + j) ∧ j < k
  | 0, _, _, _, h => by simp [nodesFrom] at h
  | k + 1, i, 0, v, h => by simp [nodesFrom] at h; simp [h]
  | k + 1, i, j + 1, v, h => by
    have := nodesFrom_get k (i + 1) j v (by simpa [nodesFrom] using h)
    rw [this.1]; constructor
    · congr 1; omega
    · omega

theorem toAtoms_vals {vs b l b'} (e : toAtoms vs b = some (l, b')) {F σ xs} (h : b'.Holds F σ)
    (hl : vs.length = xs.length) (hv : Vals σ vs xs) : l.map (·.eval σ) = xs := by
  obtain ⟨_, len, s⟩ := toAtoms_sound e
  apply List.ext_getElem (by simp [len, hl])
  intro i h1 h2
  have hi : i < vs.length := by omega
  have hi2 : i < l.length := by omega
  have := s F (cxOf σ) h i (xs.getD i 0) (by simpa [List.getD, hi] using hv i vs[i] (by simp [hi]))
  simpa [List.getD, hi2, h2, cxOf] using this

theorem keepCall_ok (F : Calls) : CallOk F keepCall := by
  intro f args k b
  unfold keepCall
  split
  · exact ⟨b.le_refl, fun _ _ _ _ _ j v _ h => by simp at h⟩
  rename_i l b1 h1
  refine ⟨Bld.le_trans (toAtoms_sound h1).1 (Bld.node_le ..), fun σ xs hb hl hv j v hj h => ?_⟩
  have e := toAtoms_vals h1 (hb.mono (Bld.node_le ..)) hl hv
  have s := Bld.node_sat hb j hj
  rw [(nodesFrom_get _ _ _ _ h).1, ← e]
  exact s.symm

theorem symStmt_sound {F call kb} (hc : CallOk F call) (s : Stmt) (i : Nat) (e : SEnv) (b : Bld) :
    b.le (symStmt kb call s i e b).2 ∧ ∀ σ τ, (symStmt kb call s i e b).2.Holds F σ → e.Rel σ τ → s.Sat F τ i →
      (symStmt kb call s i e b).1.Rel σ τ := by
  cases s with
  | op o x y z =>
    refine ⟨mkOpK_le .., fun σ τ hb he hs => he.set ?_⟩
    rw [show τ i = _ from hs]
    exact mkOpK_sound hb (he.atom x) (he.atom y) (he.atom z)
  | cat l =>
    simp only [symStmt]
    split
    · exact ⟨b.le_refl, fun _ _ _ he _ => he⟩
    rename_i t b1 h1
    obtain ⟨l1, s1⟩ := symCat_sound l b h1
    refine ⟨l1, fun σ τ hb he hs => he.set ?_⟩
    have : τ i = catEval σ (fit t 64) := by
      rw [show τ i = _ from hs]
      refine (catEval_ext fun j hj => ?_).symm
      rw [bit_fit, s1 F σ τ hb he, catEval_bit]
    rw [this]
    exact ofSlices_sound (cxOf σ) _
  | sel x alts =>
    refine ⟨mkSel_le .., fun σ τ hb he hs => he.set ?_⟩
    rw [show τ i = _ from hs]
    refine mkSel_sound (cx := cxOf σ) (f := fun j => (alts.getD j (.c 0)).eval τ) hb (he.atom x) fun j => ?_
    have : (alts.map e.atom).getD j (.c 0) = e.atom (alts.getD j (.c 0)) := by
      simp only [List.getD, List.getElem?_map]
      cases alts[j]? <;> rfl
    rw [this]
    exact he.atom _
  | app f args k =>
    obtain ⟨l1, s1⟩ := hc f (args.map e.atom) k b
    refine ⟨l1, fun σ τ hb he hs => SEnv.Rel.setAll _ _ _ _ he fun j v hj hv => ?_⟩
    rw [hs j hj]
    exact s1 σ _ hb (by simp) (Vals.map he args) j v hj hv
  | assert a => exact ⟨b.le_refl, fun _ _ _ he _ => he⟩

theorem symBody_sound {F call kb} (hc : CallOk F call) : ∀ (l : List Stmt) (d : List Bool) (i : Nat) (e : SEnv) (b : Bld),
    b.le (symBody kb call l d i e b).2 ∧ ∀ σ τ, (symBody kb call l d i e b).2.Holds F σ → e.Rel σ τ → Sat F τ i l →
      (symBody kb call l d i e b).1.Rel σ τ
  | [], _, _, _, b => by simp only [symBody]; exact ⟨b.le_refl, fun _ _ _ he _ => he⟩
  | s :: r, true :: d, i, e, b => by
    simp only [symBody]
    obtain ⟨l1, s1⟩ := symBody_sound (kb := kb) hc r d (i + s.width) e b
    exact ⟨l1, fun σ τ hb he hs => s1 σ τ hb he hs.2⟩
  | s :: r, [], i, e, b | s :: r, false :: d, i, e, b => by
    simp only [symBody]
    generalize List.tail _ = d'
    obtain ⟨l0, s0⟩ := symStmt_sound (kb := kb) hc s i e b
    obtain ⟨l1, s1⟩ := symBody_sound (kb := kb) hc r d' (i + s.width) (symStmt kb call s i e b).1 (symStmt kb call s i e b).2
    exact ⟨Bld.le_trans l0 l1, fun σ τ hb he hs => s1 σ τ hb (s0 σ τ (hb.mono l1) he hs.1) hs.2⟩

theorem symFn_sound {F call kb} (hc : CallOk F call) (g : Fn) (d : List Bool) (args : List SV) (b : Bld) :
    b.le (symFn kb call g d args b).2 ∧ ∀ σ xs, (symFn kb call g d args b).2.Holds F σ → Vals σ args xs →
      Vals σ (symFn kb call g d args b).1 (g.eval F xs) := by
  unfold symFn
  cases w : wfBody g.nIn g.body
  · exact ⟨b.le_refl, fun _ _ _ _ j v h => by simp at h⟩
  obtain ⟨l1, s1⟩ := symBody_sound (kb := kb) hc g.body d g.nIn (SEnv.setAll .nil 0 g.nIn args) b
  refine ⟨l1, fun σ xs hb hv => Vals.map (s1 σ _ hb ?_ (g.nodes_sat F xs w)) g.outs⟩
  refine SEnv.Rel.setAll _ _ _ _ (fun i v h => by simp at h) fun j v hj h => ?_
  rw [Nat.zero_add, g.nodes_in F xs j hj]
  exact hv j v h

/-- The functions of the trie are what `F` calls. -/
def Inlines (F : Calls) (t : Trie Fn) : Prop := ∀ i g, t.get i = some g → ∀ x, F.fn i x = g.eval F x

theorem Inlines.nil (F : Calls) : Inlines F .nil := fun _ _ h => by simp at h

theorem callAt_ok {F t} (h : Inlines F t) : ∀ d, CallOk F (callAt t d)
  | 0 => keepCall_ok F
  | d + 1 => fun f args k b => by
    simp only [callAt]
    split
    · rename_i g hg
      obtain ⟨l1, s1⟩ := symFn_sound (kb := false) (callAt_ok h d) g [] args b
      exact ⟨l1, fun σ xs hb _ hv j v _ hj => by rw [h f g hg]; exact s1 σ xs hb hv j v hj⟩
    · exact keepCall_ok F f args k b

theorem pickTable_get {p} : ∀ (t : List (Option Fn)) (k i : Nat) (g : Fn), (pickTable p t k).get i = some g →
    k ≤ i ∧ t[i - k]? = some (some g)
  | [], _, _, _, h => by simp [pickTable] at h
  | o :: r, k, i, g, h => by
    have step : (pickTable p r (k + 1)).get i = some g → k ≤ i ∧ (o :: r)[i - k]? = some (some g) := fun h => by
      obtain ⟨a, b⟩ := pickTable_get r (k + 1) i g h
      rw [show i - k = i - (k + 1) + 1 by omega]
      exact ⟨by omega, by simpa using b⟩
    cases o with
    | none => exact step h
    | some f =>
      simp only [pickTable] at h
      cases hp : p k <;> rw [hp] at h
      · exact step h
      · rw [Bool.cond_true, Trie.get_set] at h
        split at h
        · cases h; subst i; simp
        · exact step h

theorem Implements.inlines {F t} (h : Implements F t) (p : Nat → Bool) : Inlines F (pickTable p t 0) :=
  fun i g hg x => (h i g (by simpa using (pickTable_get t 0 i g hg).2) x).1

/-- The same calls without assumptions. -/
def total (F : Calls) : Calls := ⟨F.fn, fun _ _ => True⟩

theorem finish_holds {F : Calls} {b : Bld} (h : finish b = true) (outs : List Atom) (x : List W) :
    b.Holds (total F) (Fn.nodes F.fn ⟨b.base, b.body, outs⟩ x) := by
  simp only [finish, Bool.and_eq_true] at h
  refine b.holds_of_sat (Fn.nodes_sat (total F) ⟨b.base, b.body, outs⟩ x h.1) fun s hs => ?_
  have := List.all_eq_true.1 h.2 s hs
  cases s <;> first | trivial | cases this

theorem args_vals {F : Calls} {k body outs} {args : List Arg} (c : args.all (·.lt k) = true) (x : List W) :
    Vals (Fn.nodes F.fn ⟨k, body, outs⟩ x) (args.map ofSlices) (args.map (·.val x)) := by
  intro i v hv
  simp only [List.getElem?_map, Option.map_eq_some_iff] at hv
  obtain ⟨a, ha, rfl⟩ := hv
  have : (args.map (·.val x)).getD i 0 = catEval (Fn.nodes F.fn ⟨k, body, outs⟩ x) a := by
    simp only [List.getD, List.getElem?_map, ha, Option.map_some, Option.getD_some, Arg.val, catEval]
    congr 1
    exact (catNat_congr_lt (fun i hi => Fn.nodes_in F ⟨k, body, outs⟩ x i hi)
      (List.all_eq_true.1 c a (List.mem_of_getElem? ha))).symm
  rw [this]
  exact ofSlices_sound (cxOf _) a

theorem normAt_sound {F kb t d g k args h} (ht : Inlines F t) (e : normAt kb t d g k args = some h) (x : List W) :
    h.eval F x = g.eval F (args.map (·.val x)) := by
  unfold normAt at e
  dsimp only at e
  split at e
  · cases e
  rename_i outs b h1
  cases c : finish b && args.all (·.lt k) && Nat.beq outs.length g.outs.length <;> rw [c] at e <;> cases e
  simp only [Bool.and_eq_true, beq_eq, decide_eq_true_eq] at c
  obtain ⟨l1, s1⟩ := symFn_sound (kb := kb) (callAt_ok (F := total F) ht d) g (deadOf g) (args.map ofSlices) (Bld.init k)
  obtain ⟨l2, len, _⟩ := toAtoms_sound h1
  have base : b.base = k := l2.1.trans l1.1
  have hb := finish_holds (F := F) c.1.1 outs x
  rw [base] at hb
  exact toAtoms_vals h1 hb (by simp [Fn.eval, ← len, c.2]) (s1 _ _ (hb.mono l2) (args_vals c.1.2 x))

theorem eval_idArgs (F : Calls) (g : Fn) (x : List W) : g.eval F ((idArgs g.nIn).map (·.val x)) = g.eval F x := by
  have : (List.range g.nIn).map (((idArgs g.nIn).map (·.val x)).getD · 0) = (List.range g.nIn).map (x.getD · 0) := by
    apply List.map_congr_left
    intro i hi
    have hi : i < g.nIn := by simpa using hi
    simp [idArgs, List.getD, hi, Arg.val, catEval_whole, Atom.eval]
  simp only [Fn.eval, Fn.nodes, this]

/-- STATUS: inlining, simplifying and removing dead code keep the value of a word function. -/
theorem flatten_sound {F t d g h} (ht : Inlines F t) (e : flatten t d g = some h) (x : List W) :
    h.eval F x = g.eval F x := by
  unfold flatten at e
  split at e
  · cases e
  rename_i h1 e1
  rw [normAt_sound (Inlines.nil F) e, eval_idArgs, normAt_sound ht e1, eval_idArgs]

theorem flattenBytes_sound {F g h} (e : flattenBytes g = some h) (x : List W) : h.eval F x = g.eval F x := by
  unfold flattenBytes at e
  split at e
  · cases e
  rename_i h1 e1
  rw [normAt_sound (Inlines.nil F) e, eval_idArgs, normAt_sound (Inlines.nil F) e1, eval_idArgs]

theorem sameAt_sound {F kb t d f g df dg k args} (ht : Inlines F t) (e : sameAt kb t d f g df dg k args = true)
    (x : List W) : f.eval F (args.map (·.val x)) = g.eval F (args.map (·.val x)) := by
  unfold sameAt at e
  dsimp only at e
  split at e
  · cases e
  rename_i u b1 h1
  split at e
  · cases e
  rename_i v b h2
  simp only [Bool.and_eq_true, beq_eq, decide_eq_true_eq, beq_iff_eq] at e
  obtain ⟨⟨⟨⟨fin, hn⟩, hu⟩, hv⟩, huv⟩ := e
  have hc := callAt_ok (F := total F) ht d
  obtain ⟨l1, s1⟩ := symFn_sound (kb := kb) hc f df (args.map ofSlices) (Bld.init k)
  obtain ⟨l2, s2⟩ := symFn_sound (kb := kb) hc g dg (args.map ofSlices)
    (symFn kb (callAt t d) f df (args.map ofSlices) (Bld.init k)).2
  obtain ⟨l3, len3, _⟩ := toAtoms_sound h1
  obtain ⟨l4, len4, _⟩ := toAtoms_sound h2
  have base : b.base = k := l4.1.trans (l3.1.trans (l2.1.trans l1.1))
  have hb := finish_holds (F := F) fin [] x
  rw [base] at hb
  have hx := args_vals (F := F) (body := b.body) (outs := []) hn x
  have h3 := hb.mono l4
  have a1 := toAtoms_vals h1 h3 (by simp [Fn.eval, ← len3, hu]) (s1 _ _ ((h3.mono l3).mono l2) hx)
  have a2 := toAtoms_vals h2 hb (by simp [Fn.eval, ← len4, hv]) (s2 _ _ (h3.mono l3) hx)
  exact a1.symm.trans (huv ▸ a2)

/-- STATUS: two word functions that the check `sameFn` accepts are equal on all inputs. -/
theorem sameFn_sound {F t d f g} (ht : Inlines F t) (e : sameFn t d f g = true) (x : List W) :
    f.eval F x = g.eval F x := by
  simp only [sameFn, Bool.and_eq_true, beq_eq, decide_eq_true_eq] at e
  have := sameAt_sound ht e.2 x
  rwa [eval_idArgs, e.1, eval_idArgs] at this

theorem pick_eval (F : Calls) (f : Fn) (l : List Nat) (x : List W) :
    (f.pick l).eval F x = l.map ((f.eval F x).getD · 0) := by
  simp only [Fn.pick, Fn.eval, List.map_map]
  apply List.map_congr_left
  intro j _
  simp only [Function.comp, List.getD, List.getElem?_map]
  cases f.outs[j]? <;> rfl

theorem allBelow_spec {p : Nat → Bool} : ∀ {n : Nat}, allBelow p n = true → ∀ i, i < n → p i = true
  | n + 1, h, i, hi => by
    simp only [allBelow, Bool.and_eq_true] at h
    by_cases e : i = n
    · exact e ▸ h.1
    · exact allBelow_spec h.2 i (by omega)

theorem catNat_lt (σ : Nat → W) : ∀ bits : List Bits, catNat σ (bits.map (·.slice)) < 2 ^ bitsLen bits
  | [] => by simp [catNat, bitsLen]
  | s :: r => by
    have := catNat_lt σ r
    have h : ((σ s.i).toNat >>> s.lo) % 2 ^ s.len < 2 ^ s.len := Nat.mod_lt _ (Nat.two_pow_pos _)
    simp only [List.map_cons, catNat, bitsLen, Bits.slice, Atom.eval, Nat.pow_add] at this ⊢
    calc _ < 2 ^ s.len + 2 ^ s.len * _ := Nat.add_lt_add_right h _
      _ = 2 ^ s.len * (_ + 1) := by rw [Nat.mul_succ, Nat.add_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ this

theorem fixBits_val (x : List W) : ∀ (bits : List Bits) (a : List Arg), bits.all (fun s => Nat.ble s.len 64) = true →
    (∀ i l, a[i]? = some l → Arg.val x l = x.getD i 0) →
    (fixBits bits (catNat (x.getD · 0) (bits.map (·.slice))) a).map (·.val x) = a.map (·.val x)
  | [], _, _, _ => rfl
  | s :: r, a, hb, ha => by
    simp only [List.all_cons, Bool.and_eq_true, ble_eq, decide_eq_true_eq] at hb
    generalize hv : catNat (x.getD · 0) ((s :: r).map (·.slice)) = v
    have hdiv : v / 2 ^ s.len = catNat (x.getD · 0) (r.map (·.slice)) := by
      rw [← hv]
      simp only [List.map_cons, catNat, Bits.slice]
      rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos _)), Nat.zero_add]
    have key : ∀ l, a[s.i]? = some l → Arg.val x
        (fit l s.lo ++ ⟨.c (BitVec.ofNat 64 v), 0, s.len⟩ :: Sym.skip (fit l 64) (s.lo + s.len)) = Arg.val x l := by
      intro l hl
      refine catEval_congr fun j hj => ?_
      have e : (x.getD s.i 0).getLsbD j = bit (x.getD · 0) l j := by
        rw [← ha _ _ hl, Arg.val, catEval_bit]; simp [hj]
      rw [bit_append, total_fit, bit_fit]
      split
      · simp [*]
      · simp only [bit, Atom.eval, bit_skip, bit_fit]
        split
        · rename_i h1 h2
          rw [← e, Nat.zero_add, BitVec.getLsbD_ofNat, ← hv, catNat_testBit]
          simp only [List.map_cons, bit, Bits.slice, h2, ite_true, Atom.eval]
          rw [show s.lo + (j - s.lo) = j by omega]
          simp; omega
        · rw [show s.lo + s.len + (j - s.lo - s.len) = j by omega]; simp [hj]
    have same : (a.modify s.i fun l => fit l s.lo ++ ⟨.c (BitVec.ofNat 64 v), 0, s.len⟩ ::
        Sym.skip (fit l 64) (s.lo + s.len)).map (·.val x) = a.map (·.val x) := by
      apply List.ext_getElem?
      intro i
      simp only [List.getElem?_map, List.getElem?_modify]
      cases hi : a[i]? with
      | none => rfl
      | some l =>
        by_cases e : s.i = i
        · subst e; simp [key l hi]
        · simp [e]
    rw [fixBits, hdiv, fixBits_val x r _ (by simpa [ble_eq] using hb.2), same]
    intro i l hl
    have := congrArg (·[i]?) same
    simp only [List.getElem?_map, hl, Option.map_some] at this
    cases hi : a[i]? with
    | none => simp [hi] at this
    | some l' => rw [hi] at this; exact (Option.some.inj this).trans (ha i l' hi)

theorem sameCases_sound {F f g bits outs} (e : sameCases f g bits outs = true) (x : List W) :
    ∀ j ∈ outs, (f.eval F x).getD j 0 = (g.eval F x).getD j 0 := by
  unfold sameCases at e
  split at e
  case h_2 => cases e
  rename_i f' g' hf hg
  simp only [Bool.and_eq_true, beq_eq, decide_eq_true_eq] at e
  have h := sameAt_sound (Inlines.nil F) (allBelow_spec e.2 _ (catNat_lt (x.getD · 0) bits)) x
  rw [fixBits_val x bits _ e.1.2, eval_idArgs, e.1.1, eval_idArgs, flatten_sound (Inlines.nil F) hf,
    flatten_sound (Inlines.nil F) hg, pick_eval, pick_eval] at h
  · exact List.map_inj_left.1 h
  · intro i l hl
    simp only [idArgs, List.getElem?_map, Option.map_eq_some_iff] at hl
    obtain ⟨j, hj, rfl⟩ := hl
    have : j = i := by
      obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 hj
      simpa using h2.symm
    subst this
    exact catEval_whole (.n j)

/-- STATUS: two word functions that agree in every case of the listed input bits (check `sameByCases`) are equal. -/
theorem sameByCases_sound {F f g groups} (e : sameByCases f g groups = true) (x : List W) :
    f.eval F x = g.eval F x := by
  simp only [sameByCases, Bool.and_eq_true, beq_eq, decide_eq_true_eq] at e
  apply List.ext_getElem (by simp [Fn.eval, e.1.1])
  intro j h1 h2
  obtain ⟨p, hp, hj⟩ := List.any_eq_true.1 (allBelow_spec e.1.2 j (by simpa [Fn.eval] using h1))
  have e2 := e.2
  split at e2
  case h_2 => cases e2
  rename_i f' g' hf hg
  have := sameCases_sound (F := F) (List.all_eq_true.1 e2 p hp) x j (by simpa using hj)
  rw [flattenBytes_sound hf, flattenBytes_sound hg] at this
  simpa [List.getD, h1, h2] using this

end NistP.Word

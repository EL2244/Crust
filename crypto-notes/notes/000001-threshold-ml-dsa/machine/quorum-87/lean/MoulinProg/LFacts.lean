import MoulinProg.LFactsA
/-! Facts on the representations. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Lean.Grind Classical
variable {p : Nat} [FermatPrime p]
attribute [local instance] Semiring.natCast Ring.intCast

theorem sc_ne (hp : Md p) : sc p ≠ 0 := by
  unfold sc; split
  · exact fun h => Field.zero_ne_one h.symm
  · rw [Zp.ne_zero_iff, Zp.val_pow, show Zp.val (2 : Zp p) = 2 % p from rfl]; rcases hp with rfl | rfl
    · decide +kernel
    · contradiction
theorem sc_P : sc Fields.P = (2 : FP) ^ 44 := if_neg (by decide)
theorem val_lt (v : Zp p) : v.val < p := Zp.val_lt v
theorem val_nat {x : Nat} (h : x < p) : (nat x : Zp p).val = x := Nat.mod_eq_of_lt h
theorem nat_val (v : Zp p) : nat v.val = v := Sig.ZP.ofNat_val v
theorem val_inj {u v : Zp p} (h : u.val = v.val) : u = v := Zp.ext h
theorem nat_add (a b : Nat) : (nat (a + b) : Zp p) = nat a + nat b := Zp.ext (by rw [Zp.val_add]; exact Nat.add_mod ..)
theorem nat_mul (a b : Nat) : (nat (a * b) : Zp p) = nat a * nat b := Zp.ext (by rw [Zp.val_mul]; exact Nat.mul_mod ..)
theorem nat_cast (a : Nat) : (nat a : Zp p) = (a : Zp p) := rfl
theorem nat_mod {a b : Nat} (h : a % p = b % p) : (nat a : Zp p) = nat b := Zp.ext h
theorem val_int (z : Int) : (z : Zp p).val = (z % p).toNat := by have := Sig.ZP.val_intCast (p := p) z; rw [← this]; rfl
theorem isP_iff {a n f} : IsP a n f ↔ IsV a n f := Iff.rfl
theorem w8_iff {a o n f} : W8 a o n f ↔ Wd 8 a o n f := Iff.rfl
theorem w4_iff {a o n f} : W4 a o n f ↔ Wd 4 a o n f := Iff.rfl
section
variable {a b : Vec} {n m o s : Nat} {f g : Nat → Zp p}
theorem IsV.size (h : IsV a n f) : a.size = n := h.1
theorem IsV.bnd (h : IsV a n f) : Bnd a p := Is.bnd h (Nat.lt_of_le_of_lt (Nat.zero_le _) (val_lt (0 : Zp p))) fun _ _ => val_lt _
theorem IsV.get (h : IsV a n f) {i} (hi : i < n) : rd a i = (f i).val := h.2 i hi
theorem IsV.congr (h : IsV a n f) (e : ∀ i, i < n → f i = g i) : IsV a n g := Is.congr h fun i hi => by rw [e i hi]
theorem IsV.slice (h : IsV a n f) (hm : o + m ≤ n) : IsV (Lang.slice a o m) m fun i => f (o + i) := Is.slice h hm
theorem IsV.of_bnd (hn : a.size = n) (h : Bnd a p) : IsV a n fun i => (nat (rd a i) : Zp p) := ⟨hn, fun i _ => (val_nat (h i)).symm⟩
theorem IsV.zeros : IsV (Lang.zeros n) n fun _ => (0 : Zp p) := ⟨size_zeros, fun _ _ => rd_zeros.trans Zp.val_zero.symm⟩
theorem IsV.lazy {f : Nat → FP} (h : IsV a n f) : IsL a n f := ⟨h.1, h.bnd.mono (by decide), fun i hi => by rw [h.get hi, nat_val]⟩
theorem Wd.congr (h : Wd s a o n f) (e : ∀ i, i < n → f i = g i) : Wd s a o n g := ⟨h.1, fun i hi => by rw [h.2 i hi, e i hi]⟩
theorem Wd.sub (h : Wd s a o n f) {k} (hm : k + m ≤ n) : Wd s a (o + s * k) m fun i => f (k + i) := by
  have a1 := Nat.mul_le_mul_left s hm
  have := h.1
  rw [Nat.mul_add] at a1
  exact ⟨by omega, fun i hi => by rw [Nat.add_assoc, ← Nat.mul_add]; exact h.2 _ (by omega)⟩
theorem Wd.slice (h : Wd s a o n f) {u l} (hu : u ≤ o) (hl : o + s * n ≤ u + l) (ha : u + l ≤ a.size) : Wd s (Lang.slice a u l) (o - u) n f := ⟨by rw [size_slice ha]; omega, fun i hi => by
  have a1 := Nat.mul_le_mul_left s (show i + 1 ≤ n from hi)
  rw [Nat.mul_add] at a1
  rw [le_slice (by omega), ← h.2 i hi]; congr 1; omega⟩
theorem Wd.splice (h : Wd s b o n f) {u} (ha : u + b.size ≤ a.size) : Wd s (Lang.splice a u b) (u + o) n f := ⟨by have := h.1; rw [size_splice]; omega, fun i hi => by
  have a1 := Nat.mul_le_mul_left s (show i + 1 ≤ n from hi)
  have := h.1
  rw [Nat.mul_add] at a1
  rw [← h.2 i hi]
  exact le_same fun k hk => by rw [getD_toList, getD_toList, rd_splice_in (by omega) (by omega) (by omega)]; congr 1; omega⟩
theorem Wd.keep (h : Wd s a o n f) (hs : b.size = a.size) (e : ∀ k, o ≤ k → k < o + s * n → rd b k = rd a k) : Wd s b o n f := ⟨by have := h.1; omega, fun i hi => by
  have a1 := Nat.mul_le_mul_left s (show i + 1 ≤ n from hi)
  rw [Nat.mul_add] at a1
  rw [← h.2 i hi]
  exact le_same fun k hk => by rw [getD_toList, getD_toList, e _ (by omega) (by omega)]⟩
theorem Wd.join (h : Wd s a o n f) (h' : Wd s a (o + s * n) m fun i => f (n + i)) : Wd s a o (n + m) f := ⟨by have := h'.1; rw [Nat.mul_add]; omega, fun i hi => by
  by_cases c : i < n
  · exact h.2 i c
  · have := h'.2 (i - n) (by omega)
    dsimp only at this
    rwa [Nat.add_assoc, ← Nat.mul_add, show n + (i - n) = i by omega] at this⟩
theorem Wd.zeros (h : ∀ k, o ≤ k → k < o + s * n → rd a k = 0) (hs : o + s * n ≤ a.size) : Wd s a o n fun _ => (0 : Zp p) := ⟨hs, fun i hi => by
  have a1 := Nat.mul_le_mul_left s (show i + 1 ≤ n from hi)
  rw [Nat.mul_add] at a1
  rw [Zp.val_zero, le_same (c := []) (p := 0) fun k hk => by rw [getD_toList, h _ (by omega) (by omega)]; rfl]
  generalize s = u
  induction u with
  | zero => rfl
  | succ u ih => rw [le_step, ih]; simp⟩
theorem Has.keep {x : Bytes} (h : Has a o x) (hs : b.size = a.size) (e : ∀ k, o ≤ k → k < o + x.length → rd b k = rd a k) : Has b o x := ⟨by have := h.1; omega, by
  have := h.2
  rw [cut, ← toList_slice] at this ⊢
  rw [← this, length_toList', size_slice h.1]
  exact congrArg _ (slice_congr hs fun j hj => e _ (by omega) (by omega))⟩
theorem Has.append {x y : Bytes} : Has a o (x ++ y) ↔ Has a o x ∧ Has a (o + x.length) y := by
  unfold Has cut
  rw [List.length_append, List.take_add, List.drop_drop]
  constructor
  · intro ⟨h1, h2⟩
    have := List.append_inj h2 (by simp; omega)
    exact ⟨⟨by omega, this.1⟩, by omega, this.2⟩
  · intro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨by omega, by rw [h2, h4]⟩
theorem Has.slice {x : Bytes} (h : Has a o x) : (Lang.slice a o x.length).toList = x := by rw [toList_slice]; exact h.2
theorem Has.of_slice {x : Bytes} (h : (Lang.slice a o n).toList = x) (hs : o + n ≤ a.size) : Has a o x := by
  have e : x.length = n := by rw [← h, length_toList', size_slice hs]
  exact ⟨by omega, by rw [cut, e, ← toList_slice, h]⟩
theorem Has.splice (ha : o + b.size ≤ a.size) : Has (Lang.splice a o b) o b.toList := Has.of_slice (n := b.size) (by rw [slice_splice_same rfl ha]) (by rw [size_splice]; exact ha)
theorem Has.get {x : Bytes} (h : Has a o x) {k} (hk : k < x.length) : rd a (o + k) = x.getD k 0 := by rw [← rd_slice_lt (n := x.length) hk]; exact rd_of_toList h.slice
end
theorem getD_val (l : List (Zp p)) (i : Nat) : (l.map (·.val)).getD i 0 = (l.getD i 0).val := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? with
  | none => exact Zp.val_zero.symm
  | some _ => rfl
theorem encZ_P (l : List FP) : encZ l = encP l := by
  have : ∀ l : List FP, encN Fields.P (l.map (·.val)) = encP l := by
    intro l
    induction l using encP.induct with
    | case1 a b l ih => rw [List.map_cons, List.map_cons, encN_cons2 (by decide), ih, encP]
    | case2 a => rfl
    | case3 => rfl
  exact this l
theorem encZ_Q (l : List Fq) : encZ l = encQ l := by rw [encZ, show encN Fields.q = encN 8380417 from rfl, encN_q, List.flatMap_map]; rfl
theorem lenZ_P (n : Nat) : lenZ Fields.P n = lenP n := if_neg (by decide)
theorem lenZ_Q (n : Nat) : lenZ Fields.q n = 3 * n := if_pos rfl
theorem length_encZ (l : List (Zp p)) : (encZ l).length = lenZ p l.length := by rw [encZ, length_encN, List.length_map]
theorem encZ_bytes (l : List (Zp p)) : IsBytes (encZ l) := encN_bytes _ _
theorem encZ_append {l : List (Zp p)} (h : l.length % 2 = 0) (l' : List (Zp p)) : encZ (l ++ l') = encZ l ++ encZ l' := by rw [encZ, List.map_append, encN_append _ _ _ (by simpa using h)]; rfl
theorem lenZ_add {n : Nat} (h : n % 2 = 0) (m : Nat) : lenZ p (n + m) = lenZ p n + lenZ p m := by unfold lenZ lenP; split <;> omega
/-- The m values from the even place k on, as j_unpack reads them. -/
theorem Has.chunk {a : Vec} {o k m : Nat} {l : List (Zp p)} (h : Has a o (encZ l)) (hk : k % 2 = 0) (hm : k + m ≤ l.length) :
    o + lenZ p k + lenZ p m ≤ a.size ∧ (Lang.slice a (o + lenZ p k) (lenZ p m)).toList <+: encZ (l.drop k) := by
  have e : encZ l = encZ (l.take k) ++ encZ (l.drop k) := by
    rw [← encZ_append (by rw [List.length_take, Nat.min_eq_left (by omega)]; exact hk), List.take_append_drop]
  rw [e, Has.append, length_encZ, List.length_take, Nat.min_eq_left (by omega)] at h
  have h2 := h.2
  have m1 : lenZ p m ≤ (encZ (l.drop k)).length := by rw [length_encZ, List.length_drop]; unfold lenZ lenP; split <;> omega
  refine ⟨by have := h2.1; omega, ?_⟩
  rw [← h2.2, toList_slice, cut]
  exact List.take_prefix_take_left m1
theorem extOk_P : ExtOk XP := ⟨by rw [spec_fields.1.1]; decide, by rw [spec_fields.1.1]; decide, by rw [spec_fields.1.1]; exact spec_fields.1.2.1⟩
theorem extOk_Q : ExtOk MM.XQ := ⟨by rw [spec_fields.2.1.1]; decide, by rw [spec_fields.2.1.1]; decide, by rw [spec_fields.2.1.1]; exact spec_fields.2.1.2.1⟩
theorem extOk_P' : ExtOk XP' := ⟨by rw [spec_fields.2.2.1.1]; decide, by rw [spec_fields.2.2.1.1]; decide, by rw [spec_fields.2.2.1.1]; exact spec_fields.2.2.1.2.1⟩
theorem extOk_Q' : ExtOk XQ' := ⟨by rw [spec_fields.2.2.2.1.1]; decide, by rw [spec_fields.2.2.2.1.1]; decide, by rw [spec_fields.2.2.2.1.1]; exact spec_fields.2.2.2.1.2.1⟩
theorem IsE.coords {E : Type} [Lean.Grind.Field E] {X : Ext (Zp p) E} {a : Vec} {e : E} : IsE X a e ↔ IsV a X.dim ((coords X e).getD · 0) := by
  have e : ∀ i, i < X.dim → (E2E.coords X e).getD i 0 = X.coord e i := fun i hi => by simp [E2E.coords, tab, List.getD_eq_getElem?_getD, hi]
  exact ⟨fun h => IsV.congr h fun i hi => (e i hi).symm, fun h => IsV.congr h e⟩
theorem IsE.of_isV {E : Type} [Lean.Grind.Field E] {X : Ext (Zp p) E} {a : Vec} {f : Nat → Zp p} (h : IsV a X.dim f) : IsE X a (X.ofCoords f) := IsV.congr h fun i hi => (X.coord_ofCoords f i hi).symm
section
variable {o : Ops} {R : Par} {i : Place} {rid : Y} {s : Strm} {key : E2E.Vec} {hd ks : Vec} (h : Keys o R i rid s key hd ks)
include h
theorem Keys.octs {u : Nat} (hu : u + 64 ≤ 85672) : Octs 64 (cut ks.toList u 64) := by
  rw [cut, ← toList_slice]
  exact ⟨by rw [length_toList', size_slice (by rw [h.size]; exact hu)], fun x hx => h.bnd.slice.mem hx⟩
theorem Keys.rk (j : Place) : Octs 64 (rkAt ks j) := h.octs (by omega)
theorem Keys.pk (j : Place) : Octs 64 (pkAt ks j) := h.octs (by omega)
theorem Keys.srcP {j l} (hj : j ∈ partners R i) (hl : l ∈ laneLabels) :
    Src o (rkAt ks j) (.strm l i j false) (s.p l i j) ∧ Src o (rkAt ks j) (.strm l j i false) (s.p l j i) := ⟨⟨h.rk j, rfl, fun n => by rw [(h.lane j hj l hl n).1]; rfl⟩, h.rk j, rfl, fun n => by rw [(h.lane j hj l hl n).2.1]; rfl⟩
theorem Keys.srcQ {j l} (hj : j ∈ partners R i) (hl : l ∈ laneLabels) :
    Src o (rkAt ks j) (.strm l i j true) (s.q l i j) ∧ Src o (rkAt ks j) (.strm l j i true) (s.q l j i) := ⟨⟨h.rk j, rfl, fun n => by rw [(h.lane j hj l hl n).2.2.1]; rfl⟩, h.rk j, rfl, fun n => by rw [(h.lane j hj l hl n).2.2.2]; rfl⟩
theorem Keys.pads {G l} (hG : ∀ j ∈ G, j ≠ i → j ∈ partners R i) (hl : l ∈ padLabels) :
    PadSrc o i G l rid ks s.p ∧ PadSrc o i G l rid ks s.q := by
  have nl : l ≠ .late := by
    rintro rfl
    simp only [padLabels, tab, List.mem_cons, List.mem_map, Lab.late, Lab.round, Lab.show, Sum.inr.injEq, Fin.ext_iff] at hl
    rcases hl with hl | ⟨r, _, hl⟩
    · exact absurd hl (by decide)
    · have : r % 32 = 33 := hl
      omega
  exact ⟨fun j hj hne => by rw [if_neg nl]; exact ⟨h.rk j, rfl, fun n => by rw [(h.pad j (hG j hj hne) l hl n).1]; rfl⟩,
    fun j hj hne => by rw [if_neg nl]; exact ⟨h.rk j, rfl, fun n => by rw [(h.pad j (hG j hj hne) l hl n).2]; rfl⟩⟩
theorem Keys.lates (_hk : R.kind ≠ .batch) (hi : i ∈ R.S) : PadSrc o i R.S .late rid ks s.p ∧ PadSrc o i R.S .late rid ks s.q := ⟨fun j hj hne => by rw [if_pos rfl]; exact ⟨h.pk j, rfl, fun n => by rw [(h.late hi j hj hne n).1]; rfl⟩,
    fun j hj hne => by rw [if_pos rfl]; exact ⟨h.pk j, rfl, fun n => by rw [(h.late hi j hj hne n).2]; rfl⟩⟩
end
/-- The points of distinct places of one side. -/
theorem distinct_pt (hp : Md p) {G : List Place} (hn : G.Nodup) (h : (∀ j ∈ G, j.val < 128) ∨ ∀ j ∈ G, 128 ≤ j.val) : Distinct (ptZ p) G := placePt_distinct (by rcases hp with rfl | rfl <;> decide) hn h
end Threshold.JPf

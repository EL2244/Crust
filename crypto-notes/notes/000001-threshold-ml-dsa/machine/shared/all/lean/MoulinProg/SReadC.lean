import MoulinProg.SReadB
/-! A reply in a string of bytes, part by part. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
namespace Rd
def lenW (w : Nat × Nat) : Nat := if w.1 < 2 then 1 + w.2 else if w.1 = 2 then 5 + 3 * w.2 else 5 + lenP w.2
def SegW (a : Vec) (o : Nat) (n : Nat × Nat) : Prop := ∃ w, wordForm w n ∧ Has a o (encW w)
def wordBody : Word → Bytes | .salt b => b | .wrnd w => encQ w | .vals z => encP z | _ => []
theorem encW_facts {a : Vec} {o : Nat} {w : Word} {n : Nat × Nat} (h : wordForm w n) :
    (encW w).length = lenW n ∧ (Has a o (encW w) → Has a (o + if n.1 < 2 then 1 else 5) (wordBody w)) := by
  cases w with
  | none => cases h; exact ⟨rfl, fun e => (has_cons.1 e).2⟩
  | salt b => obtain ⟨rfl, h⟩ := h; exact ⟨by rw [encW, List.length_cons, h.1]; rfl, fun e => (has_cons.1 e).2⟩
  | wrnd w =>
    cases h
    refine ⟨by simp [encW, lenW, length_le, length_encQ]; omega, fun e => ?_⟩
    have := (Has.append.1 e).2
    rwa [List.length_cons, length_le] at this
  | vals w =>
    cases h
    refine ⟨by simp [encW, lenW, length_le, length_encP]; omega, fun e => ?_⟩
    have := (Has.append.1 e).2
    rwa [List.length_cons, length_le] at this
  | draw => cases h
  | tie => cases h
theorem segW_low {a : Vec} (b : Bnd a 256) {o k n : Nat} (hk : k < 2) (h0 : k = 0 → n = 0) (h1 : k = 1 → n = 64) (h : o + 1 + n ≤ a.size) :
    SegW a o (k, n) ↔ rd a o = k := by
  refine ⟨fun ⟨w, f, e⟩ => ?_, fun e => ?_⟩
  · cases w with
    | none => cases f; exact (has_cons.1 e).1.2
    | salt => cases f.1; exact (has_cons.1 e).1.2
    | wrnd => cases f; omega
    | vals => cases f; omega
    | draw => cases f
    | tie => cases f
  · by_cases z : k = 0
    · subst z; cases h0 rfl; exact ⟨.none, rfl, has_one.2 ⟨by omega, e⟩⟩
    · have : k = 1 := by omega
      subst this; cases h1 rfl
      exact ⟨.salt (cut a.toList (o + 1) 64), ⟨rfl, (has_cut b h).1⟩, has_cons.2 ⟨⟨by omega, e⟩, (has_cut b h).2⟩⟩
theorem has_head {a : Vec} (b : Bnd a 256) {o k n : Nat} {x : Bytes} (hn : n < 2 ^ 32) (h : o + 5 ≤ a.size) :
    Has a o (k :: Moulin.le 4 n ++ x) ↔ rd a o = k ∧ Num.le a.toList (o + 1) 4 = n ∧ Has a (o + 5) x := by
  rw [Has.append, has_cons, has_le b (by omega), List.length_cons, length_le]
  exact ⟨fun h => ⟨h.1.1.2, h.1.2.2, h.2⟩, fun e => ⟨⟨⟨by omega, e.1⟩, by omega, e.2.1⟩, e.2.2⟩⟩
theorem segW_two {a : Vec} (b : Bnd a 256) {o n : Nat} (hn : n < 2 ^ 32) (h : o + 5 ≤ a.size) :
    SegW a o (2, n) ↔ rd a o = 2 ∧ Num.le a.toList (o + 1) 4 = n ∧ SegQ a (o + 5) n := by
  refine ⟨fun ⟨w, f, e⟩ => ?_, fun ⟨e1, e2, l, hl, e3⟩ => ⟨.wrnd l, by rw [← hl]; rfl, ?_⟩⟩
  · cases w with
    | wrnd l => cases f; have := (has_head b hn h).1 e; exact ⟨this.1, this.2.1, l, rfl, this.2.2⟩
    | none => cases f
    | salt => cases f.1
    | vals => cases f
    | draw => cases f
    | tie => cases f
  · subst hl; exact (has_head b hn h).2 ⟨e1, e2, e3⟩
theorem segW_three {a : Vec} (b : Bnd a 256) {o n : Nat} (hn : n < 2 ^ 32) (h : o + 5 ≤ a.size) :
    SegW a o (3, n) ↔ rd a o = 3 ∧ Num.le a.toList (o + 1) 4 = n ∧ SegP a (o + 5) n 0 16291530649 := by
  refine ⟨fun ⟨w, f, e⟩ => ?_, fun ⟨e1, e2, l, hl, e3, _⟩ => ⟨.vals l, by rw [← hl]; rfl, ?_⟩⟩
  · cases w with
    | vals l => cases f; have := (has_head b hn h).1 e; exact ⟨this.1, this.2.1, l, rfl, this.2.2, fun x _ => ⟨Nat.zero_le _, valP_lt x⟩⟩
    | none => cases f
    | salt => cases f.1
    | wrnd => cases f
    | draw => cases f
    | tie => cases f
  · subst hl; exact (has_head b hn h).2 ⟨e1, e2, e3⟩

variable (p : Plan)
def onN (f : Place → Nat × Nat) (j : Nat) : Nat × Nat := f (pl j)
noncomputable def flag (j : Nat) : Nat := bit (p.tag (pl j))
def o1 : Nat := 8 + lenP p.sum.1 + 3 * p.sum.2
def o2 : Nat := o1 p + lenE (onN p.ent) 256
def o3 : Nat := o2 p + lenW p.word
def o4 : Nat := o3 p + lenE (onN p.plain) 256
def o5 : Nat := o4 p + lenE (onN p.kept) 256
def o6 : Nat := o5 p + lenE (onN p.sym) 256
def o7 : Nat := o6 p + (8 + lenP p.gS)
def o8 : Nat := o7 p + (8 + lenP p.gW.1 + 3 * p.gW.2)
noncomputable def o9 : Nat := o8 p + lenT (flag p) 256
/-- The places of the parts. -/
structure Offs (ix : Vec) : Prop where
  size : ix.size = 1288
  head : rd ix 0 = 8 ∧ rd ix 1 = o2 p + (if p.word.1 < 2 then 1 else 5) ∧ rd ix 2 = o6 p + 8 ∧ rd ix 3 = o7 p + 8 ∧ rd ix 4 = o3 p ∧
    rd ix 5 = o9 p ∧ rd ix 6 = o9 p + p.key ∧ rd ix 7 = o9 p + p.key + 64 * p.rc
  parts : ∀ j, j < 256 → rd ix (8 + j) = bodyAt (onN p.ent) (o1 p) j ∧ rd ix (264 + j) = bodyAt (onN p.plain) (o3 p) j ∧
    rd ix (520 + j) = bodyAt (onN p.kept) (o4 p) j ∧ rd ix (776 + j) = bodyAt (onN p.sym) (o5 p) j ∧ rd ix (1032 + j) = tagAt (flag p) (o8 p) j
noncomputable def sumOf (y : Got) : E2E.Vec := ⟨if p.roots then y.1.x.com.sum.p.map LK.lowRoot else y.1.x.com.sum.p, y.1.x.com.sum.q⟩
variable {p}
theorem len_on {f : Place → Nat × Nat} {e : Place → E2E.Vec} (h : ∀ j, (e j).Len (f j)) (j : Place) : (e j).Len (onN f j.val) := by
  rw [onN, pl_fin]; exact h j
theorem len_off {f : Place → Nat × Nat} {e : Place → E2E.Vec} (h : ∀ j : Place, (e j).Len (onN f j.val)) (j : Place) : (e j).Len (f j) := by
  have := h j; rwa [onN, pl_fin] at this
theorem tags_iff {g : Place → Bytes} : TagsFit (flag p) g ↔ ∀ j, if p.tag j then Octs 32 (g j) else g j = [] :=
  forall_congr' fun j => by rw [flag, pl_fin]; by_cases h : p.tag j <;> simp [h, bit]
theorem length_flatY (l : List Y) : (flatY l).length = 64 * l.length := by
  induction l with
  | nil => rfl
  | cons y l ih => rw [flatY, List.flatMap_cons, List.length_append, ← flatY, ih]; simp [bytesOf]; omega
theorem com_eq (y : Got) : encC (if p.roots then { y.1.x.com with sum := ⟨y.1.x.com.sum.p.map LK.lowRoot, y.1.x.com.sum.q⟩ } else y.1.x.com) =
    encV (sumOf p y) ++ encE y.1.x.com.ents ++ encW y.1.x.com.word := by unfold sumOf; split <;> rfl
/-- The parts of a reply and their places. -/
def Parts (p : Plan) (y : Got) (a : Vec) : Prop :=
  Has a 0 (encV (sumOf p y)) ∧ Has a (o1 p) (encE y.1.x.com.ents) ∧ Has a (o2 p) (encW y.1.x.com.word) ∧ Has a (o3 p) (encE y.1.x.prv.plain) ∧
  Has a (o4 p) (encE y.1.x.prv.kept) ∧ Has a (o5 p) (encE y.1.x.prv.sym) ∧ Has a (o6 p) (encV ⟨y.1.x.prv.gS, []⟩) ∧
  Has a (o7 p) (encV y.1.x.prv.gW) ∧ Has a (o8 p) (encT y.1.tags) ∧ Has a (o9 p) y.2.1 ∧ Has a (o9 p + p.key) (flatY y.2.2)
theorem sum_len {y : Got} (f : p.Fits y) : (sumOf p y).Len p.sum := ⟨by unfold sumOf; split <;> simp [f.1.1], f.1.2⟩
theorem lens {y : Got} (f : p.Fits y) :
    (encV (sumOf p y) ++ encE y.1.x.com.ents ++ encW y.1.x.com.word).length = o3 p ∧ o3 p + (encR y.1.x.prv y.1.tags).length = o9 p ∧
    ∀ a : Vec, Bnd a 256 → (Has a 0 (p.wire y) ↔ Parts p y a) := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ := id f
  have z : Bnd (#[] : Vec) 256 := fun _ => by simp [rd]
  have l1 := length_encV (sum_len f)
  have l2 := (encE_facts z 0 (len_on fun j => (f5 j).1)).1
  have l3 := (encW_facts (a := #[]) (o := 0) f3).1
  have l4 := (encE_facts z 0 (len_on fun j => (f5 j).2.1)).1
  have l5 := (encE_facts z 0 (len_on fun j => (f5 j).2.2.1)).1
  have l6 := (encE_facts z 0 (len_on fun j => (f5 j).2.2.2.1)).1
  have l7 := length_encV (v := ⟨y.1.x.prv.gS, []⟩) (n := (p.gS, 0)) ⟨f6, rfl⟩
  have l8 := length_encV f7
  have l9 := (encT_facts z 0 (tags_iff.2 fun j => (f5 j).2.2.2.2.2)).1
  refine ⟨?_, ?_, fun a _ => ?_⟩
  · simp only [List.length_append, l1, l2, l3, o3, o2, o1]
  · simp only [encR, List.length_append, l4, l5, l6, l7, l8, l9, o9, o8, o7, o6, o5, o4]; omega
  · simp only [Plan.wire, com_eq, encR, Has.append, List.length_append, l1, l2, l3, l4, l5, l6, l7, l8, l9, f8.1, Parts, o9, o8, o7, o6, o5, o4,
      o3, o2, o1, Nat.zero_add, Nat.mul_zero, Nat.add_zero, Nat.add_assoc, and_assoc]
theorem wire_len {y : Got} (f : p.Fits y) : (p.wire y).length = o9 p + p.key + 64 * p.rc := by
  have l := lens f
  rw [Plan.wire, com_eq, List.length_append, List.length_append, List.length_append, l.1, l.2.1, f.2.2.2.2.2.2.2.1.1, length_flatY, f.2.2.2.2.2.2.2.2]
theorem whole {a : Vec} {x : Bytes} : a.toList = x ↔ Has a 0 x ∧ x.length = a.size := by
  refine ⟨fun e => by subst e; exact ⟨⟨by simp, by rw [cut, List.drop_zero]; exact List.take_of_length_le (Nat.le_refl _)⟩, by simp⟩, fun h => ?_⟩
  have := h.1.2
  rwa [h.2, cut, List.drop_zero, List.take_of_length_le (by simp)] at this
theorem located {y : Got} {inp ix : Vec} (f : p.Fits y) (e : p.wire y = inp.toList) (b : Bnd inp 256) (s : inp.size < 2 ^ 40) (x : Offs p ix) :
    Located p y inp ix := by
  have l := lens f
  have wl := wire_len f
  have w := whole.1 e.symm
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := (l.2.2 inp b).1 w.1
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7⟩ := x.head
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ := id f
  have w1 := w.1
  rw [Plan.wire, Has.append, Has.append, Has.append, com_eq, l.1, Nat.zero_add] at w1
  refine ⟨f, b, s, x.size, x0 ▸ hasV_of h1, ?_, x2 ▸ (hasV_of h7).1, x3 ▸ hasV_of h8, ⟨by omega, by omega, by omega, by omega, x0, ?_, e.symm, ?_, ?_, ?_, ?_⟩,
    fun j => ?_⟩
  · have := (encW_facts f3).2 h3
    rw [x1]; revert this; cases y.1.x.com.word <;> exact id
  · rw [x4, o3, o2, o1]; omega
  · have := w1.1.1.1.2
    rwa [l.1, cut, List.drop_zero, ← com_eq, ← x4] at this
  · have := w1.1.1.2.2
    rwa [show (encR y.1.x.prv y.1.tags).length = rd ix 5 - rd ix 4 by omega, ← x4] at this
  · have := h10.2
    rwa [f8.1, ← x5] at this
  · have := h11.2
    rwa [length_flatY, f9, cut, List.take_of_length_le (by simp; omega), ← x6] at this
  · obtain ⟨a1, a2, a3, a4, a5⟩ := x.parts j.val j.isLt
    rw [a1, a2, a3, a4, a5]
    exact ⟨encE_hasV b (len_on fun j => (f5 j).1) h2 j, encE_hasV b (len_on fun j => (f5 j).2.1) h4 j, encE_hasV b (len_on fun j => (f5 j).2.2.1) h5 j,
      encE_hasV b (len_on fun j => (f5 j).2.2.2.1) h6 j, encT_has b (tags_iff.2 fun j => (f5 j).2.2.2.2.2) h9 j⟩
theorem root_within {z : FP} (h : LK.NzSquare z) : Within 1 8145765325 (LK.lowRoot z).val := by
  have r := LK.lowRoot_spec h
  have l : 2 * (LK.lowRoot z).val < 16291530649 := r.2
  refine ⟨Nat.pos_of_ne_zero fun e => h.1 ?_, by omega⟩
  rw [← r.1, show LK.lowRoot z = 0 from Sig.ZP.ext e]; grind
theorem root_sq {r : FP} (h : Within 1 8145765325 r.val) : LK.NzSquare (r * r) ∧ LK.lowRoot (r * r) = r := by
  have nz : r ≠ 0 := fun e => by have := h.1; rw [e] at this; exact absurd this (by decide)
  have s : LK.NzSquare (r * r) := ⟨by grind, r, rfl⟩
  have l : 2 * r.val < 16291530649 := by have := h.2; omega
  exact ⟨s, (LK.root_exists_unique s).2 _ _ (LK.lowRoot_spec s) ⟨rfl, l⟩⟩
theorem flatY_tab {a : Vec} (b : Bnd a 256) {o : Nat} : ∀ n, o + 64 * n ≤ a.size → Has a o (flatY (tab n fun k => yAt a.toList (o + 64 * k)))
  | 0, h => has_nil.2 h
  | n + 1, h => by
    have ih := flatY_tab b (o := o) n (by omega)
    rw [tab, List.range_succ, List.map_append, flatY, List.flatMap_append, ← flatY, ← tab, Has.append, length_flatY]
    refine ⟨ih, has_iff.2 ⟨by simp [tab, bytesOf]; omega, fun k hk => ?_⟩⟩
    have hk' : k < 64 := by simpa [bytesOf] using hk
    have := b (o + 64 * n + k)
    simp only [tab, List.length_map, List.length_range, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [E2E.PF.bytesOf_getD _ hk', yAt, getD_toList]
    exact (Nat.mod_eq_of_lt this).symm
theorem exists_iff {a : Vec} (b : Bnd a 256) (s : o9 p + p.key + 64 * p.rc = a.size) : (∃ y, p.Fits y ∧ p.wire y = a.toList) ↔
    SegV a 0 p.sum (bit (p.roots = true)) (16291530649 - 8145765324 * bit (p.roots = true)) ∧ SegE a (o1 p) (onN p.ent) ∧ SegW a (o2 p) p.word ∧
    SegE a (o3 p) (onN p.plain) ∧ SegE a (o4 p) (onN p.kept) ∧ SegE a (o5 p) (onN p.sym) ∧ SegV a (o6 p) (p.gS, 0) 0 16291530649 ∧
    SegV a (o7 p) p.gW 0 16291530649 ∧ SegT a (o8 p) (flag p) := by
  have all : ∀ l : List FP, ∀ x ∈ l, Within 0 16291530649 x.val := fun _ x _ => ⟨Nat.zero_le _, valP_lt x⟩
  refine ⟨fun ⟨y, f, e⟩ => ?_, fun ⟨⟨v, v1, v2, v3⟩, ⟨e1, e2, e3⟩, ⟨w, w1, w2⟩, ⟨c1, c2, c3⟩, ⟨d1, d2, d3⟩, ⟨g1, g2, g3⟩, ⟨u, u1, u2, _⟩,
    ⟨k, k1, k2, _⟩, t, t1, t2⟩ => ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, -, -⟩ := ((lens f).2.2 a b).1 (whole.1 e.symm).1
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ := id f
    refine ⟨⟨_, sum_len f, h1, fun x hx => ?_⟩, ⟨_, len_on fun j => (f5 j).1, h2⟩, ⟨_, f3, h3⟩, ⟨_, len_on fun j => (f5 j).2.1, h4⟩,
      ⟨_, len_on fun j => (f5 j).2.2.1, h5⟩, ⟨_, len_on fun j => (f5 j).2.2.2.1, h6⟩, ⟨_, ⟨f6, rfl⟩, h7, all _⟩, ⟨_, f7, h8, all _⟩,
      _, tags_iff.2 fun j => (f5 j).2.2.2.2.2, h9⟩
    by_cases r : p.roots = true
    · rw [sumOf, if_pos r] at hx
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
      rw [bit_pos r]; exact root_within (f2 r z hz)
    · rw [bit_neg r]; exact ⟨Nat.zero_le _, valP_lt x⟩
  · let y : Got := (⟨⟨⟨⟨if p.roots then v.p.map fun r => r * r else v.p, v.q⟩, e1, w, []⟩, ⟨c1, d1, g1, fun _ => false, u.p, k⟩⟩, t⟩,
      cut a.toList (o9 p) p.key, tab p.rc fun n => yAt a.toList (o9 p + p.key + 64 * n))
    have hc := has_cut b (o := o9 p) (n := p.key) (by omega)
    have uq : u.q = [] := List.eq_nil_of_length_eq_zero u1.2
    have sv : sumOf p y = v := by
      unfold sumOf
      by_cases r : p.roots = true
      · rw [bit_pos r] at v3
        simp only [y, if_pos r, List.map_map]
        rw [List.map_congr_left (f := LK.lowRoot ∘ fun r => r * r) (g := id) fun x hx => (root_sq (v3 x hx)).2, List.map_id]
      · simp only [y, if_neg r]
    have f : p.Fits y := ⟨⟨by simp only [y]; split <;> simp [v1.1], v1.2⟩, fun r z hz => by
        simp only [y, if_pos r] at hz
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
        rw [bit_pos r] at v3
        exact (root_sq (v3 x hx)).1, w1, rfl,
      fun j => ⟨len_off e2 j, len_off c2 j, len_off d2 j, len_off g2 j, rfl, tags_iff.1 t1 j⟩, u1.1, k1, hc.1, by simp [y, tab]⟩
    refine ⟨y, f, (whole.2 ⟨((lens f).2.2 a b).2 ⟨sv ▸ v2, e3, w2, c3, d3, g3, ?_, k2, t2, hc.2, flatY_tab b _ (by omega)⟩, by rw [wire_len f, s]⟩).symm⟩
    show Has a _ (encV ⟨u.p, []⟩)
    rw [← uq]; exact u2
end Rd
end Threshold.JPf

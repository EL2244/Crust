import NistP.Small.Words.Halves
import NistP.Spec.P384
/-! # Elements in signed words (gen/sve.go) -/
namespace NistP.Small
variable [rt : Routines]
open Isa NistP.Arith NistP.SmallBase.Trace

namespace Signed
open NistP.Cert.Inv
variable {S : Signed} {p : ℕ} {D : Ideal} {f : List W → List W} {x : List W}

def scans (S : Signed) : Scans := ⟨S.limbs, fun _ _ _ => 0, 0, 0, []⟩

theorem look {C : Curve} {R} {F : Calls} (f : Fn) (s : Seek) (x : List W) (h : s.eightOk S.limbs f = true) :
    (s.lane S.scans).Holds (p := C.p) (S.format _) (ideal C R) x ((List.range f.outs.length).map ((f.eval F x).getD · 0)) := look_eights (T := S.scans) rfl f s x h

theorem number_take : ∀ (l : List W) (k : ℕ), number l < 2 ^ (64 * k) → number (l.take k) = number l
  | [], _, _ => by simp
  | l, 0, h => by simp at h; simp [number, h]
  | w :: l, k + 1, h => by
    rw [List.take_succ_cons, number, number, number_take l k (by
      rw [number, mul_add, pow_add, mul_one, mul_comm (2 ^ (64 * k))] at h; exact Nat.lt_of_mul_lt_mul_left ((Nat.le_add_left ..).trans_lt h))]

/-! ## From certificates -/

def place (S : Signed) (j : ℕ) : List ℕ := List.range' (S.limbs * j) S.limbs
/-- Elements of the classes cs, one after the other. -/
def side (S : Signed) (cs : List ℕ) : Side :=
  ⟨(List.range cs.length).flatMap fun j => (List.range S.limbs).map fun i => (S.limbs * j + i, ⟨S.lo (cs.getD j 0), S.hi (cs.getD j 0)⟩), [],
    (List.range cs.length).map fun j => (List.range S.limbs).map fun i => (S.limbs * j + i, 2 ^ (S.bits * i)), [], []⟩
def sideOk (s : Side) : Bool := signedOk s.words && s.elems.all (allRanged s.words)

omit rt in
theorem place_at {j i} (h : i < S.limbs) : (words x (S.place j)).getD i 0 = x.getD (S.limbs * j + i) 0 := by simp [words, place, h]

omit rt in
theorem side_iff {cs} (ok : sideOk (S.side cs)) (y : List W) : ((S.side cs).InRange y ↔ ∀ j < cs.length, S.Fits (cs.getD j 0) (words y (S.place j))) ∧
    ((S.side cs).InRange y → (S.side cs).res p y = (List.range cs.length).map fun j => (S.value (words y (S.place j)) : ZMod p)) := by
  simp only [sideOk, Bool.and_eq_true] at ok
  have w : (S.side cs).InRange y ↔ Cert.Inv.Within (S.side cs).words y := by
    rw [← within_iff ok.1]; simp [Side.InRange, side]
  refine ⟨w.trans ?_, fun h => ?_⟩
  · simp only [Cert.Inv.Within, side, List.forall_mem_flatMap, List.forall_mem_map, List.mem_range, Fits]
    exact forall₂_congr fun j _ => ⟨fun h => ⟨by simp [words, place], fun i hi => place_at hi ▸ h i hi⟩, fun h i hi => by have := h.2 i hi; rwa [place_at hi] at this⟩
  · simp only [Side.res, Side.vals, val_eq, int_eq ok.1 (w.1 h)]
    rw [List.map_congr_left fun e he => valWith_signed y (List.all_eq_true.1 ok.2 e he)]
    simp only [side, List.map_map, Function.comp_def, valWith_map, value]
    exact List.map_congr_left fun j _ => congrArg (fun l : List ℤ => ((l.sum : ℤ) : ZMod p)) (List.map_congr_left fun i hi => by rw [place_at (List.mem_range.1 hi)]; rfl)

omit rt in
theorem out_rep {ds v k} (ok : sideOk (S.side ds)) {y} (h : (S.side ds).InRange y ∧ (S.side ds).res p y = v) (hk : S.limbs * ds.length ≤ k) {j} (hj : j < ds.length) :
    (S.format p).rep (ds.getD j 0) (words ((List.range k).map (y.getD · 0)) (S.place j)) (v.getD j 0) := by
  obtain ⟨a, b⟩ := side_iff (p := p) ok y
  have : words ((List.range k).map (y.getD · 0)) (S.place j) = words y (S.place j) := words_range fun i hi => by
    have := List.mem_range'_1.1 hi; have := Nat.mul_le_mul_left S.limbs (show j + 1 ≤ ds.length from hj); rw [Nat.mul_succ] at this; omega
  rw [this, ← h.2, b h.1]
  exact ⟨a.1 h.1 j hj, by simp [hj]⟩

omit rt in
theorem in_rep {cs vs} (ok : sideOk (S.side cs)) (h : ∀ j < cs.length, (S.format p).rep (cs.getD j 0) (words x (S.place j)) (List.getD vs j 0)) (l : vs.length = cs.length) :
    (S.side cs).InRange x ∧ (S.side cs).res p x = vs := by
  obtain ⟨a, b⟩ := side_iff (p := p) ok x
  have r := a.2 fun j hj => (h j hj).1
  refine ⟨r, (b r).trans (List.ext_getElem (by simp [l]) fun j h1 h2 => ?_)⟩
  have := (h j (l ▸ h2)).2
  simpa [h2] using this

omit rt in
/-- A function from elements of the classes cs to elements of the classes ds. -/
theorem lane {cs ds : List ℕ} {es : List Expr} {P g k} (h : Refines p (S.side cs) (S.side ds) f P g) (ok : sideOk (S.side cs) && sideOk (S.side ds) && es.length == ds.length && S.limbs * ds.length ≤ k)
    (hg : ∀ vs : List (ZMod p × List ℕ), vs.length = cs.length → ∀ r, g (vs.map (·.1)) = es.map (·.value vs r)) :
    Lane.Holds (S.format p) D x ((List.range k).map ((f x).getD · 0))
      ⟨"", cs.zipIdx.map fun c => .elem c.1 (S.place c.2), (ds.zip es).zipIdx.map fun e => .elem e.1.1 (S.place e.2) e.1.2, []⟩ := by
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
  refine Lane.plain fun vs hv o ho => ?_
  have l : vs.length = cs.length := by simpa using hv.length_eq.symm
  obtain ⟨r, v⟩ := in_rep (x := x) (vs := vs.map (·.1)) ok.1.1.1 (fun j hj => by
    have := (List.Forall₂.get hv (i := j) (by simpa using hj) (l ▸ hj))
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_zipIdx, Nat.zero_add, Arg.Holds] at this
    simpa [hj, l ▸ hj] using this.1) (by simpa using l)
  obtain ⟨⟨⟨c, e⟩, j⟩, he, rfl⟩ := List.mem_map.1 ho
  obtain ⟨hj, ej⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 he)
  simp only [List.length_zip, List.getElem_zip, Prod.mk.injEq] at hj ej
  have := out_rep ok.1.1.2 ⟨(h x r).2.1, (h x r).2.2.trans (v.symm ▸ hg vs l ((D.fn "" []).getD · []))⟩ ok.2 (j := j) (by omega)
  simpa [Out.Holds, show j < ds.length by omega, show j < es.length by omega, ej] using this

omit rt in
/-- With zeros for its first operand. -/
theorem second {b c d e P g} (h : Refines p (S.side [b, c]) (S.side [d]) f P g) (ok : sideOk (S.side [b, c]) && sideOk (S.side [d]) && S.lo b ≤ 0 && 0 ≤ S.hi b) (hg : ∀ w r, g [0, w.1] = [Expr.value [w] r e]) :
    Lane.Holds (S.format p) D x ((List.range S.limbs).map ((f x).getD · 0)) ⟨"", [.elem c (S.place 1)], [.elem d (S.place 0) e], (List.range S.limbs).map (·, 0)⟩ := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  intro fx
  refine Lane.plain ?_ fx
  rintro _ (_ | ⟨hw, ⟨⟩⟩) _ (_ | ⟨_, ⟨⟩⟩)
  have z (i) (hi : i < S.limbs) : (words x (S.place 0)).getD i 0 = 0 := (place_at hi).trans (by simpa using fx (i, 0) (List.mem_map_of_mem (List.mem_range.2 hi)))
  obtain ⟨r, v⟩ := in_rep (x := x) (vs := [0, _]) ok.1.1.1 (fun j hj => match j, hj with
    | 0, _ => ⟨⟨by simp [words, place], fun i hi => by rw [z i hi]; exact ⟨ok.1.2, ok.2⟩⟩, by
      rw [value, List.sum_eq_zero fun a ha => by obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha; rw [z i (List.mem_range.1 hi)]; simp]; simp⟩
    | 1, _ => hw.1) rfl
  exact out_rep ok.1.1.2 ⟨(h x r).2.1, (h x r).2.2.trans (v.symm ▸ hg _ _)⟩ (k := S.limbs) (by simp) (j := 0) (by simp)

variable {C : Curve} {R : C.S} {I O : Side}

theorem set {k d P} (h : Refines C.p I (S.side [d]) f P id) (ok : sideOk (S.side [d]) && linkIn I [.number (List.range k) C.p] && C.p < 2 ^ (64 * k) && k ≤ 9) :
    Lane.Holds (S.format C.p) (ideal C R) x ((List.range S.limbs).map ((f x).getD · 0)) ⟨"set", [.data 0 (List.range 9)], [.elem d (S.place 0) (.cast 0)], []⟩ := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  refine Lane.named (by decide) ?_
  rintro _ (_ | ⟨hv, ⟨⟩⟩) pre _ (_ | ⟨_, ⟨⟩⟩)
  have hv : _ = [number (words x (List.range 9))] := hv
  simp only [List.map, hv, ideal, asks] at pre
  have w : number (words x (List.range k)) = number (words x (List.range 9)) := by
    rw [← number_take _ k (pre.trans ok.1.2), words, words, ← List.map_take, List.take_range, Nat.min_eq_left ok.2]
  obtain ⟨r, v⟩ := in_range (x := x) ok.1.1.2 (.cons (number_holds (w.symm ▸ pre)) .nil)
  have := out_rep ok.1.1.1 (h x r).2 (k := S.limbs) (by simp) (j := 0) (by simp)
  simpa only [Side.res, v, w, Out.Holds, Expr.value, hv, ideal, gives, id, List.map, List.getD_cons_zero, List.headD_cons, Int.cast_natCast] using this

/-- Limbs are joined to a number below 2p, which is then reduced. -/
theorem get {j : List W → List W} {c P} (h : Refines C.p (S.side [c]) O j P id) (ok : sideOk (S.side [c]) && linkOut O 9 1 [.result (List.range 9) (some (2 * C.p))])
    (lj : ∀ x, (j x).length = 9) (lf : (f x).length = 9) (hf : number (j x) < 2 * C.p → number (f x) = number (j x) % C.p) :
    Lane.Holds (S.format C.p) (ideal C R) x ((List.range 9).map ((f x).getD · 0)) ⟨"id", [.elem c (S.place 0)], [.data 0 (List.range 9) 0], []⟩ := by
  haveI : NeZero C.p := ⟨C.p_prime.ne_zero⟩
  simp only [Bool.and_eq_true] at ok
  refine Lane.named (by decide) ?_
  rintro _ (_ | ⟨hv, ⟨⟩⟩) - _ (_ | ⟨_, ⟨⟩⟩)
  obtain ⟨r, b⟩ := in_rep (x := x) (vs := [_]) ok.1 (fun j hj => match j, hj with | 0, _ => hv.1) rfl
  obtain ⟨-, r', e⟩ := h x r
  obtain ⟨_, _ | ⟨t, _ | _⟩, v⟩ := out_range ok.2 r'
  rw [Cert.Inv.range_map_getD (lj x)] at t
  obtain ⟨t1, t2⟩ := result_holds t
  rw [show words (j x) (List.range 9) = j x from Cert.Inv.range_map_getD (lj x)] at t1
  subst t1
  rw [b] at e
  simp only [Side.res, v, id, List.map, one_mul, Int.cast_natCast, List.cons.injEq, and_true] at e
  simp only [Out.Holds, Format.has, if_true, List.map, ideal, gives, List.getD_cons_zero, hv.2, Cert.Inv.range_map_getD lf]
  rw [show words (f x) (List.range 9) = f x from Cert.Inv.range_map_getD lf, hf (t2 _ rfl)]
  exact congrArg ([·]) (val_of (Nat.mod_lt _ C.p_prime.pos) (by rw [ZMod.natCast_mod]; exact e)).symm

end Signed
end NistP.Small

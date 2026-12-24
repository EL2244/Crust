import NistP.Cert.Inv.Bridge
import NistP.Arith.Link
import NistP.GoSmall.Asm.Elements
/-! # From certificates to elements with signed limbs -/
namespace NistP.GoSmall.Asm.Arm
open Isa NistP.Arith Trace Cert.Inv

/-- Elements of these classes, one after the other. -/
def side (V : Vector) (cs : List ℕ) : Side :=
  ⟨(List.range cs.length).flatMap fun j => (List.range V.planes).map fun k => let r := (V.range (cs.getD j 0)).getD k (0, 0); (V.planes * j + k, ⟨r.1, r.2⟩), [],
    (List.range cs.length).map fun j => (List.range V.planes).map fun k => (V.planes * j + k, 2 ^ V.bits.getD k 0), [], []⟩
def sideOk (V : Vector) (cs : List ℕ) : Bool :=
  (signedOk (side V cs).words && (side V cs).elems.all (allRanged (side V cs).words)) && (V.limbs == .signed && V.scale == 1 && V.bits.length == V.planes && cs.all fun c => (V.range c).length == V.planes)

variable {V : Vector} {m : ℕ}
def Fit (V : Vector) (c : ℕ) (x : ℕ → W) : Prop := ∀ k < V.planes, ((V.range c).getD k (0, 0)).1 ≤ (x k).toInt ∧ (x k).toInt ≤ ((V.range c).getD k (0, 0)).2
def worth (V : Vector) (m : ℕ) (x : ℕ → W) : ZMod m := (((List.range V.planes).map fun k => 2 ^ V.bits.getD k 0 * (x k).toInt).sum : ℤ)

theorem holds_iff {c x v} (s : V.limbs = .signed) (k : V.scale = 1) (b : V.bits.length = V.planes) (r : (V.range c).length = V.planes) :
    V.Holds m c x v ↔ x.length = V.planes ∧ Fit V c (x.getD · 0) ∧ worth V m (x.getD · 0) = v := by
  simp only [Vector.Holds, Vector.read, s, k, Nat.cast_one, one_mul]
  refine and_congr_right fun l => and_congr ?_ (iff_of_eq (congrArg (· = v) ?_))
  · rw [List.forall₂_iff_get]
    refine ⟨fun h i hi => by simpa [l, r, hi] using h.2 i (by simpa [l] using hi) (r ▸ hi), fun h => ⟨by simp [l, r], fun i a c => ?_⟩⟩
    simpa [l, r, r ▸ c] using h i (r ▸ c)
  · simp only [worth, Int.cast_list_sum, List.map_map]
    exact congrArg List.sum (List.ext_getElem (by simp [l, b]) fun i a c => by
      have : i < V.planes := by simpa using c
      simp [l, b, this])

theorem valWith_map {α} (v : ℕ → ℤ) (f : α → ℕ) (g : α → ℤ) : ∀ l : List α, valWith v (l.map fun a => (f a, g a)) = (l.map fun a => g a * v (f a)).sum
  | [] => rfl
  | a :: l => by rw [List.map_cons, valWith, valWith_map v f g l]; rfl

theorem side_iff {cs} (ok : sideOk V cs) (y : List W) : ((side V cs).InRange y ↔ ∀ j < cs.length, Fit V (cs.getD j 0) fun k => y.getD (V.planes * j + k) 0) ∧
    ((side V cs).InRange y → (side V cs).res m y = (List.range cs.length).map fun j => worth V m fun k => y.getD (V.planes * j + k) 0) := by
  simp only [sideOk, Bool.and_eq_true] at ok
  have w : (side V cs).InRange y ↔ Cert.Inv.Within (side V cs).words y := by
    rw [← within_iff ok.1.1]; simp [Side.InRange, side]
  refine ⟨w.trans ?_, fun h => ?_⟩
  · simp only [Cert.Inv.Within, side, List.forall_mem_flatMap, List.forall_mem_map, List.mem_range, Fit]; rfl
  · simp only [Side.res, Side.vals, val_eq, int_eq ok.1.1 (w.1 h)]
    rw [List.map_congr_left fun e he => valWith_signed y (List.all_eq_true.1 ok.1.2 e he)]
    simp only [side, List.map_map, Function.comp_def, valWith_map, worth]; rfl

theorem flat_getD {α} {n : ℕ} (f : α → List W) : ∀ (l : List α), (∀ e ∈ l, (f e).length = n) → ∀ j (h : j < l.length), ∀ k < n, (l.flatMap f).getD (n * j + k) 0 = (f l[j]).getD k 0
  | a :: l, h, 0, _, k, hk => by simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (h a (by simp) ▸ hk)]
  | a :: l, h, j + 1, hj, k, hk => by
    have := flat_getD f l (fun e he => h e (by simp [he])) j (by simpa using hj) k hk
    rw [List.flatMap_cons, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [h a (by simp), Nat.mul_succ]; omega), ← List.getD_eq_getElem?_getD, h a (by simp), show n * (j + 1) + k - n = n * j + k by rw [Nat.mul_succ]; omega]
    exact this

theorem Maps.of {I O f P g cs d} {G : List (ZMod m) → ZMod m} (h : Refines m I O f P g) (e : (I == side V cs && O == side V [d] && sideOk V cs && sideOk V [d]) = true)
    (hg : ∀ vs, vs.length = cs.length → g vs = [G vs]) : Maps V m f cs d G := by
  simp only [Bool.and_eq_true, beq_iff_eq] at e
  obtain ⟨⟨⟨rfl, rfl⟩, oi⟩, oo⟩ := e
  rintro l rfl hl
  have q := oi; have q' := oo
  simp only [sideOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.forall_mem_singleton] at q q'
  have one (j) (hj : j < l.length) := (holds_iff q.2.1.1.1 q.2.1.1.2 q.2.1.2 (q.2.2 _ (List.mem_map_of_mem (List.getElem_mem hj)))).1 (hl _ (List.getElem_mem hj))
  have len : ∀ e ∈ l, e.1.length = V.planes := fun e he => (hl e he).1
  obtain ⟨a, b⟩ := side_iff (m := m) oi (l.flatMap (·.1))
  have r := a.2 fun j hj k hk => by
    have hj : j < l.length := by simpa using hj
    simpa only [flat_getD _ l len j hj k hk, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some] using (one j hj).2.1 k hk
  have v : (side V (l.map (·.2.1))).res m (l.flatMap (·.1)) = l.map (·.2.2) := (b r).trans (List.ext_getElem (by simp) fun j h1 h2 => by
    have hj : j < l.length := by simpa using h2
    simp only [List.getElem_map, List.getElem_range, ← (one j hj).2.2, worth]
    exact congrArg (fun l : List ℤ => ((l.sum : ℤ) : ZMod m)) (List.map_congr_left fun k hk => by rw [flat_getD _ l len j hj k (List.mem_range.1 hk)]))
  obtain ⟨-, o, e⟩ := h _ r
  obtain ⟨a', b'⟩ := side_iff (m := m) oo (f (l.flatMap (·.1)))
  rw [v, b' o, hg _ (by simp)] at e
  refine (holds_iff q'.2.1.1.1 q'.2.1.1.2 q'.2.1.2 q'.2.2).2 ⟨by simp, fun k hk => ?_, ?_⟩
  · simpa [hk] using a'.1 o 0 (by simp) k hk
  · rw [← List.head_eq_of_cons_eq e]
    exact congrArg (fun l : List ℤ => ((l.sum : ℤ) : ZMod m)) (List.map_congr_left fun k hk => by simp [List.mem_range.1 hk])

end NistP.GoSmall.Asm.Arm

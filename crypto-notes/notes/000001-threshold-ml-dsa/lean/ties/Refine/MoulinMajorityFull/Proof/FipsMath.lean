import Rust.Std.Bytes
import Shared.Ntt.Product
/-! # The layers of the transform on a row of ring elements

The code runs each layer of butterflies over all ring elements of a slice at once. A slice is read as a function on
the natural numbers, and each layer is given in closed form. This module names no translated item. -/
open Common
open Rust
noncomputable section
namespace Refine.MoulinMajorityFull.Fips
open Aeneas Aeneas.Std Shared.Games Shared.Games.Rust Function
variable {n m : ℕ}

/-- The transform on each ring element of a vector. -/
def nttVec (v : Vec n Fq) : Vec n Fq := fun c => Ntt.ntt (Ntt.elt v c.divNat) c.modNat
/-- The inverse transform on each ring element of a vector. -/
def inttVec (v : Vec n Fq) : Vec n Fq := fun c => Ntt.intt (Ntt.elt v c.divNat) c.modNat

def Holds (l : List U32) (m : ℕ) (f : ℕ → Fq) : Prop := l.length = m ∧ ∀ x < m, l[x]!.val = (f x).val
def wide {S : Type} [Zero S] (v : Fin m → S) (x : ℕ) : S := if h : x < m then v ⟨x, h⟩ else 0
@[simp] theorem wide_val {S : Type} [Zero S] (v : Fin m → S) (i : Fin m) : wide v i = v i := by simp [wide]
theorem wide_lt {S : Type} [Zero S] (v : Fin m → S) {x : ℕ} (h : x < m) : wide v x = v ⟨x, h⟩ := dif_pos h
theorem Holds.congr {l : List U32} {f g : ℕ → Fq} (h : Holds l m f) (e : ∀ x < m, f x = g x) : Holds l m g :=
  ⟨h.1, fun x hx => e x hx ▸ h.2 x hx⟩
theorem Holds.get {l : List U32} {f : ℕ → Fq} (h : Holds l m f) {x : ℕ} (hx : x < l.length) : l[x].val = (f x).val := by
  rw [← h.2 x (h.1 ▸ hx), getElem!_pos l x hx]
theorem Holds.set {l : List U32} {f : ℕ → Fq} (h : Holds l m f) (i : ℕ) {y : U32} {a : Fq} (hy : y.val = a.val) :
    Holds (l.set i y) m (update f i a) := by
  refine ⟨by simpa using h.1, fun x hx => ?_⟩
  have hl : x < l.length := h.1 ▸ hx
  rw [getElem!_pos _ x (by simpa using hl), List.getElem_set, update_apply]
  by_cases e : i = x
  · rw [if_pos e, if_pos e.symm, hy]
  · rw [if_neg e, if_neg (Ne.symm e), h.get hl]
theorem Holds.push {l : List U32} {f : ℕ → Fq} (h : Holds l m f) {y : U32} (hy : y.val = (f m).val) :
    Holds (l ++ [y]) (m + 1) f := by
  refine ⟨by simp [h.1], fun x hx => ?_⟩
  rw [getElem!_pos _ x (by simp [h.1]; omega)]
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with lt | rfl
  · rw [List.getElem_append_left (h.1 ▸ lt), h.get]
  · rw [List.getElem_append_right h.1.le]; simpa [h.1] using hy
theorem holds_nil (f : ℕ → Fq) : Holds [] 0 f := ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
theorem below_iff {l : List U32} {v : Fin m → Fq} : Below q l v ↔ Holds l m (wide v) := by
  constructor
  · intro h
    refine ⟨h.length, fun x hx => ?_⟩
    have := congrArg (·[x]?) h
    simp only [nats, List.getElem?_map, List.getElem?_ofFn, dif_pos hx, List.getElem?_eq_getElem (h.length ▸ hx), Option.map_some,
      Option.some.injEq] at this
    rw [getElem!_pos l x (h.length ▸ hx), this, wide_lt v hx]
  · intro h
    refine List.ext_getElem (by simp [h.1]) fun x h1 h2 => ?_
    have hx : x < m := by simpa using h2
    simp only [nats, List.getElem_map, List.getElem_ofFn]
    rw [h.get, wide_lt v hx]
theorem Holds.below {l : List U32} {f : ℕ → Fq} {v : Fin m → Fq} (h : Holds l m f) (e : ∀ i : Fin m, f i = v i) : Below q l v :=
  below_iff.2 (h.congr fun x hx => by rw [wide_lt v hx]; exact e ⟨x, hx⟩)

def blockFn (s len k : ℕ) (a c : Fq → Fq → Fq) (f : ℕ → Fq) (x : ℕ) : Fq :=
  if s ≤ x ∧ x < s + k then a (f x) (f (x + len)) else if s + len ≤ x ∧ x < s + len + k then c (f (x - len)) (f x) else f x
theorem blockFn_zero (s len : ℕ) (a c f) : blockFn s len 0 a c f = f := funext fun x => by
  rw [blockFn, if_neg (by omega), if_neg (by omega)]
theorem blockFn_low {s len k : ℕ} (a c f) (h : k < len) : blockFn s len k a c f (s + k) = f (s + k) := by
  rw [blockFn, if_neg (by omega), if_neg (by omega)]
theorem blockFn_high {s len k : ℕ} (a c f) : blockFn s len k a c f (s + k + len) = f (s + k + len) := by
  rw [blockFn, if_neg (by omega), if_neg (by omega)]
theorem blockFn_succ {s len k : ℕ} (a c f) (h : k < len) :
    update (update (blockFn s len k a c f) (s + k) (a (f (s + k)) (f (s + k + len)))) (s + k + len) (c (f (s + k)) (f (s + k + len))) =
      blockFn s len (k + 1) a c f := funext fun x => by
  rw [update_apply, update_apply, blockFn, blockFn]
  by_cases e' : x = s + k + len
  · rw [if_pos e', if_neg (by omega), if_pos (by omega), e', Nat.add_sub_cancel]
  by_cases e : x = s + k
  · rw [if_neg e', if_pos e, if_pos (by omega), e]
  rw [if_neg e', if_neg e]
  exact if_congr (by omega) rfl (if_congr (by omega) rfl rfl)
def layerFn (len b : ℕ) (a c : ℕ → Fq → Fq → Fq) (f : ℕ → Fq) (x : ℕ) : Fq :=
  if x < 2 * len * b then if x % (2 * len) < len then a (x / (2 * len)) (f x) (f (x + len)) else c (x / (2 * len)) (f (x - len)) (f x)
  else f x
theorem layerFn_zero (len : ℕ) (a c f) : layerFn len 0 a c f = f := funext fun x => by rw [layerFn, if_neg (by omega)]
theorem layerFn_succ {len : ℕ} (h : len ∈ Ntt.lens) (b : ℕ) (a c f) :
    blockFn (2 * len * b) len len (a b) (c b) (layerFn len b a c f) = layerFn len (b + 1) a c f := funext fun x => by
  have key : 2 * len * b ≤ x → x < 2 * len * (b + 1) → x / (2 * len) = b ∧ (x % (2 * len) < len ↔ x < 2 * len * b + len) := by
    rcases Ntt.mem_lens h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have m1 : 2 * len * (b + 1) = 2 * len * b + 2 * len := Nat.mul_succ ..
  have out (y : ℕ) (hy : ¬ y < 2 * len * b) : layerFn len b a c f y = f y := if_neg hy
  rw [blockFn]
  by_cases lo : x < 2 * len * b
  · rw [if_neg (by omega), if_neg (by omega), layerFn, layerFn, if_pos lo, if_pos (show x < 2 * len * (b + 1) by omega)]
  by_cases hi : x < 2 * len * (b + 1)
  · obtain ⟨k1, k2⟩ := key (by omega) hi
    rw [layerFn.eq_1 len (b + 1), if_pos hi, k1]
    by_cases y : x < 2 * len * b + len
    · rw [if_pos (by omega), if_pos (k2.2 y), out _ lo, out _ (by omega)]
    · rw [if_neg (by omega), if_pos (by omega), if_neg (mt k2.1 y), out _ lo, out _ (by omega)]
  · rw [if_neg (by omega), if_neg (by omega), out _ lo, layerFn, if_neg hi]

def part (f : ℕ → Fq) (e y : ℕ) : Fq := f (256 * e + y)
theorem part_wide (v : Vec n Fq) (e : Fin n) (k : Fin 256) : part (wide v) e k = Ntt.elt v e k := by
  rw [part, wide_lt v (by omega), Ntt.elt]
  exact congrArg v (Fin.ext (by simp [finProdFinEquiv, Nat.add_comm]))
theorem places {len : ℕ} (h : len ∈ Ntt.lens) {e y : ℕ} (he : e < n) (hy : y < 256) :
    256 * e + y < 2 * len * (n * 256 / (2 * len)) ∧ (256 * e + y) % (2 * len) = y % (2 * len) ∧
    (256 * e + y) / (2 * len) % (128 / len) = y / (2 * len) ∧ (¬ y % (2 * len) < len → 256 * e + y - len = 256 * e + (y - len)) := by
  rcases Ntt.mem_lens h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
def up (len : ℕ) : (ℕ → Fq) → ℕ → Fq := layerFn len (n * 256 / (2 * len))
  (fun b x y => x + y * Ntt.zetas (128 / len + b % (128 / len))) fun b x y => x - y * Ntt.zetas (128 / len + b % (128 / len))
def down (len : ℕ) : (ℕ → Fq) → ℕ → Fq := layerFn len (n * 256 / (2 * len))
  (fun _ x y => x + y) fun b x y => (y - x) * Ntt.zetas (256 / len - 1 - b % (128 / len))
theorem part_up {len : ℕ} (h : len ∈ Ntt.lens) (f : ℕ → Fq) {e y : ℕ} (he : e < n) (hy : y < 256) :
    part (up (n := n) len f) e y = Ntt.fwd len (part f e) y := by
  obtain ⟨p1, p2, p3, p4⟩ := places h he hy
  rw [part, up, layerFn, if_pos p1, p2, p3, Ntt.fwd]
  split_ifs with c
  · simp only [part, Nat.add_assoc]; ring
  · simp only [part, p4 c]; ring
theorem part_down {len : ℕ} (h : len ∈ Ntt.lens) (f : ℕ → Fq) {e y : ℕ} (he : e < n) (hy : y < 256) :
    part (down (n := n) len f) e y = Ntt.inv len (part f e) y := by
  obtain ⟨p1, p2, p3, p4⟩ := places h he hy
  rw [part, down, layerFn, if_pos p1, p2, p3, Ntt.inv]
  split_ifs with c
  · simp only [part, Nat.add_assoc]
  · simp only [part, p4 c]; ring
theorem eval_up {len : ℕ} (h : len ∈ Ntt.lens) (f : ℕ → Fq) {e i : ℕ} (he : e < n) (hi : i < 256) :
    Ntt.blockEval len (part (up (n := n) len f) e) i = Ntt.blockEval (2 * len) (part f e) i := by
  rw [Ntt.blockEval_congr (List.mem_cons_of_mem _ h) (fun y hy => part_up h f he hy) hi, Ntt.blockEval_fwd h _ hi]
theorem twice_mem {len : ℕ} (h : len ∈ Ntt.lens) : 2 * len ∈ 256 :: Ntt.lens := by
  rcases Ntt.mem_lens h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
theorem eval_down {len : ℕ} (h : len ∈ Ntt.lens) (f : ℕ → Fq) {e i : ℕ} (he : e < n) (hi : i < 256) :
    Ntt.blockEval (2 * len) (part (down (n := n) len f) e) i = 2 * Ntt.blockEval len (part f e) i := by
  rw [Ntt.blockEval_congr (twice_mem h) (fun y hy => part_down h f he hy) hi, Ntt.blockEval_inv h _ hi]
theorem part_place (f : ℕ → Fq) (c : Fin (n * 256)) : part f c.divNat c.modNat = f c := by
  rw [part]; exact congrArg f (Nat.div_add_mod c 256)

theorem elt_of (g : Fin n → Fin 256 → Fq) (e : Fin n) : Ntt.elt (fun c => g c.divNat c.modNat) e = g e := funext fun k => by
  have h := finProdFinEquiv.symm_apply_apply (e, k)
  rw [finProdFinEquiv_symm_apply, Prod.mk.injEq] at h
  simp only [Ntt.elt, h.1, h.2]
theorem elt_nttVec (v : Vec n Fq) (e : Fin n) : Ntt.elt (nttVec v) e = Ntt.ntt (Ntt.elt v e) :=
  elt_of (fun e => Ntt.ntt (Ntt.elt v e)) e
theorem elt_place (v : Vec n Fq) (c : Fin (n * 256)) : Ntt.elt v c.divNat c.modNat = v c :=
  congrArg v (finProdFinEquiv.apply_symm_apply c)
theorem app_eq (A : Mat) (v : Vec 5 Fq) :
    inttVec (fun c => ∑ j, Ntt.elt (nttVec v) j c.modNat * Ntt.ntt (A c.divNat j) c.modNat) = A.app v := funext fun c => by
  rw [inttVec, elt_of fun r k => ∑ j, Ntt.elt (nttVec v) j k * Ntt.ntt (A r j) k, ← elt_place (A.app v), ← Ntt.applies]
  refine congrFun (congrArg Ntt.intt (funext fun k => ?_)) _
  simp only [elt_nttVec, Finset.sum_apply, Pi.mul_apply, mul_comm]
theorem scale_eq (c : Fin 256 → ℤ) (v : Vec n Fq) :
    inttVec (fun x => nttVec v x * Ntt.ntt (fun k => (c k : Fq)) x.modNat) = scale c v := funext fun x => by
  have e := elt_of (n := n) (fun r k => Ntt.ntt (Ntt.elt v r) k * Ntt.ntt (fun k => (c k : Fq)) k) x.divNat
  refine (congrFun (congrArg Ntt.intt e) _).trans ?_
  exact congrFun (Ntt.intt_eq (by rw [Ntt.carries, mul_comm]; rfl)) _
end Refine.MoulinMajorityFull.Fips

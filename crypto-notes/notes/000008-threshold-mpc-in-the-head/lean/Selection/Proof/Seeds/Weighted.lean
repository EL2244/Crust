import Selection.Proof.Seeds.Filled
import Selection.Proof.Ratio.Bound
/-! The ideal world, weighted by the event that the hidden calls hold, is the real world. -/
namespace Selection.Seeds.Core
open Faest Selection.Ratio
open Faest.Prog hiding pure bind
variable {O : Sig} {lam s m : Nat} {labT : Labels lam s 2} {labΛ : Labels lam s m} {α β : Type}

theorem expect_pick (p : P0 α) (c : α) (g : α → Rat) : p.expect (fun x => ind (x = c) * g x) = mass p c * g c := by
  rw [mass_eq, ← expect_mul_right]
  congr 1; funext x
  by_cases h : x = c
  · rw [h]
  · simp [ind_false h]

theorem two_pow_mul_inv (n : Nat) : (1 : Rat) / 2 ^ n * 2 ^ n = 1 := by
  have := two_pow_pos n; grind

/-- The root, the opening and the hidden calls of one tree. -/
def joint (labT : Labels lam s 2) (labΛ : Labels lam s m) (salt : BitVec s) (t : Paths)
    (f : BitVec lam → Opening lam m → List (Call lam lam) → Rat) : Rat :=
  (fill t).expect fun F => F.top.expect fun a => (F.calls labT labΛ salt a).expect fun H => f a F.opening H

theorem top_leaf (v) (o : Blocks lam m) : (Filled.leaf v o).top = bits lam := rfl
theorem top_node (v) (l r : Filled lam m) : (Filled.node v l r).top = bits lam := rfl
theorem top_free (l r : Filled lam m) : (Filled.free l r).top = bits lam := rfl

theorem joint_two {salt} (l r : Paths) (f : BitVec lam → BitVec lam → Opening lam m → List (Call lam lam) →
      BitVec lam → Opening lam m → List (Call lam lam) → Rat) :
    ((fill l).expect fun (Fl : Filled lam m) => (fill r).expect fun (Fr : Filled lam m) => (bits lam).expect fun k =>
      Fl.top.expect fun a => Fr.top.expect fun b => (Fl.calls labT labΛ salt a).expect fun Hl =>
        (Fr.calls labT labΛ salt b).expect fun Hr => f k a Fl.opening Hl b Fr.opening Hr) =
    (bits lam).expect fun k => joint labT labΛ salt l fun a ol Hl => joint labT labΛ salt r (f k a ol Hl) := by
  unfold joint
  rw [expect_comm (bits lam)]
  congr 1; funext Fl
  rw [expect_comm (fill r)]
  congr 1; funext k
  rw [expect_comm (fill r)]
  congr 1; funext a
  rw [expect_comm (Fl.calls labT labΛ salt a)]
  congr 1; funext Fr
  rw [expect_comm (Fl.calls labT labΛ salt a)]

theorem weight_single (E : Cipher lam lam) (k x y H) :
    weight E (⟨k, x, y⟩ :: H) = ind (y = E.enc k x) * 2 ^ lam * weight E H := by
  simp only [weight, holds_cons, ind_and, List.length_cons, Nat.mul_add, pow_add', Nat.mul_one, eq_comm (a := y)]
  grind

theorem weight_nil (E : Cipher lam lam) : weight E [] = 1 := by
  simp [weight, ind_true (show E.Holds [] from fun _ h => nomatch h)]

theorem weight_zip (E : Cipher lam lam) (k) (xs o : Blocks lam m) :
    weight E (List.zipWith (fun x y => ⟨k, x, y⟩) xs.toList o.toList) =
      ind (o = xs.map (E.enc k)) * 2 ^ (lam * m) := by
  unfold weight
  congr 1
  · apply ind_congr
    constructor
    · intro h
      ext i hi
      have := h ⟨k, xs[i], o[i]⟩ (List.mem_iff_getElem.2 ⟨i, by simpa using hi, by simp⟩)
      simp only at this
      simp [this]
    · rintro rfl c hc
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hc
      simp
  · simp

theorem expect_bits_pick (c : BitVec lam) (g : BitVec lam → Rat) :
    (bits lam : P0 _).expect (fun x => ind (x = c) * 2 ^ lam * g x) = g c := by
  simp only [Rat.mul_assoc]
  rw [expect_pick, mass_bits, ← Rat.mul_assoc, two_pow_mul_inv, Rat.one_mul]

variable {C : CipherIn O lam lam} {T : Keyed O lam s 2} {Λ : Keyed O lam s m}

theorem joint_weight (E : Cipher lam lam) (hΛ : Encrypts C Λ labΛ) (salt) (t : Paths)
    (hT : t.inner ≠ [] → Encrypts C T labT) (g : BitVec lam → Opening lam m → Rat) :
    joint labT labΛ salt t (fun a o H => weight E H * g a o) =
      (bits lam).expect fun k => (withFns (C.fns E) (walk T Λ salt t k)).expect (g k) := by
  induction t generalizing g with
  | opened v => simp [joint, fill, expect_bind, Filled.top, Filled.calls, Filled.opening, walk, weight_nil]
  | leaf v =>
    simp only [joint, fill, expect_bind, expect_pure, Filled.top, Filled.calls, Filled.opening, walk, bind_eq,
      withFns_bind, hΛ E, pure_eq, withFns_pure, weight_zip]
    rw [expect_comm]
    congr 1; funext k
    simp only [Rat.mul_assoc]
    rw [expect_pick, mass_vec (mass_bits lam), pow_div, ← Rat.mul_assoc, two_pow_mul_inv, Rat.one_mul]
  | node v l r il ir =>
    have hT' := hT (by simp [Paths.inner])
    have := joint_two (labT := labT) (labΛ := labΛ) (salt := salt) l r fun k a ol Hl b or Hr =>
      weight E (⟨k, (labT salt v)[0], a⟩ :: ⟨k, (labT salt v)[1], b⟩ :: (Hl ++ Hr)) * g k (ol ++ or)
    simp only [joint, fill, expect_bind, expect_pure, top_node, Filled.calls, Filled.opening]
    rw [this]
    congr 1; funext k
    have e1 (a ol Hl) := ir (fun _ => hT') fun b or => weight E Hl *
      (ind (a = E.enc k (labT salt v)[0]) * 2 ^ lam * (ind (b = E.enc k (labT salt v)[1]) * 2 ^ lam * g k (ol ++ or)))
    have e2 : (fun a ol Hl => joint labT labΛ salt r fun b or Hr =>
        weight E (⟨k, (labT salt v)[0], a⟩ :: ⟨k, (labT salt v)[1], b⟩ :: (Hl ++ Hr)) * g k (ol ++ or)) =
        fun a ol Hl => weight E Hl * (ind (a = E.enc k (labT salt v)[0]) * (2 : Rat) ^ lam *
          (withFns (C.fns E) (walk T Λ salt r (E.enc k (labT salt v)[1]))).expect fun or => g k (ol ++ or)) := by
      funext a ol Hl
      have := e1 a ol Hl
      simp only [expect_mul_left, expect_bits_pick] at this
      rw [← this]
      congr 1; funext b or Hr
      simp only [weight_single, weight_append]; grind
    rw [e2, il fun _ => hT']
    simp only [expect_mul_left, expect_bits_pick, walk, bind_eq, withFns_bind, hT' E, pure_eq, expect_bind, expect_pure,
      withFns_pure, Vector.getElem_map]
  | free l r il ir =>
    have := joint_two (labT := labT) (labΛ := labΛ) (salt := salt) l r fun k a ol Hl b or Hr =>
      weight E (Hl ++ Hr) * g k (ol ++ or)
    simp only [joint, fill, expect_bind, expect_pure, top_free, Filled.calls, Filled.opening]
    rw [this]
    congr 1; funext k
    have e2 : (fun (_ : BitVec lam) ol Hl => joint labT labΛ salt r fun _ or Hr => weight E (Hl ++ Hr) * g k (ol ++ or)) =
        fun _ ol Hl => weight E Hl * (bits lam).expect fun b =>
          (withFns (C.fns E) (walk T Λ salt r b)).expect fun or => g k (ol ++ or) := by
      funext a ol Hl
      have := ir (fun h => hT (by simp [Paths.inner, h])) fun _ or => weight E Hl * g k (ol ++ or)
      simp only [expect_mul_left] at this
      rw [← this]
      congr 1; funext b or Hr
      simp only [weight_append]; grind
    rw [e2, il fun h => hT (by simp [Paths.inner, h])]
    simp only [walk, bind_eq, withFns_bind, pure_eq, expect_bind, expect_pure, withFns_pure, withFns_bits]

def shownOf (vs : List (Session lam s m)) : List (BitVec s × Opening lam m) := vs.map fun v => (v.1, v.2.opening)

theorem expect_hiddenAll_cons (v : Session lam s m) (vs) (g : List (Call lam lam) → Rat) :
    (hiddenAll labT labΛ (v :: vs)).expect g = v.2.top.expect fun a => (v.2.calls labT labΛ v.1 a).expect fun H =>
      (hiddenAll labT labΛ vs).expect fun H' => g (H ++ H') := by
  simp [hiddenAll, mapList, expect_bind]

theorem all_weight (E : Cipher lam lam) (hΛ : Encrypts C Λ labΛ) (ts : List Paths)
    (hT : ∀ t ∈ ts, t.inner ≠ [] → Encrypts C T labT) (G : List (BitVec s × Opening lam m) → Rat) :
    (drawAll ts).expect (fun vs => (hiddenAll labT labΛ vs).expect (weight E) * G (shownOf vs)) =
      (mapList (fun t => withFns (C.fns E) (treeReal T Λ t)) ts).expect G := by
  induction ts generalizing G with
  | nil => simp [drawAll, mapList, hiddenAll, expect_bind, weight_nil, shownOf]
  | cons t ts ih =>
    have ih := fun G => ih (fun t h => hT t (List.mem_cons_of_mem _ h)) G
    simp only [mapList, expect_bind, expect_pure, ← ih]
    simp only [expect_bind, expect_pure, treeReal, bind_eq, withFns_bind, withFns_bits, pure_eq, withFns_pure]
    unfold drawAll
    simp only [mapList, expect_bind, expect_pure]
    congr 1; funext salt
    rw [← joint_weight E hΛ salt t (hT t List.mem_cons_self) fun _ o => _]
    simp only [joint, expect_hiddenAll_cons, weight_append, expect_mul_left, expect_mul_right, shownOf, List.map_cons,
      Rat.mul_assoc]

/-! The shown values are uniform. -/

theorem expect_mapList_append (f : α → P0 β) (l l' : List α) (g : List β → Rat) :
    (mapList f (l ++ l')).expect g = (mapList f l).expect fun a => (mapList f l').expect fun b => g (a ++ b) := by
  induction l generalizing g with
  | nil => simp [mapList]
  | cons x l ih => simp [mapList, expect_bind, ih]

theorem expect_fill (t : Paths) (g : Opening lam m → Rat) :
    (fill t).expect (fun F => g F.opening) = (uniformOpening t).expect g := by
  have two (l r : Paths) (il : ∀ g : Opening lam m → Rat, (fill l).expect (fun F => g F.opening) = (uniformOpening l).expect g)
      (ir : ∀ g : Opening lam m → Rat, (fill r).expect (fun F => g F.opening) = (uniformOpening r).expect g)
      (g : Opening lam m → Rat) :
      ((fill l).expect fun a => (fill r).expect fun b => g (a.opening ++ b.opening)) =
      (mapList (fun v => (bits lam).bind fun z => .pure (v, z)) (l.cover ++ r.cover)).expect fun z =>
        (mapList (fun v => (vec (bits lam) m).bind fun o => .pure (v, o)) (l.leaves ++ r.leaves)).expect fun o =>
          g ⟨z, o⟩ := by
    rw [il fun a => (fill r).expect fun b => g (a ++ b.opening)]
    simp only [fun a => ir fun b => g (a ++ b), uniformOpening, bind_eq, pure_eq, expect_bind, expect_pure,
      expect_mapList_append]
    congr 1; funext z
    rw [expect_comm]; rfl
  induction t generalizing g with
  | opened v => simp [fill, uniformOpening, Paths.cover, Paths.leaves, mapList, expect_bind, Filled.opening]
  | leaf v => simp [fill, uniformOpening, Paths.cover, Paths.leaves, mapList, expect_bind, Filled.opening]
  | node v l r il ir =>
    simpa [fill, uniformOpening, Paths.cover, Paths.leaves, expect_bind, Filled.opening] using two l r il ir g
  | free l r il ir =>
    simpa [fill, uniformOpening, Paths.cover, Paths.leaves, expect_bind, Filled.opening] using two l r il ir g

theorem expect_drawAll (ts : List Paths) (G : List (BitVec s × Opening lam m) → Rat) :
    (drawAll ts).expect (fun vs => G (shownOf vs)) = (mapList treeIdeal ts).expect G := by
  induction ts generalizing G with
  | nil => rfl
  | cons t ts ih =>
    simp only [mapList, expect_bind, expect_pure, treeIdeal, bind_eq, pure_eq, ← expect_fill]
    unfold drawAll
    simp only [mapList, expect_bind, expect_pure]
    congr 1; funext salt; congr 1; funext F
    exact ih fun l => G ((salt, F.opening) :: l)

end Selection.Seeds.Core

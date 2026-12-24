import Selection.Proof.Seeds.HashedTree
/-! The ideal world, weighted by the event that the hidden calls and the pairs hold, is the real world. -/
namespace Selection.Seeds.Hashed
open Faest Selection.Ratio Core
open Faest.Prog hiding pure bind
variable {O : Sig} {lam s b w nb : Nat} {labT : Labels lam s 2} {labΛ : Labels lam s nb}

theorem weightO_nil (H : Table lam s b w) : weightO H [] = 1 := by
  simp [weightO, ind_true (show Holds H [] from fun _ h => nomatch h)]

theorem weightO_append (H : Table lam s b w) (G G') : weightO H (G ++ G') = weightO H G * weightO H G' := by
  have : Holds H (G ++ G') ↔ Holds H G ∧ Holds H G' := List.forall_mem_append
  simp only [weightO, ind_congr this, ind_and, List.length_append, Nat.mul_add, pow_add']
  grind

theorem weightO_single (H : Table lam s b w) (x y) : weightO H [(x, y)] = ind (y = H x) * 2 ^ (lam * w) := by
  simp [weightO, Holds, eq_comm]

noncomputable def weightBoth (H : Table lam s b w) (E : Cipher lam lam) (x : Both lam s b w) : Rat := weight E x.1 * weightO H x.2

theorem weightBoth_append (H : Table lam s b w) (E) (x y : Both lam s b w) :
    weightBoth H E (x.1 ++ y.1, x.2 ++ y.2) = weightBoth H E x * weightBoth H E y := by
  simp only [weightBoth, weight_append, weightO_append]; grind

variable (b labT labΛ) in
def joint (salt : BitVec s) (t : Paths) (f : BitVec lam → Opening lam (w + nb) → Both lam s b w → Rat) : Rat :=
  (fill t).expect fun F => F.top.expect fun a => (both b labT labΛ salt F a).expect fun H => f a F.opening H

theorem joint_two {salt} (l r : Paths) (f : BitVec lam → BitVec lam → Opening lam (w + nb) → Both lam s b w →
      BitVec lam → Opening lam (w + nb) → Both lam s b w → Rat) :
    ((fill l).expect fun (Fl : Filled lam (w + nb)) => (fill r).expect fun (Fr : Filled lam (w + nb)) =>
      (bits lam).expect fun k => Fl.top.expect fun x => Fr.top.expect fun y => (both b labT labΛ salt Fl x).expect fun Hl =>
        (both b labT labΛ salt Fr y).expect fun Hr => f k x Fl.opening Hl y Fr.opening Hr) =
    (bits lam).expect fun k => joint b labT labΛ salt l fun a ol Hl => joint b labT labΛ salt r (f k a ol Hl) := by
  unfold joint
  rw [expect_comm (bits lam)]
  congr 1; funext Fl
  rw [expect_comm (fill r)]
  congr 1; funext k
  rw [expect_comm (fill r)]
  congr 1; funext a
  rw [expect_comm (both b labT labΛ salt Fl a)]
  congr 1; funext Fr
  rw [expect_comm (both b labT labΛ salt Fl a)]

theorem expect_blocks_pick {m : Nat} (c : Blocks lam m) (g : Blocks lam m → Rat) :
    (vec (bits lam) m : P0 _).expect (fun x => ind (x = c) * 2 ^ (lam * m) * g x) = g c := by
  simp only [Rat.mul_assoc]
  rw [expect_pick, mass_vec (mass_bits lam), pow_div, ← Rat.mul_assoc, two_pow_mul_inv, Rat.one_mul]

variable {R : OracleIn O lam s b w} {T : Keyed O lam s 2} {Λ : Keyed O lam s (w + nb)}

theorem joint_weight (H E) (hΛ : R.Commits Λ labΛ) (salt) (t : Paths)
    (hT : t.inner ≠ [] → Encrypts (R.cipher H) T labT) (g : BitVec lam → Opening lam (w + nb) → Rat) :
    joint b labT labΛ salt t (fun a o x => weightBoth H E x * g a o) =
      (bits lam).expect fun k => (withFns (R.fns H E) (walk T Λ salt t k)).expect (g k) := by
  induction t generalizing g with
  | opened v =>
    simp [joint, fill, expect_bind, Filled.top, both, Filled.opening, walk, weightBoth, weight_nil, weightO_nil]
  | leaf v =>
    simp only [joint, fill, expect_bind, expect_pure, Filled.top, both, Filled.opening, walk, bind_eq,
      withFns_bind, hΛ H E, pure_eq, withFns_pure, weightBoth, weight_zip, weightO_single]
    rw [expect_comm]
    congr 1; funext k
    simp only [expect_split, head_append, tail_append, Rat.mul_assoc (ind _ * 2 ^ (lam * nb)), expect_blocks_pick]
  | node v l r il ir =>
    have hT' : ∀ k salt v, withFns (R.fns H E) (T k salt v) = .pure ((labT salt v).map (E.enc k)) :=
      hT (by simp [Paths.inner]) E
    have hT'' := hT (by simp [Paths.inner])
    have := joint_two (b := b) (labT := labT) (labΛ := labΛ) (salt := salt) l r fun k x ol Hl y or Hr =>
      weightBoth H E (⟨k, (labT salt v)[0], x⟩ :: ⟨k, (labT salt v)[1], y⟩ :: (Hl.1 ++ Hr.1), Hl.2 ++ Hr.2) * g k (ol ++ or)
    simp only [joint, fill, expect_bind, expect_pure, top_node, both, Filled.opening]
    rw [this]
    congr 1; funext k
    have e1 (x ol Hl) := ir (fun _ => hT'') fun y or => weightBoth H E Hl *
      (ind (x = E.enc k (labT salt v)[0]) * 2 ^ lam * (ind (y = E.enc k (labT salt v)[1]) * 2 ^ lam * g k (ol ++ or)))
    have e2 : (fun x ol (Hl : Both lam s b w) => joint b labT labΛ salt r fun y or Hr =>
        weightBoth H E (⟨k, (labT salt v)[0], x⟩ :: ⟨k, (labT salt v)[1], y⟩ :: (Hl.1 ++ Hr.1), Hl.2 ++ Hr.2) * g k (ol ++ or)) =
        fun x ol Hl => weightBoth H E Hl * (ind (x = E.enc k (labT salt v)[0]) * (2 : Rat) ^ lam *
          (withFns (R.fns H E) (walk T Λ salt r (E.enc k (labT salt v)[1]))).expect fun or => g k (ol ++ or)) := by
      funext x ol Hl
      have := e1 x ol Hl
      simp only [expect_mul_left, expect_bits_pick] at this
      rw [← this]
      congr 1; funext y or Hr
      simp only [weightBoth, weight_single, weight_append, weightO_append]; grind
    rw [e2, il fun _ => hT'']
    simp only [expect_mul_left, expect_bits_pick, walk, bind_eq, withFns_bind, hT', pure_eq, expect_bind, expect_pure,
      withFns_pure, Vector.getElem_map]
  | free l r il ir =>
    have := joint_two (b := b) (labT := labT) (labΛ := labΛ) (salt := salt) l r fun k _ ol Hl _ or Hr =>
      weightBoth H E (Hl.1 ++ Hr.1, Hl.2 ++ Hr.2) * g k (ol ++ or)
    simp only [joint, fill, expect_bind, expect_pure, top_free, both, Filled.opening]
    rw [this]
    congr 1; funext k
    have e2 : (fun (_ : BitVec lam) ol (Hl : Both lam s b w) => joint b labT labΛ salt r fun _ or Hr =>
        weightBoth H E (Hl.1 ++ Hr.1, Hl.2 ++ Hr.2) * g k (ol ++ or)) =
        fun _ ol Hl => weightBoth H E Hl * (bits lam).expect fun y =>
          (withFns (R.fns H E) (walk T Λ salt r y)).expect fun or => g k (ol ++ or) := by
      funext a ol Hl
      have := ir (fun h => hT (by simp [Paths.inner, h])) fun _ or => weightBoth H E Hl * g k (ol ++ or)
      simp only [expect_mul_left] at this
      rw [← this]
      congr 1; funext y or Hr
      simp only [weightBoth_append]; grind
    rw [e2, il fun h => hT (by simp [Paths.inner, h])]
    simp only [walk, bind_eq, withFns_bind, pure_eq, expect_bind, expect_pure, withFns_pure, withFns_bits]

theorem all_weight (H E) (hΛ : R.Commits Λ labΛ) (ts : List Paths)
    (hT : ∀ t ∈ ts, t.inner ≠ [] → Encrypts (R.cipher H) T labT) (G : List (BitVec s × Opening lam (w + nb)) → Rat) :
    (drawAll ts).expect (fun vs => (hiddenBoth b labT labΛ vs).expect (weightBoth H E) * G (shownOf vs)) =
      (mapList (fun t => withFns (R.fns H E) (treeReal T Λ t)) ts).expect G := by
  induction ts generalizing G with
  | nil => simp [drawAll, mapList, hiddenBoth, weightBoth, weight_nil, weightO_nil, shownOf]
  | cons t ts ih =>
    have ih := fun G => ih (fun t h => hT t (List.mem_cons_of_mem _ h)) G
    simp only [mapList, expect_bind, expect_pure, ← ih]
    simp only [expect_bind, expect_pure, treeReal, bind_eq, withFns_bind, withFns_bits, pure_eq, withFns_pure]
    unfold drawAll
    simp only [mapList, expect_bind, expect_pure]
    congr 1; funext salt
    rw [← joint_weight H E hΛ salt t (hT t List.mem_cons_self) fun _ o => _]
    simp only [joint, hiddenBoth, expect_bind, expect_pure, weightBoth_append, expect_mul_left, expect_mul_right, shownOf,
      List.map_cons, Rat.mul_assoc]

end Selection.Seeds.Hashed

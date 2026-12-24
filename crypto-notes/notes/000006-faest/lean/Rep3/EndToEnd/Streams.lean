import Rep3.Spec.Streams
import Rep3.EndToEnd.QuantumActs
import Rep3.EndToEnd.BatchCoins
import Faest.Proof.IdealSwapB
/-! The theorems of `Rep3/Spec/Streams.lean`. -/
namespace Faest
open List (range)

namespace Prog
variable {S : Sig} {α β : Type} {w : S.Q → Nat} {n m : Nat}

theorem Spends.mono {a : Prog S α} (h : a.Spends w n) (l : n ≤ m) : a.Spends w m := by
  induction a generalizing n m with
  | pure => trivial
  | unif j k ih => exact fun i => ih i (h i) l
  | query q k ih => exact ⟨Nat.le_trans h.1 l, fun r => ih r (h.2 r) (by omega)⟩

theorem Spends.bind_on {P : α → Prop} {a : Prog S α} {f : α → Prog S β} (h : a.Spends w n) (hP : All P a)
    (hf : ∀ x, P x → (f x).Spends w m) : (a.bind f).Spends w (n + m) := by
  induction a generalizing n with
  | pure a => exact (hf a hP).mono (by omega)
  | unif j k ih => exact fun i => ih i (h i) (hP i)
  | query q k ih => exact ⟨Nat.le_trans h.1 (by omega), fun r => (ih r (h.2 r) (hP r)).mono (by have := h.1; omega)⟩

theorem Spends.bind {a : Prog S α} {f : α → Prog S β} (h : a.Spends w n) (hf : ∀ x, (f x).Spends w m) : (a.bind f).Spends w (n + m) :=
  h.bind_on (P := fun _ => True) (all_of_forall (fun _ => trivial) _) fun x _ => hf x

theorem Spends.map {a : Prog S α} (h : a.Spends w n) (f : α → β) : (a.bind fun x => .pure (f x)).Spends w n :=
  h.bind (m := 0) fun _ => trivial

theorem spends_ask (q : S.Q) : (ask q).Spends w (w q) := ⟨Nat.le_refl _, fun _ => trivial⟩

theorem spends_mapList {f : α → Prog S β} {l : List α} (h : ∀ x, (f x).Spends w n) : (mapList f l).Spends w (n * l.length) := by
  induction l with
  | nil => trivial
  | cons a l ih => exact ((h a).bind fun _ => ih.map _).mono (by rw [List.length_cons, Nat.mul_succ]; omega)

theorem AtMost.spends {a : Prog S α} (h : a.AtMost (fun _ => true) 0) : a.Spends w 0 := by
  induction a with
  | pure => trivial
  | unif j k ih => exact fun i => ih i (h i)
  | query q k ih => exact absurd h.1 (by decide)

theorem Spends.square {a : Prog S α} (h : a.Spends w n) : a.Spends (w · ^ 2) (n ^ 2) := by
  induction a generalizing n with
  | pure => trivial
  | unif j k ih => exact fun i => ih i (h i)
  | query q k ih =>
    refine ⟨Nat.pow_le_pow_left h.1 2, fun r => (ih r (h.2 r)).mono ?_⟩
    obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le h.1
    simp only [Nat.add_sub_cancel_left, Nat.pow_two, Nat.add_mul, Nat.mul_add]; omega

end Prog

namespace Rep3.E2E
open Prog hiding pure bind
open Ideal Ideal.Swap Batching

theorem QLift.shadow_spends {S : Sig} {m d α} {w : S.Q → Nat} {p : QProg S m d α} {n} : (QLift.shadow p).Spends w n ↔ p.Spends w n := by
  induction p generalizing n with
  | measure b k ih =>
    simp only [QLift.shadow, Prog.Spends, QProg.Spends, ih]
    exact ⟨fun h r => by cases r; exact h 1; exact h 0, fun h _ => h _⟩
  | _ => simp [QLift.shadow, Prog.Spends, QProg.Spends, *]

theorem spendsAddsUp : SpendsAddsUp := by
  refine ⟨fun S α p A => ?_, fun w l n => ?_, by decide, by decide⟩
  · induction A with
    | pure => exact fun _ => Iff.rfl
    | unif j k ih => exact fun n => forall_congr' fun i => ih i n
    | query q k ih => intro n; by_cases h : p q <;> simp [Spends, AtMost, h, ih]
  · intro A
    have sum : ∀ (l : List Nat) n {β} (f : List Unit → β),
        ((mapList (fun k => (ask (S := Streams) k).bind fun _ => .pure ()) l).bind fun x => .pure (f x)).Spends w n ↔ (l.map w).sum ≤ n := by
      intro l
      induction l with
      | nil => exact fun _ _ _ => ⟨fun _ => Nat.zero_le _, fun _ => trivial⟩
      | cons a l ih =>
        intro n β f
        have := ih (n - w a) fun x => f (() :: x)
        simp only [mapList, ask, bind_assoc', query_bind, pure_bind', Spends, List.map_cons, List.sum_cons] at this ⊢
        exact ⟨fun h => by have := this.1 (h.2 (0 : BitVec a)); have := h.1; omega, fun h => ⟨by omega, fun _ => this.2 (by omega)⟩⟩
    have sum : A.Spends w n ↔ (l.map w).sum ≤ n := by simpa only [bind_pure', id] using sum l n id
    exact ⟨sum, fun m d => by rw [← QLift.shadow_spends, QLift.shadow_ofProg]; exact sum⟩

namespace Blocks

/-- The first `n` bits of a list of blocks. -/
def glue (n : Nat) (ys : List Block) : BitVec n := bvOfFn n fun k => (ys.getD (k / 128) 0).getLsbD (k % 128)

theorem drawUnif_mean (xs : List Block) (g) : (drawUnif xs).expect g = mean xs.length g := by
  induction xs generalizing g with
  | nil => rfl
  | cons x xs ih =>
    simp only [drawUnif] at ih
    simp only [drawUnif, mapList, expect_bind, expect_pure, expect_bits, ih, List.length_cons, mean]

theorem mean_glue (n) (g : BitVec n → Rat) : mean (blocks n) (fun ys => g (glue n ys)) = avg g := by
  have r : Reg fun v : Vector Block (blocks n) => glue (128 * blocks n) v.toList :=
    Reg.of_inj_card (by simp [Nat.pow_mul]) fun a b h => Vector.ext fun i hi => bv_ext fun k hk => by
      have := congrArg (·.getLsbD (128 * i + k)) h
      have e : (128 * i + k) / 128 = i ∧ (128 * i + k) % 128 = k ∧ 128 * i + k < 128 * blocks n := by omega
      simpa [glue, e, hi] using this
  have le : n ≤ 128 * blocks n := by unfold blocks; omega
  rw [mean_vec, ← (Reg.setWidth le).comp r]
  refine avg_congr fun v => congrArg g (bv_ext fun k hk => ?_)
  simp [glue, hk, Nat.lt_of_lt_of_le hk le]

theorem inputs_nodup {N counter} (h : InjectiveBelow N counter) {b} (l : b ≤ N) (s : Block) : ((range b).map (s ^^^ counter ·)).Nodup :=
  List.pairwise_map.2 (List.Pairwise.imp_of_mem (fun {i j} hi hj ne e => ne (h i j (by have := List.mem_range.1 hi; omega)
    (by have := List.mem_range.1 hj; omega) ((BitVec.xor_right_inj s).1 e))) (List.nodup_range (n := b)))

theorem perm_eq (counter n) (g : BitVec n → Rat) : (permStreams counter n).expect g =
    avg fun s : Block => (drawPerm ((range (blocks n)).map (s ^^^ counter ·))).expect fun ys => g (glue n ys) := by
  simp only [permStreams, drawPerm, bind_eq, pure_eq, expect_bind, expect_pure, expect_bits, glue]

def price (W : Nat) : Rat := 1 / (1 - W / 2 ^ 128)

theorem one_le {counter n} (h : InjectiveBelow (2 ^ 64) counter) (hn : squared n < 2 ^ 128) {g : BitVec n → Rat} (hg : ∀ x, 0 ≤ g x) :
    (permStreams counter n).expect g ≤ price (squared n) * (bits n).expect g := by
  have b : blocks n < 2 ^ 64 := Nat.lt_of_not_le fun l => by
    have := Nat.pow_le_pow_left l 2
    unfold squared at hn; omega
  have p : ratio (blocks n) ^ (blocks n * 1) ≤ price (squared n) := by
    have e : 1 * blocks n * blocks n = squared n := by rw [squared, Nat.one_mul, Nat.pow_two]
    have := ratio_le (b := blocks n) (n := blocks n) (qs := 1) (e ▸ hn)
    rwa [Ctx.gammaHidden, e] at this
  rw [perm_eq, expect_bits, ← avg_const (α := Block) (_ * _)]
  refine avg_mono fun s => Rat.le_trans (draw_le (n := blocks n) (inputs_nodup h (Nat.le_of_lt b) s) (by simp) (.inr (by omega)) fun _ => hg _) ?_
  rw [drawUnif_mean, List.length_map, List.length_range, mean_glue]
  exact Rat.mul_le_mul_of_nonneg_right (by simpa using p) (avg_nonneg hg)

theorem inv_spec {x : Rat} (h : x < 1) : 0 < 1 / (1 - x) ∧ 1 / (1 - x) * (1 - x) = 1 := by
  rw [Rat.div_def, Rat.one_mul]
  exact ⟨Rat.inv_pos.2 (by grind), Rat.inv_mul_cancel _ (by grind)⟩

theorem price_mul {a W : Nat} (l : a ≤ W) (h : W < 2 ^ 128) : 0 ≤ price a ∧ 1 ≤ price W ∧ price a * price (W - a) ≤ price W := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le l
  have c := cast_lt h
  have a0 : (0 : Rat) ≤ a := Rat.natCast_nonneg
  have b0 : (0 : Rat) ≤ b := Rat.natCast_nonneg
  simp only [price, Nat.add_sub_cancel_left, Rat.natCast_add] at c ⊢
  have ⟨p1, e1⟩ := inv_spec (x := a / 2 ^ 128) (by grind)
  have ⟨p2, e2⟩ := inv_spec (x := b / 2 ^ 128) (by grind)
  have ⟨p3, e3⟩ := inv_spec (x := (a + b) / 2 ^ 128) (by grind)
  have x0 : (0 : Rat) ≤ a / 2 ^ 128 := by grind
  have y0 : (0 : Rat) ≤ b / 2 ^ 128 := by grind
  have s : ((a : Rat) + b) / 2 ^ 128 = a / 2 ^ 128 + b / 2 ^ 128 := by grind
  rw [s] at p3 e3 ⊢
  generalize (a : Rat) / 2 ^ 128 = x at *
  generalize (b : Rat) / 2 ^ 128 = y at *
  generalize 1 / (1 - x) = u at *
  generalize 1 / (1 - y) = v at *
  generalize 1 / (1 - (x + y)) = z at *
  have h1 := Rat.mul_nonneg (Rat.le_of_lt p3) (Rat.add_nonneg x0 y0)
  have h2 := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt p1) (Rat.le_of_lt p2)) (Rat.le_of_lt p3)) (Rat.mul_nonneg x0 y0)
  have h3 : z - u * v = u * v * z * (x * y) := by grind
  exact ⟨Rat.le_of_lt p1, by grind, by grind⟩

end Blocks
open Blocks

theorem distinctBlocks : DistinctBlocks := by
  intro counter D' W inj h lt
  simp only [prob_eq]
  have hg (b : Bool) := ind_nonneg (b = true)
  show _ ≤ price W * _
  induction D' generalizing W with
  | pure a =>
    have := Rat.mul_le_mul_of_nonneg_right (price_mul (Nat.le_refl W) lt).2.1 (hg a)
    rwa [Rat.one_mul] at this
  | unif j k ih =>
    simp only [lift_unif, expect_unif, ← avg_mul_left]
    exact avg_mono fun i => ih i W (h i) lt
  | query n k ih =>
    obtain ⟨p0, -, p⟩ := price_mul h.1 lt
    simp only [lift_query, expect_bind]
    refine Rat.le_trans (one_le inj (Nat.lt_of_le_of_lt h.1 lt) fun _ => expect_nonneg _ hg) (Rat.le_trans
      (Rat.mul_le_mul_of_nonneg_left (expect_mono _ fun r => ih r _ (h.2 r) (by omega)) p0) ?_)
    rw [expect_mul_left, ← Rat.mul_assoc]
    exact Rat.mul_le_mul_of_nonneg_right p (expect_nonneg _ fun _ => expect_nonneg _ hg)

theorem absorb {w x p u : Rat} (w0 : 0 ≤ w) (u0 : 0 ≤ u) (h : p ≤ 1 / (1 - (2 ^ 116 : Nat) / 2 ^ 128) * u) :
    max 0 (w * x - (1 + 1 / 2 ^ 11) * (w * u)) ≤ max 0 (w * x - w * p) := by
  have a := Rat.le_trans h (Rat.mul_le_mul_of_nonneg_right (show _ ≤ (1 + 1 / 2 ^ 11 : Rat) by decide +kernel) u0)
  have := Rat.mul_le_mul_of_nonneg_left a w0
  simp only [Rat.max_def]; split <;> split <;> grind

theorem perm_le {counter} {D' : Prog Streams Bool} (inj : InjectiveBelow (2 ^ 64) counter)
    (h : D'.Spends squared (2 ^ 116) ∨ D'.Spends blocks (2 ^ 58)) :
    (D'.lift (S := Streams) (permStreams counter)).prob ≤ 1 / (1 - (2 ^ 116 : Nat) / 2 ^ 128) * (D'.lift (S := Streams) bits).prob :=
  distinctBlocks counter D' _ inj (h.elim id fun h => h.square) (by decide)

theorem prob_nonneg' (p : Prog Sig.empty Bool) : 0 ≤ p.prob := expect_nonneg _ fun _ => by split <;> decide

theorem slackAbsorbs : SlackAbsorbs := fun _ _ inj h => by
  simpa only [Rat.one_mul, advCtr, advPerm] using absorb (w := 1) (by decide) (prob_nonneg' _) (perm_le inj h)

namespace Blocks

theorem avg_outside {u : List Block} (h : u.Nodup) : avg (fun a => ind (a ∉ u)) = 1 - u.length / 2 ^ 128 := by
  induction u with
  | nil => simp [ind, avg_const]; grind
  | cons x u ih =>
    have ⟨a, b⟩ := List.nodup_cons.1 h
    have e : avg (fun y => ind (y ∉ x :: u) + ind (y = x)) = avg fun y => ind (y ∉ u) := avg_congr fun y => by
      by_cases c : y = x <;> simp [ind, c, a] <;> grind
    rw [avg_add, avg_ind_eq, ih b] at e
    simp only [card_bitVec, Rat.natCast_pow, List.length_cons, Rat.natCast_add] at e ⊢
    grind

theorem mean_nonneg {k} {F : List Block → Rat} (h : ∀ l, 0 ≤ F l) : 0 ≤ mean k F := by
  induction k generalizing F with
  | zero => exact h _
  | succ k ih => exact avg_nonneg fun _ => ih fun _ => h _

theorem mean_const (k) (c : Rat) : mean k (fun _ : List Block => c) = c := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [mean, ih, avg_const]

theorem mean_mul (k) (c : Rat) (F : List Block → Rat) : mean k (fun l => c * F l) = c * mean k F := by
  induction k generalizing F with
  | zero => rfl
  | succ k ih => simp only [mean, ih, avg_mul_left]

/-- `k` uniform blocks avoid `u` with probability at most `1 / (1 + k |u| / 2^128)`. -/
theorem avoid {u : List Block} (h : u.Nodup) (k : Nat) : (1 + k * (u.length / 2 ^ 128)) * mean k (fun ys => ind (∀ y ∈ ys, y ∉ u)) ≤ 1 := by
  induction k with
  | zero => simp [mean, ind]
  | succ k ih =>
    have e : mean (k + 1) (fun ys => ind (∀ y ∈ ys, y ∉ u)) = (1 - u.length / 2 ^ 128) * mean k fun ys => ind (∀ y ∈ ys, y ∉ u) := by
      simp only [mean, List.forall_mem_cons, ind_and, mean_mul, avg_mul_right, avg_outside h]
    have n := mean_nonneg (k := k) fun ys => ind_nonneg (∀ y ∈ ys, y ∉ u)
    have x0 : (0 : Rat) ≤ u.length / 2 ^ 128 := by have : (0 : Rat) ≤ u.length := Rat.natCast_nonneg; grind
    rw [e, Rat.natCast_add]
    generalize (u.length : Rat) / 2 ^ 128 = x at *
    have := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg x0 x0) (Rat.add_nonneg (Rat.natCast_nonneg (a := k)) (show (0 : Rat) ≤ 1 by decide))) n
    grind

theorem split_glue {n} {ys : List Block} (h : ys.length = n) : ((range n).map fun j => (glue (128 * n) ys).extractLsb' (128 * j) 128) = ys :=
  List.ext_getElem (by simp [h]) fun j _ hj => bv_ext fun k hk => by
    have e : (128 * j + k) / 128 = j ∧ (128 * j + k) % 128 = k ∧ 128 * j + k < 128 * n := by omega
    simp [glue, e, hk, hj]

theorem lose {counter} (m : Nat) (inj : InjectiveBelow (m + m) counter) :
    ((allDistinct (m + m)).lift (S := Streams) (permStreams counter)).prob = 1 ∧
      (1 + m * (m / 2 ^ 128)) * ((allDistinct (m + m)).lift (S := Streams) bits).prob ≤ 1 := by
  have b : blocks (128 * (m + m)) = m + m := by unfold blocks; omega
  simp only [allDistinct, prob_eq, lift_query, lift_pure, expect_bind, expect_pure, decide_eq_true_eq]
  constructor
  · rw [perm_eq, b]
    refine (avg_congr fun s => ?_).trans (avg_const 1)
    rw [drawPerm, expect_bind]
    refine (expect_congr_on (all_asks _ [] (by simpa using inputs_nodup inj (Nat.le_refl _) s) .nil) fun r hr => ?_).trans (expect_const _ 1)
    rw [expect_pure, split_glue (by simpa using hr.2), ind_true (by simpa using hr.1)]
  · rw [expect_bits, ← mean_glue, b, ← mean_mul]
    refine Rat.le_trans (mean_mono (G := fun ys => (1 + m * (m / 2 ^ 128)) * ind ys.Nodup) fun ys h => by rw [split_glue h]; exact Rat.le_refl) ?_
    rw [mean_add]
    refine Rat.le_trans (mean_mono (G := fun _ => 1) fun x hx => ?_) (by rw [mean_const]; exact Rat.le_refl)
    have p : (0 : Rat) ≤ 1 + m * (m / 2 ^ 128) := by
      have a : (0 : Rat) ≤ m := Rat.natCast_nonneg
      have := Rat.mul_nonneg a (show (0 : Rat) ≤ m / 2 ^ 128 by grind)
      grind
    by_cases nd : x.Nodup
    · have := avoid nd m
      rw [hx, ← mean_mul] at this
      exact Rat.le_trans (mean_mono fun y _ => Rat.mul_le_mul_of_nonneg_left
        (ind_mono fun h z hz hz' => (List.nodup_append.1 h).2.2 z hz' z hz rfl) p) this
    · refine Rat.le_trans (mean_mono (G := fun _ => 1) fun y _ => ?_) (by rw [mean_const]; exact Rat.le_refl)
      rw [ind_false fun h => nd (List.nodup_append.1 h).1, Rat.mul_zero]; decide

end Blocks

theorem binary_injective {n} (h : n ≤ 2 ^ 128) : InjectiveBelow n (BitVec.ofNat 128) := fun i j a b e => by
  have := congrArg BitVec.toNat e
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le a h), Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le b h)] at this

theorem half {x : Rat} (h : 2 * x ≤ 1) : x ≤ 1 / 2 := by grind

theorem longStreamsLose : LongStreamsLose := by
  refine ⟨binary_injective (by decide), fun counter inj => ?_⟩
  have e : 2 ^ 65 = 2 ^ 64 + 2 ^ 64 := by decide
  rw [e] at inj ⊢
  have ⟨a, b⟩ := lose (2 ^ 64) inj
  rw [show (1 + ((2 ^ 64 : Nat) : Rat) * (((2 ^ 64 : Nat) : Rat) / 2 ^ 128)) = 2 by decide +kernel] at b
  exact ⟨a, half b⟩

theorem repeatedCounterShows : RepeatedCounterShows := fun c => by
  simp only [allDistinct, prob_eq, lift_query, lift_pure, expect_bind, expect_pure, decide_eq_true_eq]
  constructor
  · simp only [ctrStreams, expect_bind, expect_pure, expect_bits]
    refine (avg_congr fun s => ind_false ?_).trans (avg_const 0)
    have e : bvOfFn (128 * 2) (ctrStream (fun _ => c) s) = glue (128 * 2) (List.replicate 2
        (aes 128 (s.extractLsb' 0 128) (s.extractLsb' 128 128 ^^^ c))) := bv_ext fun k hk => by
      have : k / 128 < 2 := by omega
      simp only [glue, getLsbD_bvOfFn, ctrStream, List.getD_eq_getElem?_getD, List.getElem?_replicate, this, ite_true, Option.getD_some]
    rw [e, split_glue List.length_replicate]; simp
  · rw [perm_eq]
    refine (avg_congr fun s => ?_).trans (avg_const 0)
    rw [drawPerm, expect_bind, show (range (blocks (128 * 2))).map (fun _ => s ^^^ c) = [s ^^^ c, s ^^^ c] from rfl]
    refine (expect_congr_on (P := fun r => ∃ y, r.1 = [y, y]) ?_ fun r ⟨y, e⟩ => ?_).trans (expect_const _ 0)
    · show All _ (asks _ _)
      rw [asks_cons]
      refine (all_lazyPerm_fresh rfl (by decide)).bind fun r h => ?_
      rw [asks_cons, h.2, lazyPerm_hit (y := r.1) (by simp)]
      exact ⟨r.1, rfl⟩
    · rw [expect_pure, e, split_glue (n := 2) rfl, ind_false (by simp)]

end Rep3.E2E
end Faest

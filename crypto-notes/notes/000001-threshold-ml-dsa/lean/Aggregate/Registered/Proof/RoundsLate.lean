import Aggregate.Registered.Proof.RoundsFields
import Aggregate.Registered.Proof.RoundsPoints
open Compressed

/-! # The rounds after the second table -/

set_option linter.unusedSectionVars false

noncomputable section
namespace Aggregate.Registered
open Classical Finset Aggregate.Circuit.Rounds.Prot Aggregate.Iop Aggregate.Iop.WordReading Aggregate.Iop.Inner Aggregate.Iop.Inner.FrontProof Aggregate.Iop.OpFrame Aggregate.Flat Aggregate.Flat.DigestRing
open Aggregate.Circuit.Rounds (Prot)
open Aggregate.Circuit.Compact (W)

section
variable {R : Type} [Field R]
theorem deg_extR (N : ℕ) (T : ℕ → R) : Deg 1 (extR N T) := Deg.sum _ fun z _ => (Deg.eqZ N z).mul_const _
theorem cube_pairs (N : ℕ) (T₀ f T₁ g : ℕ → R) : cube (fun x => extR N T₀ x * extR N f x + extR N T₁ x * extR N g x) N 0 =
    ∑ z ∈ range (2 ^ N), (T₀ z * f z + T₁ z * g z) :=
  sum_congr rfl fun z hz => by simp only [extR, sum_eqZ_mix (mem_range.1 hz)]

/-- The weight of entry `z` in the sum over the signers' keys. -/
def onKeys (P : Pub) (hb : ℕ) (xs ph g : ℕ → R) (z : ℕ) : R :=
  (∑ h ∈ range (2 ^ hb), eqR hb ph h * g (z % 64 + 64 * h)) * ∑ j ∈ range P.s, if P.index j = z / 64 then eqR P.n xs j else 0
theorem onKeys_sum {P : Pub} (hP : ∀ j < P.s, P.index j < 2 ^ P.n) (hb : ℕ) (xs ph g f : ℕ → R) :
    ∑ z ∈ range (2 ^ (P.n + 6)), onKeys P hb xs ph g z * f z = ∑ j ∈ range P.s, eqR P.n xs j *
      ∑ l ∈ range 64, (∑ h ∈ range (2 ^ hb), eqR hb ph h * g (l + 64 * h)) * f (l + 64 * P.index j) := by
  rw [show 2 ^ (P.n + 6) = 64 * 2 ^ P.n by ring, sum_split]
  have e : ∀ i ∈ range (2 ^ P.n), ∑ l ∈ range 64, onKeys P hb xs ph g (l + 64 * i) * f (l + 64 * i) =
      ∑ j ∈ range P.s, if P.index j = i then eqR P.n xs j *
        ∑ l ∈ range 64, (∑ h ∈ range (2 ^ hb), eqR hb ph h * g (l + 64 * h)) * f (l + 64 * i) else 0 := fun i _ => by
    rw [sum_congr rfl fun l hl => by
      have := mem_range.1 hl
      rw [onKeys, show (l + 64 * i) % 64 = l by omega, show (l + 64 * i) / 64 = i by omega, mul_sum, sum_mul], sum_comm]
    refine sum_congr rfl fun j _ => ?_
    split_ifs
    · rw [mul_sum]; exact sum_congr rfl fun l _ => by ring
    · simp
  rw [sum_congr rfl e, sum_comm]
  exact sum_congr rfl fun j hj => by rw [sum_ite_eq, if_pos (mem_range.2 (hP j (mem_range.1 hj)))]
theorem entries_ext {P : Pub} (hP : ∀ j < P.s, P.index j < 2 ^ P.n) (hb : ℕ) (xs ph g x : ℕ → R) {t : ℕ} (γ : R) (w : Fin t → R) :
    (∑ i ∈ range (2 ^ (6 + hb)), eqR (6 + hb) (cat 6 x ph) i * g i) *
      (∑ j ∈ range P.s, eqR P.n xs j * eqR P.n (fun k => x (6 + k)) (P.index j)) +
      ∑ i, γ ^ (i.val + 1) * pw (P.n + 6) (w i) x =
    extR (P.n + 6) (fun z => onKeys P hb xs ph g z + ∑ i, γ ^ (i.val + 1) * w i ^ z) x := by
  simp only [extR, mul_add, sum_add_distrib, pw_eq_sum]
  congr 1
  · rw [sum_congr rfl fun z _ => mul_comm (eqZ _ x z) _, onKeys_sum hP, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [pow_add, sum_split, sum_comm, mul_left_comm, sum_mul]
    refine congrArg _ (sum_congr rfl fun l hl => ?_)
    have := eqZ_two 6 P.n x (P.index j) (mem_range.1 hl)
    rw [add_comm P.n, show eqZ (6 + P.n) x (l + 64 * P.index j) = _ from this, sum_mul, sum_mul]
    refine sum_congr rfl fun h _ => ?_
    rw [show eqR (6 + hb) (cat 6 x ph) (l + 2 ^ 6 * h) = _ from eqZ_cat 6 hb x ph h (mem_range.1 hl)]
    simp only [eqR, eqZ]; ring
  · simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
theorem spread (n : ℕ) (a g : ℕ → R) : ∑ z ∈ range (2 ^ (n + 6)), (if z % 16 = 0 then a (z / 16) else 0) * g z =
    ∑ y ∈ range (2 ^ (n + 2)), a y * g (16 * y) := by
  rw [show 2 ^ (n + 6) = 16 * 2 ^ (n + 2) by ring, sum_split]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_eq_single 0 (fun l hl ne => by have := mem_range.1 hl; rw [if_neg (by omega), zero_mul]) (by simp)]
  simp
theorem records_ext (n : ℕ) (s : R) (a x : ℕ → R) : extR (n + 6) (fun z => if z % 16 = 0 then s * a (z / 16) else 0) x =
    s * ∑ y ∈ range (2 ^ (n + 2)), a y * eqR (n + 6) x (16 * y) := by
  rw [extR, sum_congr rfl fun z _ => mul_comm (eqZ _ _ z) _, spread n (fun y => s * a y), mul_sum]
  exact sum_congr rfl fun _ _ => mul_assoc _ _ _

/-- One field's share of the later rounds: a false claim before the queries leaves a false first claim of the rounds. -/
theorem start_false {Ω : Type} [Fintype Ω] [Nonempty Ω] {d : Ω → R} {ε : ℚ} (hd : ∀ v, chance {ω | d ω = v} ≤ ε)
    {pt : ℕ → R} (hp : Set.InjOn pt (Set.Iio (8192 * 1023))) (n t : ℕ) (f f' wt a g : ℕ → R) (cr cv S : R)
    (h : ¬ (cr = ∑ z ∈ range (2 ^ (n + 6)), wt z * f' z ∧ cv = S * ∑ y ∈ range (2 ^ (n + 2)), a y * g y)) :
    chance {q : (Fin t → Word) × Ω | cr + ∑ i, d q.2 ^ (i.val + 1) *
      (∑ z ∈ range (2 ^ (n + 6)), f' z * pt (position (q.1 i)) ^ z) + d q.2 ^ (t + 1) * cv =
      cube (fun x => extR (n + 6) (fun z => wt z + ∑ i, d q.2 ^ (i.val + 1) * pt (position (q.1 i)) ^ z) x * extR (n + 6) f x +
        extR (n + 6) (fun z => if z % 16 = 0 then d q.2 ^ (t + 1) * S * a (z / 16) else 0) x *
          extR (n + 6) (fun z => g (z / 16)) x) (n + 6) 0} ≤ miss n ^ t + (t + 1) * ε := by
  refine le_trans (chance_mono fun q hq => ?_) (gap_chance hd hp n t f f' wt cr (cv - S * ∑ y ∈ range (2 ^ (n + 2)), a y * g y)
    ((not_and_or.1 h).imp_right sub_ne_zero.2))
  rw [Set.mem_setOf_eq, cube_pairs, sum_add_distrib, spread n (fun y => d q.2 ^ (t + 1) * S * a y)] at hq
  simp only [add_mul, sum_add_distrib, sum_mul, Nat.mul_div_cancel_left _ (show 0 < 16 by norm_num), mul_assoc, ← mul_sum] at hq
  rw [sum_comm] at hq
  simp only [Set.mem_setOf_eq, sub_mul, sum_sub_distrib, mul_sub, ← mul_sum, mul_comm (f _)] at hq ⊢
  linear_combination hq
theorem start_true (n : ℕ) {t : ℕ} (γ : R) (w : Fin t → R) (f wt a g : ℕ → R) (cr cv S : R)
    (h : cr = ∑ z ∈ range (2 ^ (n + 6)), wt z * f z) (h' : cv = S * ∑ y ∈ range (2 ^ (n + 2)), a y * g y) :
    cr + ∑ i, γ ^ (i.val + 1) * (∑ z ∈ range (2 ^ (n + 6)), f z * w i ^ z) + γ ^ (t + 1) * cv =
      cube (fun x => extR (n + 6) (fun z => wt z + ∑ i, γ ^ (i.val + 1) * w i ^ z) x * extR (n + 6) f x +
        extR (n + 6) (fun z => if z % 16 = 0 then γ ^ (t + 1) * S * a (z / 16) else 0) x *
          extR (n + 6) (fun z => g (z / 16)) x) (n + 6) 0 := by
  rw [cube_pairs, sum_add_distrib, spread n (fun y => γ ^ (t + 1) * S * a y), h, h']
  simp only [add_mul, sum_add_distrib, sum_mul, Nat.mul_div_cancel_left _ (show 0 < 16 by norm_num), mul_assoc, ← mul_sum]
  rw [sum_comm]
  simp only [← mul_sum, mul_comm (f _)]
end

variable {F G : Type} [Field F] [Field G] [Algebra (ZMod 8380417) F] [Algebra (ZMod p) G] {A : Flat.Ext F} {B : Flat.Ext G}
  {P : Pub} {L : Keys} {z c : ℕ → ℕ → W} {κ : ℚ}

theorem sizes (h : P.Ok) : 8 ≤ P.e ∧ P.e + P.r = P.n + 6 ∧ 6 ≤ P.n ∧ P.n ≤ 14 ∧ 4 ≤ P.r ∧ 68 ≤ P.top ∧ P.s ≤ 2 ^ P.n := by
  have := h.1
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
  exact ⟨by unfold Pub.e; omega, by unfold Pub.e; omega, by omega, by omega, by omega, by omega,
    (Nat.le_add_right _ _).trans h.2.2.1⟩

/-- The sums of a slot row. -/
def sums (A : Flat.Ext F) (B : Flat.Ext G) (P : Pub) (L : Keys) (z : ℕ → ℕ → W) (o : Mid F G) (y t : ℕ) : ℕ :=
  ∑ j ∈ range 256, ∑ l ∈ range 64, if (P.flat L).data z j y l then P.onSlots A B o (64 * j + l) t else 0
theorem node_zero (hP : P.Ok) (L : Keys) (u : Out F G) (xh y t : ℕ) :
    (P.rows A B u).node z c 0 xh y t = sums A B P L z u.toMid (xh + 2 ^ (P.e - 4) * y) t := by
  obtain ⟨h1, h2, h3, -⟩ := sizes hP
  have e1 : P.r + (P.e - 4) - 4 = P.n + 2 - 4 := by omega
  have e2 : (P.flat L).high = 2 := by show P.n + 4 - (P.n + 2) = 2; omega
  simp only [Rows.node, Rows.bit, Rows.power, sums, Flat.Pub.data, e2, if_true, Pub.rows, e1]
  rfl
theorem recorded (hP : P.Ok) (L : Keys) {u : Out F G} (h : (P.rows A B u).Summed z c) (dA : A.d = 9) (dB : B.d = 5) {y : ℕ}
    (hy : y < 2 ^ (P.n + 2)) : kept (bitF A) c y = A.of (sums A B P L z u.toMid y) ∧
      kept (bitG B) c y = B.of fun t => sums A B P L z u.toMid y (9 + t) := by
  obtain ⟨h1, h2, -⟩ := sizes hP
  have pos : 0 < 2 ^ (P.e - 4) := by positivity
  have lt : y / 2 ^ (P.e - 4) < 2 ^ P.r := by
    rw [Nat.div_lt_iff_lt_mul pos, ← pow_add]; exact hy.trans_eq (congrArg _ (by omega))
  have one (t) (ht : t < 14) : (P.rows A B u).node z c 2 (y % 2 ^ (P.e - 4)) (y / 2 ^ (P.e - 4)) t = sums A B P L z u.toMid y t := by
    rw [← (h _ lt t ht).2 (y % 2 ^ (P.e - 4)) (Nat.mod_lt y pos), node_zero hP L, Nat.mod_add_div]
  have a := node_two (o := P.rows A B u) (z := z) (c := c) (s := id) (of_record_left dA) (y % 2 ^ (P.e - 4)) (y / 2 ^ (P.e - 4))
  have b := node_two (o := P.rows A B u) (z := z) (c := c) (s := (9 + ·)) (of_record_right dB) (y % 2 ^ (P.e - 4))
    (y / 2 ^ (P.e - 4))
  rw [show (P.rows A B u).hx = P.e - 4 from rfl, Nat.mod_add_div] at a b
  exact ⟨a.symm.trans (sum_congr rfl fun t ht => by rw [← one t (by rw [dA, mem_range] at ht; omega)]; rfl),
    b.symm.trans (sum_congr rfl fun t ht => by beta_reduce; rw [← one (9 + t) (by rw [dB, mem_range] at ht; omega)])⟩
theorem summed (hA : A.Ok 8380417 7) (hB : B.Ok p 4) (dA : A.d = 9) (dB : B.d = 5) (xA : A.x ^ 9 = 2) (xB : B.x ^ 5 = 2)
    (hP : P.Ok) {u : Out F G} (h : (P.rows A B u).Summed z c) :
    ∑ y ∈ range (2 ^ P.r), eqR P.r (fun k => u.xz (P.e + k)) y * A.of (u.V y) =
      u.be₀ * extR (P.n + 6) (entry (bitF A) c) u.xz + u.be₁ * extR (P.n + 6) (fun z => kept (bitF A) c (z / 16)) u.xz ∧
    ∑ y ∈ range (2 ^ P.r), eqR P.r (fun k => u.yz (P.e + k)) y * B.of (fun k => u.V y (9 + k)) =
      u.be₀' * extR (P.n + 6) (entry (bitG B) c) u.yz + u.be₁' * extR (P.n + 6) (fun z => kept (bitG B) c (z / 16)) u.yz := by
  obtain ⟨h1, h2, -⟩ := sizes hP
  have e : 4 + (P.e - 4) = P.e := by omega
  have add {R : Type} [Field R] (X : Flat.Ext R) (s : ℕ → ℕ) (hs : ∀ t < X.d, s t < 14) (y) (hy : y < 2 ^ P.r) :
      X.of (fun t => u.V y (s t)) = ∑ xh ∈ range (2 ^ (P.e - 4)), X.of fun t => (P.rows A B u).node z c 1 xh y (s t) := by
    simp only [Ext.of]
    rw [sum_comm]
    exact sum_congr rfl fun t ht => by
      rw [show u.V y (s t) = _ from (h y hy _ (hs t (mem_range.1 ht))).1, Nat.cast_sum, sum_mul]; rfl
  constructor
  · let a (k : ℕ) : F := if k < 2 ^ P.e then u.be₀ * eqR P.e u.xz k
      else u.be₁ * eqR (P.e - 4) (fun k => u.xz (4 + k)) (k - 2 ^ P.e)
    have f (x k : ℕ) : A.of (fun t => (P.rows A B u).field x k (id t)) = a x * bitF A k :=
      of_field_left dA xA _ x k (hA.2.2.1 (a x))
    have := long_sums (V := fun y => A.of (u.V y)) (a := a) u.xz u.be₀ u.be₁ (P.e - 4) P.r (fun _ => by rw [e]; rfl)
      (entry (bitF A) c) (kept (bitF A) c) fun y hy => (add A id (fun t ht => by rw [dA] at ht; exact ht.trans (by norm_num))
        y hy).trans (sum_congr rfl fun xh _ => node_one f xh y)
    rwa [e, h2] at this
  · let a (k : ℕ) : G := if k < 2 ^ P.e then u.be₀' * eqR P.e u.yz k
      else u.be₁' * eqR (P.e - 4) (fun k => u.yz (4 + k)) (k - 2 ^ P.e)
    have f (x k : ℕ) : B.of (fun t => (P.rows A B u).field x k (9 + t)) = a x * bitG B k :=
      of_field_right dB xB _ x k fun d => by
        rw [← hB.2.2.1 (2 ^ (14 * d) * a x)]
        simp only [Pub.rows, Ext.of, if_neg (show ¬ 1 + d = 0 by omega), Nat.add_sub_cancel_left, a]
    have := long_sums (V := fun y => B.of fun k => u.V y (9 + k)) (a := a) u.yz u.be₀' u.be₁' (P.e - 4) P.r
      (fun _ => by rw [e]; rfl) (entry (bitG B) c) (kept (bitG B) c) fun y hy => (add B (9 + ·)
        (fun t ht => by rw [dB] at ht; omega) y hy).trans (sum_congr rfl fun xh _ => node_one (s := (9 + ·)) f xh y)
    rwa [e, h2] at this

/-- The true folds of the list. -/
def foldF (A : Flat.Ext F) (L : Keys) (o : Mid F G) (z : ℕ) : F :=
  ∑ c ∈ range 148, Pub.foldWeight A o c * algebraMap _ F (L.row (z / 64) (c / 4) (64 * (c % 4) + z % 64))
@[inherit_doc foldF]
def foldG (B : Flat.Ext G) (L : Keys) (o : Mid F G) (z : ℕ) : G := ∑ c ∈ range 64, eqR 6 o.ph' c *
  (algebraMap _ G (L.mat 0 (z / 64) (64 * c + z % 64)) + B.x * algebraMap _ G (L.mat 1 (z / 64) (64 * c + z % 64)))
theorem leaf_folds {n : ℕ} {leaf} (h : L.Tree n leaf) (o : Mid F G) (w : ℕ) :
    ∑ c ∈ range 148, Pub.foldWeight A o c * (field (leaf (position w)) (23 * c) 23 : F) =
      ∑ z ∈ range (2 ^ (n + 6)), foldF A L o z * algebraMap _ F (pointQ (position w)) ^ z ∧
    ∑ c ∈ range 64, eqR 6 o.ph' c * ((field (leaf (position w)) (3404 + 41 * c) 41 : G) +
      B.x * (field (leaf (position w)) (3404 + 41 * (64 + c)) 41 : G)) =
      ∑ z ∈ range (2 ^ (n + 6)), foldG B L o z * algebraMap _ G (pointP (position w)) ^ z := by
  obtain ⟨a, b⟩ := h _ (position_lt w)
  simp only [foldF, foldG, sum_mul]
  constructor <;> rw [sum_comm] <;> refine sum_congr rfl fun c hc => ?_
  · rw [← map_natCast (algebraMap (ZMod 8380417) F), a c (mem_range.1 hc), map_sum, mul_sum]
    exact sum_congr rfl fun _ _ => by rw [map_mul, map_pow, mul_assoc]
  · have b0 := b 0 c (mem_range.1 hc)
    have b1 := b 1 c (mem_range.1 hc)
    simp only [Fin.val_zero, Fin.val_one, mul_zero, zero_add, mul_one] at b0 b1
    rw [← map_natCast (algebraMap (ZMod p) G), ← map_natCast (algebraMap (ZMod p) G), b0, b1, map_sum, map_sum, mul_sum,
      ← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun _ _ => by simp only [map_mul, map_pow]; ring
theorem true_iff (hP : P.Ok) (o : Mid F G) : P.True A B L z o ↔
    (o.cr = ∑ x ∈ range (2 ^ (P.n + 6)), onKeys P 2 o.xs o.ph (onPlace o.ρ o.xu) x * foldF A L o x ∧
      o.cv = 1 * ∑ y ∈ range (2 ^ (P.n + 2)), eqR (P.n + 2) (cat 4 (fun k => o.xu (4 + k)) o.xs) y * A.of (sums A B P L z o y)) ∧
    o.cr' = ∑ x ∈ range (2 ^ (P.n + 6)), onKeys P 6 o.ys o.ph' (onShift o.ρ' o.yu o.yg) x * foldG B L o x ∧
      o.cv' = o.S * ∑ y ∈ range (2 ^ (P.n + 2)), eqR (P.n + 2) (cat 4 (fun k => o.yu (4 + k)) o.ys) y *
        B.of fun t => sums A B P L z o y (9 + t) := by
  have m (l) (hl : l ∈ range 64) (i : ℕ) : (l + 64 * i) / 64 = i ∧ (l + 64 * i) % 64 = l := by
    have := mem_range.1 hl; omega
  rw [onKeys_sum hP.2.2.2, onKeys_sum hP.2.2.2, one_mul]
  refine and_congr (and_congr_left' (Eq.congr_right ?_)) (and_congr_left' (Eq.congr_right ?_)) <;>
    refine sum_congr rfl fun j _ => congrArg _ (sum_congr rfl fun l hl => ?_)
  · rw [foldF, (m l hl _).1, (m l hl _).2]; rfl
  · rw [foldG, (m l hl _).1, (m l hl _).2]; rfl

theorem field_lt (w : ℕ → ℕ) (a : ℕ) : ∀ n, field w a n < 2 ^ n
  | 0 => by simp [field]
  | n + 1 => by
    have := field_lt w a n
    rw [field, sum_range_succ, ← field, pow_succ]
    split_ifs <;> omega
theorem long_lt (hP : P.Ok) (v : (Fin (2 ^ P.r) → Fin 14 → Word) × (Fin ((5 * (P.top - 64) * 2 ^ P.r + 63) / 64) → Word))
    (y k : ℕ) : (point (point v.1 y) k).val + (if 9 ≤ k then 2 ^ 64 * field (fun i => (point v.2 i).val)
      ((P.top - 64) * (5 * y + (k - 9))) (P.top - 64) else 0) < 2 ^ P.top := by
  have t := (sizes hP).2.2.2.2.2.1
  have a := (point (point v.1 y) k).2
  have e : 2 ^ P.top = 2 ^ 64 * 2 ^ (P.top - 64) := by rw [← pow_add]; congr 1; omega
  have := Nat.mul_le_mul_left (2 ^ 64) (Nat.succ_le_of_lt (field_lt (fun i => (point v.2 i).val)
    ((P.top - 64) * (5 * y + (k - 9))) (P.top - 64)))
  rw [e]; split_ifs <;> omega

theorem second_sound (hA : A.Ok 8380417 7) (hB : B.Ok p 4) (dA : A.d = 9) (dB : B.d = 5) (xA : A.x ^ 9 = 2)
    (xB : B.x ^ 5 = 2) (hP : P.Ok) (l₁ : 2 * A.ε ≤ κ) (l₂ : 2 * B.ε ≤ κ) {g : ℕ} {leaf} {o : Mid F G} (hg : g ≤ 56)
    (l₃ : (miss P.n ^ P.tq + (P.tq + 1) * max A.ε B.ε) * Iop.pass g ≤ κ) (hL : L.Tree P.n leaf) (h : ¬ P.True A B L z o) :
    Doomed (ENNReal.ofReal κ) (fun u => (∀ y t, u.V y t < 2 ^ P.top) → (P.rows A B u).Summed z c)
      (ground g (P.Query A B) fun d => P.second A B o d fun i => leaf (position (d.1 i))) := by
  have hA' : A.Ok 8380417 6 := ⟨(by norm_num : 6 ≤ 7).trans hA.1, hA.2⟩
  have hB' : B.Ok p 2 := ⟨(by norm_num : 2 ≤ 4).trans hB.1, hB.2⟩
  have m := (Nat.mod_le g 64).trans hg
  have p0 := (pass_le hg).1
  have short := long_lt hP
  by_cases hr : ∀ y < 2 ^ (P.n + 2), kept (bitF A) c y = A.of (sums A B P L z o y) ∧
    kept (bitG B) c y = B.of fun t => sums A B P L z o y (9 + t)
  swap
  · have m0 : 0 ≤ miss P.n ^ P.tq + (P.tq + 1) * max A.ε B.ε := add_nonneg (pow_nonneg (miss_nonneg _) _)
      (mul_nonneg (by positivity) (((chance_nonneg _).trans (hA.2.2.2.2 0)).trans (le_max_left _ _)))
    refine doomed_ground_of m ∅ (chance_empty.trans_le m0) l₃ fun d _ => ?_
    unfold Pub.second
    refine Doomed.bind (fun t _ v => ?_) (doomed_of_false _ _)
    refine doomed_check.2 fun _ => doomed_check.2 fun _ => doomed_ret.2 fun hR => hr fun y hy => ?_
    exact recorded hP L (hR (short v)) dA dB hy
  rw [true_iff hP, not_and_or] at h
  rcases h with h | h
  · rw [← sum_congr rfl fun y hy => congrArg _ (hr y (mem_range.1 hy)).1] at h
    refine doomed_ground_of m _ ((start_false (d := fun w : (Fin A.draws → Word) × (Fin B.draws → Word) => A.draw w.1)
      (fun v => (chance_fst {w | A.draw w = v}).trans_le (hA.2.2.2.2 v)) (pt := fun x => algebraMap _ F (pointQ x))
      ((algebraMap (ZMod 8380417) F).injective.comp_injOn pointQ_inj) P.n P.tq (entry (bitF A) c) _ _ _ _ _ _ _ h).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left (le_max_left _ B.ε) (by positivity)) _)) l₃ fun d hd => ?_
    unfold Pub.second
    refine Doomed.bind (fun t ht v => ?_)
      (both_left hA' (by simp) (by simpa [passing] using l₁) (fits_plain (((deg_extR _ _).mul (deg_extR _ _)).add
        ((deg_extR _ _).mul (deg_extR _ _)))) (P.n + 6) _ fun e => hd (by
          simp only [(leaf_folds (B := B) hL o _).1] at e; exact e))
    refine doomed_check.2 fun e => doomed_check.2 fun _ => doomed_ret.2 fun hR => ht ?_
    have := (summed hA hB dA dB xA xB hP (hR (short v))).1
    dsimp only at this
    rw [cube_zero, ← e, this, ← entries_ext hP.2.2.2 2, records_ext, mul_one]
    simp only [map_pow]
    rfl
  · rw [← sum_congr rfl fun y hy => congrArg _ (hr y (mem_range.1 hy)).2] at h
    refine doomed_ground_of m _ ((start_false (d := fun w : (Fin A.draws → Word) × (Fin B.draws → Word) => B.draw w.2)
      (fun v => chance_snd_le (fun _ => {w | B.draw w = v}) ((chance_nonneg _).trans (hB.2.2.2.2 v)) fun _ => hB.2.2.2.2 v)
      (pt := fun x => algebraMap _ G (pointP x)) ((algebraMap (ZMod p) G).injective.comp_injOn pointP_inj) P.n P.tq
      (entry (bitG B) c) _ _ _ _ _ _ _ h).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left (le_max_right A.ε _) (by positivity)) _)) l₃ fun d hd => ?_
    unfold Pub.second
    refine Doomed.bind (fun t ht v => ?_)
      (both_right hB' (by simp) l₂ _ (fits_plain (((deg_extR _ _).mul (deg_extR _ _)).add
        ((deg_extR _ _).mul (deg_extR _ _)))) (P.n + 6) _ fun e => hd (by
          simp only [(leaf_folds (A := A) hL o _).2] at e; exact e))
    refine doomed_check.2 fun _ => doomed_check.2 fun e => doomed_ret.2 fun hR => ht ?_
    have := (summed hA hB dA dB xA xB hP (hR (short v))).2
    dsimp only at this
    rw [cube_zero, ← e, this, ← entries_ext hP.2.2.2 6, records_ext]
    simp only [map_pow]
    rfl

end Aggregate.Registered

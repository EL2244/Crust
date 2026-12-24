import Aggregate.Circuit.Proof.Chi.RingInst
import Aggregate.Circuit.Proof.Chi.Row
import Aggregate.Circuit.Proof.Fidelity.TreeRounds
import Aggregate.Circuit.Proof.Fidelity.WalkRules
import Aggregate.Circuit.Statement.Bits
import Aggregate.Circuit.Statement.Fidelity.Rows
import Aggregate.Circuit.Statement.Fidelity.Value
import Aggregate.Inner.Proof.Verifier.Mass
import Aggregate.Inner.Statement.Machine
open Aggregate.Iop.Inner

open Finset hiding val

namespace Aggregate.Iop.Fidelity.Rows

open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Fidelity.Tree
open Aggregate.Iop.Inner (hor root2)

variable {K R E : Type} [Field K] [Field R] [Algebra K R] [Field E] [Algebra K E]
  {X : Model K R} {φ : R →ₐ[K] E} {σ : ℕ → K}

theorem foldr_rise (r : E) (m : List (Lc R)) :
    m.foldr (fun x t => r * (t + val φ σ x)) 0 = ∑ i ∈ range m.length, vals φ σ m i * r ^ (i + 1) := by
  induction m with
  | nil => simp
  | cons a l ih =>
    rw [List.foldr_cons, ih, List.length_cons, sum_range_succ', mul_add, mul_sum]
    simp only [V.vals_cons_succ, V.vals_cons_zero]
    congr 1
    · exact sum_congr rfl fun i _ => by ring
    · ring

theorem v_eqClaim (claim q r : Lc R) (m : List (Lc R)) : Spec X σ (eqClaim X.O claim q r m) fun c =>
    val φ σ c = val φ σ claim + val φ σ q * ∑ i ∈ range m.length, vals φ σ m i +
      ∑ i ∈ range m.length, vals φ σ m i * val φ σ r ^ (i + 1) := by
  refine (bindM (V.mul φ _ _) fun a => bindM (spec_turns_val (val φ σ)
    (fun t x => val φ σ r * (t + val φ σ x)) _ m.reverse [] fun b i _ =>
      (V.mul φ _ _).mono fun _ _ h => by rw [h, V.val_add]) fun t => pureM _).mono ?_
  rintro _ - ⟨a, ha, t, ht, rfl⟩
  rw [V.val_add, V.val_add, ha, ht, List.foldl_reverse, V.val_nil, foldr_rise, V.val_sum, V.sum_vals]

theorem foldl_hor (g : E) : ∀ x : List (Lc R),
    x.dropLast.reverse.foldl (fun a y => g * a ^ 2 + val φ σ y) (val φ σ (x.getLastD [])) =
      hor g (x.map (val φ σ))
  | [] => by simp [hor]
  | [a] => by simp [hor]
  | a :: b :: l => by
    have ih := foldl_hor g (b :: l)
    rw [List.dropLast_cons_cons, List.reverse_cons, List.foldl_append, List.map_cons, hor, ← ih, add_comm]
    rfl

theorem v_hornerSq (g : Lc R) (x : List (Lc R)) : Spec X σ (Rows.horner X.O true g x) fun c =>
    val φ σ c = hor (val φ σ g) (x.map (val φ σ)) :=
  (spec_eachFold_val (val φ σ) (fun a y => val φ σ g * a ^ 2 + val φ σ y) _ _ _ fun b y _ =>
    (bindM (V.sq φ b) fun s => bindM (V.mul φ g s) fun m => pureM (add X.O m y)).mono <| by
      rintro _ - ⟨s, hs, m, hm, rfl⟩
      rw [V.val_add, hm, hs]).mono fun _ _ h => h.trans (foldl_hor _ x)

theorem v_horner (g : Lc R) (x : List (Lc R)) : Spec X σ (Rows.horner X.O false g x) fun c =>
    val φ σ c = ∑ i ∈ range x.length, val φ σ g ^ i * vals φ σ x i :=
  (spec_eachFold_val (val φ σ) (fun a y => val φ σ g * a + val φ σ y) _ _ _ fun b y _ =>
    (bindM (pureM b) fun s => bindM (V.mul φ g s) fun m => pureM (add X.O m y)).mono <| by
      rintro _ - ⟨s, rfl, m, hm, rfl⟩
      rw [V.val_add, hm]).mono fun _ _ h => h.trans <|
    (foldl_rise _ x).trans (sum_congr rfl fun _ _ => mul_comm _ _)

theorem v_products (claim : Lc R) (la : ℕ) (m : List (Lc R)) :
    Spec X σ (products X.O claim la m) fun _ => ∏ i ∈ range m.length, vals φ σ m i = val φ σ claim := by
  refine (bindM (V.prodList φ _) fun l => bindM (V.prodList φ _) fun r => V.assertMul φ l r claim).mono ?_
  rintro _ - ⟨l, hl, r, hr, h⟩
  rw [← h, hl, hr, ← List.prod_append, ← List.map_append, List.take_append_drop, V.prod_vals]

def halfOf (f : ℕ → E) (y : E) : ℕ → E := fun i => f (2 * i) + y * (f (2 * i) + f (2 * i + 1))

theorem v_lerps (m : List (Lc R)) (s : Lc R) : Spec X σ (lerps X.O m s) fun w =>
    vals φ σ w = halfOf (vals φ σ m) (val φ σ s) := by
  refine (V.seqList φ [] _ _ (fun x => vals φ σ x 0 + val φ σ s * (vals φ σ x 0 + vals φ σ x 1))
    fun x _ => V.lerp φ _ _ s).mono fun w _ h => ?_
  obtain ⟨h1, h2⟩ := chunks_spec (n := 2) (by norm_num) m.length m le_rfl
  funext i
  by_cases hi : i < (chunks 2 m.length m).length
  · rw [h.2 i hi]; simp only [h2, V.vals_take, V.vals_drop, halfOf]; simp
  · rw [V.vals_past φ (by rw [h.1]; omega), halfOf, V.vals_past φ (by omega), V.vals_past φ (by omega)]
    simp

theorem v_halves (s m : List (Lc R)) : Spec X σ (turns (lerps X.O) s m) fun w =>
    vals φ σ w = s.foldl (fun f x => halfOf f (val φ σ x)) (vals φ σ m) :=
  spec_turns_val (vals φ σ) _ _ s m fun b i _ => v_lerps b i

theorem halves_eq {la : ℕ} (hla : la = 1 ∨ la = 2) {s : List (Lc R)} (hs : s.length = la)
    (f : ℕ → E) : s.foldl (fun f x => halfOf f (val φ σ x)) f 0 =
      ∑ j : Fin (2 ^ la), eqv la (vals φ σ s) j * f j := by
  rw [Fin.sum_univ_eq_sum_range fun j => eqv la (vals φ σ s) j * f j]
  rcases hla with rfl | rfl
  · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hs
    simp [halfOf, eqv, sum_range_succ]; ring
  · obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 hs
    have t : ∀ j b : ℕ, j < 4 → b < 2 → j.testBit b = decide (j / 2 ^ b % 2 = 1) := by
      intro j b hj hb; interval_cases j <;> interval_cases b <;> rfl
    simp [halfOf, eqv, sum_range_succ, prod_range_succ, t]; ring

theorem v_leaves (claim : Lc R) (p : Pt R) (b u : List (Lc R)) :
    Spec X σ (leaves X.O claim p b u) fun _ =>
      ∑ k ∈ range 23, eqv 5 (pv φ σ p) k * vals φ σ b k * vals φ σ u k = val φ σ claim := by
  refine (bindM (V.eqWiresP φ 5 p) fun ek => bindM (V.eachTab φ 23 _
    (fun k => vals φ σ ek k * vals φ σ b k) fun k _ => V.mul φ _ _) fun x =>
      bindM (V.dot φ x u) fun s => V.assertEq φ s claim).mono ?_
  rintro _ - ⟨ek, hek, x, hx, s, ⟨-, hs⟩, h⟩
  rw [← h, hs, hx.1]
  exact sum_congr rfl fun k hk => by
    have := mem_range.1 hk
    rw [hx.2 k this, ← hek.2 k (by omega)]

theorem v_twist (rho q : List (Lc R)) : Spec X σ (twist X.O rho q) fun c => ∀ n, rho.length = n →
    q.length = n → val φ σ c = ∏ k ∈ range n, (vals φ σ q k + vals φ σ rho k) :=
  (V.prod φ _).mono fun _ _ h n h1 h2 => by
    rw [h, List.length_zipWith, h1, h2, min_self]
    exact prod_congr rfl fun k hk => by
      have := mem_range.1 hk
      rw [V.vals_zipWith φ _ _ _ k (by omega) (by omega), V.val_add, V.vals_getElem φ (by omega),
        V.vals_getElem φ (by omega)]

theorem foldl_sq (x : E) (n : ℕ) : (List.range n).foldl (fun z _ => z ^ 2) x = x ^ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.foldl_append, ih]; simp only [List.foldl_cons, List.foldl_nil, ← pow_mul, ← pow_succ]

theorem vals_nots (h : σ (stmt 0) = 1) (l : List (Lc R)) {k : ℕ} (hk : k < l.length) :
    vals φ σ (nots X.O l) k = vals φ σ l k + 1 := by
  rw [nots, V.vals_map_val φ _ (fun a => 1 + a) (V.val_compl φ h) l k hk, add_comm]

theorem v_limbsEnd (ml va claim h h' p0 : Lc R) (d : List (Lc R)) :
    Spec X σ (limbsEnd X.O ml va claim h h' p0 d) fun _ =>
      val φ σ va * Inner.eq1 (val φ σ h) (val φ σ h') * ∑ k ∈ range 23, val φ σ ml ^ k *
        (vals φ σ d k + val φ σ p0 * (vals φ σ d k + vals φ σ d (k + 32))) = val φ σ claim := by
  refine (bindM (V.eachTab φ 23 _ (fun k => vals φ σ d k + val φ σ p0 * (vals φ σ d k +
    vals φ σ d (k + 32))) fun k _ => V.lerp φ _ _ p0) fun t => bindM (v_horner (φ := φ) ml t) fun f =>
      bindM (V.mul φ f _) fun f' => V.assertMul φ va f' claim).mono ?_
  rintro _ h1 ⟨t, ht, f, hf, f', hf', e⟩
  have e' : ∑ k ∈ range 23, val φ σ ml ^ k * vals φ σ t k = ∑ k ∈ range 23, val φ σ ml ^ k *
      (vals φ σ d k + val φ σ p0 * (vals φ σ d k + vals φ σ d (k + 32))) :=
    sum_congr rfl fun k hk => by rw [ht.2 k (mem_range.1 hk)]
  rw [← e, hf', hf, ht.1, V.val_eq1 φ h1, Inner.eq1, e']
  ring

variable [Fintype E]

theorem root2_sq (X : Model K R) (φ : R →ₐ[K] E) (x : E) : root2 x ^ 2 = x := by
  have := V.charP φ X
  obtain ⟨n, -, hn⟩ := FiniteField.card E 2
  have : Fintype.card E / 2 * 2 = Fintype.card E :=
    Nat.div_mul_cancel (hn ▸ dvd_pow_self 2 n.ne_zero)
  rw [root2, ← pow_mul, this, FiniteField.pow_card]

theorem v_roots (q : List (Lc R)) : Spec X σ (each X.O q (sqrtHint X.O)) fun r =>
    r.length = q.length ∧ ∀ k < q.length, vals φ σ r k = root2 (vals φ σ q k) :=
  V.eachList φ [] q _ (fun x => root2 (val φ σ x)) fun x _ =>
    (V.sqrtHint φ x).mono fun _ _ h => (h.2 _ (root2_sq X φ _)).symm

theorem v_twistEnd (g v claim : Lc R) (rho pt : List (Lc R)) :
    Spec X σ (twistEnd X.O g v claim rho pt) fun xp => ∀ n, rho.length = n → pt.length = n →
      hor (val φ σ g) ((List.range 23).map fun i =>
        ∏ k ∈ range n, (root2^[i] (vals φ σ pt k + 1) + vals φ σ rho k)) * val φ σ v ^ 2 ^ 22 =
        val φ σ claim ∧ ∀ k < n, vals φ σ xp k = root2^[22] (vals φ σ pt k + 1) + 1 := by
  let I (done : List ℕ) (x : List (Lc R) × List (Lc R)) : Prop := rho.length = pt.length →
    x.1.length = pt.length ∧
    (∀ k < pt.length, vals φ σ x.1 k = root2^[done.length] (vals φ σ pt k + 1)) ∧
    x.2.map (val φ σ) = (List.range (done.length + 1)).map fun i =>
      ∏ k ∈ range pt.length, (root2^[i] (vals φ σ pt k + 1) + vals φ σ rho k)
  refine (bindM (spec_eachFold_val (val φ σ) (fun z _ => z ^ 2) _ _ v fun b _ _ => V.sq φ b) fun z =>
    bindM (v_twist (φ := φ) rho _) fun t => bindM (spec_eachFold _ I _ _ fun done i rest x _ =>
      (bindM (v_roots (φ := φ) x.1) fun q => bindM (v_twist (φ := φ) rho q) fun t =>
        pureM (q, x.2 ++ [t])).mono ?_) fun w => bindM (v_hornerSq (φ := φ) g w.2) fun om =>
      bindM (V.assertMul φ om z claim) fun _ => pureM _).mono ?_
  · rintro _ - ⟨q, hq, t, ht, rfl⟩ hI e
    obtain ⟨h1, h2, h3⟩ := hI e
    have h4 : ∀ k < pt.length, vals φ σ q k = root2^[done.length + 1] (vals φ σ pt k + 1) :=
      fun k hk => by rw [hq.2 k (by omega), h2 k hk, Function.iterate_succ_apply']
    rw [List.length_append, List.length_singleton]
    refine ⟨hq.1.trans h1, h4, ?_⟩
    rw [List.map_append, h3, List.range_succ (n := done.length + 1), List.map_append, List.map_singleton,
      List.map_singleton, ht _ e (hq.1.trans h1), prod_congr rfl fun k hk => by rw [h4 k (mem_range.1 hk)]]
  · rintro _ h1 ⟨z, hz, t, ht, w, hw, om, hom, -, e, rfl⟩ n hr rfl
    have hn : (nots X.O pt).length = pt.length := List.length_map _
    obtain ⟨h2, h3, h4⟩ := hw (fun _ => ⟨hn, fun k hk => vals_nots h1 pt hk, by
      rw [List.map_singleton, ht _ hr hn, prod_congr rfl fun k hk => by rw [vals_nots h1 pt (mem_range.1 hk)]]
      rfl⟩) hr
    rw [List.length_range] at h3 h4
    refine ⟨by rw [← e, hom, h4, hz, foldl_sq], fun k hk => ?_⟩
    rw [vals_nots h1 _ (by omega), h3 k hk]

end Aggregate.Iop.Fidelity.Rows

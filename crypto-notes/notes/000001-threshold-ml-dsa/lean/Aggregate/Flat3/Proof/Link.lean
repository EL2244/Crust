import Aggregate.Flat3.Statement.Rounds
open Aggregate.Flat Compressed

/-! # Category 3: the link from bits to integers -/

set_option linter.unusedSectionVars false

noncomputable section
namespace Aggregate.Flat3
export Aggregate.Bottom (any_draw ext_cat prod_mdeg wSum_prod split_sum regroup chance_table)
open Classical Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Iop Aggregate.Iop.WordReading Aggregate.Iop.Inner Aggregate.Iop.Inner.Trees Aggregate.Iop.Inner.Sum Aggregate.Iop.Front Aggregate.Iop.Complete Aggregate.Iop.StreamProof Aggregate.Flat
open Aggregate.Bottom (leafQ leafQ_mdeg wSum_leaf)
open Aggregate.Flat.Link (card4)
open Aggregate.Circuit.Compact (W)
open Aggregate.Iop.Fields (K E4)

theorem small (d : ℕ) (hd : d ≤ 2 ^ 53 := by norm_num) : (d : ℚ) / Fintype.card E4 ≤ 1 / 2 ^ 203 := by
  rw [card4, div_le_div_iff₀ (by positivity) (by positivity)]
  have : (d : ℚ) ≤ 2 ^ 53 := by exact_mod_cast hd
  push_cast
  nlinarith

theorem bottom_sound {nr w : ℕ} (h3 : 3 ≤ nr) (h2 : 2 ≤ w) (data : ℕ → ℕ → ℕ → Bool) (H : ℕ → E4) (st : E4 × (ℕ → E4))
    (h : st.1 ≠ ext2 nr (w + 4) (nibbles data H) st.2) :
    Doomed κ (fun o => o.BitHolds nr w data ∧ o.TableHolds w H) (bottom nr w st) :=
  Bottom.sound E4 nr w _ data H st h3 h2 (by exact_mod_cast small 2) h

theorem bind_assoc {A B C : Type} (q : A → Prot B) (r : B → Prot C) :
    ∀ p : Prot A, (p.bind q).bind r = p.bind fun a => (q a).bind r
  | .done none => rfl
  | .done (some _) => rfl
  | .send _ k => congrArg (Prot.send _) (funext fun m => bind_assoc q r (k m))
  | .chal _ μ k => congrArg (Prot.chal _ μ) (funext fun c => bind_assoc q r (k c))
theorem over_append (round : E4 → E4 → Prot (E4 × E4)) : ∀ (a b : List ℕ) (st : E4 × (ℕ → E4)),
    overCoords round (a ++ b) st = (overCoords round a st).bind (overCoords round b)
  | [], _, _ => rfl
  | k :: a, b, st => by
    rw [List.cons_append, overCoords, overCoords, bind_assoc]
    exact congrArg _ (funext fun o => over_append round a b _)
theorem doomed_of_bind {A B : Type} {ε : ENNReal} {R : B → Prop} {q : A → Prot B} :
    ∀ {p : Prot A}, Doomed ε R (p.bind q) → Doomed ε (fun a => ¬ Doomed ε R (q a)) p
  | .done none, _ => trivial
  | .done (some _), h => not_not.2 h
  | .send _ _, h => fun m => doomed_of_bind (h m)
  | .chal _ _ _, h => doomed_chal_of_bad _ h fun _ hc => doomed_of_bind (not_not.1 hc)

section
variable {w : ℕ} {H₁ H₂ : ℕ → E4} {C : Type} [Fintype C] [Nonempty C] {o : BotOut E4}
theorem leaves_any {R : C → Prop} (h : chance {x | R x} ≤ 1 / 2 ^ 203) : Doomed κ R (leaves w H₁ H₂ C o) :=
  doomed_check.2 fun _ => all_bind _ fun _ _ => doomed_check.2 fun _ => any_draw fun _ => all_bind _ fun _ _ =>
    doomed_draw_of {x : E4 × C | R x.2} (chance_snd_le (fun _ => {x | R x}) (by positivity) fun _ => h)
      fun _ hx => doomed_check.2 fun _ => hx

theorem leaves_sound (h : ¬ o.TableHolds w fun l => H₁ l * H₂ l) : Doomed κ (fun _ => True) (leaves w H₁ H₂ C o) := by
  refine doomed_check.2 fun hp => Doomed.bind (fun s hs => ?_)
    (over_sound (eq_sound 4) (leafQ_mdeg w (fun l => H₁ l * H₂ l) o.rb) (small 4) List.nodup_range _ (by
      rw [wSum_leaf _ _ hp]
      exact fun e => h ((div_left_inj' (prod_ne_zero_iff.2 fun k hk => hp k (mem_range.1 hk))).1 e).symm))
  intro v
  refine doomed_check.2 fun hc => ?_
  have hv : v ≠ fun b : Fin 4 => ∑ x ∈ range (2 ^ (w + 4)), eqv (w + 4) s.2 x * (H₁ (4 * x + b) * H₂ (4 * x + b)) :=
    fun e => hs (by
      rw [← hc, e, leafQ, ← Fin.prod_univ_eq_prod_range
        (fun b => 1 + o.rb b * ∑ x ∈ range (2 ^ (w + 4)), eqv (w + 4) s.2 x * (H₁ (4 * x + b) * H₂ (4 * x + b)))])
  refine doomed_draw_of _ ((chance_join_four hv).trans (by exact_mod_cast small 2)) fun y hy => ?_
  have all := over_sound (eq_sound 2) (prod_mdeg (w + 6) H₁ H₂) (small 2) (List.nodup_range (n := w + 6))
    (∑ b : Fin 4, eqv 2 (point y) b * v b, cat 2 (point y) s.2) (by rw [wSum_prod, ext_cat]; exact hy)
  rw [List.range_succ, over_append] at all
  refine Doomed.bind (fun t ht c => ?_) (doomed_of_bind all)
  have last := (not_not.1 ht) c
  refine doomed_draw_of {x : E4 × C | x.1 ∈ {y | t.1 + t.2 (w + 5) * ∑ i, c i + ∑ i, c i * y ^ ((i : ℕ) + 1) =
    ext (w + 6) H₁ (Function.update t.2 (w + 5) y) * ext (w + 6) H₂ (Function.update t.2 (w + 5) y)}} ?_
    fun x hx => doomed_check.2 fun e => absurd e hx
  rw [chance_fst, ← Rat.cast_le (K := ℝ), ← ENNReal.ofReal_le_ofReal_iff (by positivity), ← pr_unif]
  refine le_trans (MeasureTheory.measure_mono ?_) last
  intro y hy hn
  exact hn hy
end

/-! ## The claim on the bits, by slots -/

variable {S : Digested}
theorem sizes (h : S.Ok) : 4 ≤ S.r ∧ S.r ≤ 7 ∧ S.n = S.r - 4 + S.high ∧ S.high ≤ 7 ∧ S.n ≤ 10 ∧ S.s ≤ 2 ^ S.n := by
  have h1 := h.1
  have h2 := h.2.2
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
  unfold Digested.slots at h2
  unfold Pub.high
  omega

theorem onBlock_bits (h : S.Ok) (z : ℕ → ℕ → W) (b : BotOut E4) : OnBlock S.n ⟨cat (S.r - 4) (drop 4 b.row) b.word,
      fun bit i => eqv 10 (cat 4 b.row (drop S.high b.word)) i * eqv 6 b.bit bit, b.value⟩ z ↔
    b.BitHolds S.r S.wide (S.data z) := by
  obtain ⟨h4, -, hn, -⟩ := sizes h
  have := regroup (S.r - 4) S.high b.row b.word fun j i =>
    ∑ l ∈ range 64, eqv 6 b.bit l * if (z j (7168 + i)).getLsbD l then 1 else 0
  rw [← hn, show 4 + (S.r - 4) = S.r by omega] at this
  refine Eq.congr_left (Eq.trans ?_ (this.trans ?_))
  · simp only [mul_sum, mul_assoc]
    rfl
  · simp only [mul_sum, Pub.data, Pub.wide, mul_assoc, add_assoc]

/-! ## The roots -/

variable {F G : Type} [Field F] [Field G] [Algebra (ZMod 8380417) F] [Algebra (ZMod p) G] (A : Flat.Ext F) (B : Flat.Ext G)

/-- The true sums. -/
def sums (S : Digested) (e : ℕ → ℕ → ℕ) (z : ℕ → ℕ → W) (y t : ℕ) : ℕ :=
  ∑ j ∈ range (2 ^ S.wide), ∑ l ∈ range 64, if S.data z j y l then e (64 * j + l) t else 0

theorem root_eq (e : ℕ → ℕ → ℕ) (z : ℕ → ℕ → W) (m : ℕ) (η : ℕ → E4) (y : ℕ) :
    top (S.wide + 4) (nibbles (S.data z) fun l => ∏ t ∈ range m, η t ^ e l t) y 0 =
      ∏ t ∈ range m, η t ^ sums S e z y t := Bottom.root_eq _ _ _ e η y

/-- The weight of a plane over each of the two primes. -/
def most (π : ℕ) : ℕ × ℕ := ((part π).elim 0 (·.2), ((List.range 108).find? fun i => planeAt i = π).elim 0 fun i => 2 ^ (i % 7))
theorem most_sum : ∑ b ∈ range 64, ∑ d ∈ range 4, (most (d + 4 * b)).1 ≤ 2 ^ 27 ∧
    ∑ b ∈ range 64, ∑ d ∈ range 4, (most (d + 4 * b)).2 ≤ 2 ^ 11 := by decide +kernel

theorem sums_of (h : S.Ok) {e : ℕ → ℕ → ℕ} {t : ℕ} (c : ℕ → ℕ) (one : ∀ l, e l t ≤ c (l % 4 + 4 * (l / 2 ^ S.wide)))
    (tot : ∑ b ∈ range 64, ∑ d ∈ range 4, c (d + 4 * b) ≤ 2 ^ 52) (z : ℕ → ℕ → W) (y : ℕ) : sums S e z y t ≤ 2 ^ 63 := by
  obtain ⟨-, -, -, h7, -⟩ := sizes h
  calc _ ≤ ∑ j ∈ range (2 ^ S.wide), ∑ l ∈ range 64, c (l % 4 + 4 * (j / 2 ^ S.high)) := by
        refine sum_le_sum fun j _ => sum_le_sum fun l hl => ?_
        have hl := mem_range.1 hl
        split_ifs
        · refine (one _).trans_eq (congrArg c ?_)
          rw [show (64 * j + l) % 4 = l % 4 by omega, Pub.wide, add_comm S.high, pow_add, ← Nat.div_div_eq_div_mul,
            show (64 * j + l) / 2 ^ 6 = j by omega]
        · exact Nat.zero_le _
    _ = ∑ b ∈ range 64, 2 ^ S.high * (16 * ∑ d ∈ range 4, c (d + 4 * b)) := by
        rw [Pub.wide, sum_pow_add S.high 6]
        refine sum_congr rfl fun b _ => ?_
        rw [sum_congr rfl (g := fun _ => 16 * ∑ d ∈ range 4, c (d + 4 * b)) fun j hj => ?_, sum_const, card_range, smul_eq_mul]
        rw [Nat.mul_add_div (by positivity), Nat.div_eq_of_lt (mem_range.1 hj), add_zero,
          show (64 : ℕ) = 2 ^ (2 + 4) from rfl, sum_pow_add 2 4,
          sum_congr rfl (g := fun _ => ∑ d ∈ range (2 ^ 2), c (d + 4 * b)) fun u _ => sum_congr rfl fun d hd => by
            rw [show (2 ^ 2 * u + d) % 4 = d by have := mem_range.1 hd; omega], sum_const, card_range, smul_eq_mul]
        rfl
    _ ≤ 2 ^ 7 * (16 * 2 ^ 52) := by
        rw [← mul_sum, ← mul_sum]
        exact Nat.mul_le_mul (Nat.pow_le_pow_right two_pos h7) (Nat.mul_le_mul_left _ tot)
    _ = _ := by norm_num

theorem sums_le (h : S.Ok) (hA : A.Ok 8380417 6) (hB : B.Ok p 2) (o : Sums F G) (z : ℕ → ℕ → W) (y t : ℕ) :
    sums S (S.power A B o) z y t ≤ 2 ^ 63 := by
  let c (π : ℕ) : ℕ := if t < A.d then (most π).1 * 2 ^ 23 else (most π).2 * 2 ^ 41
  have one : ∀ l, S.power A B o l t ≤ c (l % 4 + 4 * (l / 2 ^ S.wide)) := fun l => by
    unfold Digested.power c most
    dsimp only
    split_ifs
    · cases part (l % 4 + 4 * (l / 2 ^ S.wide)) with
      | none => exact Nat.zero_le _
      | some a => exact Nat.mul_le_mul_left _ ((hA.2.1 _ _).le.trans (by norm_num))
    · cases (List.range 108).find? fun i => planeAt i = l % 4 + 4 * (l / 2 ^ S.wide) with
      | none => exact Nat.zero_le _
      | some a => exact Nat.mul_le_mul_left _ ((hB.2.1 _ _).le.trans (by norm_num))
    all_goals exact Nat.zero_le _
  have tot : ∑ b ∈ range 64, ∑ d ∈ range 4, c (d + 4 * b) ≤ 2 ^ 52 := by
    simp only [c]
    split_ifs <;> simp only [← sum_mul]
    · exact (Nat.mul_le_mul_right _ most_sum.1).trans (by norm_num)
    · exact (Nat.mul_le_mul_right _ most_sum.2).trans (by norm_num)
  exact sums_of h c one tot z y

theorem chance_ext {Ω : Type} [Fintype Ω] {r y : ℕ} {x : ℚ} (Φ Ψ : Ω → ℕ → E4) (hy : y < 2 ^ r)
    (h : chance {η | Φ η y = Ψ η y} ≤ x) :
    chance {d : Ω × (Fin r → E4) | ext r (Φ d.1) (point d.2) = ext r (Ψ d.1) (point d.2)} ≤ x + r / Fintype.card E4 := by
  refine le_trans (chance_mono fun d hd => Or.inr ?_) (chance_fst_or_snd_le _ (fun η => {τ : Fin r → E4 |
      ∑ i ∈ range (2 ^ r), eqv r (point τ) i * (Φ η i - Ψ η i) = 0}) h (by positivity) fun η hη =>
      chance_table (fun i => Φ η i - Ψ η i) hy (sub_ne_zero.2 hη))
  simp only [Set.mem_setOf_eq, mul_sub, sum_sub_distrib, sub_eq_zero]
  exact hd

theorem chance_roots {m r y t : ℕ} (hm : m ≤ 14) (hr : r ≤ 7) (V V' : ℕ → ℕ → ℕ) (hy : y < 2 ^ r) (ht : t < m)
    (hne : V y t ≠ V' y t) (h : ∀ t, V y t < 2 ^ 64) (h' : ∀ t, V' y t ≤ 2 ^ 63) :
    chance {d : (Fin m → E4) × (Fin r → E4) | ext r (fun i => ∏ t ∈ range m, point d.1 t ^ V i t) (point d.2) =
      ext r (fun i => ∏ t ∈ range m, point d.1 t ^ V' i t) (point d.2)} ≤ (2 ^ 64 + 21) / 2 ^ 256 := by
  have pw : ∀ (η : Fin m → E4) (f : ℕ → ℕ), ∏ t ∈ range m, point η t ^ f t = ∏ t : Fin m, η t ^ f t := fun η f => by
    rw [← Fin.prod_univ_eq_prod_range (fun t => point η t ^ f t)]
    exact prod_congr rfl fun t _ => by rw [point, dif_pos t.2]
  have hη := (exponent_sound E4 m (2 ^ 64)).2 (fun t => V y t) (fun t => V' y t)
    (fun e => hne (congrFun e ⟨t, ht⟩)) fun t => by
      have a := h t
      have b := h' t
      rw [abs_lt]
      constructor <;> push_cast <;> omega
  refine (chance_ext (fun η i => ∏ t ∈ range m, point η t ^ V i t) (fun η i => ∏ t ∈ range m, point η t ^ V' i t) hy
    (le_trans (le_of_eq (congrArg chance (Set.ext fun η => by rw [Set.mem_setOf_eq, pw, pw]; rfl))) hη)).trans ?_
  have a : (m : ℚ) ≤ 14 := by exact_mod_cast hm
  have b : (r : ℚ) ≤ 7 := by exact_mod_cast hr
  rw [card4, ← add_div]
  push_cast
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- False sums leave a false claim on the planes. -/
theorem root_ext (e : ℕ → ℕ → ℕ) (z : ℕ → ℕ → W) (m : ℕ) (η p : ℕ → E4) :
    ext2 S.r 0 (top (S.wide + 4) (nibbles (S.data z) fun l => ∏ t ∈ range m, η t ^ e l t)) p =
      ext S.r (fun y => ∏ t ∈ range m, η t ^ sums S e z y t) p := sum_congr rfl fun i _ => by
  rw [pow_zero, sum_range_one, show ∀ p : ℕ → E4, eqv 0 p 0 = 1 from fun _ => prod_range_zero _, mul_one, root_eq]
section
variable (h : S.Ok) {T : Type} {R : T → Prop} {k : BotOut E4 → Prot T} {e : ℕ → ℕ → ℕ} {z : ℕ → ℕ → W} {m : ℕ} {η p : ℕ → E4} {v : E4}
include h
/-- The trees from a claim on the roots down to the claims on bits and leaves. -/
theorem trees_doomed (hv : v ≠ ext S.r (fun y => ∏ t ∈ range m, η t ^ sums S e z y t) p)
    (hk : ∀ b, ¬ (b.BitHolds S.r S.wide (S.data z) ∧ b.TableHolds S.wide fun l => ∏ t ∈ range m, η t ^ e l t) → Doomed κ R (k b)) :
    Doomed κ R ((dense S.r 0 (S.wide + 4) (v, p)).bind fun c => (bottom S.r S.wide c).bind k) := by
  obtain ⟨h4, -⟩ := sizes h
  have start := dense_sound E4 S.r 0 (S.wide + 4) (1 / 2 ^ 203) (nibbles (S.data z) fun l => ∏ t ∈ range m, η t ^ e l t)
    (v, p) (by omega) (by exact_mod_cast small 4) fun e' => hv (e'.trans (root_ext e z m η p))
  rw [zero_add] at start
  exact Doomed.bind (fun c hc => Doomed.bind hk (bottom_sound (by omega) (by unfold Pub.wide; omega) (S.data z) _ c hc)) start
theorem trees_pass {δ : ℚ} (h0 : 0 ≤ δ) (h1 : δ < 1 - 1 / (Fintype.card E4 : ℚ))
    (hv : v = ext S.r (fun y => ∏ t ∈ range m, η t ^ sums S e z y t) p)
    (hk : ∀ b, (b.BitHolds S.r S.wide (S.data z) ∧ (b.TableHolds S.wide fun l => ∏ t ∈ range m, η t ^ e l t) ∧
      ∀ k < S.wide + 4, 1 + b.tp k + b.rt k ≠ 0) → ¬ Doomed (ENNReal.ofReal δ) R (k b)) :
    ¬ Doomed (ENNReal.ofReal δ) R ((dense S.r 0 (S.wide + 4) (v, p)).bind fun c => (bottom S.r S.wide c).bind k) := by
  obtain ⟨h4, -⟩ := sizes h
  have start := dense_live' (nr := S.r) (np := 0) (h := S.wide + 4) (T := nibbles (S.data z) fun l => ∏ t ∈ range m, η t ^ e l t)
    (st := (v, p)) (by omega) h0 (h1.trans_le (sub_le_self _ (by positivity))) (hv.trans (root_ext e z m η p).symm)
  rw [zero_add] at start
  exact nd_bind (fun c hc => nd_bind hk (Bottom.live E4 S.r S.wide _ (S.data z) _ c (by omega)
    (by unfold Pub.wide; omega) h0 h1 hc)) start
end

theorem link_sound (h : S.Ok) (hA : A.Ok 8380417 6) (hB : B.Ok p 2) (hd : A.d + B.d ≤ 14) (o : Sums F G) (z : ℕ → ℕ → W)
    (hV : ∀ y t, o.V y t < 2 ^ 64) (hne : ¬ S.Summed A B o z) :
    Doomed κ (fun l => OnBlock S.n l.1 z) (link A B S o) := by
  obtain ⟨h4, h7, -⟩ := sizes h
  obtain ⟨y, hy, t, ht, hyt⟩ : ∃ y < 2 ^ S.r, ∃ t < A.d + B.d, o.V y t ≠ sums S (S.power A B o) z y t := by
    by_contra hn
    push Not at hn
    exact hne hn
  have hs := sums_le A B h hA hB o z
  unfold link
  generalize S.power A B o = e at *
  refine doomed_ground_of (by norm_num) _ (chance_roots hd h7 o.V (sums S e z) hy ht hyt (hV y) (hs y))
    (by norm_num [Iop.pass, eighths]) fun d hd' => ?_
  simp only [zero_add]
  refine trees_doomed h hd' fun b hb => ?_
  by_cases h1 : b.BitHolds S.r S.wide (S.data z)
  · refine (leaves_sound fun e => hb ⟨h1, ?_⟩).map fun _ _ => trivial
    simpa only [← prod_range_add] using e
  · exact all_bind _ fun _ e => h1 ((onBlock_bits h z b).1 e)

/-- An event of the last draws alone. -/
theorem link_last (o : Sums F G) {R : Link E4 → Prop}
    (h : chance {x : (Fin S.n → E4) × (Fin 4 → E4) | R (onMu S.toPub (point x.1) (point x.2))} ≤ 1 / 2 ^ 203) :
    Doomed κ (fun l => R l.2) (link A B S o) :=
  doomed_ground_of (by norm_num) ∅ (x := 0) (by simp [chance]) (by norm_num) fun _ _ =>
    all_bind _ fun _ => all_bind _ fun _ => (leaves_any h).map fun _ e => e

/-! ## The steps -/

theorem follows_over {M : Type} {d : Decode M} (hd : Function.Surjective d.run) (g : E4 → E4 → M → E4 → E4) :
    ∀ (ks : List ℕ) (st : E4 × (ℕ → E4)) {n : ℕ}, ks.length = n →
      Follows (overCoords (fun τ c => send M fun m => draw E4 fun y => ret (g τ c m y, y)) ks st) (many n d) :=
  Bottom.follows_over el_uniform hd g

theorem follows_layers {nr : ℕ} (h3 : 3 ≤ nr) : ∀ (as : List ℕ) (np : ℕ) (st : E4 × (ℕ → E4)),
    Follows (layersFrom nr as np st) (denseSteps nr as np) := Bottom.follows_layers el_uniform h3

theorem follows_all {M : Type} {d : Decode M} (hd : Function.Surjective d.run) (g : E4 → E4 → M → E4 → E4) (n : ℕ) (st) :
    Follows (overCoords (fun τ c => send M fun m => draw E4 fun y => ret (g τ c m y, y)) (List.range n) st) (many n d) :=
  follows_over hd g (List.range n) st List.length_range

theorem follows_bottom (nr w : ℕ) (st : E4 × (ℕ → E4)) : Follows (bottom nr w st) (many (w + 8) two4 ++ (.msg (two4.pair two4) :: .draw el ::
    (many (nr + w + 3) two4 ++ ([.msg two4, .draw el] ++ (many (nr + w + 4) two4 ++ [.msg (els 4), .draw (els 2)]))))) :=
  Bottom.follows_bottom el_uniform nr w st

theorem follows_leaves (w : ℕ) (H₁ H₂ : ℕ → E4) {C : Type} [Fintype C] [Nonempty C] {d : Decode C} (hd : d.Uniform) (o) :
    Follows (leaves w H₁ H₂ C o) (many (w + 4) (els 4) ++ (.msg (els 4) :: .draw (els 2) ::
      (many (w + 5) (els 2) ++ [.msg (els 2), .draw (el.pair d)]))) :=
  follows_check (follows_bind (fun _ => follows_send (els_onto 4) fun _ => follows_check (follows_draw (els_uniform 2) fun _ =>
    follows_bind (fun _ => follows_send (els_onto 2) fun _ => follows_draw (pair_uniform el_uniform hd) fun _ =>
      follows_check (follows_ret _)) (follows_all (els_onto 2) _ _ _))) (follows_all (els_onto 4) _ _ _))

theorem follows_link (h : S.Ok) (o : Sums F G) : Follows (link A B S o) (linkSteps A B S) := by
  have one {M : Type} (d : Decode M) : many 1 d = [.msg d, .draw el] := rfl
  have := follows_ground (gv := 12) (pair_uniform word_uniform (pair_uniform (els_uniform (A.d + B.d)) (els_uniform S.r)))
    fun d => follows_bind (fun c => follows_bind (fun b => follows_map (follows_leaves S.wide
      (fun l => ∏ t ∈ range A.d, point d.1 (0 + t) ^ S.power A B o l (0 + t))
      (fun l => ∏ t ∈ range B.d, point d.1 (A.d + t) ^ S.power A B o l (A.d + t))
      (pair_uniform (els_uniform S.n) (els_uniform 4)) b) fun x =>
      ((⟨cat (S.r - 4) (drop 4 b.row) b.word, fun bit i => eqv 10 (cat 4 b.row (drop S.high b.word)) i * eqv 6 b.bit bit,
        b.value⟩ : Link E4), onMu S.toPub (point x.1) (point x.2))) (follows_bottom S.r S.wide c))
      (follows_layers (nr := S.r) (by have := sizes h; omega) (layers (S.wide + 4)) 0
        (ext S.r (fun y => ∏ t ∈ range (A.d + B.d), point d.1 (0 + t) ^ o.V y (0 + t)) (point d.2), point d.2))
  simp only [linkSteps, one, List.append_assoc, List.cons_append, List.nil_append] at this ⊢
  exact this

end Aggregate.Flat3

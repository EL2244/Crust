import Aggregate.Inner.Proof.Verifier.Switch
import Aggregate.Registered.Proof.TreesPow
open Compressed

/-! # Registered flat form: the product trees are sound, take their steps, and pass true sums -/

set_option linter.unusedSectionVars false

noncomputable section
namespace Aggregate.Registered
open Classical Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Iop Aggregate.Iop.WordReading Aggregate.Iop.Inner Aggregate.Iop.Inner.Trees Aggregate.Iop.Inner.Sum Aggregate.Iop.Front Aggregate.Iop.Complete Aggregate.Iop.StreamProof
open Aggregate.Circuit.Compact (W)
variable {E : Type} [Field E] [Fintype E] [CharP E 2] {κ : ℚ} {o : Rows} {η : ℕ → E}

theorem coords_head {e : ℕ} (h : 3 ≤ e) : layerCoords (e + 1) 5 = e :: (layerCoords (e + 1) 5).tail := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
  simp [layerCoords, show k + 3 + 1 - 3 = k + 1 by omega, List.range_succ]

/-- The summand of the twist. -/
def twistQ (o : Rows) (η pt : ℕ → E) (lt : E) (q : ℕ → E) : E :=
  ext2 (o.hx + 4 + 1) 5 (fun x g => ∑ a ∈ range 23, lt ^ a * o.twist pt a x g) q * (ext2 (o.hx + 4 + 1) 5 (o.bases η) q + 1)
theorem twistQ_mdeg (pt : ℕ → E) (lt : E) : MDeg 2 (twistQ o η pt lt) :=
  (mdeg_of_aff (aff_ext2 _ _ _)).mul ((mdeg_of_aff (aff_ext2 _ _ _)).add (MDeg.const 1 1))
theorem wSum_twist (pt p : ℕ → E) (lt : E) : wSum wtOne (twistQ o η pt lt) (List.range (o.hx + 4 + 6)) p =
    ∑ a : Fin 23, lt ^ a.val * o.twisted η pt a := by
  rw [wSum_one (n := o.hx + 4 + 1 + 5) (Q := twistQ o η pt lt) (List.Perm.refl _) fun q q' e => congrArg₂ (· * ·)
      (reads_of_aff (aff_ext2 _ _ _) q q' e) (congrArg (· + 1) (reads_of_aff (aff_ext2 _ _ _) q q' e)),
    Fin.sum_univ_eq_sum_range (fun a => lt ^ a * o.twisted η pt a), sum_pow_add]
  simp only [Rows.twisted, mul_sum]
  rw [sum_comm, sum_comm (s := range 23)]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_comm (s := range 23)]
  refine sum_congr rfl fun g hg => ?_
  have lt' : 2 ^ (o.hx + 4 + 1) * g + x < 2 ^ (o.hx + 4 + 1 + 5) := by
    calc _ < 2 ^ (o.hx + 4 + 1) * (g + 1) := by rw [mul_add, mul_one]; exact Nat.add_lt_add_left (mem_range.1 hx) _
      _ ≤ _ := by rw [pow_add _ (o.hx + 4 + 1) 5]; exact Nat.mul_le_mul_left _ (mem_range.1 hg)
  rw [twistQ, ext2_eq, ext2_eq, sum_eqv_bits lt', sum_eqv_bits lt', (div_mod (mem_range.1 hx) g).1, (div_mod (mem_range.1 hx) g).2,
    sum_mul]
  exact sum_congr rfl fun a _ => mul_assoc ..
theorem bases_eq (h : o.Ok) : o.bases η = up 2 ([2, 2].foldr up (nibbles o.digit (Rows.square η))) :=
  funext fun x => funext fun _ => (o.top_powers η h x).symm

theorem chance_batch {n : ℕ} {v v' : Fin (n + 1) → E} (h : v ≠ v') :
    chance {t : E | ∑ a, t ^ a.val * v a = ∑ a, t ^ a.val * v' a} ≤ (n : ℚ) / Fintype.card E := by
  obtain ⟨a, ha⟩ := Function.ne_iff.1 h
  refine le_trans (le_of_eq (congrArg chance (Set.ext fun t => ?_))) (Front.chance_roots
    (∑ a : Fin (n + 1), Polynomial.monomial a.val (v a - v' a)) (fun e => ha (sub_eq_zero.1 ?_))
    (Polynomial.natDegree_sum_le_of_forall_le _ _ fun a _ => (Polynomial.natDegree_monomial_le _).trans (Nat.le_of_lt_succ a.2)))
  · simp only [Set.mem_setOf_eq, Polynomial.eval_finset_sum, Polynomial.eval_monomial, mul_comm _ (t ^ _), mul_sub,
      sum_sub_distrib, sub_eq_zero]
  · simpa [Polynomial.coeff_monomial, Fin.val_inj] using congrArg (·.coeff a) e

theorem powers_sound (h : o.Ok) (hκ : 22 / (Fintype.card E : ℚ) ≤ κ) (s : E × (ℕ → E))
    (hs : s.1 ≠ ext (o.hx + 16) (o.whole η) s.2 * ext (o.hx + 16) (o.second η) s.2) :
    Doomed (ENNReal.ofReal κ) (fun _ => True) (o.powers η s) := by
  have k4 : 4 / (Fintype.card E : ℚ) ≤ κ := div_card_le (by norm_num) hκ
  have k2 : 2 / (Fintype.card E : ℚ) ≤ κ := div_card_le (by norm_num) hκ
  have h3 : 3 ≤ o.hx + 4 + 1 := by omega
  intro ya
  refine doomed_check.2 fun hc => ?_
  have hy : ya ≠ fun a : Fin 23 => o.twisted η s.2 a := fun e => hs (by rw [hc, o.ext_whole, e])
  refine doomed_draw_of _ ((chance_batch hy).trans (by exact_mod_cast hκ)) fun lt hl => Doomed.bind (fun t ht => ?_)
    (over_sound plain_sound (twistQ_mdeg (o := o) (η := η) s.2 lt) (by exact_mod_cast k2) List.nodup_range (_, fun _ => 0)
      (by rw [wSum_twist]; exact hl))
  refine headed_iff.2 fun vb hv => ?_
  rw [← coords_head (by omega)]
  have ne : vb ≠ ext2 (o.hx + 4 + 1) 5 (up 2 ([2, 2].foldr up (nibbles o.digit (Rows.square η)))) t.2 :=
    fun e => ht (by rw [hv, twistQ, bases_eq h, e])
  refine Doomed.bind (fun c hc => ?_) (rounds_sound (a := 2) h3 (.inr rfl) k4 (vb, t.2) ne)
  rw [layerQ_four] at hc
  refine Doomed.bind (fun d hd => ?_) (end4_sound (t := fun j => ext2 (o.hx + 4 + 1) 5
    (child 2 ([2, 2].foldr up (nibbles o.digit (Rows.square η))) j) c.2) k2 hc)
  rw [← join_four] at hd
  refine Doomed.bind (fun n hn => ?_) (layersFrom_sound (T := nibbles o.digit (Rows.square η)) h3 k4 [2, 2] (by simp) 7 (_, _) hd)
  refine Doomed.bind (fun b hb => ?_) ((bottom_iff ..).2 (bot_sound E _ 7 κ o.digit (Rows.square η) n h3 (by norm_num) k2 hn))
  exact doomed_check.2 fun hb' => leaves_sound k4 hb'.2 (fun e => hb ⟨hb'.1, e⟩) fun v hv => doomed_check.2 fun e => absurd e hv

theorem powers_live (h : o.Ok) (h2 : 2 < Fintype.card E) (s : E × (ℕ → E))
    (hs : s.1 = ext (o.hx + 16) (o.whole η) s.2 * ext (o.hx + 16) (o.second η) s.2) :
    ¬ Doomed (ENNReal.ofReal (1 / 2 ^ 27 : ℚ)) (fun _ => True) (o.powers η s) := by
  have h3 : 3 ≤ o.hx + 4 + 1 := by omega
  have hq : (1 / 2 ^ 27 : ℚ) < 1 - 1 / Fintype.card E := by simpa using slim_lt (k := 1) (show 1 < Fintype.card E by omega) (by norm_num)
  refine nd_send (fun a : Fin 23 => o.twisted η s.2 a) (nd_check (by rw [hs, o.ext_whole]) (nd_draw Set.univ (by norm_num)
    (by rw [chance_univ]; norm_num) fun lt _ => nd_bind (fun t ht hd => ?_) (over_live' plain_live
      (twistQ_mdeg (o := o) (η := η) s.2 lt) slim0 slim1 List.nodup_range (_, fun _ => 0) (wSum_twist ..).symm)))
  have := headed_iff.1 hd _ ht
  rw [← coords_head (by omega)] at this
  refine nd_bind (fun c hc => nd_bind (fun d hd => nd_bind (fun n hn => nd_bind (fun b hb => ?_)
    ((bottom_iff ..).not.2 (bot_live E _ 7 _ o.digit (Rows.square η) n h3 (by norm_num) slim0 hq hn)))
    (layersFrom_live (T := nibbles o.digit (Rows.square η)) h3 slim0 slim1 [2, 2] (by simp) 7 _ (hd.trans (join_four ..).symm)))
    (end4_live slim0 slim1 (hc.trans (layerQ_four ..))))
    (rounds_live (a := 2) h3 slim0 slim1 (_, t.2) (congrArg (ext2 _ 5 · t.2) (bases_eq h))) this
  exact nd_check ⟨hb.1, hb.2.2⟩ (leaves_live hb.2.2 hb.2.1 fun v hv => nd_check hv nd_ret_true)

/-! ## The trees -/

variable {z c : ℕ → ℕ → W}
theorem join_eq (s : ℕ → E) (a b : E) :
    (s 0 + s 2) * a + s 1 * b + s 3 = ∑ j : Fin 4, s j * ![a, b, a, 1] j := by
  simp [Fin.sum_univ_four]; ring

theorem chance_raise {B t : ℕ} {f f' : ℕ → ℕ} (ht : t < 14) (hne : f t ≠ f' t) (h : ∀ t < 14, f t < B) (h' : ∀ t < 14, f' t < B) :
    chance {d : Fin 14 → E | Rows.raise (point d) 0 14 f = Rows.raise (point d) 0 14 f'} ≤ (B + 14 : ℚ) / Fintype.card E := by
  have pw : ∀ (d : Fin 14 → E) (f : ℕ → ℕ), Rows.raise (point d) 0 14 f = ∏ t : Fin 14, d t ^ f t := fun d f => by
    rw [Rows.raise_zero, ← Fin.prod_univ_eq_prod_range (fun t => point d t ^ f t)]
    exact prod_congr rfl fun t _ => by rw [point, dif_pos t.2]
  have := (exponent_sound E 14 B).2 (fun t => f t) (fun t => f' t) (fun e => hne (congrFun e ⟨t, ht⟩)) fun t => by
    have a := h t t.2
    have b := h' t t.2
    rw [abs_lt]
    constructor <;> omega
  simpa only [pw, Nat.cast_ofNat] using this

theorem range_head (n : ℕ) : 0 :: List.range' 1 (n + 3) = List.range (n + 4) := by
  rw [List.range_eq_range', List.range'_succ (s := 0)]

theorem doomed_of_map {A B : Type} {ε : ENNReal} {R : A → Prop} {R' : B → Prop} {f : A → B} {p : Prot A}
    (h : Doomed ε R' (p.map f)) (hf : ∀ a, R a → R' (f a)) : Doomed ε R p :=
  not_not.1 fun hn => nd_bind (q := fun a => ret (f a)) (fun a ha hd => doomed_ret.1 hd (hf a ha)) hn h

theorem ext_root (p : ℕ → E) : ext2 o.r 0 (top o.hx (o.nodes z c η 1)) p =
    ext o.r (fun y => Rows.raise η 0 14 fun t => ∑ xh ∈ range (2 ^ o.hx), o.node z c 1 xh y t) p :=
  sum_congr rfl fun i _ => by
    rw [pow_zero, sum_range_one, show ∀ p : ℕ → E, eqv 0 p 0 = 1 from fun _ => prod_range_zero _, mul_one, o.top_root]

/-- From the second tree on. -/
theorem tail_sound (h : o.Ok) (hκ : 22 / (Fintype.card E : ℚ) ≤ κ) (g : ℕ) (hg : g ≤ 56) {x : ℚ} (hx : x * Iop.pass g ≤ κ)
    (Bad : Set ((Fin 14 → E) × (Fin o.r → E))) (hB : chance Bad ≤ x)
    (H : ∀ d ∉ Bad, Doomed (ENNReal.ofReal κ) (fun n => n.1 = ext2 o.r o.hx (o.nodes z c (point d.1) 1) n.2 ∧
      ext2 o.r o.hx (o.nodes z c (point d.1) 0) n.2 = ext2 o.r o.hx (o.nodes z c (point d.1) 2) n.2)
      (dense o.r 0 o.hx (ext o.r (fun y => Rows.raise (point d.1) 0 14 (o.V y)) (point d.2), point d.2))) :
    Doomed (ENNReal.ofReal κ) (o.Left z c) (o.trees (E := E) g) := by
  have k4 : 4 / (Fintype.card E : ℚ) ≤ κ := div_card_le (by norm_num) hκ
  have k2 : 2 / (Fintype.card E : ℚ) ≤ κ := div_card_le (by norm_num) hκ
  unfold Rows.trees
  refine doomed_ground_of (by omega) Bad hB hx fun d hd => Doomed.bind (fun n hn va => ?_) (H d hd)
  have ne : ![va, n.1, va, 1] ≠ ![ext2 o.r o.hx (o.nodes z c (point d.1) 0) n.2, ext2 o.r o.hx (o.nodes z c (point d.1) 1) n.2,
      ext2 o.r o.hx (o.nodes z c (point d.1) 2) n.2, 1] :=
    fun e => hn ⟨congrFun e 1, (congrFun e 0).symm.trans (congrFun e 2)⟩
  refine doomed_draw_of _ ((chance_join_four ne).trans k2) fun sg hs => ?_
  have two := dense_sound E o.r (o.hx + 2) 12 κ (nibbles (o.data z c) fun l => Rows.raise (point d.1) 0 14 (o.leaf l))
    ((eqv 2 (point sg) 0 + eqv 2 (point sg) 2) * va + eqv 2 (point sg) 1 * n.1 + eqv 2 (point sg) 3,
      Flat.cat (o.r + o.hx) n.2 (point sg)) h.1 k4 (by rw [o.ext_sides, join_eq]; exact hs)
  rw [show o.hx + 2 + 12 = o.hx + 10 + 4 by omega] at two
  refine Doomed.bind (fun s hs' => Doomed.bind (fun b hb => ?_) ((bottom_iff ..).2 (bot_sound E _ (o.hx + 10) κ (o.data z c)
    (fun l => Rows.raise (point d.1) 0 14 (o.leaf l)) s h.1 (by omega) k2 hs'))) two
  refine headed_iff.2 fun v hv => ?_
  by_cases h1 : b.BitHolds o.r (o.hx + 10) (o.data z c)
  · rw [range_head]
    refine leaves_sound k4 hv.2 (fun e => hb ⟨h1, e⟩) fun t ht => Doomed.bind
      (fun u hu => (powers_sound h hκ u hu).map fun _ _ => trivial)
      (over_sound (eq_sound 2) (prod_mdeg _ _ _) (by exact_mod_cast k2) List.nodup_range t ?_)
    rw [wSum_prod]
    simpa only [Rows.whole_mul] using ht
  · refine all_bind _ fun _ => all_bind _ fun _ => all_bind _ fun _ => all_bind _ fun _ e => h1 ?_
    exact (o.bits_split z c h ..).trans ((congrArg₂ _ (congrArg₂ _ (congrArg _ e.1) (congrArg _ e.2.1))
      (congrArg _ e.2.2)).trans hv.1.symm)

theorem trees_sound : TreesSound := by
  intro E _ _ _ o z c g B κ h hg hx hκ b1 b2 hV h0 hn
  have k4 : 4 / (Fintype.card E : ℚ) ≤ κ := div_card_le (by norm_num) hκ
  have hq : (B + 14 : ℚ) / Fintype.card E + o.r / Fintype.card E = (B + 14 + o.r : ℕ) / Fintype.card E := by
    push_cast; ring
  by_cases hs : ∀ y < 2 ^ o.r, ∀ t < 14, o.V y t = ∑ xh ∈ range (2 ^ o.hx), o.node z c 1 xh y t
  · obtain ⟨y, hy, t, ht, xh, hxh, ne⟩ : ∃ y < 2 ^ o.r, ∃ t < 14, ∃ xh < 2 ^ o.hx, o.node z c 0 xh y t ≠ o.node z c 2 xh y t := by
      by_contra a
      push Not at a
      exact hn fun y hy t ht => ⟨hs y hy t ht, a y hy t ht⟩
    refine tail_sound h hκ g hg hx {d | d.1 ∈ {η : Fin 14 → E | o.nodes z c (point η) 0 y xh = o.nodes z c (point η) 2 y xh}} ?_
      fun d hd => ?_
    · rw [chance_fst, ← hq]
      exact (chance_raise ht ne (fun t _ => h0 ..) fun t ht => (o.node_two z c xh y ht).trans_le b2).trans
        (le_add_of_nonneg_right (by positivity))
    · obtain ⟨k, e⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ o.hx by have := h.2.1; omega)
      have := dense_apart h.1 (div_card_le (by norm_num) hκ) hy (e ▸ hxh) hd
        (ext o.r (fun y => Rows.raise (point d.1) 0 14 (o.V y)) (point d.2), point d.2)
      rw [← e] at this
      exact this.mono le_rfl fun _ a => a.2
  · push Not at hs
    obtain ⟨y, hy, t, ht, ne⟩ := hs
    let S (y t : ℕ) := ∑ xh ∈ range (2 ^ o.hx), o.node z c 1 xh y t
    let D (η : Fin 14 → E) (y : ℕ) := Rows.raise (point η) 0 14 (o.V y) - Rows.raise (point η) 0 14 (S y)
    refine tail_sound h hκ g hg hx {d | d.1 ∈ {η | Rows.raise (point η) 0 14 (o.V y) = Rows.raise (point η) 0 14 (S y)} ∨
      d.2 ∈ {τ | ∑ i ∈ range (2 ^ o.r), eqv o.r (point τ) i * D d.1 i = 0}} ?_ fun d hd => ?_
    · rw [← hq]
      refine chance_fst_or_snd_le _ (fun η => {τ | ∑ i ∈ range (2 ^ o.r), eqv o.r (point τ) i * D η i = 0})
        (chance_raise ht ne (fun t _ => hV ..) fun t ht => lt_of_le_of_lt ?_ b1) (by positivity) fun η hη =>
        chance_table (D η) hy (sub_ne_zero.2 hη)
      refine (sum_le_card_nsmul _ _ _ fun xh _ => o.node_one h z c xh y ht).trans_eq ?_
      rw [card_range, smul_eq_mul]; ring
    · have ne' : ext o.r (fun y => Rows.raise (point d.1) 0 14 (o.V y)) (point d.2) ≠
          ext2 o.r 0 (top o.hx (o.nodes z c (point d.1) 1)) (point d.2) := fun e => hd (.inr (by
        rw [ext_root] at e
        show ∑ i ∈ range (2 ^ o.r), eqv o.r (point d.2) i * (_ - _) = 0
        simp only [mul_sub, sum_sub_distrib, sub_eq_zero]
        exact e))
      have := dense_sound E o.r 0 o.hx κ _ (_, point d.2) h.1 k4 ne'
      rw [zero_add] at this
      exact this.mono le_rfl fun _ a => a.1

theorem trees_live : TreesLive := by
  intro E _ _ _ o z c g h hg h2 hs
  have hq : (1 / 2 ^ 27 : ℚ) < 1 - 1 / Fintype.card E := by simpa using slim_lt (k := 1) (show 1 < Fintype.card E by omega) (by norm_num)
  unfold Rows.trees
  refine nd_ground (by omega) Set.univ (by norm_num) (by rw [chance_univ, mul_one]; exact slim_pass hg) fun d _ => ?_
  have start := dense_live' (np := 0) (h := o.hx) (T := o.nodes z c (point d.1) 1)
    (st := (ext o.r (fun y => Rows.raise (point d.1) 0 14 (o.V y)) (point d.2), point d.2)) h.1 slim0 slim1
    (by
      rw [ext_root]
      show ext _ _ _ = ext _ _ (point d.2)
      refine sum_congr rfl fun i hi => congrArg (eqv o.r (point d.2) i * ·) ?_
      simp only [Rows.raise_zero]
      exact prod_congr rfl fun t ht => by rw [(hs i (mem_range.1 hi) t (mem_range.1 ht)).1])
  rw [zero_add] at start
  refine nd_bind (fun n hn => nd_send (ext2 o.r o.hx (o.nodes z c (point d.1) 0) n.2) (nd_draw Set.univ (by norm_num)
    (by rw [chance_univ]; norm_num) fun sg _ => ?_)) start
  have same : ext2 o.r o.hx (o.nodes z c (point d.1) 2) n.2 = ext2 o.r o.hx (o.nodes z c (point d.1) 0) n.2 :=
    sum_congr rfl fun i hi => sum_congr rfl fun x hx => by
      rw [Rows.nodes, Rows.nodes, Rows.raise_zero, Rows.raise_zero,
        prod_congr rfl fun t ht => by rw [← (hs i (mem_range.1 hi) t (mem_range.1 ht)).2 x (mem_range.1 hx)]]
  have two := dense_live' (np := o.hx + 2) (h := 12) (T := nibbles (o.data z c) fun l => Rows.raise (point d.1) 0 14 (o.leaf l))
    (st := ((eqv 2 (point sg) 0 + eqv 2 (point sg) 2) * ext2 o.r o.hx (o.nodes z c (point d.1) 0) n.2 +
      eqv 2 (point sg) 1 * n.1 + eqv 2 (point sg) 3, Flat.cat (o.r + o.hx) n.2 (point sg))) h.1 slim0 slim1
    (by rw [o.ext_sides, same, ← show n.1 = _ from hn, join_eq])
  rw [show o.hx + 2 + 12 = o.hx + 10 + 4 by omega] at two
  refine nd_bind (fun s hs' => nd_bind (fun b hb hd => ?_) ((bottom_iff ..).not.2 (bot_live E _ (o.hx + 10) _ (o.data z c)
    (fun l => Rows.raise (point d.1) 0 14 (o.leaf l)) s h.1 (by omega) (by norm_num) hq hs'))) two
  have := headed_iff.1 hd (_, _, _) ⟨hb.1.symm.trans (o.bits_split z c h ..), hb.2.2⟩
  rw [range_head] at this
  refine leaves_live hb.2.2 hb.2.1 (fun t ht => nd_bind (fun u hu => fun a => powers_live h h2 u hu
    (doomed_of_map a fun _ _ => ⟨rfl, rfl, rfl⟩)) (over_live' (eq_live 2) (prod_mdeg _ _ _) slim0 slim1 List.nodup_range t ?_)) this
  rw [wSum_prod]
  simpa only [Rows.whole_mul] using ht

/-! ## The steps -/

section
omit [CharP E 2]
variable {el : Decode E} (hu : el.Uniform)
include hu
theorem follows_four (b : BotOut E) (s) : Follows (four b s) (fourSteps el) :=
  follows_send (els_onto hu 4) fun _ => follows_check (follows_draw (pi_uniform 2 hu) fun _ => follows_ret _)
theorem follows_headed {A S : Type} {d : Decode A} (hd : Function.Surjective d.run) {k n : ℕ} {ks : List ℕ} {ok : A → Prop}
    {c : A → E} {p : ℕ → E} {next : A → E × (ℕ → E) → Prot S} {ss : List Step} (hn : ks.length = n)
    (h : ∀ a s, Follows (next a s) ss) :
    Follows (headed k ks ok c p next) (many el 1 (d.pair (Decode.pi 4 el)) ++ (many el n (Decode.pi 4 el) ++ ss)) :=
  follows_send (pair_onto hd (els_onto hu 4)) fun m => follows_check (follows_draw hu fun _ =>
    follows_bind (h m.1) (follows_over hu (els_onto hu 4) _ _ _ hn))
theorem follows_powers (s : E × (ℕ → E)) : Follows (o.powers η s) (powerSteps el o.hx) :=
  follows_send (els_onto hu 23) fun _ => follows_check (follows_draw hu fun _ => follows_bind (fun _ =>
    follows_headed hu (Keeps.surjective hu) (by
      rw [List.length_tail, (layerCoords_perm (by omega) 5).length_eq, List.length_range]; rfl) fun _ _ =>
      follows_bind (fun _ => follows_bind (fun _ => follows_bind (fun _ => follows_check (follows_bind (fun _ =>
        follows_bind_nil (follows_four hu _ _) fun _ => follows_check (follows_ret _))
        (follows_over hu (els_onto hu 4) _ _ _ List.length_range))) (follows_bottom hu _ _ _))
        (follows_layers hu (by omega) _ _ _)) (follows_end hu _)) (follows_over hu (two_onto hu) _ _ _ List.length_range))
end

theorem trees_shaped : TreesShaped := by
  intro E _ _ el o g hu h
  unfold Rows.trees treeSteps
  refine follows_ground (pair_uniform word_uniform (pair_uniform (pi_uniform 14 hu) (pi_uniform o.r hu))) fun d => ?_
  refine follows_bind (fun _ => follows_send (Keeps.surjective hu) fun _ => follows_draw (pi_uniform 2 hu) fun _ => ?_)
    (follows_layers hu h.1 _ _ _)
  refine follows_bind (fun _ => follows_bind (fun _ => ?_) (follows_bottom hu _ _ _)) (follows_layers hu h.1 _ _ _)
  refine follows_headed hu (pair_onto (Keeps.surjective hu) (two_onto hu)) List.length_range' fun _ _ => ?_
  exact follows_bind (fun _ => follows_bind (fun _ => follows_map (follows_powers hu _) _)
    (follows_over hu (els_onto hu 2) _ _ _ List.length_range)) (follows_four hu _ _)

end Aggregate.Registered

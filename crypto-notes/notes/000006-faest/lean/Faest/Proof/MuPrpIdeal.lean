import Faest.Proof.TreeMuDefs
import Faest.Proof.LazyPerm
/-! The ideal side of the key hybrid: distinct blocks against independent blocks. -/
namespace Faest
open Prog hiding pure bind

section generic
variable {S S' : Sig} {α β σ ι : Type}

theorem pi_simulate_embed (h : Handler S S' σ) (p : Prog Sig.empty α) (t : σ) :
    (p.embed : Prog S α).simulate h t = (p.embed : Prog S' α).bind fun a => .pure (a, t) := by
  induction p with
  | pure a => rfl
  | unif n k ih => exact congrArg (Prog.unif n) (funext ih)
  | query q => exact nomatch q

theorem pi_embed_empty (p : Prog Sig.empty α) : (p.embed : Prog Sig.empty α) = p := by
  induction p with
  | pure a => rfl
  | unif n k ih => exact congrArg (Prog.unif n) (funext ih)
  | query q => exact nomatch q

theorem pi_embed_pure (a : α) : ((Prog.pure a).embed : Prog S α) = .pure a := rfl

theorem pi_embed_bind (p : Prog Sig.empty α) (f : α → Prog Sig.empty β) :
    ((p.bind f).embed : Prog S β) = p.embed.bind fun a => (f a).embed := lift_bind _ _ _

theorem pi_mapList_embed {F : ι → Prog S β} {G : ι → Prog Sig.empty β} {l : List ι}
    (h : ∀ a ∈ l, F a = (G a).embed) : mapList F l = (mapList G l).embed := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [mapList, pi_embed_bind, h a (by simp), ih fun b hb => h b (by simp [hb])]; rfl

theorem pi_one_le_mul {κ x : Rat} (hκ : 1 ≤ κ) (hx : 0 ≤ x) : x ≤ κ * x := by
  have := Rat.mul_le_mul_of_nonneg_right hκ hx; grind

theorem pi_mapList_hit {h : Handler S Sig.empty σ} {t : σ} {F : ι → Prog S β} {G : ι → Prog Sig.empty β}
    {hit : ι → Prop} {κ : Rat} (hκ : 1 ≤ κ) {l : List ι}
    (hn : ∀ a ∈ l, ¬ hit a → F a = (G a).embed) (hp : l.Pairwise fun a b => ¬(hit a ∧ hit b))
    (hh : ∀ a ∈ l, hit a → ∀ g : β → Rat, (∀ b, 0 ≤ g b) →
      ((F a).simulate h t).expect (fun r => g r.1) ≤ κ * (G a).expect g)
    (g : List β → Rat) (hg : ∀ b, 0 ≤ g b) :
    ((mapList F l).simulate h t).expect (fun r => g r.1) ≤ κ * (mapList G l).expect g := by
  induction l generalizing g with
  | nil => exact pi_one_le_mul hκ (hg _)
  | cons a l ih =>
    have ⟨hp1, hp2⟩ := List.pairwise_cons.1 hp
    by_cases ha : hit a
    · have e : mapList F l = (mapList G l).embed :=
        pi_mapList_embed fun b hb => hn b (by simp [hb]) fun hb' => hp1 b hb ⟨ha, hb'⟩
      simp only [mapList, e, simulate_bind, pi_simulate_embed, pi_embed_empty, expect_bind,
        simulate_pure, expect_pure]
      exact hh a (by simp) ha (fun b => (mapList G l).expect fun bs => g (b :: bs))
        fun b => expect_nonneg _ fun _ => hg _
    · simp only [mapList, hn a (by simp) ha, simulate_bind, pi_simulate_embed, pi_embed_empty,
        expect_bind, simulate_pure, expect_pure]
      rw [← expect_mul_left]
      exact expect_mono _ fun b => ih (fun x hx => hn x (by simp [hx])) hp2
        (fun x hx => hh x (by simp [hx])) (fun bs => g (b :: bs)) fun _ => hg _
end generic

theorem pi_ratio_le {N : Rat} {k n : Nat} (hk : k ≤ n) (hn : (n : Rat) < N) :
    N / (N - k) ≤ N / (N - n) ∧ 1 ≤ N / (N - n) := by
  have h0 : (0 : Rat) ≤ k := Rat.natCast_nonneg
  have h1 : (k : Rat) ≤ n := Rat.natCast_le_natCast.2 hk
  have a : 0 < N - n := by grind
  have b : 0 < N - k := by grind
  have ia := Rat.inv_pos.2 a
  have ib := Rat.inv_pos.2 b
  have ea := Rat.mul_inv_cancel _ (Rat.ne_of_gt a)
  have eb := Rat.mul_inv_cancel _ (Rat.ne_of_gt b)
  have c : (N - k)⁻¹ ≤ (N - n)⁻¹ := by
    apply Rat.le_of_mul_le_mul_left (c := N - n) _ a
    rw [ea, ← eb]; exact Rat.mul_le_mul_of_nonneg_right (by grind) (Rat.le_of_lt ib)
  refine ⟨Rat.mul_le_mul_of_nonneg_left c (by grind), ?_⟩
  rw [Rat.div_def, ← ea]; exact Rat.mul_le_mul_of_nonneg_right (by grind) (Rat.le_of_lt ia)

theorem pi_one_le_pow {ρ : Rat} (h : 1 ≤ ρ) (n : Nat) : 1 ≤ ρ ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Rat.pow_succ]; exact Rat.le_trans h (pi_one_le_mul ih (by grind))

theorem pi_pow_mono {ρ : Rat} (h : 1 ≤ ρ) {a b : Nat} (hab : a ≤ b) : ρ ^ a ≤ ρ ^ b := by
  induction hab with
  | refl => exact Rat.le_refl
  | step _ ih =>
    rw [Rat.pow_succ, Rat.mul_comm]
    exact Rat.le_trans ih (pi_one_le_mul h (Rat.le_trans (by decide) (pi_one_le_pow h _)))

theorem pi_perm_list {ι : Type} (pt : ι → Block) {n : Nat} (hn : n < 2 ^ 128) (s : List ι)
    (t : List (Block × Block)) (hd : (s.map pt).Nodup) (hf : ∀ x ∈ s, t.lookup (pt x) = none)
    (hl : t.length + s.length ≤ n) (g : List Block → Rat) (hg : ∀ b, 0 ≤ g b) :
    ((mapList (fun x => ask (S := PrpSig) (pt x)) s).simulate lazyPerm t).expect (fun r => g r.1) ≤
      ((2 ^ 128 : Rat) / (2 ^ 128 - n)) ^ s.length * (mapList (fun _ => bits 128) s).expect g := by
  have hn' : (n : Rat) < 2 ^ 128 := by
    have := Rat.natCast_lt_natCast.2 hn; rwa [Rat.natCast_pow] at this
  induction s generalizing t g with
  | nil => exact pi_one_le_mul (pi_one_le_pow (pi_ratio_le (Nat.le_refl _) hn').2 _) (hg _)
  | cons x s ih =>
    rw [List.length_cons] at hl
    have ⟨r1, r2⟩ := pi_ratio_le (k := t.length) (by omega) hn'
    generalize (2 ^ 128 : Rat) / (2 ^ 128 - n) = ρ at *
    have ⟨hd1, hd2⟩ := List.nodup_cons.1 hd
    simp only [mapList, simulate_bind, simulate_ask (S := PrpSig) lazyPerm, expect_bind, simulate_pure, expect_pure,
      expect_bits, List.length_cons]
    refine Rat.le_trans (lazyPerm_fresh_le (hf x (by simp)) (by omega)
      fun r => expect_nonneg _ fun _ => hg _) ?_
    have hA : avg (fun y : Block => ((mapList (fun x => ask (S := PrpSig) (pt x)) s).simulate lazyPerm
          ((pt x, y) :: t)).expect fun r => g (y :: r.1)) ≤
        ρ ^ s.length * avg fun y : Block => (mapList (fun _ => bits 128) s).expect fun bs => g (y :: bs) := by
      rw [← avg_mul_left]
      refine avg_mono fun y => ih _ hd2 (fun z hz => ?_) (by rw [List.length_cons]; omega)
        (fun bs => g (y :: bs)) fun _ => hg _
      have : (pt z == pt x) = false := by
        exact beq_false_of_ne fun e => hd1 (by rw [← e]; exact List.mem_map_of_mem hz)
      rw [List.lookup_cons, this]; exact hf z (by simp [hz])
    refine Rat.le_trans (Rat.mul_le_mul_of_nonneg_right r1
      (avg_nonneg fun _ => expect_nonneg _ fun _ => hg _)) ?_
    refine Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hA (by grind)) ?_
    rw [Rat.pow_succ, Rat.mul_comm (ρ ^ _) ρ, Rat.mul_assoc]; exact Rat.le_refl

theorem pi_append_inj {m n : Nat} {a c : BitVec m} {b d : BitVec n} (h : a ++ b = c ++ d) :
    a = c ∧ b = d := by
  constructor
  · refine BitVec.eq_of_getLsbD_eq fun i _ => ?_
    have := congrArg (·.getLsbD (n + i)) h
    simpa [BitVec.getLsbD_append, show ¬(n + i < n) by omega] using this
  · refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
    have := congrArg (·.getLsbD i) h
    simpa only [BitVec.getLsbD_append, ite_eq_left hi] using this

theorem pi_ivAdd_inj (iv : BitVec 128) {t j t' j' : Nat} (ht : t < 2 ^ 32) (hj : j < 2 ^ 32)
    (ht' : t' < 2 ^ 32) (hj' : j' < 2 ^ 32) (h : Ctx.ivAdd iv t j = Ctx.ivAdd iv t' j') :
    t = t' ∧ j = j' := by
  unfold Ctx.ivAdd at h
  have ⟨h1, h2⟩ := pi_append_inj h
  have ⟨h3, _⟩ := pi_append_inj h1
  have a := congrArg BitVec.toNat ((BitVec.add_right_inj _).1 h2)
  have b := congrArg BitVec.toNat ((BitVec.add_right_inj _).1 h3)
  simp only [BitVec.toNat_ofNat] at a b
  omega

namespace Ctx
variable {C : Ctx}

theorem pi_after {α : Type} (J : Nat) (p : Prog C.MuSig α) (c n) (h : J < n * C.P.tau) :
    p.simulate (C.prpHandler J) (c, n) = (p.simulate (C.keyHyb J.succ) (c, n)).embed := by
  induction p generalizing c n with
  | pure a => rfl
  | unif m k ih => exact congrArg (Prog.unif m) (funext fun i => ih i c n h)
  | query q k ih =>
    cases q with
    | ro q =>
      simp only [simulate_query, prpHandler, keyHyb, bind_assoc', pure_bind', pi_embed_bind,
        noOracle_eq, ih _ _ _ h]
    | new mu sets =>
      have h' : J < (n + 1) * C.P.tau := by rw [Nat.succ_mul]; omega
      simp only [simulate_query, prpHandler, keyHyb, Bind.bind, Pure.pure, bind_assoc',
        pure_bind', pi_embed_bind, noOracle_eq, ih _ _ _ h']
      refine congrArg (Prog.bind (bits 128)) (funext fun ivpre => congrArg _ (funext fun r => ?_))
      congr 1
      refine pi_mapList_embed fun a _ => ?_
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; rfl

theorem pi_main {α : Type} {N : Nat} (hN : N < 2 ^ 128) (J : Nat) (p : Prog C.MuSig α)
    (hB : p.AtMost (C.badNew N) 0) (c n) (f : α × Cache C.P.M × Nat → Rat) (hf : ∀ r, 0 ≤ f r) :
    ((p.simulate (C.prpHandler J) (c, n)).simulate (S := PrpSig) lazyPerm []).expect (fun r => f r.1) ≤
      ((2 ^ 128 : Rat) / (2 ^ 128 - N)) ^ N * (p.simulate (C.keyHyb J.succ) (c, n)).expect f := by
  have hN' : (N : Rat) < 2 ^ 128 := by
    have := Rat.natCast_lt_natCast.2 hN; rwa [Rat.natCast_pow] at this
  have hρ := (pi_ratio_le (Nat.le_refl _) hN').2
  have hκ := pi_one_le_pow hρ N
  induction p generalizing c n with
  | pure a => exact pi_one_le_mul hκ (hf _)
  | unif m k ih =>
    simp only [simulate_unif, expect_unif]
    rw [← avg_mul_left]; exact avg_mono fun i => ih i (hB i) c n
  | query q k ih =>
    have ⟨hq, hk⟩ := atMost_query.1 hB
    have hk' : ∀ r, (k r).AtMost (C.badNew N) 0 := fun r => by simpa using hk r
    cases q with
    | ro q =>
      simp only [simulate_query, prpHandler, keyHyb, simulate_bind, noOracle_eq, pi_simulate_embed,
        pi_embed_empty, expect_bind, simulate_pure, expect_pure]
      rw [← expect_mul_left]; exact expect_mono _ fun r => ih _ (hk' _) _ _
    | new mu sets =>
      have hv : C.badNew N (.new mu sets) = false := by
        cases e : C.badNew N (.new mu sets)
        · rfl
        · exact absurd (hq e) (by omega)
      simp only [badNew, Bool.not_eq_false', Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hv
      obtain ⟨⟨⟨v1, v2⟩, v3⟩, v4⟩ := hv
      simp only [simulate_query, prpHandler, keyHyb, Bind.bind, Pure.pure, simulate_bind, simulate_bits,
        noOracle_eq, pi_simulate_embed, pi_embed_empty, expect_bind, simulate_pure, expect_pure]
      rw [← expect_mul_left]
      refine expect_mono _ fun ivpre => ?_
      rw [← expect_mul_left]
      refine expect_mono _ fun r => ?_
      by_cases hJ : J < (n + 1) * C.P.tau
      · simp only [pi_after J _ _ _ hJ, pi_simulate_embed, pi_embed_empty, expect_bind, expect_pure]
        rw [Nat.succ_mul] at hJ
        refine pi_mapList_hit (hit := fun sc => n * C.P.tau + sc.2 = J) hκ (fun a _ ha => ?_) ?_
          (fun a ha hit g hg => ?_)
          (fun bs => ((k (ivpre, bs)).simulate (C.keyHyb J.succ) (r.2, n + 1)).expect f)
          fun _ => expect_nonneg _ hf
        · by_cases h1 : n * C.P.tau + a.2 < J
          · rw [ite_eq_left h1, ite_eq_left (by omega)]; exact (lift_unifSet _ _).symm
          · rw [ite_eq_right h1, ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
        · have : (sets.zipIdx.map (·.2)).Pairwise (· ≠ ·) := by
            rw [List.zipIdx_map_snd]; exact List.nodup_range'
          exact (List.pairwise_map.1 this).imp fun h ⟨a, b⟩ => h (by omega)
        · have hm : a.1 ∈ sets := List.fst_mem_of_mem_zipIdx ha
          rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
          have hnd : a.1.Nodup := v3.sublist (List.sublist_flatten_of_mem hm)
          refine Rat.le_trans (pi_perm_list (fun tj : Nat × Nat => ivAdd r.1 tj.1 tj.2) hN a.1 [] ?_
            (fun _ _ => rfl) (by simpa using v2 _ hm) g hg) ?_
          · rw [List.Nodup, List.pairwise_map]
            refine List.Pairwise.imp_of_mem (fun {x y} hx hy hne e => hne ?_) hnd
            have bx := v4 x (List.mem_flatten.2 ⟨_, hm, hx⟩)
            have by' := v4 y (List.mem_flatten.2 ⟨_, hm, hy⟩)
            have := pi_ivAdd_inj _ bx.1 bx.2 by'.1 by'.2 e
            exact Prod.ext this.1 this.2
          · exact Rat.mul_le_mul_of_nonneg_right (pi_pow_mono hρ (v2 _ hm)) (expect_nonneg _ hg)
      · rw [Nat.succ_mul] at hJ
        rw [pi_mapList_embed (G := fun sc : List (Nat × Nat) × Nat =>
          if n * C.P.tau + sc.2 < J.succ then unifSet sc.1 else C.encSet r.1 sc.1) fun a ha => ?_]
        · simp only [pi_simulate_embed, pi_embed_empty, expect_bind, expect_pure]
          rw [← expect_mul_left]; exact expect_mono _ fun bs => ih _ (hk' _) _ _
        · have := (List.mem_zipIdx ha).2.1
          rw [ite_eq_left (by omega), ite_eq_left (by omega)]; exact (lift_unifSet _ _).symm

theorem prpIdeal_prpAdv {B : Prog C.MuSig Bool} {n} (hB : B.AtMost (C.badNew n) 0) (hn : n < 2 ^ 128) (J : Nat) :
    prpIdeal (C.prpAdv B J) ≤ ((2 ^ 128 : Rat) / (2 ^ 128 - n)) ^ n * C.keyProb B (J + 1) := by
  have := pi_main hn J B hB [] 0 (fun r => ind (r.1 = true)) fun _ => ind_nonneg _
  simp only [prpIdeal, prpAdv, prob_eq, simulate_bind, simulate_pure, expect_bind, expect_pure]
  exact this

end Ctx
end Faest

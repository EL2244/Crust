import Aggregate.Inner.Proof.BoolHalf.Main
import Aggregate.Unregistered.Proof.Inner.BoolClose

open Finset Polynomial Aggregate.Circuit Aggregate.Circuit.Compact Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Circuit.Rounds.Circ
open Aggregate.Iop.Front Aggregate.Iop.Complete Aggregate.Iop.Inner.Sum
open Aggregate.Iop.Inner.BoolProof (h2 all_bind all_draw nd_all rounds_sound rounds_live deg_eq deg_plain deg_lane sum_eq sum_plain sum_lane fit_eq fit_plain fit_lane up msum deg_lag lag_at deg_skip skip_at skip_fit rev_perm rev_nodup)
open scoped Classical

namespace Aggregate.Iop.Inner.Any.BoolK

variable {K E : Type} [Field K] [Field E] [Algebra K E] (B : Bool8 K E) (n : ℕ) (Z : ℕ → ℕ → W)

noncomputable def q1 (lag rt p : ℕ → E) : E :=
  ∑ t ∈ range (2 ^ 12), eqv 12 rt t * ∑ y ∈ range (2 ^ 5), B.zk y *
    (xt B n Z lag 0 t y p * xt B n Z lag 1 t y p + xt B n Z lag 2 t y p * xt B n Z lag 3 t y p +
      xt B n Z lag 4 t y p)
noncomputable def yk (lag zo : ℕ → E) (k : Fin 5) (y : ℕ) (q : ℕ → E) : E :=
  ∑ t ∈ range (2 ^ 12), eqv 12 q t * xt B n Z lag k t y zo
noncomputable def q2 (lag zo q : ℕ → E) : E :=
  ∑ y ∈ range (2 ^ 5), B.zk y * (yk B n Z lag zo 0 y q * yk B n Z lag zo 1 y q +
    yk B n Z lag zo 2 y q * yk B n Z lag zo 3 y q)
noncomputable def vk (lag zo zt : ℕ → E) (k : Fin 5) (u : ℕ → E) : E :=
  ∑ y ∈ range (2 ^ 5), eqv 5 u y * yk B n Z lag zo k y zt
noncomputable def q3 (lag zo zt u : ℕ → E) : E :=
  (∑ y ∈ range (2 ^ 5), eqv 5 u y * B.zk y) * (vk B n Z lag zo zt 0 u * vk B n Z lag zo zt 1 u +
    vk B n Z lag zo zt 2 u * vk B n Z lag zo zt 3 u)
def qh (ub : Fin 5 → E) (pl : Fin 4 → ℕ → E) (p' : ℕ → E) (w : Fin 4 → (ℕ → E) → E) (w' : (ℕ → E) → E)
    (p : ℕ → E) : E :=
  ∑ q : Fin 4, ub q.castSucc * eqPt n (pl q) p * mT n Z (w q) p + ub 4 * eqPt n p' p * mT n Z w' p

theorem q1_ok (lag rt : ℕ → E) : MDeg 2 (q1 B n Z lag rt) ∧ Reads n (q1 B n Z lag rt) := by
  have a : ∀ k t y, AffOn (Set.Iio n) (xt B n Z lag k t y) := fun k t y => aff_ext1 n _
  have m := fun k t y => mdeg_of_aff (a k t y)
  refine ⟨msum _ fun t _ => (msum _ fun y _ => ((((m 0 t y).mul (m 1 t y)).add
    ((m 2 t y).mul (m 3 t y))).add (up (m 4 t y) (by norm_num))).const_mul _).const_mul _,
    fun p p' h => ?_⟩
  simp only [q1, fun k t y => (a k t y).reads p p' h]

theorem q2_ok (lag zo : ℕ → E) : MDeg 2 (q2 B n Z lag zo) ∧ Reads 12 (q2 B n Z lag zo) := by
  have a : ∀ k y, AffOn (Set.Iio 12) (yk B n Z lag zo k y) := fun k y => aff_ext1 12 _
  have m := fun k y => mdeg_of_aff (a k y)
  refine ⟨msum _ fun y _ => (((m 0 y).mul (m 1 y)).add ((m 2 y).mul (m 3 y))).const_mul _,
    fun p p' h => ?_⟩
  simp only [q2, fun k y => (a k y).reads p p' h]

theorem q3_ok (lag zo zt : ℕ → E) : MDeg 3 (q3 B n Z lag zo zt) ∧ Reads 5 (q3 B n Z lag zo zt) := by
  have a : ∀ k, AffOn (Set.Iio 5) (vk B n Z lag zo zt k) := fun k => aff_ext1 5 _
  have m := fun k => mdeg_of_aff (a k)
  have z := aff_ext1 5 B.zk
  refine ⟨(mdeg_of_aff z).mul (((m 0).mul (m 1)).add ((m 2).mul (m 3))), fun p p' h => ?_⟩
  have := z.reads p p' h
  simp only [q3, fun k => (a k).reads p p' h]
  exact congrArg (· * _) this

theorem qh_ok (ub : Fin 5 → E) (pl : Fin 4 → ℕ → E) (p' : ℕ → E) (w : Fin 4 → (ℕ → E) → E) (w' : (ℕ → E) → E) :
    MDeg 2 (qh n Z ub pl p' w w') ∧ Reads n (qh n Z ub pl p' w w') := by
  have a : ∀ w : (ℕ → E) → E, AffOn (Set.Iio n) (mT n Z w) := fun w => aff_ext1 n _
  have e := fun (c : E) (q : ℕ → E) => (AffOn.eqPt_right n q).const_mul c
  have m := fun c q w => (mdeg_of_aff (e c q)).mul (mdeg_of_aff (a w))
  refine ⟨(msum _ fun q _ => m _ _ _).add (m _ _ _), fun p p' h => ?_⟩
  have e' : ∀ q, eqPt n q p = eqPt n q p' := fun q => (AffOn.eqPt_right n q).reads p p' h
  simp only [qh, fun w => (a w).reads p p' h, e']

theorem vk_eq (lag zo zt zy : ℕ → E) (k : Fin 5) :
    vk B n Z lag zo zt k zy = fT B n Z lag zo zt zy k := by
  simp only [vk, yk, fT, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem deg_q1 (hf : Set.InjOn B.f8 (Set.Iio 256)) (rt p : ℕ → E) :
    Deg 126 fun z => q1 B n Z (B.lag z) rt p := by
  have x : ∀ k t y, Deg 63 fun z => xt B n Z (B.lag z) k t y p := fun k t y =>
    Deg.sum _ fun i _ => (Deg.sum _ fun s hs =>
      (deg_lag B hf (mem_range.1 hs)).mul (Deg.const 0 _)).const_mul _
  exact Deg.sum _ fun t _ => (Deg.sum _ fun y _ => ((((x 0 t y).mul (x 1 t y)).add
    ((x 2 t y).mul (x 3 t y))).add ((x 4 t y).mono (by norm_num))).const_mul _).const_mul _

noncomputable def gi (s : ℕ) (ro : ℕ → E) : E :=
  ∑ i ∈ range (2 ^ n), eqv n ro i * ∑ th ∈ range (2 ^ 11), eqv 11 (drop n ro) th * inner B i (Z i) th s

theorem aff_gi (s : ℕ) : AffOn (Set.Iio (n + 11)) (gi B n Z s) :=
  AffOn.sum _ fun i _ => aff_mul (AffOn.eqv n i) ((aff_ext1 11 fun th => inner B i (Z i) th s).drop n)
    (fun k hk hk' => by simp at hk hk'; omega) (fun k hk => by simp at hk ⊢; omega)
    fun k hk => by simp at hk ⊢; omega

variable [CharP E 2]

theorem gi_bits (s : ℕ) {i th : ℕ} (hi : i < 2 ^ n) (ht : th < 2 ^ 11) :
    gi B n Z s (bitsOf (2 ^ n * th + i)) = inner B i (Z i) th s := by
  rw [gi, sum_eqv_of_bits hi fun k hk => by rw [bitsOf_add hi, if_pos hk],
    sum_eqv_of_bits ht fun k _ => by rw [drop, bitsOf_add hi, if_neg (by omega)]; simp]

theorem g_at (hf : Set.InjOn B.f8 (Set.Iio 256)) {s : ℕ} (hs : s < 64) (ro : ℕ → E) :
    ∑ i ∈ range (2 ^ n), eqv n ro i * q1 B n Z (B.lag (B.f8 s))
      (fun k => if k = 0 then B.r0 else ro (n + k - 1)) (bitsOf i) = gi B n Z s ro := by
  refine sum_congr rfl fun i hi => congrArg _ ?_
  have x : ∀ k t y, xt B n Z (B.lag (B.f8 s)) k t y (bitsOf i) = facAt B i (Z i) k t y s :=
    fun k t y => by rw [xt, sum_eqv_bits (mem_range.1 hi), lag_at B hf hs]
  simp only [q1, x]
  refine (sum_eqv_add 1 11 _ _).trans (sum_congr rfl fun th _ => ?_)
  rw [inner, mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [eqv_congr (n := 1) (p' := fun _ => B.r0) (fun b hb => if_pos (by omega)),
    eqv_congr (n := 11) (p' := drop n ro) (fun b _ => by
      rw [if_neg (by omega), drop]; congr 1; omega), pow_one, show (2 : ℕ) ^ 5 = 32 by norm_num]
  ring

theorem qh_total (ub : Fin 5 → E) (pl : Fin 4 → ℕ → E) (p' : ℕ → E) (w : Fin 4 → (ℕ → E) → E)
    (w' : (ℕ → E) → E) : ∑ x ∈ range (2 ^ n), qh n Z ub pl p' w w' (bitsOf x) =
      ∑ q : Fin 4, ub q.castSucc * mT n Z (w q) (pl q) + ub 4 * mT n Z w' p' := by
  simp only [mT, Fin.sum_univ_four, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  simp only [qh, mT, Fin.sum_univ_four, eqPt_bits, sum_eqv_bits (mem_range.1 hx)]
  ring

theorem q2_total (lag rt zo : ℕ → E) : q1 B n Z lag rt zo + cbT B n Z lag rt zo =
    ∑ t ∈ range (2 ^ 12), eqv 12 rt t * q2 B n Z lag zo (bitsOf t) := by
  rw [q1, cbT, ← sum_add_distrib]
  refine sum_congr rfl fun t ht => ?_
  rw [← mul_add, ← sum_add_distrib, q2]
  refine congrArg _ (sum_congr rfl fun y _ => ?_)
  simp only [yk, sum_eqv_bits (mem_range.1 ht)]
  linear_combination (B.zk y * xt B n Z lag 4 t y zo) * (h2 (E := E))

theorem q3_total (lag zo zt : ℕ → E) :
    q2 B n Z lag zo zt = ∑ y ∈ range (2 ^ 5), q3 B n Z lag zo zt (bitsOf y) :=
  sum_congr rfl fun y hy => by simp only [q3, vk, sum_eqv_bits (mem_range.1 hy)]

section Claims
variable [Algebra (ZMod 2) K] (β : Module.Basis (Fin 64) (ZMod 2) K) (lr0 : ℕ) (a : Tab K)

theorem link_iff (hC : CarriedStmt) (hβ : ∀ z, β z = B.x ^ (z : ℕ)) (q : Fin 4) (l : Link E) :
    LinkAt β n lr0 q l a ↔ mT n (words β n lr0 a) (linkWeight q l) l.pl = l.val := by
  refine Eq.congr_left (sum_congr rfl fun i _ => ?_)
  rw [carried, ← (hC K E β B n lr0 a i hβ).2.1 q l]
  simp only [mul_sum, mul_assoc]

theorem sample_iff (hC : CarriedStmt) (hβ : ∀ z, β z = B.x ^ (z : ℕ)) (p : ℕ → E) (v : E) :
    Sample1 n lr0 p v a ↔ mT n (words β n lr0 a) (sampleWeight B (drop n p)) p = v := by
  refine Eq.congr_left (sum_congr rfl fun i _ => ?_)
  rw [carried, ← (hC K E β B n lr0 a i hβ).2.2 (drop n p)]
  simp only [mul_sum, mul_assoc]
  rfl

end Claims

theorem out_is [Algebra (ZMod 2) K] [Fintype E] (hC : CarriedStmt) (P : Parts K E) (hL : P.Layout)
    (hB : Consts B P.β) (hF : Fills B P) (a : Tab K) : OutIs P.n (words P.β P.n P.lr0 a) P.lr0
      fun o => o.1.Holds P.β P.g₀ a ∧ o.2.1.Holds P.data ∧ o.2.2.Holds P.data := fun zo p zc v lam x y =>
  and_congr (point_iff P.β P.g₀ P.n P.lr0 hL.1 hL.2.1 hL.2.2.1 a _
      (fun i => (hC K E P.β B P.n P.lr0 a i hB.2.2.2).1) zo p v)
    (and_congr (sig_iff P.data hF.2.2.1 hF.2.2.2.1 hF.2.2.2.2 zc p lam x)
      (block_iff P.data hF.2.2.1 hF.2.2.2.1 hF.2.2.2.2 zc p lam y))

theorem bool_sound_of (hIn : InnerStmt) (hStep : StepStmt) (hSplit : SplitStmt) (hAff : AffStmt)
    (hC : CarriedStmt) : BoolStmt := by
  intro K E _ _ _ _ _ _ P B κ hL hB hF h127 hn l p v a hbad
  have le : ∀ d : ℕ, d ≤ 127 → (d : ℚ) / Fintype.card E ≤ κ := fun d hd =>
    le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hd) Front.card_pos.le) h127
  obtain ⟨hf, hin⟩ := hIn K E P.β B hB
  rw [hF.1]
  set n := P.n
  set Z := words P.β n P.lr0 a with hZd
  have close := fun z rt zo zt zy f cb moved => closing_doomed B n Z hStep hSplit hAff hB.1
    (fun i j hj => if_neg (by omega)) P.lr0 (out_is B hC P hL hB hF a)
    (by exact_mod_cast le 2 (by norm_num)) l (drop n p) z rt zo zt zy f cb moved
  by_cases hcar : (∀ q, LinkAt P.β n P.lr0 q (l q) a) ∧ Sample1 n P.lr0 p v a
  · have hc : ¬ Circuit P.β n P.lr0 B.s a := fun h => hbad ⟨hF.2.1 ▸ h, hcar⟩
    obtain ⟨i, hi, th, ht, s, hs, hne⟩ : ∃ i < 2 ^ n, ∃ th < 2 ^ 11, ∃ s < 64, inner B i (Z i) th s ≠ 0 := by
      by_contra h
      push Not at h
      exact hc fun i hi => (hin i _).2 (h i hi)
    refine doomed_draw_of _ ((chance_zero (aff_gi B n Z s)
      ⟨_, by rwa [gi_bits B n Z s hi ht]⟩).trans hn) fun r hr gs => ?_
    set rt : ℕ → E := fun k => if k = 0 then B.r0 else point r (n + k - 1) with hrt
    have dG : Deg 126 fun z => ∑ i ∈ range (2 ^ n), eqv n (point r) i * q1 B n Z (B.lag z) rt (bitsOf i) :=
      Deg.sum _ fun i _ => (deg_q1 B n Z hf rt _).const_mul _
    refine doomed_draw_of {zu : E × (Fin 5 → E) | zu.1 ∈ {z | B.skip gs z =
        ∑ i ∈ range (2 ^ n), eqv n (point r) i * q1 B n Z (B.lag z) rt (bitsOf i)}}
      ((chance_fst _).trans_le ((((deg_skip B hf gs).chance_eq dG fun e => hr ?_)).trans
        (le 126 (by norm_num)))) fun zu hz => ?_
    · have := e (B.f8 s)
      rw [skip_at B hf gs hs, g_at B n Z hf hs] at this
      exact this.symm
    obtain ⟨d1, r1⟩ := q1_ok B n Z (B.lag zu.1) rt
    refine Doomed.bind (fun s₁ h1 => ?_) (rounds_sound _ Prod.fst wtEq (point r) d1
      (fun k c m => deg_eq _ k c.1 m.1) (fun k c m => sum_eq _ k c.1 m.1) (le 2 (by norm_num))
      (rev_nodup n) _ (fun _ _ => rfl) (by rw [wSum_eq (rev_perm n) r1]; exact hz))
    intro m
    refine doomed_check.2 fun _ => ?_
    by_cases hcb : m.1 = cbT B n Z (B.lag zu.1) rt s₁.2
    swap
    · exact all_bind _ fun s₂ => all_bind _ fun s₃ f => doomed_check.2 fun _ =>
        close _ _ _ _ _ _ _ _ fun h => hcb h.2.1
    obtain ⟨d2, r2⟩ := q2_ok B n Z (B.lag zu.1) s₁.2
    refine Doomed.bind (fun s₂ h2' => ?_) (rounds_sound _ id wtEq rt d2 (deg_eq rt) (sum_eq rt)
      (le 2 (by norm_num)) (rev_nodup 12) _ (fun _ _ => rfl) (by
        rw [wSum_eq (rev_perm 12) r2, ← q2_total, hcb]
        exact fun e => h1 (add_right_cancel e)))
    obtain ⟨d3, r3⟩ := q3_ok B n Z (B.lag zu.1) s₁.2 s₂.2
    refine Doomed.bind (fun s₃ h3 => ?_) (rounds_sound _ id wtOne 0 d3 deg_lane
      (fun k c m => sum_lane _ k c m) (le 3 (by norm_num)) (rev_nodup 5) _ (fun _ _ => rfl) (by
        rw [wSum_one (rev_perm 5) r3, ← q3_total]; exact h2'))
    intro f
    refine doomed_check.2 fun hc3 => close _ _ _ _ _ _ _ _ fun h => h3 ?_
    show s₃.1 = _
    rw [← hc3, q3, vk_eq, vk_eq, vk_eq, vk_eq, h.1 0, h.1 1, h.1 2, h.1 3,
      show (0 : Fin 4).castSucc = 0 by decide, show (1 : Fin 4).castSucc = 1 by decide,
      show (2 : Fin 4).castSucc = 2 by decide, show (3 : Fin 4).castSucc = 3 by decide,
      show (2 : ℕ) ^ 5 = 32 by norm_num]
  · simp only [link_iff B n P.β P.lr0 a hC hB.2.2.2, sample_iff B n P.β P.lr0 a hC hB.2.2.2] at hcar
    refine all_draw fun r gs => ?_
    let g : Fin 5 → E := Fin.snoc (fun q : Fin 4 => (l q).val + mT n Z (linkWeight q (l q)) (l q).pl)
      (v + mT n Z (sampleWeight B (drop n p)) p)
    have g4 : g 4 = v + mT n Z (sampleWeight B (drop n p)) p := Fin.snoc_last _ _
    have gq : ∀ q : Fin 4, g q.castSucc = (l q).val + mT n Z (linkWeight q (l q)) (l q).pl :=
      fun q => Fin.snoc_castSucc _ _ _
    have hg : ∃ i, g i ≠ 0 := by
      by_contra h
      push Not at h
      exact hcar ⟨fun q => (CharTwo.add_eq_zero.1 ((gq q).symm.trans (h _))).symm,
        (CharTwo.add_eq_zero.1 (g4.symm.trans (h 4))).symm⟩
    have h1 := (chance_affine 0 g (Or.inr hg)).trans (by exact_mod_cast le 1 (by norm_num))
    refine doomed_draw_of _ (chance_snd_le (fun _ : E => {η : Fin 5 → E | 0 + ∑ i, η i * g i = 0})
      ((chance_nonneg _).trans h1) fun _ => h1) fun zu hz => ?_
    obtain ⟨dh, rh⟩ := qh_ok n Z zu.2 (fun q => (l q).pl) p (fun q => linkWeight q (l q))
      (sampleWeight B (drop n p))
    refine Doomed.bind (fun s₁ h1 => ?_) (rounds_sound _ Prod.snd wtOne 0 dh
      (fun k c m => deg_plain k c.2 m.2) (fun k c m => sum_plain _ k c.2 m.2) (le 2 (by norm_num))
      (rev_nodup n) _ (fun _ _ => rfl) (by
        rw [wSum_one (rev_perm n) rh, qh_total]
        intro e
        apply hz
        have := CharTwo.add_eq_zero.2 e
        show 0 + ∑ i, zu.2 i * g i = 0
        rw [Fin.sum_univ_castSucc, show Fin.last 4 = 4 from rfl, g4]
        simp only [gq, mul_add, sum_add_distrib]
        linear_combination this))
    intro m
    refine doomed_check.2 fun hc => all_bind _ fun s₂ => all_bind _ fun s₃ f => doomed_check.2 fun _ =>
      close _ _ _ _ _ _ _ _ fun h => h1 ?_
    show s₁.1.2 = _
    simp only [hc, h.2.2.1, h.2.2.2, qh]

theorem bool_live_of (hIn : InnerStmt) (hStep : StepStmt) (hSplit : SplitStmt) (hAff : AffStmt)
    (hC : CarriedStmt) : BoolLiveStmt := by
  intro K E _ _ _ _ _ _ P B δ a hL hB hF h0 h1 hs1 hs hc l p v cq c₂
  obtain ⟨hf, hin⟩ := hIn K E P.β B hB
  rw [hF.2.1] at hc
  rw [hF.1]
  simp only [link_iff B P.n P.β P.lr0 a hC hB.2.2.2] at cq
  rw [sample_iff B P.n P.β P.lr0 a hC hB.2.2.2] at c₂
  set n := P.n
  set Z := words P.β n P.lr0 a with hZd
  refine nd_all h0 h1 fun r => ?_
  set rt : ℕ → E := fun k => if k = 0 then B.r0 else point r (n + k - 1) with hrt
  have dG : Deg 126 fun z => ∑ i ∈ range (2 ^ n), eqv n (point r) i * q1 B n Z (B.lag z) rt (bitsOf i) :=
    Deg.sum _ fun i _ => (deg_q1 B n Z hf rt _).const_mul _
  obtain ⟨gs, hgs⟩ := skip_fit B hf dG fun s hs' => by
    rw [g_at B n Z hf hs']
    refine sum_eq_zero fun i hi => mul_eq_zero_of_right _ (sum_eq_zero fun th ht => ?_)
    rw [(hin i _).1 (hc i (mem_range.1 hi)) th (mem_range.1 ht) s hs', mul_zero]
  refine nd_send gs (nd_all h0 h1 fun zu => ?_)
  obtain ⟨d1, r1⟩ := q1_ok B n Z (B.lag zu.1) rt
  obtain ⟨dh, rh⟩ := qh_ok n Z zu.2 (fun q => (l q).pl) p (fun q => linkWeight q (l q))
    (sampleWeight B (drop n p))
  refine nd_bind (fun s₁ e₁ => ?_) (rounds_live _ (fun i : Bool => if i then Prod.fst else Prod.snd)
    (fun i => if i then wtEq else wtOne) (point r) (d := 2)
    (Q := fun i => if i then q1 B n Z (B.lag zu.1) rt else qh n Z zu.2 (fun q => (l q).pl) p
      (fun q => linkWeight q (l q)) (sampleWeight B (drop n p)))
    (fun i => by cases i; exacts [dh, d1]) (fun k c φ hφ e => ?_) h0 h1 (rev_nodup n) _
    (fun _ _ _ => rfl) fun i => ?_)
  rotate_left
  · obtain ⟨m₁, h₁⟩ := fit_eq (point r) k c.1 (hφ true) (e true)
    obtain ⟨m₂, h₂⟩ := fit_plain (point r k) k c.2 (hφ false) (e false)
    exact ⟨(m₁, m₂), fun i x => by cases i; exacts [h₂ x, h₁ x]⟩
  · cases i
    · show _ = wSum wtOne _ _ _
      simp only [Bool.false_eq_true, if_false]
      rw [wSum_one (rev_perm n) rh, qh_total, c₂]
      simp only [cq]
    · show _ = wSum wtEq _ _ _
      simp only [if_true]
      rw [wSum_eq (rev_perm n) r1, hgs]
  have e1 : s₁.1.1 = q1 B n Z (B.lag zu.1) rt s₁.2 := e₁ true
  have eh : s₁.1.2 = qh n Z zu.2 (fun q => (l q).pl) p (fun q => linkWeight q (l q))
    (sampleWeight B (drop n p)) s₁.2 := e₁ false
  let mv : Fin 5 → E := Fin.snoc (fun q : Fin 4 => mT n Z (linkWeight q (l q)) s₁.2)
    (mT n Z (sampleWeight B (drop n p)) s₁.2)
  have m4 : mv 4 = mT n Z (sampleWeight B (drop n p)) s₁.2 := Fin.snoc_last _ _
  have mq : ∀ q : Fin 4, mv q.castSucc = mT n Z (linkWeight q (l q)) s₁.2 := fun q => Fin.snoc_castSucc _ _ _
  refine nd_send (cbT B n Z (B.lag zu.1) rt s₁.2, mv) (nd_check (by simp only [eh, qh, m4, mq]) ?_)
  obtain ⟨d2, r2⟩ := q2_ok B n Z (B.lag zu.1) s₁.2
  refine nd_bind (fun s₂ e₂ => ?_) (rounds_live _ (fun _ : PUnit => id) (fun _ => wtEq) rt
    (Q := fun _ => q2 B n Z (B.lag zu.1) s₁.2) (fun _ => d2)
    (fun k c φ hφ e => let ⟨m, hm⟩ := fit_eq rt k c (hφ ⟨⟩) (e ⟨⟩); ⟨m, fun _ => hm⟩) h0 h1
    (rev_nodup 12) _ (fun _ _ _ => rfl) fun _ => by
      rw [wSum_eq (rev_perm 12) r2, ← q2_total, ← e1]; dsimp only [id])
  obtain ⟨d3, r3⟩ := q3_ok B n Z (B.lag zu.1) s₁.2 s₂.2
  refine nd_bind (fun s₃ e₃ => ?_) (rounds_live _ (fun _ : PUnit => id) (fun _ => wtOne) 0
    (Q := fun _ => q3 B n Z (B.lag zu.1) s₁.2 s₂.2) (fun _ => d3)
    (fun k c φ hφ e => let ⟨m, hm⟩ := fit_lane ((0 : ℕ → E) k) k c (hφ ⟨⟩) (e ⟨⟩); ⟨m, fun _ => hm⟩)
    h0 h1 (rev_nodup 5) _ (fun _ _ _ => rfl) fun _ => by
      rw [wSum_one (rev_perm 5) r3, ← q3_total]; exact e₂ ⟨⟩)
  refine nd_send (fun k => vk B n Z (B.lag zu.1) s₁.2 s₂.2 k.castSucc s₃.2) (nd_check ?_ ?_)
  · have e3 : s₃.1 = q3 B n Z (B.lag zu.1) s₁.2 s₂.2 s₃.2 := e₃ ⟨⟩
    beta_reduce
    rw [e3, q3, show (0 : Fin 4).castSucc = 0 by decide, show (1 : Fin 4).castSucc = 1 by decide,
      show (2 : Fin 4).castSucc = 2 by decide, show (3 : Fin 4).castSucc = 3 by decide,
      show (2 : ℕ) ^ 5 = 32 by norm_num]
  exact closing_passes B n Z hStep hSplit hAff hB.1 (fun i j hj => if_neg (by omega)) P.lr0
    (out_is B hC P hL hB hF a) h0 h1 hs1 hs l (drop n p) _ _ _ _ _ _ _ _
    ⟨fun k => vk_eq B n Z _ _ _ _ _, by dsimp only, mq, m4⟩

end Aggregate.Iop.Inner.Any.BoolK

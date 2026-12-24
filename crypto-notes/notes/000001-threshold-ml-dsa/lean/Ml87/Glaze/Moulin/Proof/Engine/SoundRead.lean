import Ml87.Glaze.Moulin.Proof.Engine.SoundRing
-- A copy of `Moulin.Proof.Engine.SoundRead`, cut to what is used here, with no constant changed.
noncomputable section
namespace Moulin.Engine.Sound
open Classical Finset
variable {G : Setup} {ι κ : Type}

theorem lenSq_neg (x : O) : lenSq (-x) = lenSq x := by simp only [lenSq, co_neg, neg_sq]
attribute [local irreducible] size lenSq co cen
theorem size_sum_mul (s : Finset ι) (a b : ι → O) :
    (size (∑ i ∈ s, a i * b i) : ℤ) ^ 2 ≤ (∑ i ∈ s, lenSq (a i)) * ∑ i ∈ s, lenSq (b i) := by
  have h0 (x : O) : (0 : ℝ) ≤ lenSq x := by exact_mod_cast lenSq_nonneg x
  have h1 : (size (∑ i ∈ s, a i * b i) : ℝ) ≤ ∑ i ∈ s, √(lenSq (a i)) * √(lenSq (b i)) := by
    refine le_trans (b := ∑ i ∈ s, (size (a i * b i) : ℝ)) (by exact_mod_cast size_sum s fun i => a i * b i)
      (sum_le_sum fun i _ => ?_)
    rw [← Real.sqrt_mul (h0 _)]
    exact Real.le_sqrt_of_sq_le (by exact_mod_cast size_mul_sq_le (a i) (b i))
  have h2 := sum_mul_sq_le_sq_mul_sq s (fun i => √(lenSq (a i))) fun i => √(lenSq (b i))
  simp only [Real.sq_sqrt (h0 _)] at h2
  exact_mod_cast (pow_le_pow_left₀ (by positivity) h1 2).trans h2
theorem sum_le_subtype [Fintype ι] (p : ι → Prop) (s : Finset κ) (e : κ → ι) (he : Set.InjOn e s) (hp : ∀ k ∈ s, p (e k))
    (f : ι → ℤ) (hf : ∀ s, 0 ≤ f s) : ∑ k ∈ s, f (e k) ≤ ∑ t : {t // p t}, f t := by
  rw [← sum_image he, ← sum_subtype (univ.filter p) (by simp) f]
  exact sum_le_sum_of_subset_of_nonneg (fun t ht => by
    obtain ⟨k, hk, rfl⟩ := mem_image.1 ht; simpa using hp k hk) fun _ _ _ => hf _
theorem rounded_gap {a n : O} {b : ℤ} (hn : 2 * (size n : ℤ) < b) : rounded b (b • a + n) = a := ext_co fun i hi => by
  have hb : 0 < b := by omega
  rw [rounded, co_onCo, if_pos hi, co_add, co_smul]
  obtain ⟨h1, h2⟩ := rnd_spec (b * co a i + co n i) hb
  obtain ⟨h3, h4⟩ := abs_le.1 (abs_co_le n i)
  set r := rnd (b * co a i + co n i) b
  have h5 : b * (co a i - r) < b * 1 := by linarith
  have h6 : b * (-1) < b * (co a i - r) := by linarith
  have := lt_of_mul_lt_mul_left h5 hb.le; have := lt_of_mul_lt_mul_left h6 hb.le
  omega
theorem strand_sub (d j : ℕ) (x y : O) : strand d j (x - y) = strand d j x - strand d j y :=
  map_sub (AddMonoidHom.mk' (strand d j) (strand_add d j)) x y
theorem strand_sum' (d j : ℕ) (s : Finset ι) (f : ι → O) : strand d j (∑ i ∈ s, f i) = ∑ i ∈ s, strand d j (f i) :=
  map_sum (AddMonoidHom.mk' (strand d j) (strand_add d j)) f s

variable {D : Scene G} {V : Field G → O} {w : Part G → O}
def keyOf (g : Fin 32) : Part G := if g.val < 16 then .sk else .uk
theorem plain_ub (D : Scene G) (w : Part G → O) (g : Fin 32) : D.plain w (.ub g) =
    ∑ j ∈ D.t.old, ∑ e, D.s.W j g e * w (.rk j e) + Θ • strand 16 (g % 16) (w (keyOf g)) := by
  rw [keyOf, apply_ite w]; rfl
theorem honest_ub {i : Party G} {x : FirstDraws G} (hi : i ∈ D.t.old) (hx : Small i x)
    (hr : ∀ e, Cong Q (w (.rk i e)) (x.w (.rk i e))) (g : Fin 32) : Cong Q0 (D.first x 0 (.line (.ub g)))
      (∑ e, D.s.W i g e * w (.rk i e) + Θ • strand 16 (g % 16) (x.w (keyOf g)) + x.e (.ub g)) := by
  refine (cong_pos Q0 _).trans ?_
  rw [plain_ub, Pi.zero_apply, add_zero, sum_eq_single_of_mem i hi fun b _ hb => by simp [hx.other b hb]]
  exact ((Cong.sum _ fun e _ => (Cong.refl _ _).mul ((hr e).symm.of_dvd Q0_dvd_Q)).add (Cong.refl _ _)).add (Cong.refl _ _)
def plantNoise (D : Scene G) (V : Field G → O) (w : Part G → O) (π : Trapdoor G) (g : Fin 32) (c : Party G) : O :=
  ∑ e, (π c g).2 e * cen Q0 (full D V w (.rk c e)) + ∑ e, -(π c g).1 e * cen Q0 (full D V w (.e2 c e))
theorem corrupt_ub {π : Trapdoor G} {c : Party G} (g : Fin 32)
    (hW : ∀ i, D.s.W c g i = pos Q0 (∑ e, (π c g).1 e * D.s.Ae e i + (π c g).2 i)) :
    Cong Q0 (∑ e, D.s.W c g e * w (.rk c e) - ∑ e, (π c g).1 e * V (.line (.ua c e))) (plantNoise D V w π g c) := by
  have h1 : Cong Q0 (∑ i, D.s.W c g i * w (.rk c i)) (∑ i, (∑ e, (π c g).1 e * D.s.Ae e i + (π c g).2 i) * w (.rk c i)) :=
    Cong.sum _ fun i _ => (hW i ▸ cong_pos Q0 _).mul (Cong.refl _ _)
  have h2 : Cong Q0 (plantNoise D V w π g c)
      (∑ e, (π c g).2 e * full D V w (.rk c e) + ∑ e, -(π c g).1 e * full D V w (.e2 c e)) :=
    (Cong.sum _ fun e _ => (Cong.refl _ _).mul (cong_cen _ _)).add (Cong.sum _ fun e _ => (Cong.refl _ _).mul (cong_cen _ _))
  refine (h1.sub (Cong.refl _ _)).trans (Cong.trans (cong_of_eq ?_) h2.symm)
  have h3 : ∑ i, (∑ e, (π c g).1 e * D.s.Ae e i) * w (.rk c i) = ∑ e, (π c g).1 e * ∑ i, D.s.Ae e i * w (.rk c i) := by
    simp only [sum_mul, mul_sum, mul_assoc]; exact sum_comm
  simp only [full, shownSide, Scene.secret, Scene.plain, zero_add, add_mul, sum_add_distrib, h3, neg_mul, mul_add, mul_neg,
    neg_neg, sum_neg_distrib]
  ring
theorem short_one (hs : Short D V w) :
    25 * (len2 fun t : {t // D.Has 1 t} => cen QK (full D V w t)) ≤ 128 ^ 2 * (5 * 2 ^ 39) := by
  have h := hs 1
  rwa [fullLen, modOf, Matrix.cons_val_one, Matrix.cons_val_zero] at h
theorem vec_two {α : Type} (a b c : α) : ![a, b, c] 2 = c := rfl
theorem modOf_two : modOf 2 = Q0 := vec_two ..
theorem theta_two : theta 2 = 3 * 2 ^ 42 := vec_two ..
theorem short_two (hs : Short D V w) :
    25 * (len2 fun t : {t // D.Has 2 t} => cen Q0 (full D V w t)) ≤ 128 ^ 2 * (3 * 2 ^ 42) := by
  have h := hs 2
  rwa [fullLen, modOf_two, theta_two] at h
theorem plant_size {π : Trapdoor G} (hπ : π.Short D.t.old) (hs : Short D V w) (g : Fin 32) :
    size (∑ c ∈ D.t.old ∩ G.C, plantNoise D V w π g c) ≤ 4050 * 92988770 := by
  let e : Party G × (Fin 6 ⊕ Fin 6) → Slot G := fun p => p.2.elim (.rk p.1) (.e2 p.1)
  let a : Party G × (Fin 6 ⊕ Fin 6) → O := fun p => p.2.elim (π p.1 g).2 fun i => -(π p.1 g).1 i
  have h1 := size_sum_mul ((D.t.old ∩ G.C) ×ˢ univ) a fun p => cen Q0 (full D V w (e p))
  have h2 := sum_le_subtype (D.Has 2) ((D.t.old ∩ G.C) ×ˢ univ) e
    (by rintro ⟨c, i | i⟩ - ⟨c', i' | i'⟩ - h <;> cases h <;> rfl)
    (by rintro ⟨c, i | i⟩ h <;> exact ⟨rfl, (mem_inter.1 (mem_product.1 h).1).1⟩)
    (fun t => lenSq (cen Q0 (full D V w t))) fun _ => lenSq_nonneg _
  have h3 : 25 * (len2 fun t : {t // D.Has 2 t} => cen Q0 (full D V w t)) ≤ 128 ^ 2 * (3 * 2 ^ 42) := short_two hs
  rw [len2_eq] at h3
  have h4 : ∑ p ∈ (D.t.old ∩ G.C) ×ˢ univ, lenSq (a p) ≤ 4050 ^ 2 := by
    refine le_trans (le_of_eq ?_) (hπ.2 g)
    rw [sum_product]
    exact sum_congr rfl fun c _ => by simp [a, Fintype.sum_sum_type, len2_eq, lenSq_neg, add_comm]
  have h5 : ∑ p ∈ (D.t.old ∩ G.C) ×ˢ univ, a p * cen Q0 (full D V w (e p)) =
      ∑ c ∈ D.t.old ∩ G.C, plantNoise D V w π g c := by
    rw [sum_product]; exact sum_congr rfl fun c _ => by rw [Fintype.sum_sum_type]; rfl
  rw [h5] at h1
  have h6 := h1.trans (mul_le_mul h4 (h2.trans (show _ ≤ (92988770 : ℤ) ^ 2 by linarith))
    (sum_nonneg fun _ _ => lenSq_nonneg _) (by positivity))
  rw [← mul_pow] at h6
  exact_mod_cast (abs_le_of_sq_le_sq' h6 (by positivity)).2
theorem key_size (hs : Short D V w) (g : Fin 32) : size (cen QK (w (keyOf g))) ≤ 92988770 := by
  have h3 : 25 * (len2 fun t : {t // D.Has 1 t} => cen QK (full D V w t)) ≤ 128 ^ 2 * (5 * 2 ^ 39) := short_one hs
  have a := lenSq_le_len2 (fun s : {s // D.Has 1 s} => cen QK (full D V w s)) ⟨.sk, rfl⟩
  have b := lenSq_le_len2 (fun s : {s // D.Has 1 s} => cen QK (full D V w s)) ⟨.uk, rfl⟩
  rw [show full D V w (⟨.sk, rfl⟩ : {s // D.Has 1 s}) = w .sk from zero_add _] at a
  rw [show full D V w (⟨.uk, rfl⟩ : {s // D.Has 1 s}) = w .uk from zero_add _] at b
  unfold keyOf
  split_ifs <;> exact size_le_of_lenSq (by push_cast; linarith)
theorem key_whole {γ : O} {z : Part G → O} (opens : Opens D V w) (op : Opening D V γ z) (hs : Short D V w) :
    Cong Q (cen QK (w .sk)) (w .sk) := by
  have h1 : size (cen QK (w .sk)) ≤ 92988770 := key_size hs 0
  have h2 := opens γ z op .sk trivial
  have h3 : Cong QK (γ * cen QK (w .sk)) (z .sk) := ((Cong.refl QK γ).mul (cong_cen QK _)).trans (h2.of_dvd QK_dvd_Q)
  have h4 := op.gap.size_mul (cen QK (w .sk)); have h5 := op.keys.1
  have h6 := size_sub (γ * cen QK (w .sk)) (z .sk)
  have hQ : 2 ^ 60 < QK := by norm_num
  have e := eq_of_cong_lt h3 (by omega)
  exact op.gap.cancel dvd_rfl ((cong_of_eq e).trans h2.symm)
theorem read_line {j : Party G} (fit : Fit D j) (hs : Short D V w) {π : Trapdoor G} (hπ : π.Short D.t.old)
    (hW : ∀ c ∈ D.t.old ∩ G.C, ∀ g i, D.s.W c g i = pos Q0 (∑ e, (π c g).1 e * D.s.Ae e i + (π c g).2 i))
    (X : Party G → FirstDraws G) (ms : Party G → Field G → O) (hX : ∀ i ∈ D.t.old \ G.C, Small i (X i) ∧ ms i = D.first (X i) ∧
      ∀ e, Cong Q (w (.rk i e)) ((X i).w (.rk i e))) (g : Fin 32) :
    rounded Θ (cen Q0 (V (.line (.ub g)) - ∑ i ∈ D.t.old \ G.C, ms i (.line (.ub g)) -
      ∑ c ∈ D.t.old ∩ G.C, ∑ e, (π c g).1 e * V (.line (.ua c e)))) =
    strand 16 (g % 16) (cen QK (w (keyOf g)) - ∑ i ∈ D.t.old \ G.C, (X i).w (keyOf g)) := by
  set a := strand 16 (g % 16) (cen QK (w (keyOf g)) - ∑ i ∈ D.t.old \ G.C, (X i).w (keyOf g)) with ha
  set n := cen Q0 (full D V w (.e3 g)) - ∑ i ∈ D.t.old \ G.C, (X i).e (.ub g) +
    ∑ c ∈ D.t.old ∩ G.C, plantNoise D V w π g c with hn
  have hT : #(D.t.old \ G.C) ≤ 128 := (card_le_card sdiff_subset).trans fit.card
  have few (f : Party G → O) (hf : ∀ i ∈ D.t.old \ G.C, size (f i) ≤ 48) : size (∑ i ∈ D.t.old \ G.C, f i) ≤ 128 * 48 :=
    (size_sum _ _).trans ((sum_le_card_nsmul _ _ 48 hf).trans (Nat.mul_le_mul_right _ hT))
  have sa : size a ≤ 92988770 + 128 * 48 := (size_strand (by norm_num) _ _).trans ((size_sub _ _).trans
    (add_le_add (key_size hs g) (few _ fun i hi => ((hX i hi).1.w _).2)))
  have s3 : size (cen Q0 (full D V w (.e3 g))) ≤ 92988770 := by
    have h3 : 25 * (len2 fun t : {t // D.Has 2 t} => cen Q0 (full D V w t)) ≤ 128 ^ 2 * (3 * 2 ^ 42) := short_two hs
    have := lenSq_le_len2 (fun s : {s // D.Has 2 s} => cen Q0 (full D V w s)) ⟨.e3 g, rfl⟩
    exact size_le_of_lenSq (by push_cast; linarith)
  have sn : size n ≤ 92988770 + 128 * 48 + 4050 * 92988770 := (size_add _ _).trans (add_le_add ((size_sub _ _).trans
    (add_le_add s3 (few _ fun i hi => ((hX i hi).1.e _).2))) (plant_size hπ hs g))
  have c1 := Cong.sum (D.t.old \ G.C) fun i hi => ((hX i hi).2.1 ▸
    honest_ub (mem_sdiff.1 hi).1 (hX i hi).1 (hX i hi).2.2 g : Cong Q0 (ms i (.line (.ub g))) _)
  have c2 := Cong.sum (D.t.old ∩ G.C) fun c hc => corrupt_ub (V := V) (w := w) g (hW c hc g)
  have c3 := (cong_map (strand_add 16 (g % 16)) ((cong_cen QK (w (keyOf g))).of_dvd Q0_dvd_QK)).smul Θ
  have c4 := cong_cen Q0 (full D V w (.e3 g))
  have key : Cong Q0 (V (.line (.ub g)) - ∑ i ∈ D.t.old \ G.C, ms i (.line (.ub g)) -
      ∑ c ∈ D.t.old ∩ G.C, ∑ e, (π c g).1 e * V (.line (.ua c e))) (Θ • a + n) := by
    have := ((c4.symm.add c3.symm).sub c1).add c2
    have e3 : full D V w (.e3 g) = V (.line (.ub g)) + -D.plain w (.ub g) := rfl
    have e4 := sum_inter_add_sum_sdiff D.t.old G.C fun j => ∑ e, D.s.W j g e * w (.rk j e)
    obtain ⟨y, hy⟩ := this
    refine ⟨y, ?_⟩
    rw [← hy, hn, ha, strand_sub, strand_sum', smul_sub, smul_sum]
    rw [sum_add_distrib, sum_add_distrib, sum_sub_distrib]
    conv_rhs => arg 1; rw [e3, plain_ub, ← e4]
    ring
  have hQ : Q0 = 295147899166398641057 := by norm_num
  have sΘ := size_smul Θ a
  have sb := size_add (Θ • a) n
  rw [cen_congr key, cen_self, rounded_gap]
  · rw [show Θ = 1099511627776 by norm_num]; omega
  · rw [show Θ.natAbs = 1099511627776 by norm_num] at sΘ; omega
theorem reading (hK : HonestKeys) (hD : Drawn) : Reading := fun G D j V w γ z x k fit opens op hs hx own hr => by
  obtain ⟨π, x', ms, hπ, hW, rfl, hj, hi⟩ := hr
  let X : Party G → FirstDraws G := fun i => if i = j then x else x' i
  have hX : ∀ i ∈ D.t.old \ G.C, Small i (X i) ∧ ms i = D.first (X i) ∧ ∀ e, Cong Q (w (.rk i e)) ((X i).w (.rk i e)) := by
    intro i hm
    have hi' := (mem_sdiff.1 hm).1
    by_cases e : i = j
    · subst e
      simp only [X, if_pos]
      exact ⟨hx, hj, hK G D i V w γ z i x fit opens op hi' hx own⟩
    · obtain ⟨h1, h2, h3⟩ := hi i (mem_erase.2 ⟨e, hm⟩)
      simp only [X, if_neg e]
      have := (hD G i).1 _ h1
      exact ⟨this, h2, hK G D j V w γ z i (x' i) fit opens op hi' this fun e => by rw [h3, h2]⟩
  have line := read_line fit hs hπ hW X ms hX
  have rest (p : Part G) : ∑ i ∈ D.t.old \ G.C, (X i).w p = x.w p + ∑ i ∈ (D.t.old \ G.C).erase j, (x' i).w p := by
    rw [← add_sum_erase _ _ fit.mem]
    congr 1
    · simp [X]
    · exact sum_congr rfl fun i hi => by simp [X, (mem_erase.1 hi).1]
  have half (p : Part G) (o : ℕ) (ho : ∀ g < 16, ∃ h : o + g < 32, (o + g) % 16 = g ∧ keyOf ⟨o + g, h⟩ = p) :
      ∑ g ∈ range 16, Z ^ g * nth (fun g : Fin 32 => rounded Θ (cen Q0 (V (.line (.ub g)) -
        ∑ i ∈ D.t.old \ G.C, ms i (.line (.ub g)) - ∑ c ∈ D.t.old ∩ G.C, ∑ e, (π c g).1 e * V (.line (.ua c e))))) (o + g) +
        ∑ i ∈ (D.t.old \ G.C).erase j, (x' i).w p = cen QK (w p) - x.w p := by
    rw [sum_congr rfl (g := fun g => Z ^ g * strand 16 g (cen QK (w p) - ∑ i ∈ D.t.old \ G.C, (X i).w p)) fun g hg => by
      obtain ⟨h, h1, h2⟩ := ho g (mem_range.1 hg)
      rw [nth, dif_pos h, line, h2, h1], sum_strand (by norm_num), rest]
    ring
  refine Prod.ext ?_ (half .uk 16 fun g hg => ⟨by omega, by omega, if_neg (by simp)⟩)
  have := half .sk 0 fun g hg => ⟨by omega, by omega, if_pos (by simpa using hg)⟩
  simp only [zero_add] at this
  exact this
end Moulin.Engine.Sound

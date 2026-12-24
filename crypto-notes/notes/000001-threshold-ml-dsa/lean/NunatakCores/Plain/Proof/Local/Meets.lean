import NunatakCores.Plain.Proof.Local.Pass
import NunatakCores.Proof.Local.Rare
/-! # The four premises of the shared lemma -/
noncomputable section
namespace NunatakCores.Plain
open Classical Finset Function Common Common.KeyOnly NunatakCores.Local
open Gyre.Online (Bounds passOut cOf ctOf fromBox kappa)
open scoped ENNReal
variable {p : Profile} {w : Widths} {κ : Scene p} {A : Mat} {s : Pair} {H : Bytes → Out} {mu : Bytes} {y : Outcome} {σ : Sig}
namespace Near

/-- **Backward.** A stock pass that fits comes from a draw that passes. -/
theorem backward (hs : Short s) {n : Vec 5 Fq} {u : Vec 5 (ZMod 8)} {m : Pair} {u' : High} (hm : InRange w m)
    (h1 : passOut H A s mu n = some σ) (h2 : fitOut w κ A H (image A s) σ u m u' = some y) :
    let c := cOf H mu y.1.1; let x := flat w κ A s c (y.1.2.2 - (8 : Fq) • scale c (modq s.1)) m u'
    Good w κ A H s mu y σ x ∧ κ.nonce w x = n ∧ x.items.1.u = u := by
  unfold passOut at h1
  dsimp only at h1
  split_ifs at h1 with t
  obtain rfl := Option.some.inj h1
  have hb := bounds' hs H mu A (highBits (A.app n))
  have hi : highBits (A.app n - scale (cOf H mu (highBits (A.app n))) (modq s.2)) = highBits (A.app n) := by
    have := highBits_stable (w := A.app n - scale (cOf H mu (highBits (A.app n))) (modq s.2))
      (s := scale (cOf H mu (highBits (A.app n))) (modq s.2)) (by
        have : size (centred (scale (cOf H mu (highBits (A.app n))) (modq s.2))) ≤ 196 := by
          rw [← modq_scale]; exact (size_centred_modq _).trans (size_le_iff_abs.2 hb.two)
        have := t.2.1; omega)
    rw [← this, sub_add_cancel]
  unfold fitOut at h2
  dsimp only at h2
  rw [show sampleInBall (H (ctOf H mu (highBits (A.app n)))) = cOf H mu (highBits (A.app n)) from rfl, Gyre.Online.rest_eq, hi] at h2
  split_ifs at h2 with f
  obtain rfl := Option.some.inj h2
  obtain ⟨f1, f2, f3, f4⟩ := f
  dsimp only
  generalize hc : cOf H mu (highBits (A.app n)) = c at *
  set ψ : Vec 5 ℤ := fun i => 8 * (centred (n + scale c (modq s.1)) i + m.1 i + κ.known.m i + G - w.c₀ i) + ((u i).val + κ.arc.U i) -
    (κ.arc.g i).val with hψ
  set ψ' : Vec 6 ℤ := fun i => 16 * (lowBits (A.app n - scale c (modq s.2)) i + m.2 i + κ.known.m' i - w.c₀' i) +
    ((u' i).val + κ.known.U' i) + 8 * G - (highBits (A.app n) i).val with hψ'
  set x := flat w κ A s c (modq ψ - (8 : Fq) • scale c (modq s.1)) m u' with hx
  have F : Fits w κ A s c x := fits_flat hm
  have resp : x.resp s c = modq ψ := sub_add_cancel ..
  have val (i) : ((modq ψ i).val : ℤ) = ψ i := val_of_int rfl (f1 i).1 (f1 i).2
  have val' (i) : ((modq ψ' i).val : ℤ) = ψ' i := val_of_int rfl (f2 i).1 (f2 i).2
  have eu : x.items.1.u = u := funext fun i => by
    rw [F.u, resp, down, ← Int.cast_natCast, val, hψ]
    push_cast
    simp only [ZMod.natCast_val, ZMod.cast_id', id, show (8 : ZMod 8) = 0 from rfl]; ring
  have en : κ.nonce w x = n := funext fun i => by
    have i8 := inv8
    have z := congrFun (modq_centred (n + scale c (modq s.1))) i
    simp only [Scene.nonce, eu, show x.items.1.xi = modq ψ - (8 : Fq) • scale c (modq s.1) from rfl, show x.masks = m from rfl,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, modq, up, hψ] at z ⊢
    push_cast
    linear_combination z + ((centred (n + scale c (modq s.1)) i : Fq) + m.1 i + κ.known.m i + 523776 - w.c₀ i -
      scale c (modq s.1) i) * i8
  have el : κ.low x s c = modq ψ' := funext fun i => by
    have r := congrFun (highBits_add_lowBits (A.app n - scale c (modq s.2))) i
    rw [hi] at r
    rw [low_eq F.xi', en]
    simp only [show x.masks = m from rfl, show x.dither = u' from rfl, Pi.add_apply, Pi.smul_apply, smul_eq_mul, up, hψ'] at r ⊢
    rw [r]
    simp only [modq, Pi.add_apply, Pi.sub_apply]
    push_cast
    linear_combination ((highBits (A.app n) i).val : Fq) * q_zero
  have ev : (highBits (A.app n), modq ψ', modq ψ) = claimed κ x s c := by
    refine Prod.ext (funext fun i => ?_) (Prod.ext el.symm resp.symm)
    simp only [claimed, el, down, show x.dither = u' from rfl]
    rw [← Int.cast_natCast, val', hψ']
    push_cast
    simp only [ZMod.natCast_val, ZMod.cast_id', id, show (16 : ZMod 16) = 0 from rfl, show (4190208 : ZMod 16) = 0 from rfl]; ring
  have rel : x.release = fun i => 8 * m.1 i + (u i).val := by unfold Draw.release; rw [eu]; rfl
  refine ⟨⟨hc ▸ F, f3, hc ▸ ev, hc ▸ f4, congrArg some rel.symm, ?_⟩, en, eu⟩
  have := (facts hb F f3 (ev ▸ f4)).signature_eq (ctOf H mu (highBits (A.app n)))
  rw [← ev, en] at this
  dsimp only
  rw [hc, this]

theorem cards : ENNReal.ofReal kappa * Fintype.card (Vec 5 Fq) = Fintype.card (Vec 5 (Fin (1048575 + 1)) × Vec 5 (ZMod 8)) := by
  rw [Fintype.card_prod, Nat.cast_mul, Gyre.Online.card_vec, Gyre.Online.card_vec, Gyre.Online.card_vec, ZMod.card, ZMod.card,
    Fintype.card_fin, ← mul_pow, ← Nat.cast_mul, show (((1048575 + 1) * 8 : ℕ) : ℝ≥0∞) = 2 ^ 23 by norm_num]
  exact Gyre.Online.kappa_eq
/-- The count for fixed masks and dither. -/
theorem count (hs : Short s) {m : Pair} (hm : InRange w m) (u' : High) :
    mean (unif (Vec 5 Fq)) (fun ξ => ind (Good w κ A H s mu y σ (flat w κ A s (cOf H mu y.1.1) ξ m u'))) = .ofReal kappa *
      mean (boxInt 5 (-524287) 1048575) fun n => mean (unif (Vec 5 (ZMod 8))) fun u =>
        ind (passOut H A s mu (modq n) = some σ ∧ fitOut w κ A H (image A s) σ u m u' = some y) := by
  simp only [Gyre.Online.mean_boxInt]
  refine Eq.trans ?_ (congrArg _ (mean_unif_prod fun v : Vec 5 (Fin (1048575 + 1)) × Vec 5 (ZMod 8) =>
    ind (passOut H A s mu (modq (fromBox (-524287) v.1)) = some σ ∧ fitOut w κ A H (image A s) σ v.2 m u' = some y)))
  let x (ξ) := flat w κ A s (cOf H mu y.1.1) ξ m u'
  refine Gyre.Online.mean_unif_scale (g := fun v : Vec 5 (Fin (1048575 + 1)) × Vec 5 (ZMod 8) => (modq (fromBox (-524287) v.1), v.2))
    (j := fun ξ => (κ.nonce w (x ξ), (x ξ).items.1.u)) ?_ ?_ ENNReal.ofReal_ne_top cards (fun ξ g => ?_) fun v h => ?_
  · rintro ⟨v, u⟩ ⟨v', u'⟩ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    refine Prod.ext (Gyre.Online.fromBox_injective (-524287) 1048575 (funext fun i => ?_)) h2
    have e := congrFun h1 i
    simp only [modq] at e
    obtain ⟨k, hk⟩ := Regularity.dvd_of_cast e
    have := Gyre.Online.fromBox_range (-524287) v i; have := Gyre.Online.fromBox_range (-524287) v' i
    dsimp only; omega
  · intro ξ ξ' h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    simp only [Scene.nonce, h2, show ∀ ξ, (x ξ).masks = m from fun _ => rfl, show ∀ ξ, (x ξ).items.1.xi = ξ from fun _ => rfl,
      add_left_inj] at h1
    have := congrArg ((8 : Fq) • ·) h1
    simpa only [smul_smul, inv8, one_smul, sub_left_inj, add_left_inj] using this
  · obtain ⟨v, hv⟩ := Gyre.Online.exists_fromBox (lo' := -524287) (w := 1048575) (y := centred (κ.nonce w (x ξ))) fun i => by
      have : (centred (κ.nonce w (x ξ)) i).natAbs < 524288 := (size_lt_iff (by norm_num)).1 (g.facts hs).box i
      omega
    have e : modq (fromBox (-524287) v) = κ.nonce w (x ξ) := by rw [hv, modq_centred]
    exact ⟨(v, (x ξ).items.1.u), Prod.ext e rfl, e ▸ g.pass hs, g.fit hs⟩
  · obtain ⟨a, b, c⟩ := backward hs hm h.1 h.2
    exact ⟨_, Prod.ext b c, a⟩

theorem prep_fit (ok : Ok p w) : (prep p w).Fit := by
  intro H A s κ _ _ mu y σ h1 h2
  have hs : Short s := ⟨h1, h2⟩
  change (κ.settled w A H s mu <$> κ.start.behind w A (κ.own w A)) (y, some σ) =
    .ofReal kappa * (Gyre.Online.pass H A s mu (some σ) * κ.fit w A H (image A s) σ (some y))
  rw [← mean_ind_eq, ← mean_ind_eq (Gyre.Online.pass ..), ← mean_ind_eq (κ.fit ..), Gyre.Online.pass_eq, mean_map',
    mean_congr (g' := fun x => ind (Good w κ A H s mu y σ (flat w κ A s (cOf H mu y.1.1) x.items.1.xi x.masks x.dither))) _
      fun x hx => ind_congr ((drawn ok hx).settled_iff ok hs)]
  have fit : mean (κ.fit w A H (image A s) σ) (fun o => ind (o = some y)) = mean w.masks fun m => mean (unif High) fun u' =>
      mean (unif (Vec 5 (ZMod 8))) fun u => ind (fitOut w κ A H (image A s) σ u m u' = some y) := by
    simp only [Scene.fit, mean_bind', mean_pure']
    rw [mean_comm]
    exact congrArg _ (funext fun m => mean_comm ..)
  simp only [fit, Start.behind, Scene.start, Born.again, mean_bind', mean_pure', mean_bind, mean_pure, mean_solve, mean_const]
  rw [← mean_mul, ← mean_mul]
  refine mean_congr _ fun m hm => ?_
  rw [mean_comm, ← mean_mul, ← mean_mul]
  refine congrArg _ (funext fun u' => ?_)
  rw [count hs (inRange ok hm)]
  simp only [ind_and, mean_mul, mean_mul_const]

theorem prep_masks : (prep p w).Masks := by
  intro H A s κ _ _ mu
  refine ⟨ext_mean fun φ => ?_, fun r hr hn => ?_⟩
  · simp only [Widths.mask, Start.behind, Start.probe, mean_map, mean_map', mean_bind, mean_bind', mean_solve]
    refine congrArg _ (funext fun m => congrArg _ (funext fun n => congrArg _ (funext fun u' => congrArg _ (funext fun cores => ?_))))
    unfold Scene.settled
    dsimp only
    split_ifs with t
    · exact congrArg φ (Prod.ext rfl (@decide_eq_true _ (propDecidable _) t).symm)
    · exact congrArg φ (Prod.ext rfl (@decide_eq_false _ (propDecidable _) t).symm)
  · obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    unfold Scene.settled at hn ⊢
    dsimp only at hn ⊢
    split_ifs at hn ⊢
    rfl

theorem prep_uniform : (prep p w).Uniform := by
  intro H A s κ _ _ mu
  refine ext_mean fun φ => ?_
  have e := congrArg (mean · fun x => φ (κ.view x s (Wrapped.chal H mu (κ.top x)))) (probes p w κ.start A (κ.own w A)).2
  simp only [mean_bind, mean_map] at e
  simp only [mean_bind, mean_map']
  rw [e, mean_anew]
  simp only [mean_const, Scene.start, Born.again, mean_bind', mean_pure', mean_unif_prod]
  let c := Wrapped.chal H mu
  have step (n : Nonce p) : (mean (unif High) fun u' => mean (unif (Vec 6 Fq)) fun ξ' => mean (planted κ.named ξ') fun cores =>
      φ (κ.view ⟨(n, cores), 0, u'⟩ s (c (κ.top ⟨(n, cores), 0, u'⟩)))) = mean (unif High) fun v => mean (unif (Vec 6 Fq)) fun ψ' =>
        φ (v, ψ', n.xi + (8 : Fq) • scale (c v) (modq s.1)) := by
    rw [mean_comm]
    refine Eq.trans (b := mean (unif (Vec 6 Fq)) fun ξ' => mean (unif High) fun v =>
      φ (v, ξ' + ((16 : Fq) • κ.D - (16 : Fq) • scale (c v) (modq s.2)), n.xi + (8 : Fq) • scale (c v) (modq s.1)))
      (congrArg _ (funext fun ξ' => ?_)) ?_
    · rw [mean_comm]
      refine (mean_congr _ fun cores hc => ?_).trans (mean_const _ _)
      refine Eq.trans ?_ (mean_unif_equiv (Equiv.addRight fun i => (κ.known.U' i : ZMod 16) - (p.lift' (κ.named (p.slot i)) κ.known.late
        (fun i => (κ.D i).val) (cores (p.slot i)).xi (cores (p.slot i)).coins i : ZMod 16)) _)
      refine congrArg _ (funext fun u' => ?_)
      have t : κ.top ⟨(n, cores), 0, u'⟩ = Equiv.addRight (fun i => (κ.known.U' i : ZMod 16) - (p.lift' (κ.named (p.slot i)) κ.known.late
          (fun i => (κ.D i).val) (cores (p.slot i)).xi (cores (p.slot i)).coins i : ZMod 16)) u' := funext fun i => by
        simp only [Scene.top, Equiv.coe_addRight, Pi.add_apply, add_sub_assoc]
      have x' : Draw.xi' ⟨(n, cores), 0, u'⟩ = ξ' := funext fun i => planted_xi hc i
      simp only [Scene.view, Scene.low, x', ← t, add_sub_assoc]; rfl
    · rw [mean_comm]
      exact congrArg _ (funext fun v => mean_unif_equiv (Equiv.addRight ((16 : Fq) • κ.D - (16 : Fq) • scale (c v) (modq s.2)))
        fun ψ' => φ (v, ψ', n.xi + (8 : Fq) • scale (c v) (modq s.1)))
  simp only [c] at step
  simp only [step, mean_const]
  rw [mean_comm]
  refine congrArg _ (funext fun v => ?_)
  rw [mean_comm]
  exact congrArg _ (funext fun ψ' => mean_unif_equiv (Equiv.addRight ((8 : Fq) • scale (c v) (modq s.1))) fun ψ => φ (v, ψ', ψ))

theorem mean_pi_le {n N : ℕ} (S : Vec n (Finset Fq)) (h : ∀ i, #(S i) ≤ N) :
    mean (unif (Vec n Fq)) (fun v => ind (∀ i, v i ∈ S i)) ≤ (N ^ (n * 256) : ℕ) / (q ^ (n * 256) : ℕ) := by
  rw [Gyre.Online.mean_unif_ind, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  refine ENNReal.div_le_div_right (Nat.cast_le.2 ?_) _
  refine (card_le_card (t := Fintype.piFinset S) fun v hv => Fintype.mem_piFinset.2 (by simpa using hv)).trans ?_
  rw [Fintype.card_piFinset]
  exact (prod_le_pow_card _ _ _ fun i _ => h i).trans_eq (by simp)
theorem count_le : (8373955 ^ (6 * 256) * 8377281 ^ (5 * 256)) * 100 ≤ 19 * (q ^ (6 * 256) * q ^ (5 * 256)) := by
  set_option exponentiation.threshold 4096 in decide
theorem prep_rare (ok : Ok p w) : (prep p w).Rare := by
  intro κ _ t cf
  let lo (a : High) (k : Fin (6 * 256)) : ℤ := 15 * w.T - 16 * (261692 - w.R' + w.c₀' k) + 1 - (a k).val + 8 * G
  let S (a : High) (k : Fin (6 * 256)) : Finset Fq := {x | lo a k ≤ x.val ∧ x.val < lo a k + 8373955}
  have hS (a k) : #(S a k) ≤ 8373955 := by
    refine (card_le_card_of_injOn (t := Ico (lo a k) (lo a k + 8373955)) (fun x => (x.val : ℤ)) (fun x hx => ?_)
      fun x _ x' _ e => ZMod.val_injective q (Int.natCast_inj.1 e)).trans_eq (by simp)
    simpa [S] using hx
  rw [← mean_ind]
  calc _ ≤ mean (unif View) fun v => ind (∀ k, v.2.1 k ∈ S v.1 k) * ind (∀ i, v.2.2 i ∈ inner 1568) := by
        refine mean_mono _ fun v _ => (ind_mono fun h => ?_).trans_eq (ind_and ..)
        obtain ⟨-, -, t2, -, t4, -⟩ := h
        have := ok.rare
        refine ⟨fun k => mem_filter.2 ⟨mem_univ _, ?_⟩, fun i => mem_filter.2 ⟨mem_univ _, ?_⟩⟩
        · have := t2 k
          simp only [lo, G] at *; omega
        · have a := (max_le_iff.1 (t4 i).1).1; have b := (lt_min_iff.1 (t4 i).2).1
          simp only [q] at *; omega
    _ ≤ ((8373955 ^ (6 * 256) : ℕ) / (q ^ (6 * 256) : ℕ)) * ((8377281 ^ (5 * 256) : ℕ) / (q ^ (5 * 256) : ℕ)) := by
        simp only [mean_unif_prod, mean_mul, mean_mul_const]
        exact mul_le_mul' (mean_le _ fun a _ => mean_pi_le _ (hS a))
          (mean_pi_le (fun _ => inner 1568) fun _ => (card_inner 1568 (by norm_num)).le)
    _ ≤ 19 / 100 := by
        have top (n : ℕ) : ((n : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top n
        have pos (n : ℕ) : ((q ^ n : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero _ (by norm_num))
        rw [← ENNReal.mul_div_mul_comm (.inl (pos _)) (.inl (top _)), ← Nat.cast_mul, ← Nat.cast_mul,
          ENNReal.div_le_iff (by rw [Nat.cast_mul]; exact mul_ne_zero (pos _) (pos _)) (top _), mul_comm (19 / 100 : ℝ≥0∞), ← mul_div_assoc,
          ENNReal.le_div_iff_mul_le (.inl (by norm_num)) (.inl (by norm_num)), mul_comm _ (19 : ℝ≥0∞)]
        exact_mod_cast count_le
end Near
open Near

theorem meets : Meets := fun _ _ ok => ⟨prep_masks, prep_uniform, prep_fit ok, prep_rare ok⟩
end NunatakCores.Plain

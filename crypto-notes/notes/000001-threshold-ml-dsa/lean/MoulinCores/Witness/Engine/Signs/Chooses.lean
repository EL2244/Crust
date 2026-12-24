import MoulinCores.Witness.Engine.Signs.World

/-! # Functions that give wanted names, coins and streams -/
noncomputable section
namespace MoulinCores.Run.Signs
open Finset Function Classical Common SeedEngine SeedEngine.Setting SeedEngine.Specified SeedEngine.Specified.Witness
open SeedEngine.Proof.Honest (Hits)
open scoped ENNReal

theorem chance_le {p : Profile} {F : Frame p} {C' : Sets p.Party p.f} {X : F.Rules ∅ C'} {k : ℕ} (J : Joined X k) (o : F.Order) (ho : o.size ≤ F.most) :
    (o.program' (X.layout o)).nodeChance ≤ .ofReal (60 * F.top / k) := by
  have pos : (0 : ℝ) < k := by exact_mod_cast J.fields.1
  have card : Fintype.card (F.setting ∅ C').Rg = 4 := by
    rw [← Fintype.card_congr (proxy_equiv% Ring3 Unit Bool)]; simp
  unfold Program.nodeChance
  refine (sum_le_card_nsmul _ _ ((F.top : ℝ≥0∞) * (15 / k)) fun c _ => ?_).trans ?_
  · gcongr
    · exact_mod_cast ((J.rules o ho).2.2.2.2.2.1 c).1
    · exact_mod_cast J.fields.2 c
  · rw [card_univ, card, ENNReal.ofReal_div_of_pos pos, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
      ENNReal.ofReal_ofNat, nsmul_eq_mul, ← mul_div_assoc, ← mul_div_assoc]
    exact le_of_eq (congrArg (· / (k : ℝ≥0∞)) (by push_cast; ring))

theorem chooses : Chooses := by
  intro p F C' K X z val J ok small apart onto ⟨n, κ, hv⟩
  obtain ⟨rid, inj⟩ := apart n κ
  refine ⟨rid, fun o name t ho => ?_⟩
  intro P
  have η : 0 ≤ z.η := by
    obtain ⟨s, hs, -⟩ := ok.enough
    exact nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans hs) (by exact_mod_cast Fintype.card_pos)
  choose w hw using fun i U => onto (P i) (rid i) U (val (.inl (.seed (rid i) U))).2 (t i U, Classical.arbitrary _)
  have miss (i : Fin 3) (r : ℕ) (s : F.Str) : ∃ v : F.Tail, ¬ Hits (P i) r ((P i).coins r (0, v)) := by
    by_contra! all
    have := hits_rare (Y := K.hash) ok.enough (x := .inl (o i)) (if_pos (ho i)) (J.rules _ (ho i)).2.2.2.2.2.2.2.2.2.2 (.inr (.chain r (rid i) s))
    rw [mean_congr _ fun v _ => ind_pos (all v.2), mean_const] at this
    simp only [rawChain, Bool.toNat_true, Nat.cast_one, one_mul] at this
    refine absurd (this.trans (add_le_add (chance_le J _ (ho i)) le_rfl)) (not_le.2 ?_)
    rw [← ENNReal.ofReal_add (by positivity) η]
    exact ENNReal.ofReal_lt_one.2 small
  choose tail ht using miss
  let R (i : Fin 3) (U : Sets p.Party p.f) := K.streams.reach (.inl (.seed (rid i) U))
  let key (i : Fin 3) (U : Sets p.Party p.f) (k : Fin (R i U).keys) : F.Dg := (K.form.fn n (κ U) (.inl (.seed (rid i) U))).1 k
  let page (d : F.Dg) (m : K.hash.No) : K.hash.Page :=
    if h : ∃ y : (i : Fin 3) × (U : Sets p.Party p.f) × (k : Fin (R i U).keys) × Fin ((R i U).count k),
        d = key y.1 y.2.1 y.2.2.1 ∧ m = (R y.1 y.2.1).number y.2.2.1 y.2.2.2 then
      w h.choose.1 h.choose.2.1 h.choose.2.2.1 h.choose.2.2.2 else Classical.arbitrary _
  have at' (i U k m) : page (key i U k) ((R i U).number k m) = w i U k m := by
    have h : ∃ y : (i : Fin 3) × (U : Sets p.Party p.f) × (k : Fin (R i U).keys) × Fin ((R i U).count k),
        key i U k = key y.1 y.2.1 y.2.2.1 ∧ (R i U).number k m = (R y.1 y.2.1).number y.2.2.1 y.2.2.2 := ⟨⟨i, U, k, m⟩, rfl, rfl⟩
    have same (y : (i : Fin 3) × (U : Sets p.Party p.f) × (k : Fin (R i U).keys) × Fin ((R i U).count k))
        (hy : key i U k = key y.1 y.2.1 y.2.2.1 ∧ (R i U).number k m = (R y.1 y.2.1).number y.2.2.1 y.2.2.2) :
        w y.1 y.2.1 y.2.2.1 y.2.2.2 = w i U k m := by
      obtain ⟨i', U', k', m'⟩ := y
      have e := @inj ⟨i, U, k⟩ ⟨i', U', k'⟩ hy.1
      cases e
      obtain rfl := ((R i U).number k).injective hy.2
      rfl
    exact (dif_pos h).trans (same _ h.choose_spec)
  let g : (y : K.hash.Raw) → K.hash.Ans y := fun
    | .inl x => name x | .inr (.chain r d s) => (d, tail (invFun rid d) r s) | .inr (.page d m) => page d m
    | .inr y => (K.hash.law (.inr y)).support_nonempty.some
  refine ⟨g, fun _ => rfl, fun _ _ _ => rfl, fun i r s => ?_, fun i U => ?_⟩
  · have e := leftInverse_invFun rid.injective i
    show ¬ Hits (P i) r ((P i).coins r (0, tail (invFun rid (rid i)) r s))
    rw [e]; exact ht i r s
  · have e₂ (τ : K.hash.Book) (hτ : ∀ d m, τ (d, m) = page d m) : K.streams.lengthened τ (.inl (.seed (rid i) U)) (val _) =
        (w i U, (val (.inl (.seed (rid i) U))).2) := by
      refine Prod.ext (funext fun k => funext fun m => ?_) rfl
      have e : (val (.inl (.seed (rid i) U))).1 k = key i U k := by rw [hv U (.inl (.seed (rid i) U)) rfl]
      show τ ((val (.inl (.seed (rid i) U))).1 k, (R i U).number k m) = w i U k m
      rw [e, hτ, at']
    have e₃ := e₂ (book g) fun _ _ => rfl
    unfold values
    rw [e₃]
    exact congrArg Prod.fst (hw i U)

end MoulinCores.Run.Signs

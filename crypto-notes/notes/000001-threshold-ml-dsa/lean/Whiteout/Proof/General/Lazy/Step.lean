import Whiteout.Proof.General.Lazy.Coupling
/-! # Lazy commitments: one step -/

open scoped ENNReal BigOperators Classical
namespace Whiteout.General.Lazy
variable {τ : Ty} {P : Par τ} {𝒜 : Adv τ} {p1 p2 : ℝ≥0∞}

noncomputable def F (P : Par τ) (f : S0 τ → ℝ≥0∞) (s : S1 τ) : ℝ≥0∞ :=
  Ex (mu P) fun R => Ex (UG τ) fun g => f (build P s R g)

noncomputable def L (P : Par τ) (𝒜 : Adv τ) (f : S0 τ → ℝ≥0∞) (s : S1 τ) : ℝ≥0∞ :=
  Ex (mu P) fun R => Ex (UG τ) fun g => Ex (step0 P 𝒜 (build P s R g)) f

noncomputable def err (τ : Ty) (p1 : ℝ≥0∞) (k : ℕ) : ℝ≥0∞ :=
  (k * (Fintype.card τ.Pa + 1) + 1) * (Fintype.card τ.Cm : ℝ≥0∞)⁻¹ + 2 * k * p1

lemma S0.ext' {a b : S0 τ} (h1 : a.view = b.view) (h2 : a.sh = b.sh) (h3 : a.Hc = b.Hc) (h4 : a.H = b.H)
    (h5 : a.u = b.u) (h6 : a.tok = b.tok) (h7 : a.opn = b.opn) (h8 : a.led = b.led) : a = b := by
  cases a; cases b; simp_all

lemma le_add_ind {x y : ℝ≥0∞} {b : Prop} (hx : x ≤ 1) (h : ¬ b → x = y) : x ≤ y + ind b := by
  by_cases hb : b
  · rw [ind_true hb]; exact hx.trans le_add_self
  · rw [h hb]; exact le_self_add

lemma le_add_ind2 {x y : ℝ≥0∞} {b c : Prop} (hx : x ≤ 1) (h : ¬ b → ¬ c → x = y) :
    x ≤ y + (ind b + ind c) := by
  by_cases hb : b
  · rw [ind_true hb]; exact hx.trans (le_self_add.trans le_add_self)
  · by_cases hc : c
    · rw [ind_true hc]; exact hx.trans (le_add_self.trans le_add_self)
    · rw [h hb hc]; exact le_self_add

variable {s : S1 τ} {f : S0 τ → ℝ≥0∞} {k : ℕ}

lemma case_h {p : τ.Pt} (hq : 𝒜.next s.b.view = .h p) : L P 𝒜 f s = Ex (step1 P 𝒜 s) (F P f) := by
  have h1 : step1 P 𝒜 s = PMF.pure { s with b := s.b.say (.h p) (.ct (s.H p)) } := by
    unfold step1; simp only [hq]
  rw [h1, Ex_pure]
  unfold L F
  congr 1; funext R; congr 1; funext g
  have h0 : 𝒜.next (build P s R g).view = .h p := hq
  unfold step0; simp only [h0, Ex_pure]; rfl

lemma case_ex {i ct} (hq : 𝒜.next s.b.view = .ex i ct) : L P 𝒜 f s = Ex (step1 P 𝒜 s) (F P f) := by
  have h1 : step1 P 𝒜 s = PMF.pure { s with b := s.b.ex P i ct } := by
    unfold step1; simp only [hq]
  rw [h1, Ex_pure]
  unfold L F
  congr 1; funext R; congr 1; funext g
  have h0 : 𝒜.next (build P s R g).view = .ex i ct := hq
  have ho : (build P s R g).opn i ct = s.b.opn i ct := rfl
  unfold step0 Base.ex; simp only [h0, ho]
  cases s.b.opn i ct <;> simp only [Ex_pure] <;> rfl

lemma case_hcm (hE : Entropy P p1 p2) (hI : Inv k s.b) (hf : ∀ a, f a ≤ 1) {i wh}
    (hq : 𝒜.next s.b.view = .hcm i wh) : L P 𝒜 f s ≤ Ex (step1 P 𝒜 s) (F P f) + err τ p1 k := by
  have h1 : step1 P 𝒜 s = (s.b.hcm i wh).map fun b => { s with b := b } := by
    unfold step1; simp only [hq]
  have h0 : ∀ R g, Ex (step0 P 𝒜 (build P s R g)) f = f { build P s R g with
      view := say s.b.view (.hcm i wh) (.cm (HcOf P s.b R g (i, wh))) } := by
    intro R g
    have h0 : 𝒜.next (build P s R g).view = .hcm i wh := hq
    unfold step0; simp only [h0, Ex_pure]; rfl
  rw [h1, Ex_map]
  unfold L
  simp only [h0]
  unfold Base.hcm
  cases htc : s.b.tc (i, wh) with
  | some cm =>
    simp only [Ex_pure]
    refine le_trans (le_of_eq ?_) le_self_add
    unfold F
    congr 1; funext R; congr 1; funext g
    have : HcOf P s.b R g (i, wh) = cm := by simp [HcOf, htc]
    rw [this]; rfl
  | none =>
    simp only [Ex_map]
    let nx : τ.Cm → S1 τ := fun cm => { s with b := if cm ∈ s.b.seen then s.b.say (.hcm i wh) .bot else
      { s.b.say (.hcm i wh) (.cm cm) with
        tc := Function.update s.b.tc (i, wh) (some cm), seen := insert cm s.b.seen } }
    calc _ = Ex (mu P) fun R => Ex (UG τ) fun g => Ex (unif τ.Cm) fun c =>
          f { build P s R (Function.update g (i, wh) c) with
            view := say s.b.view (.hcm i wh) (.cm (HcOf P s.b R (Function.update g (i, wh) c) (i, wh))) } := by
          congr 1; funext R; exact Ex_unif_update (i, wh) _
      _ ≤ Ex (mu P) fun R => Ex (UG τ) fun g => Ex (unif τ.Cm) fun c =>
          f (build P (nx c) R g) + (ind (c ∈ s.b.seen) + ind (∃ c, pend P s.b R (i, wh) c)) := by
          refine Ex_mono fun R => Ex_mono fun g => Ex_mono fun c => le_add_ind2 (hf _) fun hc hp => ?_
          have hx : HcOf P s.b R (Function.update g (i, wh) c) (i, wh) = c := by
            simp [HcOf, htc, pickOr_none hp]
          congr 1
          simp only [nx, if_neg hc]
          refine S0.ext' ?_ rfl ?_ rfl rfl rfl rfl rfl
          · rw [hx]; rfl
          · funext y
            by_cases hy : y = (i, wh)
            · subst hy
              exact hx.trans (by simp [build, HcOf])
            · show HcOf P s.b R _ y = (Function.update s.b.tc (i, wh) (some c) y).getD _
              rw [Function.update_of_ne hy]
              unfold HcOf
              rw [Function.update_of_ne hy]; rfl
      _ ≤ _ := by
          simp only [Ex_add, Ex_const]
          refine add_le_add (le_of_eq ?_) (add_le_add ((seen_le hI).trans ?_) ((hit_fixed hE hI _).trans ?_))
          · unfold F
            rw [Ex_comm (unif τ.Cm)]
            congr 1; funext R
            rw [Ex_comm (unif τ.Cm)]
          · gcongr; exact le_self_add
          · rw [mul_assoc, two_mul]; exact le_self_add

lemma case_s1 (hE : Entropy P p1 p2) (hI : Inv k s.b) (hf : ∀ a, f a ≤ 1) {i kc}
    (hq : 𝒜.next s.b.view = .s1 i kc) : L P 𝒜 f s ≤ Ex (step1 P 𝒜 s) (F P f) + err τ p1 k := by
  have h1 : step1 P 𝒜 s = (s.b.s1 P i kc).map fun b => { s with b := b } := by
    unfold step1; simp only [hq]
  rw [h1, Ex_map]
  unfold L Base.s1
  by_cases hi : i ∈ P.C
  · simp only [if_pos hi, Ex_pure]
    refine le_trans (le_of_eq ?_) le_self_add
    unfold F
    congr 1; funext R; congr 1; funext g
    have h0 : 𝒜.next (build P s R g).view = .s1 i kc := hq
    unfold step0; simp only [h0, if_pos hi, Ex_pure]; rfl
  · let st : Nn τ → (τ.Pa × τ.Wh → τ.Cm) → τ.Z → S0 τ := fun R g r =>
      { build P s R g with
        view := say s.b.view (.s1 i kc) (.cm (HcOf P s.b R g (i, whr P kc r)))
        tok := upd2 (tokOf s.b R) i (HcOf P s.b R g (i, whr P kc r)) (some (kc, r)) }
    have h0 : ∀ R g, Ex (step0 P 𝒜 (build P s R g)) f = Ex (DK P) fun r => f (st R g (r kc)) := by
      intro R g
      have h0 : 𝒜.next (build P s R g).view = .s1 i kc := hq
      rw [Ex_DK P kc fun r => f (st R g r)]
      unfold step0; simp only [h0, if_neg hi, Ex_map]; rfl
    simp only [h0, if_neg hi, Ex_map]
    let nx : τ.Cm → S1 τ := fun cm => { s with b := if cm ∈ s.b.seen then s.b.say (.s1 i kc) .bot else
      { s.b.say (.s1 i kc) (.cm cm) with
        fr := upd2 s.b.fr i cm (some kc), seen := insert cm s.b.seen } }
    calc _ = Ex (mu P) fun R => Ex (DK P) fun r => Ex (UG τ) fun g => Ex (unif τ.Cm) fun c =>
          f (st R (Function.update g (i, whr P kc (r kc)) c) (r kc)) := by
          congr 1; funext R
          rw [Ex_comm]
          congr 1; funext r
          exact Ex_unif_update (i, whr P kc (r kc)) fun g => f (st R g (r kc))
      _ ≤ Ex (mu P) fun R => Ex (DK P) fun r => Ex (UG τ) fun g => Ex (unif τ.Cm) fun c =>
          f (build P (nx c) (Function.update R (i, c) r) g)
            + (ind (c ∈ s.b.seen) + ind (badR P s.b R i (whr P kc (r kc)))) := by
          refine Ex_mono fun R => Ex_mono fun r => Ex_mono fun g => Ex_mono fun c =>
            le_add_ind2 (hf _) fun hc hb => ?_
          have hb1 : s.b.tc (i, whr P kc (r kc)) = none := by
            by_contra hh; exact hb (Or.inl (Option.isSome_iff_ne_none.2 hh))
          have hb2 : ¬ ∃ c, pend P s.b R (i, whr P kc (r kc)) c := fun hh => hb (Or.inr hh)
          have hnf : s.b.fr i c = none := by
            by_contra hh; exact hc (hI.sub _ _ (Option.isSome_iff_ne_none.2 hh))
          have hx : HcOf P s.b R (Function.update g (i, whr P kc (r kc)) c) (i, whr P kc (r kc)) = c := by
            simp [HcOf, hb1, pickOr_none hb2]
          have hfr1 : (nx c).b.fr i c = some kc := by
            simp only [nx, if_neg hc]
            rw [upd2_apply, if_pos ⟨rfl, rfl⟩]
          have hfr : ∀ j c', ¬ (j = i ∧ c' = c) → (nx c).b.fr j c' = s.b.fr j c' := by
            intro j c' hh
            simp only [nx, if_neg hc]
            rw [upd2_apply, if_neg hh]
          have htc : (nx c).b.tc = s.b.tc := by simp only [nx, if_neg hc]; rfl
          congr 1
          refine S0.ext' ?_ rfl ?_ rfl rfl ?_ ?_ ?_
          · show say _ _ (.cm (HcOf P s.b R _ _)) = (nx c).b.view
            rw [hx]; simp only [nx, if_neg hc]; rfl
          · funext y
            show HcOf P s.b R _ y = HcOf P (nx c).b _ g y
            by_cases hy : y = (i, whr P kc (r kc))
            · subst hy
              rw [hx]
              unfold HcOf
              rw [htc, hb1, Option.getD_none]
              refine (pickOr_unique (c := c) ⟨kc, hfr1, by simp⟩ ?_ _).symm
              rintro c' ⟨kc', h1, h2⟩
              by_contra hne
              have hk : ((i, c') : τ.Pa × τ.Cm) ≠ (i, c) := fun e => hne (congrArg Prod.snd e)
              rw [Function.update_of_ne hk] at h2
              rw [hfr _ _ fun hh => hne hh.2] at h1
              exact hb2 ⟨c', kc', h1, h2⟩
            · unfold HcOf
              rw [htc, Function.update_of_ne hy]
              congr 2
              funext c'
              apply propext
              unfold pend
              by_cases hk : ((y.1, c') : τ.Pa × τ.Cm) = (i, c)
              · have e1 : y.1 = i := congrArg Prod.fst hk
                have e2 : c' = c := congrArg Prod.snd hk
                rw [hk, Function.update_self, e1, e2, hnf, hfr1]
                constructor
                · rintro ⟨_, h, -⟩; simp at h
                · rintro ⟨kc', h, h'⟩
                  obtain rfl : kc = kc' := Option.some.inj h
                  exact absurd (Prod.ext e1 h'.symm) hy
              · rw [Function.update_of_ne hk, hfr _ _ fun hh => hk (Prod.ext hh.1 hh.2)]
          · show upd2 (tokOf s.b R) i (HcOf P s.b R _ _) (some (kc, r kc)) = tokOf (nx c).b _
            rw [hx]
            funext j c'
            rw [upd2_apply]
            unfold tokOf
            by_cases hh : j = i ∧ c' = c
            · obtain ⟨rfl, rfl⟩ := hh
              rw [if_pos ⟨rfl, rfl⟩, hfr1, Function.update_self]; rfl
            · have hk : ((j, c') : τ.Pa × τ.Cm) ≠ (i, c) :=
                fun e => hh ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩
              rw [if_neg hh, Function.update_of_ne hk, hfr _ _ hh]
          · show s.b.opn = (nx c).b.opn
            simp only [nx, if_neg hc]; rfl
          · show s.b.led = (nx c).b.led
            simp only [nx, if_neg hc]; rfl
      _ ≤ _ := by
          simp only [Ex_add, Ex_const]
          refine add_le_add (le_of_eq ?_) (add_le_add ((seen_le hI).trans ?_) ?_)
          · have e : ∀ c, F P f (nx c) = Ex (mu P) fun R => Ex (DK P) fun r => Ex (UG τ) fun g =>
                f (build P (nx c) (Function.update R (i, c) r) g) := fun c =>
              Ex_mu_update P (i, c) fun R => Ex (UG τ) fun g => f (build P (nx c) R g)
            show _ = Ex (unif τ.Cm) fun c => F P f (nx c)
            simp only [e]
            rw [Ex_comm (unif τ.Cm)]
            congr 1; funext R
            rw [Ex_comm (unif τ.Cm)]
            congr 1; funext r
            rw [Ex_comm (unif τ.Cm)]
          · gcongr; exact le_self_add
          · exact (Ex_mono fun R => hit_new hE hI R i kc).trans (Ex_const _ _).le

end Whiteout.General.Lazy

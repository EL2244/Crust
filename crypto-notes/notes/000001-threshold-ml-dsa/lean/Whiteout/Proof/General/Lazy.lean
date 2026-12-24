import Whiteout.Proof.General.Lazy.Step
/-! # Lazy commitments -/

open scoped ENNReal BigOperators Classical
namespace Whiteout.General.Lazy
variable {τ : Ty} {P : Par τ} {𝒜 : Adv τ} {p1 p2 : ℝ≥0∞}
variable {s : S1 τ} {f : S0 τ → ℝ≥0∞} {k : ℕ}

lemma case_s2 (hE : Entropy P p1 p2) (hI : Inv k s.b) (hf : ∀ a, f a ≤ 1) {i ct}
    (hq : 𝒜.next s.b.view = .s2 i ct) : L P 𝒜 f s ≤ Ex (step1 P 𝒜 s) (F P f) + err τ p1 k := by
  by_cases hc : s.b.can2 P i ct
  · have h1 : step1 P 𝒜 s = (P.Dm ct.kc 1).map fun r =>
        { s with b := s.b.bind2 P i ct (whr P ct.kc r) r } := by
      unfold step1; simp only [hq, if_pos hc]; rfl
    let st : Nn τ → (τ.Pa × τ.Wh → τ.Cm) → S0 τ := fun R g =>
      { build P s R g with
        view := say s.b.view (.s2 i ct) (.wh (whr P ct.kc (R (i, ct.2.2 i) ct.kc)))
        tok := upd2 (tokOf s.b R) i (ct.2.2 i) none
        opn := upd2 s.b.opn i ct (some (R (i, ct.2.2 i) ct.kc))
        led := upd2 s.b.led i ct (P.resv ct) }
    have h0 : ∀ R g, Ex (step0 P 𝒜 (build P s R g)) f = f (st R g) := by
      intro R g
      have h0 : 𝒜.next (build P s R g).view = .s2 i ct := hq
      have ht : (build P s R g).tok i (ct.2.2 i) = some (ct.kc, R (i, ct.2.2 i) ct.kc) := by
        show tokOf s.b R i _ = _
        unfold tokOf; rw [hc.1]; rfl
      have hk : P.chk2 (build P s R g).led i ct := hc.2
      unfold step0; simp only [h0, ht, true_and, if_pos hk, Ex_pure]; rfl
    rw [h1, Ex_map, ← Ex_DK P ct.kc]
    unfold L
    simp only [h0]
    let b' : Base τ := { s.b with fr := fun j c => if j = i ∧ c = ct.2.2 i then none else s.b.fr j c }
    have hb' : ∀ j c, (b'.fr j c).isSome → (s.b.fr j c).isSome := fun j c h => by
      have h' : (if j = i ∧ c = ct.2.2 i then none else s.b.fr j c).isSome := h
      split_ifs at h'
      · simp at h'
      · exact h'
    have hI' : Inv k b' := ⟨hI.seen, hI.defd,
      le_trans (Finset.card_le_card fun x hx => by
        simp only [frs, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hb' _ _ hx) hI.frs,
      fun j c h => hI.sub j c (hb' j c h)⟩
    calc _ = Ex (mu P) fun R => Ex (DK P) fun r => Ex (UG τ) fun g =>
          f (st (Function.update R (i, ct.2.2 i) r) g) :=
          Ex_mu_update P (i, ct.2.2 i) fun R => Ex (UG τ) fun g => f (st R g)
      _ ≤ Ex (mu P) fun R => Ex (DK P) fun r => Ex (UG τ) fun g =>
          f (build P { s with b := s.b.bind2 P i ct (whr P ct.kc (r ct.kc)) (r ct.kc) } R g)
            + ind (badR P b' R i (whr P ct.kc (r ct.kc))) := by
          refine Ex_mono fun R => Ex_mono fun r => Ex_mono fun g => le_add_ind (hf _) fun hb => ?_
          have hb1 : s.b.tc (i, whr P ct.kc (r ct.kc)) = none := by
            by_contra hh; exact hb (Or.inl (Option.isSome_iff_ne_none.2 hh))
          have hb2 : ¬ ∃ c, pend P b' R (i, whr P ct.kc (r ct.kc)) c := fun hh => hb (Or.inr hh)
          congr 1
          refine S0.ext' ?_ rfl ?_ rfl rfl ?_ ?_ rfl
          · show say _ _ (.wh (whr P _ (Function.update R _ r _ _))) = _
            rw [Function.update_self]; rfl
          · funext y
            show HcOf P s.b _ g y = HcOf P (s.b.bind2 P i ct (whr P ct.kc (r ct.kc)) (r ct.kc)) R g y
            have htc : (s.b.bind2 P i ct (whr P ct.kc (r ct.kc)) (r ct.kc)).tc
                = Function.update s.b.tc (i, whr P ct.kc (r ct.kc)) (some (ct.2.2 i)) := rfl
            unfold HcOf
            rw [htc]
            by_cases hy : y = (i, whr P ct.kc (r ct.kc))
            · subst hy
              rw [Function.update_self, hb1, Option.getD_none, Option.getD_some]
              refine pickOr_unique (c := ct.2.2 i) ⟨ct.kc, hc.1, by simp⟩ ?_ _
              rintro c' ⟨kc', h1, h2⟩
              by_contra hne
              have hk : ((i, c') : τ.Pa × τ.Cm) ≠ (i, ct.2.2 i) := fun e => hne (congrArg Prod.snd e)
              rw [Function.update_of_ne hk] at h2
              exact hb2 ⟨c', kc', (if_neg fun hh => hne hh.2).trans h1, h2⟩
            · rw [Function.update_of_ne hy]
              congr 2
              funext c'
              apply propext
              unfold pend
              rw [fr_bind2]
              by_cases hk : ((y.1, c') : τ.Pa × τ.Cm) = (i, ct.2.2 i)
              · have e1 : y.1 = i := congrArg Prod.fst hk
                have e2 : c' = ct.2.2 i := congrArg Prod.snd hk
                rw [hk, Function.update_self, if_pos ⟨e1, e2⟩, e1, e2, hc.1]
                constructor
                · rintro ⟨kc', h, h'⟩
                  obtain rfl : ct.kc = kc' := Option.some.inj h
                  exact absurd (Prod.ext e1 h'.symm) hy
                · rintro ⟨_, h, -⟩; simp at h
              · rw [Function.update_of_ne hk, if_neg fun hh => hk (Prod.ext hh.1 hh.2)]
          · show upd2 (tokOf s.b _) i (ct.2.2 i) none
              = tokOf (s.b.bind2 P i ct (whr P ct.kc (r ct.kc)) (r ct.kc)) R
            funext j c'
            rw [upd2_apply]
            unfold tokOf
            rw [fr_bind2]
            by_cases hh : j = i ∧ c' = ct.2.2 i
            · rw [if_pos hh, if_pos hh]; rfl
            · have hk : ((j, c') : τ.Pa × τ.Cm) ≠ (i, ct.2.2 i) :=
                fun e => hh ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩
              rw [if_neg hh, if_neg hh, Function.update_of_ne hk]
          · show upd2 s.b.opn i ct (some (Function.update R _ r _ _)) = _
            rw [Function.update_self]; rfl
      _ ≤ _ := by
          simp only [Ex_add, Ex_const]
          refine add_le_add (le_of_eq ?_) (le_trans ?_ le_add_self)
          · unfold F
            rw [Ex_comm (DK P)]
          · exact (Ex_mono fun R => hit_new hE hI' R i ct.kc).trans (Ex_const _ _).le
  · have h1 : step1 P 𝒜 s = PMF.pure { s with b := s.b.say (.s2 i ct) .bot } := by
      unfold step1; simp only [hq, if_neg hc]
    rw [h1, Ex_pure]
    refine le_trans (le_of_eq ?_) le_self_add
    unfold L F
    congr 1; funext R; congr 1; funext g
    have h0 : 𝒜.next (build P s R g).view = .s2 i ct := hq
    cases hfr : s.b.fr i (ct.2.2 i) with
    | some kc =>
      have ht : (build P s R g).tok i (ct.2.2 i) = some (kc, R (i, ct.2.2 i) kc) := by
        show tokOf s.b R i _ = _
        unfold tokOf; rw [hfr]; rfl
      have hk : ¬ (kc = ct.kc ∧ P.chk2 (build P s R g).led i ct) :=
        fun h => hc ⟨by rw [hfr, h.1], h.2⟩
      unfold step0; simp only [h0, ht, if_neg hk, Ex_pure]; rfl
    | none =>
      have ht : (build P s R g).tok i (ct.2.2 i) = none := by
        show tokOf s.b R i _ = _
        unfold tokOf; rw [hfr]; rfl
      unfold step0; simp only [h0, ht, Ex_pure]; rfl

lemma case_s3 (hE : Entropy P p1 p2) (hI : Inv k s.b) (hf : ∀ a, f a ≤ 1) {i ct whs}
    (hq : 𝒜.next s.b.view = .s3 i ct whs) : L P 𝒜 f s ≤ Ex (step1 P 𝒜 s) (F P f) + err τ p1 k := by
  have h0 : ∀ R g, 𝒜.next (build P s R g).view = .s3 i ct whs := fun _ _ => hq
  cases ho : s.b.opn i ct with
  | none =>
    have h1 : step1 P 𝒜 s = PMF.pure { s with b := s.b.say (.s3 i ct whs) .bot } := by
      unfold step1; simp only [hq, ho]
    rw [h1, Ex_pure]
    refine le_trans (le_of_eq ?_) le_self_add
    unfold L F
    congr 1; funext R; congr 1; funext g
    have ho' : (build P s R g).opn i ct = none := ho
    unfold step0; simp only [h0, ho', Ex_pure]; rfl
  | some r =>
    have ho' : ∀ R g, (build P s R g).opn i ct = some r := fun _ _ => ho
    by_cases hc : s.b.chk3 P ct whs
    · refine le_trans (le_of_eq ?_) le_self_add
      unfold step1; simp only [hq, ho, if_pos hc, Ex_pure]
      unfold L F
      congr 1; funext R; congr 1; funext g
      have hk : ∀ j ∈ ct.2.1, P.cls (whs j) = ct.kc ∧ (build P s R g).Hc (j, whs j) = ct.2.2 j :=
        fun j hj => ⟨(hc j hj).1, by
          show HcOf P s.b R g _ = _
          unfold HcOf; rw [(hc j hj).2]; rfl⟩
      unfold step0; simp only [h0, ho', if_pos hk, Ex_pure]; rfl
    · have h1 : step1 P 𝒜 s = PMF.pure { s with b := s.b.say (.s3 i ct whs) .bot } := by
        unfold step1; simp only [hq, ho, if_neg hc]
      rw [h1, Ex_pure]
      unfold Base.chk3 at hc
      push Not at hc
      obtain ⟨j, hj, hne⟩ := hc
      unfold L
      calc _ ≤ Ex (mu P) fun R => Ex (UG τ) fun g =>
            f (build P { s with b := s.b.say (.s3 i ct whs) .bot } R g)
              + (ind (g (j, whs j) = ct.2.2 j) + ind (∃ c, pend P s.b R (j, whs j) c)) := by
            refine Ex_mono fun R => Ex_mono fun g => le_add_ind2 (Ex_le_one _ hf) fun hg hp => ?_
            have hk : ¬ ∀ j ∈ ct.2.1, P.cls (whs j) = ct.kc ∧ (build P s R g).Hc (j, whs j) = ct.2.2 j :=
                fun hh => by
              have h : HcOf P s.b R g (j, whs j) = ct.2.2 j := (hh j hj).2
              unfold HcOf at h
              cases htc : s.b.tc (j, whs j) with
              | none => rw [htc, Option.getD_none, pickOr_none hp] at h; exact hg h
              | some c => rw [htc, Option.getD_some] at h; exact hne (hh j hj).1 (by rw [htc, h])
            unfold step0; simp only [h0, ho', if_neg hk, Ex_pure]; rfl
        _ ≤ _ := by
            simp only [Ex_add, Ex_const]
            refine add_le_add le_rfl (add_le_add ?_ ((hit_fixed hE hI _).trans ?_))
            · rw [Ex_unif_update (j, whs j)]
              simp only [Function.update_self, Ex_unif_eq, Ex_const]
              rw [add_mul, one_mul]; exact le_add_self
            · rw [mul_assoc, two_mul]; exact le_self_add

lemma step_le (hE : Entropy P p1 p2) (hI : Inv k s.b) (hf : ∀ a, f a ≤ 1) :
    L P 𝒜 f s ≤ Ex (step1 P 𝒜 s) (F P f) + err τ p1 k := by
  cases hq : 𝒜.next s.b.view with
  | hcm i wh => exact case_hcm hE hI hf hq
  | h p => exact (case_h hq).le.trans le_self_add
  | s1 i kc => exact case_s1 hE hI hf hq
  | s2 i ct => exact case_s2 hE hI hf hq
  | s3 i ct whs => exact case_s3 hE hI hf hq
  | ex i ct => exact (case_ex hq).le.trans le_self_add

lemma init_eq (P : Par τ) (f : S0 τ → ℝ≥0∞) :
    Ex (init0 P) f = Ex (init1 P) fun s => Ex (phi P s) f := by
  unfold init0 init1
  simp only [Ex_bind, Ex_map, Ex_phi]
  congr 1; funext ks
  rw [Ex_comm]
  congr 1; funext H
  rw [Ex_comm]
  congr 1; funext u
  refine ((Ex_const (mu P) _).symm.trans ?_)
  congr 1; funext R
  congr 1; funext g
  congr 1
  refine S0.ext' rfl rfl ?_ rfl rfl ?_ rfl rfl
  · funext y
    show g y = HcOf P (Base.start _) R g y
    unfold HcOf
    rw [pickOr_none (p := pend P (Base.start (P.pub ks)) R y) fun ⟨_, _, h, _⟩ => by simp [Base.start] at h]; rfl
  · funext i c
    rfl

lemma err_le (τ : Ty) (p1 : ℝ≥0∞) {k n : ℕ} (h : k < n) :
    err τ p1 k ≤ n * (2 * Fintype.card τ.Pa + 2) * ((Fintype.card τ.Cm : ℝ≥0∞)⁻¹ + p1) := by
  unfold err
  have a1 : k * (Fintype.card τ.Pa + 1) + 1 ≤ n * (2 * Fintype.card τ.Pa + 2) := by nlinarith
  have a2 : 2 * k ≤ n * (2 * Fintype.card τ.Pa + 2) := by nlinarith
  have b1 : (k : ℝ≥0∞) * (Fintype.card τ.Pa + 1) + 1 ≤ n * (2 * Fintype.card τ.Pa + 2) := by exact_mod_cast a1
  have b2 : 2 * (k : ℝ≥0∞) ≤ n * (2 * Fintype.card τ.Pa + 2) := by exact_mod_cast a2
  exact (add_le_add (mul_le_mul_left b1 _) (mul_le_mul_left b2 _)).trans (mul_add _ _ _).ge

theorem hop01 (P : Par τ) (𝒜 : Adv τ) : Hop01 P 𝒜 := by
  intro p1 p2 hE n
  have h := intertwine (step0 P 𝒜) (step1 P 𝒜) (init0 P) (init1 P) (phi P) (fun k s => Inv k s.b) n
    (n * (2 * Fintype.card τ.Pa + 2) * ((Fintype.card τ.Cm : ℝ≥0∞)⁻¹ + p1)) (init_eq P)
    (fun s hs => by
      unfold init1 at hs
      simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hs
      obtain ⟨ks, -, H, -, u, -, rfl⟩ := hs
      exact ⟨by simp [Base.start], by simp [defd, Base.start], by simp [frs, Base.start],
        fun _ _ h => by simp [Base.start] at h⟩)
    (fun k s h => inv_step1 𝒜 k s h)
    (fun k hk s hI f hf => by
      simp only [Ex_phi]
      exact (step_le hE hI hf).trans (add_le_add le_rfl (err_le τ p1 hk)))
    n le_rfl (fun s => ind (Win P 𝒜 s.view)) fun _ => ind_le_one _
  unfold win0 win1 eps1
  rw [Pr_eq, Pr_eq]
  refine h.trans (le_of_eq ?_)
  congr 1
  · congr 1; funext s
    rw [Ex_phi]
    show (Ex (mu P) fun _ => Ex (UG τ) fun _ => ind (Win P 𝒜 s.b.view)) = _
    simp only [Ex_const]
  · ring

end Whiteout.General.Lazy

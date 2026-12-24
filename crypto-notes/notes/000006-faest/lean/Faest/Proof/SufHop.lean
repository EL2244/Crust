import Faest.Proof.SufHop2
/-! From the EUF simulator to the simulator that programs only `H₂³`. -/
namespace Faest
open Prog hiding pure bind
namespace Ctx
variable {C : Ctx}
attribute [local irreducible] sampleUntil simSign sufSign

theorem not_defined {s : St C} {c : Cache C.P.M} (hl : ∀ e ∈ c, e.1 ∈ s.log) {q : Query}
    (h : s.defined.contains q = false) : s.prog.lookup q = none ∧ c.lookup q = none := by
  have h : q ∉ s.log ∧ q ∉ s.prog.map (·.1) := by simpa [St.defined] using h
  exact ⟨lookup_eq_none_iff'.2 fun a ha => h.2 (List.mem_map.2 ⟨_, ha, rfl⟩),
    lookup_eq_none_iff'.2 fun a ha => h.1 (hl _ ha)⟩

theorem q3_lookup {a3 t ch2} {q : Query} (h : q.tag ≠ .H23) : (C.q3Of' a3 t ch2).lookup q = none :=
  lookup_eq_none_iff'.2 fun a ha => by
    obtain ⟨_, _, e⟩ := List.mem_map.1 ha
    exact h (by rw [← (Prod.mk.inj e).1])

/-- The two challenges: lazily sampled on the left, programmed on the right. -/
theorem hop_tail (pk mu rho a3 δ) (x : Core C) {s' c' s c} (hR : HopRel (C := C) s' c' s c)
    (f₁ f₂ : (Option (Signature C.P) × St C) × Cache C.P.M → Rat) (h1 : ∀ a, 0 ≤ f₁ a ∧ f₁ a ≤ 1)
    (hr : ∀ a b, HopRR a b → f₁ a ≤ f₂ b) (hb : ∀ b, HopBad b → f₂ b = 1) :
    wp (C.run (ask (S := C.O)) (C.sufTail pk mu δ x) s') c' (fun z => f₁ (C.postL mu rho a3 z.1, z.2))
      ≤ avg fun a1 : C.Ans => avg fun a2 : C.Ans =>
        f₂ (C.postR mu rho a1 a2 a3 (C.mkT pk δ x (a1.setWidth _) (a2.setWidth _)) s, c) := by
  cases e1 : s.defined.contains (C.hq1 mu x) with
  | true =>
    refine Rat.le_trans (wp_le _ _ fun _ => (h1 _).2) (le_avg fun a1 => le_avg fun a2 => ?_)
    rw [hb]
    · exact Rat.le_refl
    · have : s.defined.contains ⟨.H21, C.z1 mu x.rc.com x.c x.cmult x.ivpre⟩ = true := e1
      simp only [HopBad, postR, mkT, this, Bool.true_or, Bool.or_true]
  | false =>
    obtain ⟨p1, k1⟩ := not_defined hR.clog e1
    have p1' := hR.sub _ p1
    have k1' : c'.lookup (C.hq1 mu x) = none := by
      simpa [List.lookup_append, p1, p1', k1] using hR.view (C.hq1 mu x)
    simp only [sufTail, run, simulate_bind, simulate_pure, wp_bind, wp_pure]
    rw [wp, simulate_ask (S := C.O), run_logged_none p1', lazyRO_miss k1']
    simp only [bind_assoc', pure_bind', expect_bind, expect_bits, expect_pure]
    refine avg_mono fun a1 => ?_
    cases e2 : s.defined.contains (C.hq2 δ x (a1.setWidth _)) with
    | true =>
      refine Rat.le_trans (wp_le _ _ fun _ => (h1 _).2) (le_avg fun a2 => ?_)
      rw [hb]
      · exact Rat.le_refl
      · have : s.defined.contains ⟨.H22, C.z2 (a1.setWidth _) x.ut
            (C.dTilde (a1.setWidth _) x.rc (C.delta δ) x.ut) x.d⟩ = true := e2
        simp only [HopBad, postR, mkT, this, Bool.true_or, Bool.or_true]
    | false =>
      obtain ⟨p2, k2⟩ := not_defined hR.clog e2
      have p2' := hR.sub _ p2
      have hne : C.hq2 δ x (a1.setWidth _) ≠ C.hq1 mu x := by simp [hq1, hq2]
      have k2' : ((C.hq1 mu x, a1) :: c').lookup (C.hq2 δ x (a1.setWidth _)) = none := by
        rw [lookup_cons_ne hne]
        simpa [List.lookup_append, p2, p2', k2] using hR.view (C.hq2 δ x (a1.setWidth _))
      rw [wp, simulate_ask (S := C.O), run_logged_none (s := { s' with log := C.hq1 mu x :: s'.log }) p2', lazyRO_miss k2']
      simp only [bind_assoc', pure_bind', expect_bind, expect_bits, expect_pure]
      refine avg_mono fun a2 => hr _ _ ⟨rfl, ?_, ?_, fun q => ?_, fun q hq => ?_, hR.clog⟩
      · show _ :: s'.recs = _ :: s.recs
        rw [hR.recs]
      · exact fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hR.log h))
      · show ((C.q3Of' a3 _ _ ++ s'.prog) ++ (C.hq2 δ x (a1.setWidth _), a2) :: (C.hq1 mu x, a1) :: c').lookup q
          = (((C.hq1 mu x, a1) :: (C.hq2 δ x (a1.setWidth _), a2) :: C.q3Of' a3 _ _ ++ s.prog) ++ c).lookup q
        simp only [List.cons_append]
        by_cases hq1 : q = C.hq1 mu x
        · subst hq1
          rw [List.lookup_append, List.lookup_append, q3_lookup (by simp [Ctx.hq1]), p1',
            lookup_cons_ne hne.symm, lookup_cons_self, lookup_cons_self]
          rfl
        by_cases hq2 : q = C.hq2 δ x (a1.setWidth _)
        · subst hq2
          rw [List.lookup_append, List.lookup_append, q3_lookup (by simp [Ctx.hq2]), p2',
            lookup_cons_ne hne, lookup_cons_self, lookup_cons_self]
          rfl
        have := hR.view q
        simp only [List.lookup_append, lookup_cons_ne hq1, lookup_cons_ne hq2, Option.or_assoc] at this ⊢
        rw [this]
      · have hq : (((C.hq1 mu x, a1) :: (C.hq2 δ x (a1.setWidth _), a2) ::
            C.q3Of' a3 (C.mkT pk δ x (a1.setWidth _) (a2.setWidth _)) (a2.setWidth _)) ++ s.prog).lookup q
            = none := hq
        show (C.q3Of' a3 _ _ ++ s'.prog).lookup q = none
        rw [lookup_eq_none_iff'] at hq
        rw [List.lookup_append, hR.sub q (lookup_eq_none_iff'.2 fun a ha => hq a (by simp [ha])),
          lookup_eq_none_iff'.2 fun a ha => hq a (by simp [ha])]
        rfl

theorem simTail_bad (pk msg rho) (r : C.Mu × St C) (hy : r.2.bad = true) :
    All (fun r : Option (Signature C.P) × St C => r.2.bad = true)
      (match r.2.recs.find? fun x => x.mu == r.1 && x.rho == rho with
      | some x => (.pure (x.sig, { r.2 with signed := msg :: r.2.signed }) : Prog C.O _)
      | none => (bits C.P.M).bind fun a1 => (bits C.P.M).bind fun a2 =>
          (C.sampleUntil (2 ^ 32)).bind fun a3 =>
            (C.run (ask (S := C.O)) (C.core r.1 (C.δOf a3)) { r.2 with signed := msg :: r.2.signed }).bind
              fun y => .pure (C.postR r.1 rho a1 a2 a3
                (C.mkT pk (C.δOf a3) y.1 (a1.setWidth _) (a2.setWidth _)) y.2)) := by
  split
  · exact hy
  · refine all_bind.2 (all_of_forall (fun a1 => all_bind.2 (all_of_forall (fun a2 =>
      all_bind.2 (all_of_forall (fun a3 => ?_) _)) _)) _)
    refine (run_bad _ _ true { r.2 with signed := msg :: r.2.signed } hy).bind fun z hz => ?_
    have hz : z.2.bad = true := hz
    simp only [all_pure, postR, hz, Bool.true_or]

theorem hop_sign (pk msg rho) {s' c' s c} (hR : HopRel (C := C) s' c' s c) :
    SimLe HopRR HopBad (Faest.run ((C.sufSign pk msg rho s').lift C.sprAnswer) c')
      (Faest.run (C.simSign (ask (S := C.O)) pk
        (fun mu δ ch1 ch2 => C.run (ask (S := C.O)) (C.simBody pk mu δ ch1 ch2)) msg rho s) c) := by
  rw [sufSign_eq, simSign_eq, run_bind', run_bind']
  refine (hop_run _ hR).bind (fun ⟨⟨mu', t'⟩, d'⟩ ⟨⟨mu, t⟩, d⟩ ⟨e, hT⟩ => ?_) fun y hy => ?_
  · obtain rfl : mu' = mu := e
    have hT : HopRel t' d' t d := hT
    have hT2 : HopRel t' d' { t with signed := msg :: t.signed } d :=
      ⟨hT.recs, hT.log, hT.view, hT.sub, hT.clog⟩
    dsimp only
    rw [hT.recs]
    split
    · exact SimLe.pure ⟨rfl, hT2⟩
    intro f₁ f₂ h1 h2 hr hb
    show wp _ _ f₁ ≤ wp _ _ f₂
    simp only [wp_bind, wp_bits, wp_sampleUntil_h, wp_pure]
    simp only [← expect_avg_comm, ← wp_avg_comm]
    refine expect_mono _ fun a3 => hop_run _ hT2 _ _ (fun _ => ?_) (fun _ => ?_) (fun x y hxy => ?_)
      fun y hy => ?_
    · exact ⟨wp_nonneg _ _ fun _ => (h1 _).1, wp_le _ _ fun _ => (h1 _).2⟩
    · exact ⟨avg_nonneg fun _ => avg_nonneg fun _ => (h2 _).1, avg_le fun _ => avg_le fun _ => (h2 _).2⟩
    · rw [hxy.1]; exact hop_tail pk _ rho a3 _ _ hxy.2 f₁ f₂ h1 hr hb
    · have hy : y.1.2.bad = true := hy
      rw [avg_congr (g := fun _ => 1) fun a1 => by
        rw [avg_congr (g := fun _ => 1) fun a2 => hb _ (by simp only [HopBad, postR, hy, Bool.true_or])]
        exact avg_const _]
      exact avg_const _
  · exact all_run_of_all (simTail_bad pk msg rho y.1 hy) _

theorem simSign_bad (pk msg rho) (s : St C) (h : s.bad = true) :
    All (fun r => r.2.bad = true) (C.simSign (ask (S := C.O)) pk
      (fun mu δ ch1 ch2 => C.run (ask (S := C.O)) (C.simBody pk mu δ ch1 ch2)) msg rho s) := by
  rw [simSign_eq]
  exact (run_bad _ _ true s h).bind fun y hy => simTail_bad pk msg rho y hy

theorem simOracles_bad (pk) (q : AdvQ C) (s : St C) (h : s.bad = true) :
    All (fun r => r.2.bad = true) (C.simOracles (ask (S := C.O)) pk
      (fun mu δ ch1 ch2 => C.run (ask (S := C.O)) (C.simBody pk mu δ ch1 ch2)) q s) := by
  cases q with
  | ro q => exact logged_bad _ true q s h
  | sign msg rho =>
    exact simSign_bad pk msg rho s h

/-- The two runs up to and including `verify`. -/
theorem hop_game (B : C.Forger) (pk : PK C.P) :
    SimLe HopRR HopBad
      (Faest.run (((B pk).simulate (fun q s => (C.sufOracles pk q s).lift C.sprAnswer) {}).bind fun r =>
        (C.run (ask (S := C.O)) (C.verify pk r.1.1 r.1.2) r.2).bind fun o =>
          .pure ((r.1.1, r.1.2, o.1), o.2)) [])
      (Faest.run (C.simGame B pk) []) := by
  unfold simGame simRun
  simp only [bind_eq, pure_eq]
  rw [run_bind', run_bind']
  refine (hop_simulate (S := C.AdvSig) (simOracles_bad pk) (fun q s' c' s c hR => ?_) (B pk)
    ⟨rfl, List.Subset.refl _, fun _ => rfl, fun _ h => h, by simp⟩).bind (fun x y hxy => ?_)
    fun y hy => ?_
  · cases q with
    | ro q =>
      show SimLe _ _ (Faest.run ((C.logged C.sprRO q s').lift _) _) (Faest.run (C.logged _ q s) _)
      rw [logged_lift_h, sprRO_lift]
      exact hop_logged q s' c' s c hR
    | sign msg rho => exact hop_sign pk msg rho hR
  · rw [run_bind', run_bind', hxy.1]
    refine (hop_run _ hxy.2).bind (fun a b hab => SimLe.pure ⟨?_, hab.2⟩) fun b hb => hb
    show (_, _, a.1.1) = (_, _, b.1.1)
    rw [hab.1]
  · refine all_run_of_all (P := fun r : C.SimOut => r.2.bad = true) ?_ _
    exact all_bind.2 ((run_bad _ _ true _ hy).mono fun _ h => h)

theorem ind_not (p : Prop) : ind (¬p) = 1 - ind p := by
  by_cases h : p
  · rw [ind_true h, ind_false (not_not_intro h)]; grind
  · rw [ind_false h, ind_true h]; grind

theorem wp_ind_not {m α} (p : Prog (RO m) α) (c) (P : α × Cache m → Prop) :
    wp p c (fun r => ind (¬P r)) = 1 - wp p c fun r => ind (P r) := by
  have := wp_add p c (fun r => ind (¬P r)) fun r => ind (P r)
  rw [show (fun r => ind (¬P r) + ind (P r)) = fun _ => 1 from
    funext fun r => by rw [ind_not]; grind, wp_const] at this
  grind

theorem suf_hop (A : C.Forger) (k : C.Key) (pk : PK C.P) :
    wp (C.simGame (C.guard A) pk) [] (fun r => ind (r.1.1.2.2 = true ∨ r.1.2.bad = true ∨
        k ∈ C.candidates r.1.2.log (r.1.2.recs.map (·.masks))))
      ≤ wp (C.simGame (C.guard A) pk) [] (fun r => ind (r.1.2.bad = true)) +
        wp ((C.sufRun A pk).lift C.sprAnswer) [] (fun r => ind (r.1.1.2.2 = true ∨
          k ∈ C.candidates r.1.2.1.log (r.1.2.1.recs.map (·.masks)))) := by
  let E : C.SimOut × Cache C.P.M → Prop := fun r =>
    r.1.1.2.2 = true ∨ k ∈ C.candidates r.1.2.log (r.1.2.recs.map (·.masks))
  have h := (hop_game (C.guard A) pk).ind_le (P := fun r => ¬E r)
    (Q := fun r => ¬(E r ∧ ¬r.1.2.bad = true))
    (fun a b hab hn hb => hn (hb.1.elim (fun h => .inl (by rw [hab.1]; exact h)) fun h => .inr (by
      rw [hab.2.recs]; exact candidates_mono hab.2.log (List.Subset.refl _) h)))
    fun b hb h => h.2 hb
  have h : wp _ _ _ ≤ wp _ _ _ := h
  rw [wp_ind_not, wp_ind_not] at h
  have e : wp ((C.sufRun A pk).lift C.sprAnswer) [] (fun r => ind (r.1.1.2.2 = true ∨
      k ∈ C.candidates r.1.2.1.log (r.1.2.1.recs.map (·.masks)))) =
      wp (((C.guard A pk).simulate (fun q s => (C.sufOracles pk q s).lift C.sprAnswer) {}).bind fun r =>
        (C.run (ask (S := C.O)) (C.verify pk r.1.1 r.1.2) r.2).bind fun o =>
          .pure ((r.1.1, r.1.2, o.1), o.2)) [] fun r => ind (E r) := by
    simp only [sufRun, bind_eq, pure_eq, lift_bind, lift_pure, lift_simulate, run_lift_h, sprRO_lift,
      wp_bind, wp_pure, wp_const, E]
  rw [e]
  have h2 := wp_mono (C.simGame (C.guard A) pk) []
    (f := fun r => ind (r.1.1.2.2 = true ∨ r.1.2.bad = true ∨
        k ∈ C.candidates r.1.2.log (r.1.2.recs.map (·.masks))))
    (g := fun r => ind (r.1.2.bad = true) + ind (E r ∧ ¬r.1.2.bad = true)) fun r =>
      Rat.le_trans (ind_mono fun h => by
        by_cases hb : r.1.2.bad = true
        · exact .inl hb
        · exact .inr ⟨h.elim .inl fun h => h.elim (fun h => absurd h hb) .inr, hb⟩) (ind_or_le _ _)
  rw [wp_add] at h2
  grind

end Ctx
end Faest

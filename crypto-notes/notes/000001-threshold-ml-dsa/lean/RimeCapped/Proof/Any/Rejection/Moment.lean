import RimeCapped.Proof.Any.Rejection.MomentSteps
/-! # The moment of the charge in the ideal game, for teams -/
noncomputable section
namespace RimeCapped.Any.Teams
open Classical Finset Function Real Common Row
open Any.Core (Record Attempt Team Stage)
open Reject (ofReal_exp_add ofReal_exp_le)
open scoped ENNReal
variable {G : Sharing} {κ : Choice} {ℓ : ℕ} {lam : ℝ} {A : Mat} {g : Seed → Out} {key : Key G} {t : Shared G}

theorem act_falls (P : Prices) (F : Fit G κ ℓ) (h0 : 0 ≤ lam)
    (h : ∀ (S : Signers G) base, mean (unif G.ρ.Index) (fun k => mean (unif G.ρ.Keys) fun keys =>
      ∑ e, (places A (low k + base) keys e).elim 0 (teamPsi κ g key S)) ≤ .ofReal (κ.R * (#S.honest * lam)))
    (W : Wf A key t) (a) {c : Core.Call G} (p : Plan G c) (V : p.Valid A key t) :
    mean ((idealReads A).engine.act κ A g key t a p) (fun r => potential κ lam A g key r.2.1) ≤ potential κ lam A g key t := by
  have F' := F.row.1
  obtain ⟨M, -, R1, -, Γ, -⟩ := F'.orders
  have R : 0 ≤ κ.R := by linarith
  have M0 : 0 ≤ 1 / G.ρ.M := by positivity
  have M1 : 1 / G.ρ.M ≤ 1 := (div_le_one (by linarith)).2 M.le
  cases p with
  | calm r k b => exact (mean_pure ..).le.trans (potential_mono R (by simp only [bank, unused_congr fun i => (V i).2.1, le_refl]) fun _ => rfl)
  | hash y => exact (mean_map ..).le.trans (mean_le _ fun _ _ => le_rfl)
  | draw i slot join =>
    simp only [Engine.act, Reads.engine, idealReads, mean_bind, mean_map]
    exact falls_draw F' W h0 V h
  | drop n how u =>
    exact (mean_pure ..).le.trans (falls_early (u' := { u with stage := .dropped, kept := none }) F' W V.1 (by simp [V.2]) rfl rfl rfl rfl
      (add_le_add_right (ahead_nonneg F' _) _))
  | refine n how u e I =>
    refine (mean_map ..).le.trans (mean_le _ fun r _ => falls_early (t' := t.refined κ n u e I r.1) F' W V.1 (by simp [V.2.1]) rfl rfl rfl rfl ?_)
    rw [V.2.1]
    cases r.1 <;> simp [Shared.refined, ahead]
  | unkept n aim u =>
    exact (mean_map ..).le.trans (mean_le _ fun r _ => falls_early (u' := { u with stage := .done }) F' W V.1 V.2.1 rfl rfl rfl rfl
      (add_le_add_right (ahead_nonneg F' _) _))
  | reveal n aim u v =>
    refine (mean_bind ..).le.trans (mean_le _ fun r _ => (mean_map ..).le.trans ?_)
    rcases revealed_cases (t := t) (A := A) (g := g) n u aim v.I r.1 r.2.1 with ⟨z, hz, -, e⟩ | ⟨old, e⟩ <;> simp only [e]
    · exact falls_aim P F W V.1 V.2.1 V.2.2 hz ..
    · exact mean_le _ fun _ _ => falls_early (u' := { u with stage := .shown, val := { u.val with w := point r.1 + modq r.2.1 } })
        F' W V.1 V.2.1 rfl rfl rfl rfl (add_le_add_right (ahead_nonneg F' _) _)
  | refuse n u far =>
    obtain ⟨T, I, y, am, -⟩ := V
    have := falls_member (lam := lam) (g := g) F' W am (.pure ()) (fun _ => t.refused n u far) (fun _ => { u with stage := .done }) (fun _ => rfl)
      (fun _ => rfl) (d := 0) (fun _ => ?_) (fun _ => le_rfl) fun _ s => ?_
    · simpa only [Engine.act, mean_pure] using this
    · rw [bank_put (u' := { u with stage := .done }) W am.1 rfl rfl, am.2.1]; simp [Shared.refused, Shared.ended, ahead]
    · simp only [mul_zero, exp_zero, ENNReal.ofReal_one, one_mul, mean_pure]
      exact ENNReal.ofReal_le_ofReal ((sound (key := key) P F' T I).refuse (mem_members.1 (W.aimed_self am).1).1 s)
  | flag n u T I y v =>
    obtain ⟨am, -, ad, ok⟩ := V
    have := falls_member (lam := lam) (g := g) F' W am (coin (1 / G.ρ.M)) (fun b => t.flagged κ key n u T I y b)
      (fun b => { u with stage := if b then .flagged else .done, val := { u.val with c := T.val, x := key.rest n.1 T.S } }) (fun _ => rfl)
      (fun _ => rfl) (d := flagOf κ key T I n.1) (fun b => ?_) (fun c => absurd ad c) fun _ s => ?_
    · simp only [Engine.act, Reads.engine, idealReads, mean_map]
      refine le_trans (le_of_eq (mean_congr _ fun b _ => ?_)) this
      cases b <;> rfl
    · rw [bank_put (u' := { u with stage := if b then .flagged else .done, val := { u.val with c := T.val, x := key.rest n.1 T.S } }) W am.1 rfl rfl,
        am.2.1, flagOf, if_pos ok]
      cases b <;> simp [Shared.flagged, ahead]
    · have one (z) : 0 ≤ owedAimed κ key T I z := zero_le_one.trans ((sound (key := key) P F' T I).one_le T.S.honest z)
      rw [mean_coin M0 M1, ← ENNReal.ofReal_mul M0, ← ENNReal.ofReal_mul (sub_nonneg.2 M1), ← ENNReal.ofReal_add (mul_nonneg M0 (one _))
        (mul_nonneg (sub_nonneg.2 M1) (one _)), ← ENNReal.ofReal_mul (exp_pos _).le]
      exact ENNReal.ofReal_le_ofReal (owe_flag (mem_members.1 (W.aimed_self am).1).1 s)
  | answer n u T I =>
    obtain ⟨⟨y, am⟩, may, -⟩ := V
    have := falls_member (lam := lam) (g := g) F' W am (.pure ()) (fun _ => t.answered n u T I) (fun _ => { u with stage := .answered })
      (fun _ => rfl) (fun _ => rfl) (d := -κ.Γ0) (fun _ => ?_) (fun _ => by linarith) fun _ s => ?_
    · simpa only [Engine.act, mean_pure] using this
    · rw [bank_put (u' := { u with stage := .answered }) W am.1 rfl rfl, am.2.1]
      simp [Shared.answered, ahead, unused_answered (mem_names.1 (W.named n u am.1).1).1 may.1]
    · rw [mean_pure, ← ENNReal.ofReal_mul (exp_pos _).le]
      refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left ((sound (key := key) P F' T I).answer (mem_members.1 (W.aimed_self am).1).1 s)
        (exp_pos _).le).trans_eq ?_)
      rw [← mul_assoc, ← exp_add, mul_neg, neg_add_cancel, exp_zero, one_mul, owedAimed]
  | release n u T I =>
    have views := W.release_view V
    obtain ⟨⟨y, am⟩, may, others⟩ := V
    have me := (mem_members.1 (W.aimed_self am).1).1
    have := falls_member (lam := lam) (g := g) F' W am (.pure ()) (fun _ => t.released κ key n u T I) (fun _ => { u with stage := .answered })
      (fun _ => rfl) (fun _ => rfl) (d := ∑ l ∈ T.S.honest, κ.releaseCost G.ρ.M (nu I T.val (key.rest l T.S)) - κ.Γ0) (fun _ => ?_)
      (fun c => by obtain ⟨_, -, -, -, ad, -⟩ := views _ me; exact absurd ad c) fun _ s => ?_
    · exact (mean_map ..).le.trans (mean_le _ fun _ _ => by simpa only [mean_pure] using this)
    · rw [bank_put (u' := { u with stage := .answered }) W am.1 rfl rfl, am.2.1]
      simp [Shared.released, Shared.answered, ahead, unused_answered (mem_names.1 (W.named n u am.1).1).1 may.1, sub_eq_add_neg]
    · obtain ⟨a, b⟩ := owe_release (M := G.ρ.M) (R := κ.R) (Γ := κ.Γ0) (f := flagOf κ key T I) (r := aboveOf κ key T I) me s fun l hl => by
        obtain ⟨w, hw, sw⟩ := others l hl
        rw [marks, stages, show t.log.attempts (l, T.num l) = some w from hw, ← sw]; rfl
      rw [mean_pure, owedAimed, a, ENNReal.ofReal_one, mul_one]
      refine ENNReal.ofReal_le_ofReal (le_of_mul_le_mul_left ?_ (exp_pos (κ.R * κ.Γ0)))
      rw [owedAimed, b, ← exp_add, ← mul_add, add_sub_cancel]
      refine exp_le_exp.2 (mul_le_mul_of_nonneg_left (sum_le_sum fun l hl => ?_) R)
      obtain ⟨_, -, -, -, -, ok, -⟩ := views l hl
      rw [aboveOf, if_pos ok]
      linarith [le_max_left (κ.releaseCost G.ρ.M (nu I T.val (key.rest l T.S)) - κ.Γ0) 0]
theorem mean_lawWith_le_inv {Q α σ : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {Ψ : σ → ℝ≥0∞} {Inv : σ → Prop}
    (keep : ∀ x s, Inv s → ∀ r ∈ (h x s).support, Inv r.2) (hh : ∀ x s, Inv s → mean (h x s) (fun r => Ψ r.2) ≤ Ψ s) (p : Prog Q R α) :
    ∀ s, Inv s → mean (lawWith h p s) (fun r => Ψ r.2) ≤ Ψ s := by
  induction p with
  | ret a => exact fun s _ => (mean_pure _ _).le
  | draw l k ih => exact fun s hs => (mean_bind _ _ _).le.trans (mean_le _ fun b _ => ih b s hs)
  | ask x k ih => exact fun s hs => (mean_bind _ _ _).le.trans ((mean_mono _ fun r hr => ih r.1 r.2 (keep x s hs r hr)).trans (hh x s hs))
/-- The mean over a uniform set of what a new team will cost. -/
theorem teamPsi_le (L : Levels) (F : Fit G κ ℓ) (bal : Balanced g) (good : GoodRests κ ℓ key) (S : Signers G) :
    (∑ I, teamPsi κ g key S I) / Fintype.card (Places G.ρ.m) ≤ .ofReal ((1 + 1 / 2 ^ 74) * (#S.honest * κ.R * bracket G κ #S.honest)) := by
  have pos := (honest_nonempty F S).card_pos
  simp only [teamPsi, ← mul_sum, div_eq_mul_inv _ (Fintype.card _ : ℝ≥0∞), mul_assoc]
  rw [sum_comm, sum_mul]
  refine (mul_le_mul_right (sum_le_card_nsmul _ _ _ fun l hl => (div_eq_mul_inv _ _).ge.trans
    ((L G κ ℓ F g key bal good S l hl).2 _ pos).1) _).trans_eq ?_
  rw [nsmul_eq_mul, ← mul_assoc, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 pos.ne') (ENNReal.natCast_ne_top _), one_mul, mul_assoc]

theorem moment_of (P : Prices) (K : Keeps) (L : Levels) : Moment := by
  intro G κ ℓ F A g key bal good B
  have F' := F.row.1
  obtain ⟨-, a, R1, -, Γ, -⟩ := F'.orders
  have R : 0 ≤ κ.R := by linarith
  have o := Reject.offers_nonneg G.ρ
  have e := sub_nonneg.2 (Reject.one_le_e1 F')
  set top := ⨆ h : Icc 1 (most G), bracket G κ h with htop
  have up (S : Signers G) : bracket G κ #S.honest ≤ top :=
    le_ciSup (f := fun h : Icc 1 (most G) => bracket G κ h) (Set.finite_range _).bddAbove ⟨_, card_honest F S⟩
  have t0 : 0 ≤ top := by
    obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset (Party G))) (n := G.ρ.T) (by simpa using F.sizes.2.1.le)
    obtain ⟨l, hl⟩ := honest_nonempty F ⟨S, hS⟩
    exact ((L G κ ℓ F g key bal good _ l hl).2 _ (honest_nonempty F ⟨S, hS⟩).card_pos).2.trans (up _)
  set lam := (1 + 1 / 2 ^ 74) * offers G.ρ * top with hlam
  have l0 : 0 ≤ lam := by positivity
  have := mean_lawWith_le_inv (h := (idealReads A).engine.host κ A g key) (Ψ := fun s => potential κ lam A g key s.1) (Inv := fun s => Wf A key s.1)
    (Engine.host_wf K _) (fun c s W => act_falls P F l0 (fun S base => ?_) W _ _ (valid ..)) B (.start g, fun _ => (idealReads A).engine.nil) .start
  · refine ((mean_mono _ fun r _ => ?_).trans this).trans ?_
    · refine (ofReal_exp_le (mul_le_mul_of_nonneg_left ?_ R)).trans (le_mul_of_one_le_right' (one_le_prod' fun m _ => one_le_owed P F' _ m))
      rw [bank, add_assoc]
      exact le_add_of_nonneg_right (add_nonneg (mul_nonneg Γ (sum_nonneg fun _ _ => Nat.cast_nonneg _))
        (add_nonneg (sum_nonneg fun _ _ => ahead_nonneg F' _) (by positivity)))
    · have f : (free (Shared.start g : Shared G).log.attempts : ℝ) ≤ holders G * G.ρ.Qa := by exact_mod_cast (free_le _).trans (card_names F).le
      rw [potential, prod_eq_one (f := owed κ A g key _) fun _ _ => rfl, mul_one]
      refine ofReal_exp_le (mul_le_mul_of_nonneg_left ?_ R)
      have b : bank κ lam (Shared.start g : Shared G) = κ.Γ0 * (holders G * G.ρ.Q) + (holders G * G.ρ.Qa *
          (κ.a * (κ.e1 - 1) + κ.a * (2 ^ 22 * (κ.e1 - 1))) + lam * free (Shared.start g : Shared G).log.attempts) := by
        simp only [bank, unused, toCome, Shared.start, Books.empty, Record.empty, stages, Option.map_none, ahead, sum_const, card_holders F,
          card_names F, nsmul_eq_mul, Nat.sub_zero, zero_add, Nat.cast_mul]
      have : 0 ≤ holders G * (κ.a * G.ρ.Qa * (κ.e1 - 1)) := by positivity
      rw [b, loss, ← htop]
      have := mul_le_mul_of_nonneg_left f l0
      rw [hlam] at this ⊢
      nlinarith
  · refine (Reject.offered G.ρ A base _).trans ((mul_le_mul_right (teamPsi_le L F bal good S) _).trans ?_)
    rw [← ENNReal.ofReal_mul o]
    refine ENNReal.ofReal_le_ofReal ?_
    calc _ = κ.R * (#S.honest * ((1 + 1 / 2 ^ 74) * offers G.ρ * bracket G κ #S.honest)) := by ring
      _ ≤ _ := by rw [hlam]; gcongr; exact up S
end RimeCapped.Any.Teams

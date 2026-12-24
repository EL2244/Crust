import RimeCapped.Proof.Any.Rejection.MomentState
/-! # No step raises the potential in the mean -/
noncomputable section
namespace RimeCapped.Any.Teams
open Classical Finset Function Real Common Row
open Any.Core (Record Attempt Team Stage)
open Reject (chal ofReal_exp_add ofReal_exp_le)
open scoped ENNReal
variable {G : Sharing} {κ : Choice} {lam : ℝ} {A : Mat} {g : Seed → Out} {key : Key G} {t t' : Shared G} {n m : Name G} {u u' : Try G}
  {T : Crew G} {I : Places G.ρ.m}

theorem bank_put (W : Wf A key t) (hu : t.log.attempts n = some u) (ha : t'.log.attempts = update t.log.attempts n (some u')) (e : u'.team = u.team) :
    bank κ lam t' = bank κ lam t + (t'.spent - t.spent + κ.Γ0 * (unused t'.books - unused t.books) +
      (ahead κ (some u'.stage) - ahead κ (some u.stage))) := by
  rw [bank, bank, ha, toCome_put (W.named n u hu).1 hu e]; ring
/-- A step before the aim. -/
theorem falls_early (F : RimeCapped.Fit G.ρ κ) (W : Wf A key t) (hu : t.log.attempts n = some u) (hs : u.stage ∈ [.drawn, .dropped, .kept])
    (ha : t'.log.attempts = update t.log.attempts n (some u')) (e : u'.team = u.team) (ht : t'.log.teams = t.log.teams) (hb : t'.books = t.books)
    (h : t'.spent + ahead κ (some u'.stage) ≤ t.spent + ahead κ (some u.stage)) : potential κ lam A g key t' ≤ potential κ lam A g key t :=
  potential_mono (zero_lt_one.trans F.orders.2.2.1).le (by rw [bank_put W hu ha e, hb]; linarith) fun _ =>
    owed_other W (by rw [ha, stages_update]) (by rw [ht]) fun _ h => .inr (Option.some.inj (hu.symm.trans h) ▸ hs)
/-- A step of a member of an aimed team. -/
theorem falls_member {β : Type} (F : RimeCapped.Fit G.ρ κ) (W : Wf A key t) {s y} (am : t.Aimed n u s T I y) (p : PMF β) (f : β → Shared G)
    (v : β → Try G) (ha : ∀ x, (f x).log.attempts = update t.log.attempts n (some (v x))) (ht : ∀ x, (f x).log.teams = t.log.teams) {d : ℝ}
    (hb : ∀ x, bank κ lam (f x) ≤ bank κ lam t + d) (no : ¬ G.ρ.admits I T.val → d ≤ 0)
    (le : G.ρ.admits I T.val → marks (stages t.log.attempts) T n.1 = s → .ofReal (exp (κ.R * d)) *
      mean p (fun x => .ofReal (owedAimed κ key T I (update (marks (stages t.log.attempts) T) n.1 (v x).stage))) ≤
        .ofReal (owedAimed κ key T I (marks (stages t.log.attempts) T))) :
    mean p (fun x => potential κ lam A g key (f x)) ≤ potential κ lam A g key t := by
  have R := (zero_lt_one.trans F.orders.2.2.1).le
  have me := (W.aimed_self am).1
  obtain ⟨hu, st, ⟨m, hm, hT⟩, aim, -⟩ := am
  refine potential_one R p f (W.teams_mem hT) hb (fun x m' ne => owed_other W (by rw [ha, stages_update]) (by rw [ht]) fun u₁ h => .inl ?_) ?_
  · rw [← Option.some.inj (hu.symm.trans h), hm]; exact fun e => ne (Option.some.inj e).symm
  simp only [owed, ht, hT, ha, stages_update, Option.elim_some, owedTeam, aim, marks_update me]
  split_ifs with ad
  · exact le ad (by rw [marks, (mem_members.1 me).2, stages, hu, ← st]; rfl)
  · rw [mean_const, mul_one]
    exact (ofReal_exp_le (mul_nonpos_of_nonneg_of_nonpos R (no ad))).trans (by simp)
theorem aimed_le (P : Prices) (F : RimeCapped.Fit G.ρ κ) (hS : T.S.honest.Nonempty) {s : Party G → Stage} (h : ∀ l ∈ T.S.honest, s l = .shown) :
    ENNReal.ofReal (owedAimed κ key T I s) ≤ 1 + (#T.S.honest : ℝ≥0∞)⁻¹ * ∑ l ∈ T.S.honest,
      if nu I T.val (key.rest l T.S) ≤ G.ρ.level G.ρ.Z then .ofReal (psi G κ #T.S.honest (nu I T.val (key.rest l T.S))) else 0 := by
  refine (ENNReal.ofReal_le_ofReal ((sound P F T I).aim hS h)).trans (ENNReal.ofReal_add_le.trans ?_)
  rw [ENNReal.ofReal_one, ENNReal.ofReal_mul (by positivity), one_div, ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 hS.card_pos), ENNReal.ofReal_natCast]
  refine add_le_add_right (mul_le_mul_right ?_ _) _
  generalize #T.S.honest = k
  induction T.S.honest using Finset.induction_on with
  | empty => simp
  | insert l s hl ih =>
    rw [sum_insert hl, sum_insert hl]
    refine ENNReal.ofReal_add_le.trans (add_le_add ?_ ih)
    unfold flagOf aboveOf
    split_ifs
    · exact le_rfl
    · simp
attribute [local irreducible] chal nu in
theorem falls_aim (P : Prices) {ℓ} (F : Fit G κ ℓ) (W : Wf A key t) (hu : t.log.attempts n = some u) (hs : u.stage ∈ [.drawn, .dropped, .kept])
    {v} (hv : u.kept = some v) {aim z} (hz : t.log.aims n u aim = some z) (k r y) :
    mean (unif Out) (fun o => potential κ lam A g key ((t.shown n u k r).aimed g z.1 z.2.1 z.2.2.1.mu v.I y o)) ≤ potential κ lam A g key t := by
  obtain ⟨m, T, x, e⟩ := z
  obtain ⟨hm, hT, -, ⟨v', hv', he, others⟩, -, aim⟩ := aims_eq.1 hz
  dsimp only at hm hT he others aim ⊢
  obtain rfl : v = v' := Option.some.inj (hv.symm.trans hv')
  obtain ⟨T', hT', me⟩ := W.team n u m hu hm
  obtain rfl : T = T' := Option.some.inj (hT.symm.trans hT')
  refine potential_one (zero_lt_one.trans F.row.1.orders.2.2.1).le _ _ (W.teams_mem hT) (d := 0) (fun o => ?_) (fun o m' ne =>
    owed_other W (stages_update ..) (update_of_ne ne ..) fun _ h => .inr (Option.some.inj (hu.symm.trans h) ▸ hs)) ?_
  · rw [bank_put (u' := { u with stage := .shown, val := { u.val with w := point k + modq r } }) W hu rfl rfl]
    have := ahead_nonneg F.row.1 (some u.stage)
    simp only [Shared.aimed, Shared.shown, ahead] at this ⊢; linarith
  have up : 1 + teamPsi κ g key T.S v.I ≤ owed κ A g key t m := by
    simp only [owed, hT, Option.elim_some, owedTeam, aim, Option.elim_none]
    exact add_le_add_right (le_trans (by rw [W.offset n u v e m T hu hv he hm hT]; rfl)
      (single_le_sum (f := fun e => (places A T.x T.keys e).elim 0 (teamPsi κ g key T.S)) (fun _ _ => zero_le) (mem_univ e))) _
  refine le_trans ?_ up
  simp only [mul_zero, exp_zero, ENNReal.ofReal_one, one_mul, teamPsi, psiMean]
  rw [← mean_sum, ← mean_mul, ← mean_const (unif Out) 1, ← mean_add]
  refine mean_mono _ fun o _ => ?_
  simp only [owed, Shared.aimed, update_self, Option.elim_some, owedTeam]
  split_ifs with ad
  · refine (aimed_le (T := { T with aim := some (v.I, y), val := chal g o }) P F.row.1 (honest_nonempty F T.S) fun l hl => ?_).trans
      (by simp only [ad, true_and, le_refl])
    simp only [Shared.shown, Record.put, stages_update]
    rw [marks_update (T := { T with aim := some (v.I, y), val := chal g o }) (mem_members.2 me)]
    by_cases c : l = n.1
    · rw [c, update_self]
    · obtain ⟨w, hw, sw, -⟩ := others l (mem_erase.2 ⟨c, hl⟩)
      rw [update_of_ne c, marks, stages, show t.log.attempts (l, T.num l) = some w from hw, ← sw]; rfl
  · exact le_self_add
theorem falls_draw (F : RimeCapped.Fit G.ρ κ) (W : Wf A key t) (h0 : 0 ≤ lam) {i slot join} (may : t.MayDraw i slot join)
    (h : ∀ (S : Signers G) base, mean (unif G.ρ.Index) (fun k => mean (unif G.ρ.Keys) fun keys =>
      ∑ e, (places A (low k + base) keys e).elim 0 (teamPsi κ g key S)) ≤ .ofReal (κ.R * (#S.honest * lam))) :
    mean (unif G.ρ.Index) (fun k => mean (unif G.ρ.Keys) fun keys => potential κ lam A g key (t.drawn κ i slot join (low k) keys)) ≤
      potential κ lam A g key t := by
  have R := (zero_lt_one.trans F.orders.2.2.1).le
  have hb (l keys) : bank κ lam (t.drawn κ i slot join l keys) =
      bank κ lam t + lam * (free (t.drawn κ i slot join l keys).log.attempts - free t.log.attempts) := by
    have : unused (t.drawn κ i slot join l keys).books = unused t.books := unused_congr fun j => by
      by_cases c : j = i
      · subst c; simp [Shared.drawn, Books.drawn]
      · simp [Shared.drawn, c]
    rw [bank, bank, this, toCome, toCome, stages_drawn, sum_ahead _ (W.next_mem may), stages, W.next_none]
    simp only [Shared.drawn, ahead, Option.map_none]; ring
  have other (l keys m) (e : (t.drawn κ i slot join l keys).log.teams m = t.log.teams m) :
      owed κ A g key (t.drawn κ i slot join l keys) m = owed κ A g key t m :=
    owed_other W (stages_drawn ..) e fun u hu => by rw [W.next_none] at hu; cases hu
  rcases join with _ | x
  · exact mean_le _ fun k _ => mean_le _ fun keys _ => potential_mono R (by rw [hb, free_draw W]; simp) fun m => other _ _ m rfl
  rw [← mean_unif_prod (fun v : G.ρ.Index × G.ρ.Keys => potential κ lam A g key (t.drawn κ i slot (some x) (low v.1) v.2))]
  refine potential_one R _ _ (W.next_mem may) (d := -(#x.S.honest * lam)) (fun v => ?_) (fun v m ne => other _ _ m (update_of_ne ne ..)) ?_
  · rw [hb, ← free_join (κ := κ) W may (low v.1) v.2]; push_cast; linarith
  have b : 0 ≤ κ.R * (#x.S.honest * lam) := by positivity
  rw [mean_unif_prod]
  simp only [owed, W.next_team, Shared.drawn, drawn_teams, Option.elim_some, update_self, owedTeam, Option.elim_none, mean_add, mean_const]
  refine (mul_le_mul_right ((add_le_add_right (h x.S x.base) _).trans (show _ ≤ ENNReal.ofReal (exp (κ.R * (#x.S.honest * lam))) from ?_)) _).trans ?_
  · rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one b]
    exact ENNReal.ofReal_le_ofReal (by linarith [add_one_le_exp (κ.R * (#x.S.honest * lam))])
  · rw [← ofReal_exp_add, mul_neg, neg_add_cancel, exp_zero, ENNReal.ofReal_one]
end RimeCapped.Any.Teams

import Pingo.Game.Inner.Attempts.Toss

/-! # Pingo: the call score beside the game on attempts -/
noncomputable section
namespace Pingo.Game.Attempts
open Classical Finset Function
open Common Coin Relation Ledger
open JointTest (Test)
variable {Γ : Family} {G : Setting Γ} {l : Ledger Γ} {s : St Γ} {u : Sim Γ} {c : G.T.Core} {a r : ℕ}
  {L : Layout Γ} {pid : Dig} {b k : Serial}

theorem coupled_binds {α β γ : Type} {Rel : β → γ → Prop} (p : PMF α) {f : α → PMF β} {g : α → PMF γ}
    (h : ∀ v, Coupled Rel 1 0 (f v) (g v)) : Coupled Rel 1 0 (p.bind f) (p.bind g) := by
  simpa using (Coupled.refl p).bind (f := f) (f' := g) fun v _ e => e ▸ h v

theorem keep_late {x : Late Γ} {j p : Place Γ} : (s.keep pid b k j x).late pid b k p = if p = j then some x else s.late pid b k p := by
  simp [St.keep]
theorem scored_new {j p : Place Γ} {ch o} :
    scored (⟨.score pid b k j ch, o⟩ :: l) pid b k p = if p = j then some (ch, o) else l.scored pid b k p := by
  simp [eq_comm]
theorem sum_step {ι M : Type} [AddCommGroup M] {A : Finset ι} {j : ι} (m : j ∈ A) {f g : ι → M} {o v d : M}
    (h : ∀ p, p ≠ j → f p = g p) (hf : f j = -o) (hg : g j = 0) (e : o = v - d + ∑ p ∈ A, g p) : v = d - ∑ p ∈ A, f p := by
  rw [← add_sum_erase _ _ m, hg] at e
  rw [← add_sum_erase _ _ m, hf, sum_congr rfl fun p hp => h p (ne_of_mem_erase hp), e]; abel
/-- The attempt after a score. -/
theorem Match.score {z : G.T.Clean} (M : Match G l s L pid b k z) (legal : l.Legal G.C) {j ch T pick}
    (ok : l.Allows G.C T pick (.score pid b k j ch)) (hj : L.S j ∉ G.C) (ac : Γ.Active b j) {x : Late Γ} (hx : s.late pid b k j = some x)
    (n : ℤ) (h : Pending Γ) (o : Score) (sh : Option ℤ)
    (hsh : (∀ p ∈ Γ.actives b, L.S p ∉ G.C → p ≠ j → l.scored pid b k p ≠ none) → ∃ v : ℤ, sh = some v ∧
      o = v - (l.got (.coins pid)).elim 0 (· b k) + ∑ p ∈ Γ.actives b,
        if L.S p ∈ G.C then (Coin.mask p (bitsAt s.tapes L pid b k p) : Score) else -(l.scored pid b k p).elim 0 (·.2))
    {inst : DecidableEq (Party Γ)} :
    Match G (⟨.score pid b k j ch, o⟩ :: l) (s.keep pid b k j { x with held := h, score := n }) L pid b k
      { z with scored := @update _ _ inst z.scored (L.S j) (some ch), score := @update _ _ inst z.score (L.S j) n, shown := sh } := by
  have op p : Opened (⟨.score pid b k j ch, o⟩ :: l) pid b p ↔ l.Opened pid b p := by simp [ok.opened_iff legal]
  have cl : Closed (⟨.score pid b k j ch, o⟩ :: l) pid b ↔ Closed l pid b := by simp [closed_iff ok legal]
  have ne {p} (e : p ≠ j) : L.S p ≠ L.S j := L.S.injective.ne e
  refine ⟨M.team, M.tossed, fun p => (M.images p).trans (op p).symm, M.closed.trans (by simp only [cl]; rfl), fun p => ?_,
    fun p q => ?_, fun all => ?_, fun e => ?_⟩
  · rw [scored_new]; split_ifs with e
    · subst e; exact update_self ..
    · exact (update_of_ne (ne e) ..).trans (M.scored p)
  · obtain ⟨x', hx', nonce, law, score⟩ := M.late p ((op p).1 q)
    rw [scored_new, keep_late]; split_ifs with e
    · subst e; cases hx.symm.trans hx'
      exact ⟨_, rfl, nonce, nofun, fun _ => update_self ..⟩
    · exact ⟨x', hx', nonce, law, fun q => (update_of_ne (ne e) ..).trans (score q)⟩
  · obtain ⟨v, rfl, e⟩ := hsh fun p ac hp e => by simpa only [scored_new, if_neg e] using all p (mem_actives.1 ac) hp
    refine ⟨v, rfl, ?_⟩
    rw [got_skip (by simp)]
    refine sum_step (mem_actives.2 ac) (fun p q => ?_) ?_ ?_ e
    · simp only [scored_new, if_neg q, St.keep]
    · simp only [scored_new, if_neg hj, if_true, Option.elim_some]
    · simp only [if_neg hj, ok.1, Option.elim_none, neg_zero]
  · obtain ⟨vw, w, e, f, g⟩ := M.released e
    exact ⟨vw, w, ok.scene e, ok.place f, g⟩

theorem joined_score (G : Setting Γ) (pid : Dig) (b k : Serial) (j : Place Γ) (ch : Challenge) : Joined G (.score pid b k j ch) := by
  intro l s u c a r t K ok
  obtain ⟨fresh, coins, opened, fit, w, tw, -⟩ := id ok
  obtain ⟨L, e, hj, hb, ac, hk⟩ := (K.legal.backed (twist_mem tw)).2.2
  replace e : l.layout pid = some L := e
  have M := K.slots pid L b k e hb hk
  obtain ⟨x, hx, nonce, law, -⟩ := M.late j opened
  have allow : (c.slot (number u L pid b k) (G.team L b)).Allows (.score (L.S j) ch) :=
    ⟨(M.images j).2 opened, by rw [M.scored, fresh]; rfl, fit⟩
  have run := run_onAttempt (K.number_lt e hb hk).2 (.score (L.S j) ch) t allow (by simp [Test.Act.isRelease])
  simp only [Setting.left, Setting.right, stage, scores, fake, e, hx, Option.bind_some, Option.map_some, Option.elim_some, lawWith_map,
    show ¬ 14 < 7 by omega, show ¬ 14 < 13 by omega, if_false, lawWith_seq]
  erw [run]
  simp only [Test.cleanAct, lawWith_seq, lawWith_sample, law fresh, PMF.bind_map, PMF.map_bind, PMF.bind_bind, PMF.map_comp]
  refine coupled_binds _ fun v => ?_
  simp only [comp]
  generalize c.slot (number u L pid b k) (G.team L b) = z at M
  have last : z.Others (L.S j) (z.scored · ≠ none) ↔ ∀ p ∈ Γ.actives b, L.S p ∉ G.C → p ≠ j → l.scored pid b k p ≠ none := by
    have sc p : z.scored (L.S p) ≠ none ↔ l.scored pid b k p ≠ none := by rw [M.scored]; simp
    rw [Test.Seen.Others, M.team]
    refine ⟨fun h p ac hp e => (sc p).1 (h _ (mem_sdiff.2 ⟨place_mem_team.2 (mem_actives.1 ac), hp⟩) (L.S.injective.ne e)),
      fun h i hi e => ?_⟩
    obtain ⟨p, ac, rfl⟩ := mem_team.1 (mem_sdiff.1 hi).1
    exact (sc p).2 (h p (mem_actives.2 ac) (mem_sdiff.1 hi).2 fun q => e (q ▸ rfl))
  have link (o : Score) {z'} (M' : Match G (⟨.score pid b k j ch, o⟩ :: l) (s.keep pid b k j { x with held := v.2, score := v.1 }) L pid b k z') :
      Link G (⟨.score pid b k j ch, o⟩ :: l) (s.keep pid b k j { x with held := v.2, score := v.1 }) u
        (update c.1 (number u L pid b k) (some z'), c.2.1, c.2.2) a r :=
    Link.one (late := (s.keep pid b k j { x with held := v.2, score := v.1 }).late) K ok e hb hk (.inr ⟨j, ch, rfl⟩)
      (fun p b' k' i n => if_neg fun q => n (by cases q; rfl)) (fun p => by rw [keep_late]; split_ifs with q <;> simp [q, hx]) M'
  by_cases all : ∀ p ∈ Γ.actives b, L.S p ∉ G.C → p ≠ j → l.scored pid b k p ≠ none
  · rw [if_pos all, if_pos (last.2 all)]
    simp only [lawWith_seq, lawWith_map, lawWith_sample, lawWith_pure, PMF.bind_map, PMF.map_comp, comp_def, Option.elim_some, PMF.pure_map]
    refine coupled_binds _ fun E => .pure ?_
    have sum (f : Party Γ → ℤ) (own : f (L.S j) = v.1) (rest : ∀ i, i ≠ L.S j → f i = z.score i) : ∑ i ∈ z.team.1 \ G.C, f i =
        ∑ p ∈ Γ.actives b with L.S p ∉ G.C, ((s.keep pid b k j { x with held := v.2, score := v.1 }).late pid b k p).elim 0 (·.score) := by
      rw [M.team]
      refine (sum_team_sdiff (M := ℤ) L G.C b _).trans (sum_congr rfl fun p hp => ?_)
      rw [keep_late]; split_ifs with q
      · subst q; exact own
      · have sc := all p (mem_filter.1 hp).1 (mem_filter.1 hp).2 q
        obtain ⟨x', hx', -, -, score⟩ := M.late p (scored_backed K.legal sc).2.1
        rw [rest _ (L.S.injective.ne q), score sc, hx']; rfl
    have sum' := sum (@update _ _ (fun _ _ => propDecidable _) z.score (L.S j) v.1) (by simp) fun i q => by simp [q]
    exact ⟨by rw [← sum', K.tapes], rfl, link _ (M.score K.legal ok hj ac hx _ _ _ _ fun _ => ⟨_, rfl, by rw [← sum']⟩)⟩
  · rw [if_neg all, if_neg (mt last.1 all)]
    simp only [lawWith_map, lawWith_sample, lawWith_pure, PMF.pure_bind, PMF.map_comp, Option.elim_none]
    exact coupled_maps _ fun o => ⟨rfl, rfl, link _ (M.score K.legal ok hj ac hx _ _ _ _ fun h => (all h).elim)⟩
end Pingo.Game.Attempts

import RimeCapped.Proof.Any.Rejection.SummedLaw
/-! # The nonces of a team are summed -/
noncomputable section
namespace RimeCapped.Any.Teams
open Classical Finset Function Common Row
open scoped ENNReal
variable {G : Sharing} {κ : Choice} {ℓ : ℕ} {A : Mat} {g : Seed → Out} {key : Key G} {t : Shared G}

namespace Sum
/-- Both hosts hold the same index and refinement for each attempt that is not yet shown. -/
def Same (t : Shared G) (a a' : Name G → Held G.ρ) : Prop :=
  ∀ n u, t.log.attempts n = some u → u.stage ∈ [.drawn, .dropped, .kept] → a n = a' n
/-- p is the law of the sum for the aimed team m. -/
def Waits (A : Mat) (key : Key G) (t : Shared G) (m : Name G) (p : PMF Pair) : Prop :=
  ∃ T I y, t.log.teams m = some T ∧ T.aim = some (I, y) ∧ p = summedLaw A key t T I
structure Link (A : Mat) (key : Key G) (t : Shared G) (a a' : Name G → Held G.ρ) (b : Name G → Option (PMF Pair)) : Prop where
  wf : Wf A key t
  same : Same t a a'
  waits : ∀ m p, b m = some p → Waits A key t m p
/-- The number of names that are not taken. -/
def left (t : Shared G) : ℕ := #{n ∈ names G | n ∉ t.taken}
variable {a a' a₁ a₂ : Name G → Held G.ρ} {b : Name G → Option (PMF Pair)}
theorem Same.put (h : Same t a a') {t' : Shared G} {n u'} (e : t'.log.attempts = update t.log.attempts n (some u'))
    (h1 : ∀ m, m ≠ n → a₁ m = a m) (h2 : ∀ m, m ≠ n → a₂ m = a' m) (h3 : u'.stage ∈ [.drawn, .dropped, .kept] → a₁ n = a₂ n) : Same t' a₁ a₂ := by
  intro m u hu s
  rw [e] at hu
  by_cases c : m = n
  · subst c; rw [update_self] at hu; exact h3 (Option.some.inj hu ▸ s)
  · rw [update_of_ne c] at hu; rw [h1 m c, h2 m c]; exact h m u hu s
theorem waits_update {W : Name G → PMF Pair → Prop} (h : ∀ m p, b m = some p → W m p) {n v} (hv : ∀ p, v = some p → W n p) :
    ∀ m p, update b n v m = some p → W m p := fun m p e => by
  by_cases c : m = n
  · subst c; rw [update_self] at e; exact hv p e
  · rw [update_of_ne c] at e; exact h m p e
theorem revealed_eq (n u aim I k r o) : (t.revealed A g n u aim I k r o).log.attempts = (t.shown n u k r).log.attempts ∧
    (t.revealed A g n u aim I k r o).taken = t.taken := by
  unfold Shared.revealed
  rcases t.log.aims n u aim with _ | z
  · exact ⟨rfl, rfl⟩
  · simp only [Option.elim_some]; split_ifs <;> exact ⟨rfl, rfl⟩
theorem revealed_idle {n u aim I k r} (h : ((t.log.aims n u aim).filter fun z => input A z.2.2.1 z.2.2.2 I k r ∉ t.met) = none) (o o') :
    t.revealed A g n u aim I k r o = t.revealed A g n u aim I k r o' := by
  have old := Option.filter_eq_none_iff.1 h
  unfold Shared.revealed
  generalize t.log.aims n u aim = z at old
  rcases z with _ | z
  · simp only [Option.elim_none]
  · simp only [Option.elim_some]
    split_ifs with c
    · rfl
    · exact absurd (decide_eq_true c) (old z rfl)
theorem left_released (W : Wf A key t) {n u T I} (h : (Plan.release n u T I).Valid A key t) :
    left (t.released κ key n u T I) + #T.S.honest = left t := by
  have sub : (members T).toFinset ⊆ {n ∈ names G | n ∉ t.taken} := fun m hm => by
    obtain ⟨p, q⟩ := mem_members.1 (List.mem_toFinset.1 hm)
    obtain ⟨u', x, -, -, -, -, z⟩ := W.release_view h _ p
    rw [q] at x z
    exact mem_filter.2 ⟨(W.named _ _ x).1, z⟩
  rw [← length_members, ← List.toFinset_card_of_nodup (members_nodup T), left, left, ← card_sdiff_add_card_eq_card sub]
  congr 2
  ext m
  simp only [Shared.released, mem_filter, List.mem_append, mem_sdiff, List.mem_toFinset]
  tauto

theorem both {β : Type} {p : PMF β} {c x x' : ℝ≥0∞} {f f' : β → ℝ≥0∞} (e : x = mean p f) (e' : x' = mean p f')
    (h : ∀ v ∈ p.support, f v ≤ c * f' v) : x ≤ c * x' := by rw [e, e', ← mean_mul]; exact mean_mono _ h
theorem one {β γ : Type} {c x : ℝ≥0∞} (v : β) {f : β → γ} {φ : γ → ℝ≥0∞} (h : x ≤ c * φ (f v)) : x ≤ c * mean ((PMF.pure v).map f) φ := by
  rwa [mean_map, mean_pure]
theorem step_le (K : Keeps) (P : Peel) (F : Fit G κ ℓ) (good : Good G.ρ κ A) {c : Core.Call G} (p : Plan G c) (V : p.Valid A key t)
    (L : Link A key t a a' b) (φ : c.Reply × Shared G × (Name G → Held G.ρ) → ℝ≥0∞)
    (φ' : c.Reply × Known G × (Name G → Option (PMF Pair)) → ℝ≥0∞)
    (H : ∀ r t' a₁ a₂ b', Link A key t' a₁ a₂ b' → φ (r, t', a₁) ≤ .ofReal κ.e1 ^ left t' * φ' (r, (t', a₂), b')) :
    mean ((idealReads A).engine.act κ A g key t a p) φ ≤ .ofReal κ.e1 ^ left t * mean ((late G).act κ A g key t a' b p) φ' := by
  have next {t' a₁ a₂ b'} (l : p.Leads A key κ g t t') (s : Same t' a₁ a₂) (w : ∀ m q, b' m = some q → Waits A key t m q) :
      Link A key t' a₁ a₂ b' := ⟨K G κ A g key t t' c p L.wf V l, s, fun m q e => by
    obtain ⟨T, I, y, x, z, rfl⟩ := w m q e
    obtain ⟨x', z'⟩ := aimed_stays L.wf V l x z
    exact ⟨T, I, y, x', z, z'.symm⟩⟩
  have ne {n : Name G} {v} : ∀ m, m ≠ n → update a n v m = a m := fun _ h => update_of_ne h ..
  have ne' {n : Name G} {v} : ∀ m, m ≠ n → update a' n v m = a' m := fun _ h => update_of_ne h ..
  cases p with
  | calm => exact (mean_pure ..).le.trans ((H _ _ _ _ _ (next rfl L.same L.waits)).trans_eq (congrArg _ (mean_pure ..).symm))
  | hash y =>
    exact both (mean_map ..) (mean_map ..) fun r _ => H _ _ _ _ _ (next ⟨_, rfl⟩ L.same L.waits)
  | draw i s join =>
    have e : join.elim (PMF.pure (late G).nil) ((late G).join ·.S) = .pure none := by cases join <;> rfl
    simp only [Engine.act, Toss.act, e]
    refine both ((mean_bind ..).trans (mean_map ..)) (mean_bind ..) fun k _ => both (mean_map ..) (mean_bind ..) fun keys _ =>
      one none (H _ _ _ _ _ (next ⟨_, keys, rfl⟩ (fun m u hu st => ?_) (waits_update L.waits fun _ h => (Option.some_ne_none _ h.symm).elim)))
    by_cases x : m = t.next i
    · subst x; exact (update_self ..).trans (update_self _ _ a').symm
    · refine (ne m x).trans (Eq.trans ?_ (ne' m x).symm)
      rw [Shared.drawn, drawn_attempts, update_of_ne x] at hu
      obtain ⟨u', hu', rfl⟩ := Option.map_eq_some_iff.1 hu
      exact L.same m u' hu' (by split_ifs at st <;> exact st)
  | drop n how u =>
    exact (mean_pure ..).le.trans ((H _ _ _ _ _ (next rfl (L.same.put rfl (fun _ _ => rfl) (fun _ _ => rfl) fun _ =>
      L.same n u V.1 (by simp [V.2])) L.waits)).trans_eq (congrArg _ (mean_pure ..).symm))
  | refine n how u e I =>
    simp only [Engine.act, Toss.act, ← L.same n u V.1 (by simp [V.2.1])]
    exact both ((mean_map ..).trans (mean_map ..)) (mean_map ..) fun r _ =>
      H _ _ _ _ _ (next ⟨_, rfl⟩ (L.same.put rfl ne ne' fun _ => (update_self ..).trans (update_self _ _ a').symm) L.waits)
  | unkept n aim u =>
    simp only [Engine.act, Toss.act, ← L.same n u V.1 V.2.1]
    exact ((mean_map ..).trans (mean_pure ..)).le.trans ((H _ _ _ _ _ (next rfl (L.same.put rfl ne (fun _ _ => rfl) (by simp)) L.waits)).trans_eq
      (congrArg _ (mean_pure ..).symm))
  | reveal n aim u v =>
    have s (o w) : Same (t.revealed A g n u aim v.I (a n).1 (a n).2 o) (update a n w) a' :=
      L.same.put (revealed_eq ..).1 ne (fun _ _ => rfl) (by simp)
    have l (o) : left (t.revealed A g n u aim v.I (a n).1 (a n).2 o) = left t := by rw [left, (revealed_eq ..).2]; rfl
    simp only [Engine.act, Toss.act, ← L.same n u V.1 V.2.1]
    refine ((mean_bind ..).trans ((mean_pure ((a n).1, (a n).2, (0 : Held G.ρ)) _).trans (mean_map ..))).le.trans ?_
    generalize hz : Option.filter _ _ = z
    rcases z with _ | z
    · refine mean_le _ fun o _ => (H _ _ _ _ _ (next ⟨_, _, _, rfl⟩ (s _ _) L.waits)).trans_eq ?_
      rw [l, revealed_idle hz o 0]
      exact congrArg _ (mean_pure ..).symm
    · refine both rfl ((mean_map ..).trans (mean_map ..)) fun o _ => ?_
      rw [← l o]
      exact H _ _ _ _ _ (next ⟨_, _, _, rfl⟩ (s _ _) (waits_update L.waits (L.waits _)))
  | refuse n u far =>
    exact (mean_pure ..).le.trans ((H _ _ _ _ _ (next rfl (L.same.put rfl ne (fun _ _ => rfl) (by simp)) L.waits)).trans_eq
      (congrArg _ (mean_pure ..).symm))
  | flag n u T I y v =>
    refine both ((mean_map ..).trans (mean_map ..)) ((mean_map ..).trans (mean_map ..)) fun f _ => ?_
    cases f
    · exact H _ _ _ _ _ (next ⟨_, rfl⟩ (L.same.put rfl ne (fun _ _ => rfl) fun h : Core.Stage.done ∈ _ => by simp at h)
        (waits_update L.waits (L.waits _)))
    · exact H _ _ _ _ _ (next ⟨_, rfl⟩ (L.same.put rfl ne (fun _ _ => rfl) fun h : Core.Stage.flagged ∈ _ => by simp at h)
        (waits_update L.waits (L.waits _)))
  | answer n u T I =>
    have s : Same (t.answered n u T I) a a' := L.same.put rfl (fun _ _ => rfl) (fun _ _ => rfl) (by simp)
    simp only [Engine.act, Toss.act]
    refine (mean_pure ..).le.trans ?_
    split_ifs with x
    · refine one (some (summedLaw A key t T I)) (H _ _ _ _ _ (next rfl s (waits_update L.waits fun q e => ?_)))
      obtain ⟨⟨y, -, -, ⟨m, x', z⟩, w, -⟩, -⟩ := V
      exact ⟨T, I, y, Option.some.inj (x'.symm.trans x) ▸ z, w, (Option.some.inj e).symm⟩
    · exact (H _ _ _ _ _ (next rfl s L.waits)).trans_eq (congrArg _ (mean_pure ..).symm)
  | release n u T I =>
    have e : (b (u.team.getD n)).getD (summedLaw A key t T I) = summedLaw A key t T I := by
      obtain ⟨⟨y, -, -, ⟨m, x, z⟩, w, -⟩, -⟩ := V
      rcases hb : b (u.team.getD n) with _ | q
      · rfl
      · obtain ⟨T', I', y', z', w', rfl⟩ := L.waits _ q hb
        rw [x, Option.getD_some, z] at z'
        obtain rfl := Option.some.inj z'
        obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (w.symm.trans w'))
        rfl
    refine (mean_map ..).le.trans (le_of_le_of_eq ?_ (congrArg _ ((mean_map ..).trans (mean_map ..)).symm))
    rw [e, ← left_released (κ := κ) L.wf V, pow_add, mul_assoc]
    refine le_trans (mean_mono _ fun r hr => H _ _ _ _ _ (next rfl (fun m u' hu st => ?_) (waits_update L.waits fun _ h => (Option.some_ne_none _ h.symm).elim)))
      ((mean_mul ..).le.trans (mul_le_mul_right (release_le P F good L.wf V a fun z =>
        φ' (some (some (response key T z)), (t.released κ key n u T I, a'), update b (u.team.getD n) none)) _))
    have hu : update t.log.attempts n (some { u with stage := .answered }) m = some u' := hu
    by_cases x : m = n
    · subst x; rw [update_self] at hu; simp [← Option.some.inj hu] at st
    rw [update_of_ne x] at hu
    refine (takeAll_other _ _ _ _ r hr m fun hm => ?_).trans (L.same m u' hu st)
    obtain ⟨p, q⟩ := mem_members.1 hm
    obtain ⟨u'', z, w, -⟩ := L.wf.release_view V _ p
    rw [q, hu] at z
    obtain rfl := Option.some.inj z
    generalize u'.stage = s at st w
    cases s <;> simp at st w
theorem run_le (K : Keeps) (P : Peel) (F : Fit G κ ℓ) (good : Good G.ρ κ A) (φ : Forgery → Shared G → ℝ≥0∞) (B : Core.Player G) :
    ∀ t a a' b, Link A key t a a' b → mean (lawWith ((idealReads A).engine.host κ A g key) B (t, a)) (fun r => φ r.1 r.2.1) ≤
      .ofReal κ.e1 ^ left t * mean (lawWith ((late G).host κ A g key) B ((t, a'), b)) fun r => φ r.1 r.2.1.1 := by
  induction B with
  | ret o =>
    intro t a a' b _
    refine (mean_pure ..).le.trans (le_of_le_of_eq ?_ (congrArg _ (mean_pure ..).symm))
    exact le_mul_of_one_le_left' (one_le_pow₀ (ENNReal.one_le_ofReal.2 F.row.1.one_le_e1))
  | draw l k ih =>
    intro t a a' b L
    refine (mean_bind ..).le.trans (le_of_le_of_eq ?_ (congrArg _ (mean_bind ..).symm))
    rw [← mean_mul]
    exact mean_mono _ fun v _ => ih v t a a' b L
  | ask c k ih =>
    intro t a a' b L
    refine (mean_bind ..).le.trans (le_of_le_of_eq ?_ (congrArg _ (mean_bind ..).symm))
    exact step_le K P F good _ (valid ..) L _ _ fun r t' a₁ a₂ b' L' => ih r t' a₁ a₂ b' L'
end Sum

theorem summed_of (K : Keeps) (P : Peel) : Summed := by
  intro G κ ℓ F a good g key w B
  refine (Sum.run_le K P F good (final 0 w a) B _ _ 0 (fun _ => none)
    ⟨.start, fun _ _ h => by simp [Shared.start, Core.Record.empty] at h, fun _ _ h => nomatch h⟩).trans (mul_le_mul_left ?_ _)
  have e := F.row.1.one_le_e1
  have n : Sum.left (Shared.start g : Shared G) = holders G * G.ρ.Qa := by simp [Sum.left, Shared.start, card_names F]
  rw [n, ← ENNReal.ofReal_pow (by linarith), sumFactor, ← Nat.cast_mul, Real.exp_nat_mul]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (κ.e1 - 1)]) _)
end RimeCapped.Any.Teams

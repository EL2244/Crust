import RimeCapped.Proof.Any.End.Flip
/-! # Any T of N: the flip, from the draw that makes the team -/
noncomputable section
namespace RimeCapped.Any.End
open Classical Finset Function Common Row
open RimeCapped.End (Table hro hro_none)
open scoped ENNReal
variable {G : Sharing} {x φ : Centre} {g : Bytes → Out} {a : Rho × Mat} {shown : Key G} {img : Vec 6 Fq → Vec 6 Fq} {m : Name G} {i : Party G}

theorem flip_coin {n : ℕ} {M : ℝ} (hM : 1 < M) (i : Fin n) {F F' : (Fin n → Bool) → ℝ≥0∞} (h0 : ∀ c, c i = false → F c = 0)
    (h1 : ∀ c, F c ≤ F' (update c i false)) :
    mean (each n fun _ => coin (1 / M)) F ≤ .ofReal (1 / (M - 1)) * mean (each n fun _ => coin (1 / M)) F' := by
  have r0 : 0 ≤ 1 / M := by positivity
  have r1 : 1 / M ≤ 1 := by rw [div_le_one (by linarith)]; exact hM.le
  have m := sub_pos.2 hM
  rw [mean_each_update _ i F, mean_each_update _ i F', mean_coin r0 r1, mean_coin r0 r1, mul_add,
    mean_congr (g := fun v => F (update v i false)) (g' := fun _ => 0) _ fun v _ => h0 _ (update_self ..), mean_const, mul_zero, add_zero]
  refine le_add_left ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), show 1 / (M - 1) * (1 - 1 / M) = 1 / M by field_simp]
  exact mul_le_mul_right (mean_mono _ fun v _ => (h1 _).trans_eq (by rw [update_idem])) _

theorem undrawn (hM : 1 < G.ρ.M) (p : Core.Player G) : ∀ (u : Joint (own G x φ)) T, Sound g (u, T) → (u.b.books m.1).att ≤ m.2 →
    val a shown img (Heads m i) p (u, T) ≤ .ofReal (1 / (G.ρ.M - 1)) * val a shown img (Tails m i) p (u, T) := by
  induction p with
  | ret f => intro u T hs h; exact (val_none (fun _ _ y ⟨t, _, e, _⟩ => (hs.name_lt e).not_ge h) f).trans_le bot_le
  | draw l k ih => intro u T hs h; rw [val_draw, val_draw, ← mean_mul]; exact mean_mono _ fun b _ => ih b u T hs h
  | ask c k ih =>
    intro u T hs h
    rw [val_ask, val_ask]
    by_cases hc : (u.b.books m.1).att = m.2 ∧ ∃ ℓ join, c = .draw m.1 ℓ join
    swap
    · rw [← mean_mul]
      refine mean_mono _ fun r hr => ih r.1 r.2.1 r.2.2 (hs.step hr) ?_
      obtain e | ⟨e, e'⟩ := (move_of_mem hs hr).att m.1
      · exact e.trans_le h
      · exact e.trans_le (lt_of_le_of_ne h fun f => hc ⟨f, e'⟩)
    obtain ⟨j, _⟩ := m
    dsimp only at hc
    obtain ⟨rfl, ℓ, join, rfl⟩ := hc
    rw [step_draw a shown img u T hs.loaded]
    rcases u.s.key with _ | key <;> simp only [Option.elim_none, Option.elim_some]
    · rw [mean_pure, mean_pure]; exact ih _ u T hs h
    split_ifs with hr
    · rw [mean_pure, mean_pure]; exact ih _ u T hs h
    simp only [mean_bind]
    rw [← mean_mul]
    refine mean_mono _ fun keys _ => ?_
    have sound (coins) (τ) (hτ : τ ∈ (toss g join coins).support) (k') : Sound g (u.drawn j ℓ join keys k' τ (armOf shown key.1 j join τ), T) :=
      hs.move (A := a.2) (.draw j ℓ join keys k' coins τ key.1 rfl hr hτ)
    have lost {z b} : val a shown img (Heads (j, (u.b.books j).att) i) (k z) (u.lose, T) ≤ b :=
      val_void _ (hs.move (A := a.2) (shown := shown) (c := .books j) .lose) (.inl rfl)
    have zero (coins : Party G → Bool) (f : ¬ ∃ y ∈ join, i ∈ y.S.honest ∧ ∀ l ∈ y.S.honest, coins l) : (mean (toss g join coins) fun τ =>
        mean (place u T j ℓ join keys τ (armOf shown key.1 j join τ)) fun r =>
          val a shown img (Heads (j, (u.b.books j).att) i) (k r.1) r.2) = 0 := by
      refine le_antisymm (mean_le _ fun τ hτ => ?_) bot_le
      unfold place
      split_ifs
      swap; · rw [mean_pure]; exact lost
      rw [mean_map]
      refine mean_le _ fun k' _ => val_void _ (sound coins τ hτ k') (.inr ⟨?_, fun t e => ?_⟩)
      · simp only [Joint.drawn, drawnBox, update_self]; exact Nat.lt_succ_self _
      rcases join with _ | y
      · exact ((hs.name_lt e).ne rfl).elim
      cases (update_self _ _ _).symm.trans e
      by_cases hi : i ∈ y.S.honest
      · rw [toss, if_neg fun ⟨_, e1, e2⟩ => f ⟨_, e1, Option.some.inj e1 ▸ hi, e2⟩] at hτ
        exact .inl (by rw [(PMF.mem_support_pure_iff _ _).1 hτ])
      · exact .inr (.inl hi)
    refine flip_coin hM i (fun coins e => zero coins fun ⟨y, _, h1, h2⟩ => by simpa [e] using h2 i h1) fun coins => ?_
    by_cases f : ∃ y ∈ join, i ∈ y.S.honest ∧ ∀ l ∈ y.S.honest, coins l
    swap; · rw [zero coins f]; exact bot_le
    obtain ⟨y, rfl, hi, hc⟩ := f
    have may := not_not.1 (not_or.1 hr).2
    have e1 : toss g (some y) coins = (unif Out).map fun o => ⟨coins, some o, ball g o⟩ := if_pos ⟨y, rfl, hc⟩
    have e0 : toss g (some y) (update coins i false) = .pure ⟨update coins i false, none, 0⟩ :=
      if_neg fun ⟨_, e1, e2⟩ => by cases e1; simpa using e2 i hi
    have a0 : armOf shown key.1 j (some y) ⟨update coins i false, none, 0⟩ = none := by simp [armOf]
    have s0 := sound _ ⟨update coins i false, none, 0⟩ (by rw [e0]; exact (PMF.mem_support_pure_iff _ _).2 rfl)
    have self (k' τ) := arms_drawn_self (shown := shown) (ℓ := ℓ) hs (may.2 y rfl) keys k' τ ⟨update coins i false, none, 0⟩ key.1
    rw [e1, e0, mean_map, mean_pure, a0, place, if_pos ⟨may.1, nofun⟩, mean_map]
    rw [a0] at s0
    refine le_trans (mean_mono _ fun o _ => ?_) ((mean_comm (unif Out) (unif G.ρ.Index) fun o k' => val a shown img
      (Heads (j, (u.b.books j).att) i) (k (some (Row.low k', keys))) (u.drawn j ℓ (some y) keys k' ⟨coins, some o, ball g o⟩
        (armOf shown key.1 j (some y) ⟨coins, some o, ball g o⟩), T)).trans_le (mean_mono _ fun k' _ => ?_))
    · unfold place
      split_ifs
      · rw [mean_map]
      · rw [mean_pure]; exact lost
    · have := before (a := a) (shown := shown) (img := img) (m := (j, (u.b.books j).att))
        (t := ⟨y.S, y.num, Row.low k' + y.base, keys, none, ⟨update coins i false, none, 0⟩⟩) rfl hi hc 0
        (fun o => armOf shown key.1 j (some y) ⟨coins, some o, ball g o⟩) (k (some (Row.low k', keys))) _ T (s0 k') (update_self _ _ _)
        fun o => by rw [self]; exact sound coins _ (by rw [e1]; exact (PMF.mem_support_map_iff _ _ _).2 ⟨o, by simp, rfl⟩) k'
      have e := self k' ⟨update coins i false, none, 0⟩
      rw [a0] at e
      simp only [self, e] at this
      exact this
end RimeCapped.Any.End

import RimeCapped.Levers.Proof.Any.End.Flip
import RimeCapped.Levers.Proof.End.Top
/-! # Any T of N: the flip, from the draw that makes the team -/
noncomputable section
namespace RimeCapped.Levers.Any.End
open Classical Finset Function Common Levers.Row
open RimeCapped.End (Table hro Loaded ball)
open Levers.End (Tidy tries_mix mem_tries)
open scoped ENNReal
variable {G : Sharing} {x φ : Centre} {a : Rho × Mat} {shown : Key G} {img : Vec 6 Fq → Vec 6 Fq} {m : Name G}

/-- The arm of a team meets the ratio of the flip. -/
theorem toss_mixed {κ : Choice} (F : Levers.Fit G.ρ κ) (y : Join G) (hy : y.S.honest.Nonempty) (T : Table) : Mixed G.ρ (ball T) (toss (some y) T)
    (.ofReal (1 / if G.ρ.k < G.ρ.g then min (G.ρ.M - 1) (G.ρ.k * (G.ρ.M - 1) - 1) else G.ρ.M - 1)) (weight y.S) := by
  have gap := F.flip_pos
  obtain ⟨hk, -, hM, hk', -⟩ := F.pick
  have M1 := F.orders.1
  have g0 : (0 : ℝ) < G.ρ.g := Nat.cast_pos.2 G.ρ.g.pos
  have k0 : (0 : ℝ) < G.ρ.k := Nat.cast_pos.2 G.ρ.k.pos
  have MH : G.ρ.M ≤ G.ρ.M ^ #y.S.honest := le_self_pow₀ M1.le hy.card_pos.ne'
  simp only [toss, weight, Option.elim_some]
  generalize G.ρ.M ^ #y.S.honest = H at MH
  have H0 : 0 < H := by linarith
  have r0 : 0 ≤ (G.ρ.g / G.ρ.k / H : ℝ) := by positivity
  have r1 : (G.ρ.g / G.ρ.k / H : ℝ) ≤ 1 := (div_le_one H0).2 (hM.trans MH)
  obtain ⟨τ, τ', e, f, h⟩ := tries_mix (ρ := G.ρ) (ball T) (2 ^ 19)
  obtain ⟨t, t0, rfl⟩ : ∃ t : ℝ, 0 ≤ t ∧ τ = .ofReal t :=
    ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (e ▸ le_self_add))).symm⟩
  have t1 : t ≤ 1 := ENNReal.ofReal_le_one.1 (e ▸ le_self_add)
  obtain rfl : τ' = .ofReal (1 - t) := by
    rw [ENNReal.ofReal_sub _ t0, ENNReal.ofReal_one, ← e, ENNReal.add_sub_cancel_left ENNReal.ofReal_ne_top]
  set D := if G.ρ.k < G.ρ.g then min (G.ρ.M - 1) (G.ρ.k * (G.ρ.M - 1) - 1) else G.ρ.M - 1 with hD
  set α : ℝ := t / G.ρ.k / H with hα
  have α0 : 0 ≤ α := by positivity
  have αk : α * G.ρ.k * H ≤ 1 := by rw [hα]; field_simp; exact t1
  have eα : G.ρ.g / G.ρ.k / H * t = α * G.ρ.g := by rw [hα]; ring
  have β0 : 0 ≤ 1 - α * G.ρ.g := by rw [← eα]; nlinarith
  have e1 : ENNReal.ofReal (α * G.ρ.g) / (G.ρ.g : ℕ) = .ofReal α := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos g0, mul_div_cancel_right₀ _ g0.ne']
  have fin (N : ℕ) {x : ℝ} (h : x * D ≤ 1 - α * G.ρ.g + α * N) :
      ENNReal.ofReal x ≤ .ofReal (1 / D) * (.ofReal (1 - α * G.ρ.g) + .ofReal α * N) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul α0, ← ENNReal.ofReal_add β0 (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by rw [one_div_mul_eq_div, le_div_iff₀ gap]; exact h)
  refine ⟨.ofReal (α * G.ρ.g), .ofReal (1 - α * G.ρ.g), fun c => f fun z => c ?_, fun φ => ?_, fun N hN => ?_, fun N hN => ?_⟩
  · rw [← eα, ENNReal.ofReal_mul r0, z, mul_zero]
  · simp only [mean_bind, mean_coin r0 r1, if_true, Bool.false_eq_true, if_false, mean_pure, h]
    rw [mul_add, ← mul_assoc, ← mul_assoc, add_assoc, ← add_mul, ← ENNReal.ofReal_mul r0, ← ENNReal.ofReal_mul r0,
      ← ENNReal.ofReal_add (mul_nonneg r0 (by linarith)) (by linarith), eα]
    congr 3; rw [← eα]; ring
  · have D1 : D ≤ G.ρ.M - 1 := by rw [hD]; split_ifs; exacts [min_le_left .., le_rfl]
    have : (G.ρ.g : ℝ) = N + G.ρ.k := by exact_mod_cast hN.symm
    have m := sub_pos.2 M1
    have w0 : 0 ≤ (H - 1) / (G.ρ.M - 1) := div_nonneg (by linarith) m.le
    have w1 : (H - 1) / (G.ρ.M - 1) * D ≤ H - 1 := (mul_le_mul_of_nonneg_left D1 w0).trans_eq (div_mul_cancel₀ _ m.ne')
    rw [e1, ← ENNReal.ofReal_natCast (G.ρ.k : ℕ), ← ENNReal.ofReal_mul α0, ← ENNReal.ofReal_mul (mul_nonneg α0 w0)]
    exact fin N (by rw [this]; nlinarith [mul_le_mul_of_nonneg_left w1 (mul_nonneg α0 k0.le)])
  · have lt : G.ρ.k < G.ρ.g := by show (G.ρ.k : ℕ) < G.ρ.g; omega
    have D1 : D ≤ G.ρ.k * (G.ρ.M - 1) - 1 := by rw [hD, if_pos lt]; exact min_le_right ..
    have : (G.ρ.g : ℝ) = N + 1 + G.ρ.k := by exact_mod_cast hN.symm
    rw [e1]
    exact fin N (by rw [this]; nlinarith [mul_le_mul_of_nonneg_left D1 α0, mul_le_mul_of_nonneg_left MH (mul_nonneg α0 k0.le)])
theorem toss_fits {join : Option (Join G)} {T : Table} {o} (h : o ∈ (toss join T).support) : ∀ y ∈ o, G.ρ.Fits y.2 := by
  rcases join with _ | j
  · rw [(PMF.mem_support_pure_iff ..).1 h]; nofun
  obtain ⟨β, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h
  split_ifs at h
  · exact mem_tries _ o h
  · rw [(PMF.mem_support_pure_iff ..).1 h]; nofun

theorem undrawn (hp : Tidy G.ρ) (hk : G.ρ.k ≤ G.ρ.g) (hM : 1 < G.ρ.M) {l}
    (hν : ∀ y : Join G, y.S.honest.Nonempty → ∀ T, Mixed G.ρ (ball T) (toss (some y) T) l (weight y.S)) (p : Core.Player G) :
    ∀ (u : Joint (own G x φ)) T, Sound (u, T) → (u.b.books m.1).att ≤ m.2 → (∀ y, u.owner y ≠ some m) →
    val a shown img (Heads m) p (u, T) ≤ l * val a shown img (Tails m) p (u, T) := by
  induction p with
  | ret f => exact fun u T _ _ ho => (val_none (fun _ _ y e => ho y e.2.2) f).trans_le bot_le
  | draw q k ih => intro u T hs h ho; rw [val_draw, val_draw, ← mean_mul]; exact mean_mono _ fun b _ => ih b u T hs h ho
  | ask c k ih =>
    intro u T hs h ho
    rw [val_ask, val_ask]
    by_cases hc : (u.b.books m.1).att = m.2 ∧ ∃ ℓ join, c = .draw m.1 ℓ join
    swap
    · rw [← mean_mul]
      refine mean_mono _ fun r hr => ih r.1 r.2.1 r.2.2 (hs.step hp hr) ?_ ((move_of_mem hp hs hr).owner (fun n aim z _ e em => ?_) ho)
      · obtain e | ⟨e, e'⟩ := (move_of_mem hp hs hr).att m.1
        · exact e.trans_le h
        · exact e.trans_le (lt_of_le_of_ne h fun f => hc ⟨f, e'⟩)
      · exact (hs.name_lt (em ▸ (aiming_some (aimedAt_some e).1).2.2.2.1)).not_ge h
    obtain ⟨j, _⟩ := m
    dsimp only at hc
    obtain ⟨rfl, ℓ, join, rfl⟩ := hc
    rw [step_draw a shown img u T hs.loaded]
    rcases u.s.key with _ | key <;> simp only [Option.elim_none, Option.elim_some]
    · rw [mean_pure, mean_pure]; exact ih _ u T hs h ho
    split_ifs with hr
    · rw [mean_pure, mean_pure]; exact ih _ u T hs h ho
    simp only [mean_bind]
    rw [← mean_mul]
    refine mean_mono _ fun keys _ => ?_
    have may := not_not.1 (not_or.1 hr).2
    have sound (o k') : Sound (u.drawn j ℓ join keys k' (fresh o) (armOf shown key.1 j join o), T) := hs.move (.draw j ℓ join keys k' o key.1 rfl hr)
    have zero (o) (f : o = none ∨ ¬ Fits u.b j ℓ (armOf shown key.1 j join o)) : (mean (place u T j ℓ join keys (fresh o) (armOf shown key.1 j join o)) fun r =>
        val a shown img (Heads (j, (u.b.books j).att)) (k r.1) r.2) = 0 := by
      unfold place
      split_ifs with d
      swap; · rw [mean_pure]; exact val_void hp _ (hs.move (shown := shown) (c := .books j) .lose) (.inl rfl)
      rw [mean_map]
      refine le_antisymm (mean_le _ fun k' _ => (val_void hp _ (sound o k') (.inr ⟨?_, fun t e => .inl ?_, fun y e => (ho y e).elim⟩)).le) bot_le
      · simp only [Joint.drawn, drawnBox, update_self]; exact Nat.lt_succ_self _
      rcases join with _ | y
      · exact ((hs.name_lt e).ne rfl).elim
      · cases (update_self _ _ _).symm.trans e; exact f.resolve_right (· d)
    rcases join with _ | y
    · exact (mean_le _ fun o e => (zero o (.inl ((PMF.mem_support_pure_iff ..).1 e))).le).trans bot_le
    by_cases f : ∃ c, Fits u.b j ℓ (some (Sim.arm shown key.1 j y c))
    swap
    · exact (mean_le _ fun o _ => (zero o (o.casesOn (.inl rfl) fun o => .inr fun d => f ⟨_, d⟩)).le).trans bot_le
    obtain ⟨c, f⟩ := f
    have fits (o) (e : o ∈ (toss (some y) T).support) : Fits u.b j ℓ (armOf shown key.1 j (some y) o) := by
      refine ⟨may.1, o.casesOn (fun _ => nofun) (fun o e => ?_) e⟩
      rintro _ ⟨⟩
      exact ⟨hp.peak _ (toss_fits e _ rfl), (f.2 _ rfl).2⟩
    have e (E) : (mean (toss (some y) T) fun o => mean (place u T j ℓ (some y) keys (fresh o) (armOf shown key.1 j (some y) o)) fun r => val a shown img E (k r.1) r.2) =
        mean (unif G.ρ.Index) fun k' => mean (toss (some y) T) fun o => val a shown img E (k (some (Row.low k', keys)))
          (u.drawn j ℓ (some y) keys k' (fresh o) (armOf shown key.1 j (some y) o), T) := by
      rw [mean_comm]; exact mean_congr _ fun o e => by rw [place, if_pos (fits o e), mean_map]
    rw [e, e, ← mean_mul]
    refine mean_mono _ fun k' _ => ?_
    have self (o) := arms_drawn_self (shown := shown) (ℓ := ℓ) hs (may.2 y rfl) keys k' (fresh o) (fresh none) key.1 o
    have := before (a := a) (shown := shown) (img := img) (m := (j, (u.b.books j).att)) hp hk hM (arm := armOf shown key.1 j (some y)) rfl
      (t := ⟨y.S, y.num, Row.low k' + y.base, y.offsets, keys, none, fresh none⟩) (hν y ⟨_, (may.2 y rfl).1⟩ T) rfl (k (some (Row.low k', keys))) _ T
      (sound none k') rfl (update_self ..) (fun o => (self o).symm ▸ sound o k') ho
    simpa only [show armOf shown key.1 j (some y) none = none from rfl, self] using this
end RimeCapped.Levers.Any.End

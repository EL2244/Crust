import MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem.Proof.Needs
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.Top
/-! # From the steps of the proof to the bound -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority Moulin.Proof
open scoped ENNReal
set_option exponentiation.threshold 6000
set_option maxRecDepth 8000
variable {G : Setup} {W : Wire G} {K : MoulinHelped.Kem}

/-! ## Means -/
section
variable {β : Type} [Fintype β] [Nonempty β]
theorem meanR_eq {f : β → ℝ} (h : ∀ b, 0 ≤ f b) : meanR (unif β) f = (∑ b, f b) / Fintype.card β := by
  rw [meanR, avg, tsum_fintype, ENNReal.toReal_sum fun b _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top, Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (h b), unif, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, div_eq_inv_mul]
/-- The root form passes to means. -/
theorem near_mean {P Q e : β → ℝ} {x E : ℝ} (p : ∀ b, 0 ≤ P b) (q : ∀ b, 0 ≤ Q b) (e0 : ∀ b, 0 ≤ e b) (x0 : 0 ≤ x) (E0 : 0 ≤ E)
    (h : ∀ b, Near (P b) (Q b) x (E + e b)) : Near (meanR (unif β) P) (meanR (unif β) Q) x (E + meanR (unif β) e) := by
  rw [meanR_eq p, meanR_eq q, meanR_eq e0]
  have N : (0 : ℝ) < Fintype.card β := by exact_mod_cast Fintype.card_pos
  let R b := Q b + (E + e b)
  have r b : 0 ≤ R b := add_nonneg (q b) (add_nonneg E0 (e0 b))
  have s : (∑ b, Q b) / Fintype.card β + (E + (∑ b, e b) / Fintype.card β) = (∑ b, R b) / Fintype.card β := by
    simp only [R, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp
  have T : 0 ≤ (∑ b, R b) / Fintype.card β := div_nonneg (Finset.sum_nonneg fun b _ => r b) N.le
  have cs : (∑ b, √(R b)) / Fintype.card β ≤ √((∑ b, R b) / Fintype.card β) := by
    refine Real.le_sqrt_of_sq_le ?_
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun b => √(R b))
    simp only [Real.sq_sqrt (r _), Finset.card_univ] at this
    rw [div_pow, div_le_div_iff₀ (by positivity) N]; nlinarith
  have one b : P b ≤ R b + 2 * x * √(R b) + x ^ 2 := by
    have := (Real.sqrt_le_iff.1 (h b)).2; have := Real.sq_sqrt (r b); nlinarith
  rw [Near, s]
  refine Real.sqrt_le_iff.2 ⟨add_nonneg (Real.sqrt_nonneg _) x0, ?_⟩
  have u : (∑ b, P b) / Fintype.card β ≤ (∑ b, R b) / Fintype.card β + 2 * x * ((∑ b, √(R b)) / Fintype.card β) + x ^ 2 := by
    refine (div_le_div_of_nonneg_right (Finset.sum_le_sum fun b _ => one b) N.le).trans_eq ?_
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]; field_simp
  have := Real.sq_sqrt T
  nlinarith
theorem meanR_mul {f : β → ℝ} (h : ∀ b, 0 ≤ f b) {c : ℝ} (c0 : 0 ≤ c) : meanR (unif β) (fun b => c * f b) = c * meanR (unif β) f := by
  rw [meanR_eq h, meanR_eq fun b => mul_nonneg c0 (h b), ← Finset.mul_sum, mul_div_assoc]
end

structure Steps : Prop where
  (opens : Opens) (thinned : Thinned) (draws : ∀ D, @DrawsHidden D) (toRing : ToRing) (solved : Solved) (named : KeysNamed) (fromRing : FromRing)
  (keys : ∀ D, @KeysHidden D) (echoes : ∀ D, @Echoes D) (toLogged : ∀ D, @ToLogged D) (toGuarded : ∀ D, @ToGuarded D) (toFlowing : ∀ D, @ToFlowing D)
  (toShut : ∀ D, @ToShut D) (toVeiled : ∀ D, @ToVeiled D) (toNames : ∀ D, @ToNames D) (toGame : ToGame) (reduced : Reduced) (passing : Passing) (books : BooksPass) (masses : Masses)
/-- The step that reads the output. -/
def Booked {α : Type} (fin : α → Seats W → Box.X Bool) (pick : Pick G α) (ver : Win → State G → Box.X Bool) (M : ℕ) : Prop :=
  ∀ (_ : Data) A, Common.Sends Threshold.Move.isOracle A M → (veiled G).chance ((worldBy W fin).run A) ≤ (lazilyBy G ver false).chance ((booksBy W pick).run A)

/-- From named keys to the game, at one law. -/
theorem near_back (h : Steps) (D : Data) {α fin ver M A} {pick : Pick G α} {v : Gains} {m c : ℕ} {ε : ℝ} (hG : G.Ok) (few : M ≤ 2 ^ 64) (mono : Mono v)
    (c0 : 0 ≤ v.collide 1 (own G M) (1 / 2 ^ 496)) (hv : v.Bounds Threshold.Move.isOracle A) (hM : Common.Sends Threshold.Move.isOracle A M) (bk : Booked (W := W) fin pick ver M)
    (se : Law.Calls (· matches .wish _ (.send ..)) ((worldBy W fin).run A ()) m) (nb : Law.Calls Svc.bad ((worldBy W fin).run A ()) 0) (ε0 : 0 ≤ ε)
    (ms : ∀ j ∉ G.corrupt, ∀ c, Data.sent (j : Party G) c ≤ .ofReal ε) (hc : c ≤ own G M)
    (g' : (v.under id c).Bounds Prim.marked' ((learner G).run ((thin G).run ((worldBy W fin).run A))))
    (ev : Law.Calls Prim.evals ((learner G).run ((thin G).run ((worldBy W fin).run A)) ()) (secrets G M)) :
    Near ((primed G 6).chance ((learner G).run ((thin G).run ((worldBy W fin).run A)))) ((gameLate ver).chance ((unlayerBy W pick).run A))
      (6 * v.hideX 1 (own G M) (secrets G M / 2 ^ 512) + v.freshX 1 (own G M) M (1 / 2 ^ 384) + v.hideX 1 (own G M) (1 / 2 ^ 384))
      (6 * v.hideE 1 (own G M) (secrets G M / 2 ^ 512) + v.freshE 1 (own G M) M (1 / 2 ^ 384) + v.hideE 1 (own G M) (1 / 2 ^ 384) + 6 * (secrets G M ^ 2 / 2 ^ 513) + v.collide 1 (own G M) (1 / 2 ^ 496) +
        M * G.n / 2 ^ 256 + M / 2 ^ 183 + m * (M * G.n) * ε) := by
  have g := world_gains (fin := fin) hG hv hM; have t := world_tame (fin := fin) hG hM; have nm := world_named (fin := fin) hG A
  have μ0 : (0 : ℝ) ≤ secrets G M / 2 ^ 512 := div_nonneg (Nat.cast_nonneg _) (pow_nonneg zero_le_two _)
  obtain ⟨-, -, a₃, a₄⟩ := mono.hide _ _ _ _ (le_refl (own G M)) μ0 le_rfl
  obtain ⟨k₁, k₂, k₃, k₄⟩ := mono.hide _ _ _ _ hc μ0 le_rfl
  obtain ⟨-, -, b₃, b₄⟩ := mono.hide _ _ (1 / 2 ^ 384) _ (le_refl (own G M)) (by positivity) le_rfl
  obtain ⟨-, -, c₃, c₄⟩ := mono.fresh _ _ M (1 / 2 ^ 384) (le_refl (own G M)) (by positivity)
  obtain ⟨bg, bl⟩ := h.books D G W α pick A M v hG hv hM
  have s₆ := h.toNames D G ver _ _ M (mono.under _) bg bl
  have s₀ := h.keys D G _ _ _ g' ev
  simp only [Gains.under, id, one_mul, zero_add] at s₆ s₀
  have p₁ : (0 : ℝ) ≤ secrets G M ^ 2 / 2 ^ 513 := div_nonneg (sq_nonneg _) (pow_nonneg zero_le_two _)
  have p₂ : (0 : ℝ) ≤ M * G.n / 2 ^ 256 := by positivity
  have p₄ : (0 : ℝ) ≤ m * (M * G.n) * ε := mul_nonneg (by positivity) ε0
  have e₂ : (2 : ℝ) * secrets G M ^ 2 / 2 ^ 513 = 2 * (secrets G M ^ 2 / 2 ^ 513) := mul_div_assoc ..
  have e₃ : (3 : ℝ) * secrets G M ^ 2 / 2 ^ 513 = 3 * (secrets G M ^ 2 / 2 ^ 513) := mul_div_assoc ..
  have z {I Q α : Type} {R : Q → Type} (Γ : Game I R α) (B) : 0 ≤ Γ.chance B := chance_nonneg ..
  have u := h.echoes D G _ _ t.checks nb
  rw [Nat.cast_mul] at u
  have u₀ := u.trans (add_le_add ((h.toLogged D G _ v M m ε mono g t se ε0 ms).trans (add_le_add (add_le_add (h.toGuarded D G W α fin A hG) le_rfl) le_rfl)) le_rfl)
  rw [add_assoc, add_assoc] at u₀
  have u₁ := near_next s₀ (near_le u₀) (by linarith) le_rfl (add_nonneg (z ..) (by linarith))
  have u₂ := near_next u₁ (h.toFlowing D G _ v M mono g t nm) (by linarith) (by linarith) (add_nonneg (z ..) (by linarith))
  have u₃ := near_next u₂ (h.toShut D G _ v M mono g t) (by linarith) (by linarith) (add_nonneg (z ..) (by linarith))
  have p₅ : (0 : ℝ) ≤ M / 2 ^ 183 := by positivity
  have u₃' := near_next u₃ (near_le ((h.toVeiled D G _ M few t).trans (add_le_add (bk D A hM) le_rfl))) (by linarith) le_rfl (add_nonneg (z ..) p₅)
  have u₄ := near_next u₃' s₆ (by linarith) (by linarith) (add_nonneg (z ..) (by linarith))
  refine near_up u₄ ?_ (add_le_add (h.toGame D G W α ver pick A) ?_)
  · linarith
  · linarith
theorem spread_ge (K : MoulinHelped.Kem) : 0 ≤ spread K := ENNReal.toReal_nonneg
theorem fail_nonneg (K : MoulinHelped.Kem) : 0 ≤ K.fail := ENNReal.toReal_nonneg
theorem advantage_ring {α} (named) (win : Goal (layered W) α) (m A) : advantage K W named win m A =
    |(ring K G m true).chance ((solver K named W win).run A) - (ring K G m false).chance ((solver K named W win).run A)| :=
  ManyKeys.advantage_eq ..
theorem frac {x : ℝ} (h : 0 ≤ x) (k : ℕ) : 0 ≤ x / 2 ^ k := div_nonneg h (pow_nonneg zero_le_two k)
/-- From the scheme to named keys. -/
theorem near_front (h : Steps) {α fin A} {win : Goal (layered W) α} {v : Gains} {m s c c₁ c₂ e f : ℕ} (sz : Sized K) (hG : G.Ok) (mono : Mono v) (jd : Judges win fin)
    (o : reach K W win A ≤ (@primed padData G 0).chance ((opener K G).run (thinned (served K fin A)))) (l₁ : c₁ + (3 * e + f) ≤ c) (l₂ : c₂ ≤ c)
    (pl : Plain (thinned (served K fin A)) m e f) (g₁ : (v.under id c₁).Bounds Prim.marked (thinned (served K fin A)))
    (b₁ : (v.under id c₁).Back Prim.marked (thinned (served K fin A))) (g₂ : (v.under id c₂).Bounds Prim.marked ((opener K G).run (thinned (served K fin A))))
    (dr : Law.Calls Prim.draws ((opener K G).run (thinned (served K fin A)) ()) s) :
    Near (reach K W win A) (meanR (unif (Party G → Dig)) fun x =>
        (@primed (keyData K x) G 6).chance ((@learner (keyData K x) G).run fun _ => thinned (served K fin A) (view K x)))
      (3 * v.hideX 1 c (s / 2 ^ 512) + 2 * v.hideX 1 c (1 / 2 ^ 256))
      (3 * v.hideE 1 c (s / 2 ^ 512) + 3 * (s ^ 2 / 2 ^ 513) + 2 * v.hideE 1 c (1 / 2 ^ 256) + advantage K W false win m A + advantage K W true win m A +
        2 * (m * G.n * K.fail) + m * (2 * e) * G.n * spread K) := by
  have p₁ : (0 : ℝ) ≤ s ^ 2 / 2 ^ 513 := frac (sq_nonneg _) _
  have F0 : (0 : ℝ) ≤ m * G.n * K.fail := mul_nonneg (by positivity) (fail_nonneg K)
  have S0 : (0 : ℝ) ≤ m * (2 * e) * G.n * spread K := mul_nonneg (by positivity) (spread_ge K)
  obtain ⟨k₁, k₂, k₃, k₄⟩ := mono.hide _ _ (s / 2 ^ 512) _ l₂ (frac (Nat.cast_nonneg _) _) le_rfl
  obtain ⟨d₁, d₂, d₃, d₄⟩ := mono.hide (3 * e + f + c₁) _ (1 / 2 ^ 256) _ (le_of_eq_of_le (Nat.add_comm ..) l₁) (frac zero_le_one _) le_rfl
  have z {I Q α : Type} {R : Q → Type} (Γ : Game I R α) (B) : 0 ≤ Γ.chance B := chance_nonneg ..
  have w₀ := h.draws padData G _ _ _ g₂ dr 0 (by omega); have w₁ := h.draws padData G _ _ _ g₂ dr 1 (by omega); have w₂ := h.draws padData G _ _ _ g₂ dr 2 (by omega)
  have w₃ := h.toRing G K _ _ _ _ sz pl
  have w₄ := h.named G K _ _ _ _ _ sz (mono.under _) pl g₁ b₁
  have w₅ := h.fromRing G K _ _ _ _ sz pl
  simp only [Gains.under, id, one_mul, zero_add] at w₀ w₁ w₂ w₄
  have A₀ := (le_abs_self _).trans_eq (advantage_ring (K := K) false win m A).symm
  have A₁ := (neg_le_abs _).trans_eq (advantage_ring (K := K) true win m A).symm
  have n₀ := (abs_nonneg _).trans_eq (advantage_ring (K := K) false win m A).symm
  have n₁ := (abs_nonneg _).trans_eq (advantage_ring (K := K) true win m A).symm
  rw [h.solved G K W α win fin A _ _ _ hG jd, h.solved G K W α win fin A _ _ _ hG jd] at A₀ A₁
  have y₀ := z (ring K G m false) ((serving K G false).run (thinned (served K fin A)))
  have y₁ := z (ring K G m false) ((serving K G true).run (thinned (served K fin A)))
  have y₂ : 0 ≤ meanR (unif (Party G → Dig)) fun x =>
    (@primed (keyData K x) G 6).chance ((@learner (keyData K x) G).run fun _ => thinned (served K fin A) (view K x)) := ENNReal.toReal_nonneg
  have x₂ := z (@primed padData G 2) ((opener K G).run (thinned (served K fin A)))
  have x₃ := z (@primed padData G 3) ((opener K G).run (thinned (served K fin A)))
  clear g₁ b₁ g₂ dr pl jd z
  generalize meanR _ _ = r at *
  generalize (ring K G m false).chance ((serving K G false).run _) = r₀ at *
  generalize (ring K G m false).chance ((serving K G true).run _) = r₁ at *
  generalize (ring K G m true).chance ((serving K G false).run _) = r₂ at *
  generalize (ring K G m true).chance ((serving K G true).run _) = r₃ at *
  generalize advantage K W false win m A = a₀ at *
  generalize advantage K W true win m A = a₁ at *
  have u₁ := near_next w₀ w₁ (by linarith) k₃ (add_nonneg x₂ (by linarith))
  have u₂ := near_next u₁ w₂ (by linarith) k₃ (add_nonneg x₃ (by linarith))
  have u₃ := near_next u₂ (near_le (e := m * G.n * K.fail + a₀) (b := r₀) (le_trans w₃ (by linarith))) (by linarith) le_rfl (by linarith)
  have u₄ := near_next u₃ w₄ (by linarith) (by linarith) (by linarith)
  have u₅ := near_next u₄ (near_le (e := m * G.n * K.fail + a₁) (b := r) (by linarith)) (by linarith) le_rfl (by linarith)
  exact (Real.sqrt_le_sqrt o).trans (near_up u₅ (by linarith) (by linarith))
theorem tight {m e n M s ε σ : ℝ} (m0 : 0 ≤ m) (n0 : 0 ≤ n) (ε0 : 0 ≤ ε) (σ0 : 0 ≤ σ) (s0 : 0 ≤ s) (q₁ : e ≤ s) (q₂ : M * n ≤ s) (me : ε ≤ n * σ) :
    m * (2 * e) * n * σ + m * (M * n) * ε ≤ m * n * (3 * s * σ) := by
  have q₃ := mul_le_mul q₂ me ε0 s0
  have q₄ := mul_le_mul_of_nonneg_right q₁ (mul_nonneg n0 σ0)
  nlinarith [mul_le_mul_of_nonneg_left q₃ m0, mul_le_mul_of_nonneg_left q₄ m0]
theorem steps_under (G : Setup) (M : ℕ) : (M * G.n : ℝ) ≤ secrets G M := by
  have : M * G.n ≤ secrets G M := by unfold secrets; nlinarith [Nat.zero_le (G.n ^ 2 * M), Nat.zero_le (G.n ^ 2), Nat.zero_le (G.n * M)]
  exact_mod_cast this
theorem near_by (h : Steps) {α fin ver M S A} {win : Goal (layered W) α} {pick : Pick G α} {v : Gains} (sz : Sized K) (room : Room G M) (few : M ≤ 2 ^ 64) (mono : Mono v)
    (c0 : 0 ≤ v.collide 1 (own G M) (1 / 2 ^ 496)) (hv : v.Bounds Threshold.Move.isOracle A) (hb : v.Back Threshold.Move.isOracle A) (hM : Paced A M S)
    (jd : Judges win fin) (bk : Booked fin pick ver M) :
    Near (reach K W win A) ((gameLate ver).chance ((reduction K W fun a d => lastBy pick a d).run A)) (rootTerm' v G (own G M) M)
      (addedTerm' v G (own G M) M + kemTerm K W win M S A) := by
  have hG := room.1
  have p₁ : (0 : ℝ) ≤ secrets G M ^ 2 / 2 ^ 513 := frac (sq_nonneg _) _
  have p₂ : (0 : ℝ) ≤ M * G.n / 2 ^ 256 := frac (by positivity) _
  have p₃ : (0 : ℝ) ≤ 2 ^ 17 * M ^ 2 / 2 ^ 256 := frac (mul_nonneg (pow_nonneg zero_le_two _) (sq_nonneg _)) _
  have p₄ : (0 : ℝ) ≤ 2 ^ 8 * M ^ 2 * G.n / 2 ^ 512 := frac (mul_nonneg (mul_nonneg (pow_nonneg zero_le_two _) (sq_nonneg _)) (Nat.cast_nonneg _)) _
  have p₅ : (0 : ℝ) ≤ (2 ^ 8 * S : ℕ) * (M * G.n : ℝ) := by positivity
  have p₆ : (0 : ℝ) ≤ M / 2 ^ 183 := frac (Nat.cast_nonneg _) _
  have e₈ : (9 : ℝ) * secrets G M ^ 2 / 2 ^ 513 = 9 * (secrets G M ^ 2 / 2 ^ 513) := mul_div_assoc ..
  have F0 : (0 : ℝ) ≤ (2 ^ 8 * S : ℕ) * G.n * K.fail := mul_nonneg (by positivity) (fail_nonneg K)
  obtain ⟨-, -, a₃, a₄⟩ := mono.hide _ _ (secrets G M / 2 ^ 512) _ (le_refl (own G M)) (frac (Nat.cast_nonneg _) _) le_rfl
  obtain ⟨-, -, d₃, d₄⟩ := mono.hide _ _ (1 / 2 ^ 256) _ (le_refl (own G M)) (frac zero_le_one _) le_rfl
  obtain ⟨-, -, b₃, b₄⟩ := mono.hide _ _ (1 / 2 ^ 384) _ (le_refl (own G M)) (frac zero_le_one _) le_rfl
  obtain ⟨-, -, r₃, r₄⟩ := mono.fresh _ _ M (1 / 2 ^ 384) (le_refl (own G M)) (frac zero_le_one _)
  have n₀ : 0 ≤ advantage K W false win (2 ^ 8 * S) A := abs_nonneg _
  have n₁ : 0 ≤ advantage K W true win (2 ^ 8 * S) A := abs_nonneg _
  obtain ⟨ε, hε, me⟩ := h.masses G K sz
  have M0 : (0 : ℝ) ≤ meanR (unif (Party G → Dig)) ε := ENNReal.toReal_nonneg
  obtain ⟨un, sv, c₁, c₂, c₃, e, f, l₁, l₂, l₃, l₄, pl, g₁, b₁, g₂, dr, g₃⟩ := h.passing G K W α fin A M S v hG hM hv hb
  have S0 : (0 : ℝ) ≤ (2 ^ 8 * S : ℕ) * (2 * e) * G.n * spread K :=
    mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg zero_le_two (Nat.cast_nonneg _))) (Nat.cast_nonneg _)) (spread_ge K)
  have ti := tight (m := (2 ^ 8 * S : ℕ)) (Nat.cast_nonneg _) (Nat.cast_nonneg G.n) M0 (spread_ge K) (Nat.cast_nonneg _) (Nat.cast_le.2 l₄) (steps_under G M) me
  have fr := near_front h sz hG mono jd ((h.opens G K W α win fin A jd).trans (h.thinned G K _ (fun y => (sv y).2.1) (fun y => world_named hG _) fun y => (sv y).1))
    l₁ l₂ pl g₁ b₁ g₂ dr
  have bk' := near_mean (e := fun x => ((2 ^ 8 * S : ℕ) * (M * G.n : ℝ)) * ε x) (fun _ => chance_nonneg ..) (fun _ => chance_nonneg ..) (fun x => mul_nonneg p₅ (hε x).1)
    (by linarith) (by linarith) fun x => near_back h (keyData K x) (A := (undress K W α (view K x)).run A) hG few mono c0 (un _).1 (un _).2 bk (sv _).2.2 (sv _).2.1
      (hε x).1 (hε x).2 l₃ (g₃ _ _).1 (g₃ _ _).2
  rw [meanR_mul (fun x => (hε x).1) p₅] at bk'
  have M1 := mul_nonneg p₅ M0
  clear un sv pl g₁ b₁ g₂ dr g₃ hv hb hM jd bk
  unfold kemTerm; dsimp only
  generalize 2 ^ 8 * S = m at *
  have u := near_next fr bk' (by linarith) (by linarith) (add_nonneg ENNReal.toReal_nonneg (by linarith))
  refine near_up u ?_ (add_le_add (h.reduced G K W α pick ver A) ?_)
  · unfold rootTerm' rootTerm; linarith
  · clear u fr bk'; unfold addedTerm' addedTerm; linarith
end MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem

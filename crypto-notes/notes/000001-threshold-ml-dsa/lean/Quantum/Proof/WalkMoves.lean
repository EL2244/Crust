import Quantum.Proof.WalkDefs
/-! # Moves: isometries, phases and measured steps -/
noncomputable section
open Classical Finset
namespace Common.Walk
open Compressed
variable {C V B B' B'' : Type} [Fintype C] [Fintype V] [Nonempty V] [Fintype B] [Fintype B'] [Fintype B'']
variable {op : C → Prop} {r r' k : ℕ}

omit [Fintype C] [Fintype V] [Nonempty V] in
/-- An isometry keeps the squared size of each linear form on the function's side. -/
theorem iso_form [DecidableEq B] (A : Matrix B' B ℂ) (hA : A.conjTranspose * A = 1) (Ψ : St B C V)
    (ℓ : ((C → V) → ℂ) →ₗ[ℂ] ℂ) : ∑ b', ‖ℓ (app A Ψ b')‖ ^ 2 = ∑ b, ‖ℓ (Ψ b)‖ ^ 2 := by
  have := kraus (ι := Unit) (fun _ => A) (by simpa using hA) Ψ ℓ
  simpa using this
section iso
variable [DecidableEq B] (A : Matrix B' B ℂ) (hA : A.conjTranspose * A = 1) (Ψ : St B C V)
include hA
omit [Nonempty V] in
theorem iso_nrm : nrm (app A Ψ) = nrm Ψ := by
  unfold nrm
  rw [sum_comm, sum_comm (s := (univ : Finset B))]
  exact sum_congr rfl fun h _ => iso_form A hA Ψ (LinearMap.proj h)
omit [Nonempty V] in
theorem iso_rho (θ : C → ℝ) (D : DB C V) : Compressed.rho θ (app A Ψ) D = Compressed.rho θ Ψ D := iso_form A hA Ψ (compL θ D)
omit [Nonempty V] in
theorem iso_rough (j : C) : ∑ b, rough j (app A Ψ b) = ∑ b, rough j (Ψ b) := by
  unfold rough
  rw [sum_comm, sum_comm (s := (univ : Finset B))]
  exact sum_congr rfl fun h _ => iso_form A hA Ψ (roughL j h)
omit [Nonempty V] in
theorem iso_pot (om : DB C V → ℝ) (Rc : DB C V) : pot om Rc (app A Ψ) = pot om Rc Ψ :=
  sum_congr rfl fun D _ => by rw [iso_rho A hA]
omit [Nonempty V] in
theorem iso_thin (Rc : DB C V) (U : ℕ) : Thin Rc U (app A Ψ) ↔ Thin Rc U Ψ := by
  simp only [Thin, iso_rho A hA]
omit [Fintype C] [Fintype V] [Nonempty V] in
theorem iso_agrees (Rc : DB C V) : Agrees Rc (app A Ψ) ↔ Agrees Rc Ψ := by
  have key : ∀ h, (∃ b', app A Ψ b' h ≠ 0) ↔ ∃ b, Ψ b h ≠ 0 := fun h => by
    have e := iso_form A hA Ψ (LinearMap.proj h)
    simp only [LinearMap.proj_apply] at e
    rw [← not_iff_not]
    simp only [not_exists, ne_eq, not_not]
    have z : ∀ {X : Type} [Fintype X] (y : X → ℂ), (∀ x, y x = 0) ↔ ∑ x, ‖y x‖ ^ 2 = 0 := fun y => by
      rw [sum_eq_zero_iff_of_nonneg fun _ _ => by positivity]; simp
    rw [z fun b' => app A Ψ b' h, z fun b => Ψ b h, e]
  constructor
  · intro H b h hb
    obtain ⟨b', hb'⟩ := (key h).2 ⟨b, hb⟩
    exact H b' h hb'
  · intro H b' h hb'
    obtain ⟨b, hb⟩ := (key h).1 ⟨b', hb'⟩
    exact H b h hb
end iso

theorem moves_iso [DecidableEq B] (A : Matrix B' B ℂ) (hA : A.conjTranspose * A = 1) :
    Moves op 0 k (app A : St B C V → St B' C V) where
  norm := iso_nrm A hA
  agrees Rc Ψ := (iso_agrees A hA Ψ Rc).2
  closed j Ψ _ := iso_rough A hA Ψ j
  thin Rc U Ψ h := by simpa using (iso_thin A hA Ψ Rc U).2 h
  gain om Rc _ _ _ _ Ψ _ _ _ _ _ _ := by simp [iso_pot A hA]

theorem flat_le (f : (C → V) → ℂ) (j : C) : flat j f ≤ ∑ h, ‖f h‖ ^ 2 := by
  have hM : (0 : ℝ) < Fintype.card V := card_pos'
  rw [sum_fibre j (fun h => ‖f h‖ ^ 2), flat]
  refine sum_le_sum fun h _ => ?_
  have c1 : ‖∑ u, f (Function.update h j u)‖ ^ 2 ≤ Fintype.card V * ∑ u, ‖f (Function.update h j u)‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans (by
      simpa using sq_sum_le_card_mul_sum_sq (s := (univ : Finset V)) (f := fun u => ‖f (Function.update h j u)‖))
  rw [avg, norm_div, div_pow, Complex.norm_natCast, div_le_div_iff₀ (by positivity) hM]
  nlinarith

theorem moves_phase (ph : B → C → V → ℂ) (h1 : ∀ b c u, ‖ph b c u‖ = 1) (ho : ∀ b c, ¬ op c → ∀ u, ph b c u = 1)
    (hk : ∀ b, (univ.filter fun c => ¬ ∀ u, ph b c u = 1).card ≤ k) : Moves op 1 k (phase ph) := by
  have n1 : ∀ (Ψ : St B C V) b, ∑ h, ‖phase ph Ψ b h‖ ^ 2 = ∑ h, ‖Ψ b h‖ ^ 2 := fun Ψ b => by simp [phase, h1]
  have hn : ∀ Ψ : St B C V, nrm (phase ph Ψ) = nrm Ψ := fun Ψ => sum_congr rfl fun b _ => n1 Ψ b
  let T : DB C V → B → Finset C := fun Rc b => univ.filter fun c => Rc c = none ∧ ¬ ∀ u, ph b c u = 1
  have hT : ∀ Rc b, ∀ j ∈ T Rc b, Rc j = none := fun Rc b j hj => (mem_filter.mp hj).2.1
  have hTk : ∀ Rc b, (T Rc b).card ≤ k := fun Rc b =>
    (card_le_card (monotone_filter_right _ fun c _ hc => hc.2)).trans (hk b)
  have top : ∀ Rc b, turn (angle Rc) (T Rc b) (Real.pi / 2) = angle Rc := fun Rc b => funext fun c => by
    by_cases hc : c ∈ T Rc b
    · simp [turn, hc, angle, hT Rc b c hc]
    · simp [turn, hc]
  have mid : ∀ Rc (Ψ : St B C V) b D, ‖comp (turn (angle Rc) (T Rc b) 0) (phase ph Ψ b) D‖ =
      ‖comp (turn (angle Rc) (T Rc b) 0) (Ψ b) D‖ := fun Rc Ψ b D =>
    comp_phase _ (Ψ b) (ph b) (h1 b) (fun c hc => by
      by_contra hn
      by_cases hR : Rc c = none
      · exact hc (by simp [turn, T, hR, hn])
      · exact hc (by simp [turn, angle, hR])) D
  have l1 : ∀ Rc U (Ψ : St B C V), Thin Rc U Ψ → ∀ t b D, comp (turn (angle Rc) (T Rc b) t) (Ψ b) D ≠ 0 →
      ∃ D0, Loose Rc D0 U ∧ ∀ c ∉ T Rc b, D0 c = D c := fun Rc U Ψ hΨ t b D hD => by
    obtain ⟨D0, a1, a2⟩ := comp_support (angle Rc) _ (T Rc b) (fun c hc => by simp [turn, hc]) _ D hD
    exact ⟨D0, hΨ.at b D0 a1, a2⟩
  have l2 : ∀ Rc U (Ψ : St B C V), Thin Rc U Ψ → ∀ t b D,
      comp (turn (angle Rc) (T Rc b) t) (phase ph Ψ b) D ≠ 0 → Loose Rc D (U + k) := fun Rc U Ψ hΨ t b D hD => by
    obtain ⟨D1, a1, a2⟩ := comp_support (turn (angle Rc) (T Rc b) 0) _ (T Rc b)
      (fun c hc => by simp [turn, hc]) _ D hD
    obtain ⟨D0, a3, a4⟩ := l1 Rc U Ψ hΨ 0 b D1 (by rw [← norm_ne_zero_iff, ← mid]; simpa using a1)
    exact loose_of_near a3 (hTk Rc b) fun c hc => (a4 c hc).trans (a2 c hc)
  refine ⟨hn, fun Rc Ψ hA b h hb => hA b h (right_ne_zero_of_mul hb), fun j Ψ hj =>
    sum_congr rfl fun b _ => rough_phase (Ψ b) (ph b) (h1 b) j (ho b j hj), fun Rc U Ψ hΨ D hD => ?_,
    fun om Rc i U s G Ψ h0 hG hR hi hs hΨ => ?_⟩
  · obtain ⟨b, _, hb⟩ := exists_ne_zero_of_sum_ne_zero hD
    rw [one_mul]
    exact l2 Rc U Ψ hΨ (Real.pi / 2) b D (by rw [top]; exact fun e => hb (by simp [e]))
  · have hB : ∀ b, ∀ j ∈ T Rc b, block op Rc j = none := fun b j hj => by
      have : op j := by_contra fun h => (mem_filter.mp hj).2.2 (ho b j h)
      simp [block, this, hT Rc b j hj]
    have q1 := quarter_turn om (block op Rc) s k G 0 h0 hG le_rfl hR (angle Rc) (T Rc) hB (hTk Rc) Ψ
      fun t b D hD => by
        obtain ⟨D0, a1, a2⟩ := l1 Rc U Ψ hΨ t b D hD
        exact atMost_of_loose hi (loose_of_near a1 (hTk Rc b) a2) (by omega)
    have q2 := quarter_turn om (block op Rc) s k G 0 h0 hG le_rfl hR (angle Rc) (T Rc) hB (hTk Rc) (phase ph Ψ)
      fun t b D hD => atMost_of_loose hi (l2 Rc U Ψ hΨ t b D hD) (by omega)
    have pe : ∀ Ψ : St B C V, ∑ b, ∑ D, om D * ‖comp (angle Rc) (Ψ b) D‖ ^ 2 = pot om Rc Ψ := fun Ψ => by
      rw [sum_comm]; simp only [pot, Compressed.rho, mul_sum]
    simp only [top, mid, pe, hn, zero_mul, add_zero] at q1 q2
    have one : ∀ Φ : St B C V, √(∑ b, ∑ j ∈ T Rc b, flat j (Φ b)) ≤ √k * √(nrm Φ) := fun Φ => by
      rw [← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      rw [nrm, mul_sum]
      refine sum_le_sum fun b _ => (sum_le_card_nsmul _ _ (∑ h, ‖Φ b h‖ ^ 2) fun j _ => flat_le (Φ b) j).trans ?_
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hTk Rc b) (by positivity)
    have s1 := mul_le_mul_of_nonneg_left (one Ψ) hG
    have s2 := mul_le_mul_of_nonneg_left (one (phase ph Ψ)) hG
    rw [hn] at s2
    rw [abs_le] at q1 q2
    push_cast
    linarith [q1.1, q2.2]

theorem Moves.comp {f : St B C V → St B' C V} {g : St B' C V → St B'' C V} (hf : Moves op r k f) (hg : Moves op r' k g) :
    Moves op (r + r') k (g ∘ f) where
  norm Ψ := (hg.norm _).trans (hf.norm Ψ)
  agrees Rc Ψ h := hg.agrees Rc _ (hf.agrees Rc Ψ h)
  closed j Ψ hj := (hg.closed j _ hj).trans (hf.closed j Ψ hj)
  thin Rc U Ψ h := by
    rw [add_mul, ← add_assoc]; exact hg.thin Rc _ _ (hf.thin Rc U Ψ h)
  gain om Rc i U s G Ψ h0 hG hR hi hs hΨ := by
    rw [add_mul] at hs
    have a := hf.gain om Rc i U s G Ψ h0 hG hR hi (by omega) hΨ
    have b := hg.gain om Rc i (U + r * k) s G (f Ψ) h0 hG hR hi (by omega) (hf.thin Rc U Ψ hΨ)
    rw [hf.norm] at b
    push_cast
    rw [Function.comp_apply]
    linarith

theorem Moves.undo [DecidableEq B'] {f : St B C V → St B' C V} (A : Matrix B'' B' ℂ) (hA : A.conjTranspose * A = 1)
    (h : Moves op r k (app A ∘ f)) : Moves op r k f where
  norm Ψ := (iso_nrm A hA _).symm.trans (h.norm Ψ)
  agrees Rc Ψ hΨ := (iso_agrees A hA _ Rc).1 (h.agrees Rc Ψ hΨ)
  closed j Ψ hj := (iso_rough A hA _ j).symm.trans (h.closed j Ψ hj)
  thin Rc U Ψ hΨ := (iso_thin A hA _ Rc _).1 (h.thin Rc U Ψ hΨ)
  gain om Rc i U s G Ψ h0 hG hR hi hs hΨ := by
    rw [← iso_pot A hA (f Ψ)]; exact h.gain om Rc i U s G Ψ h0 hG hR hi hs hΨ

theorem Moves.mono {f : St B C V → St B' C V} {k' : ℕ} (h : Moves op r k f) (hr : r ≤ r') (hk : k ≤ k') :
    Moves op r' k' f where
  norm := h.norm
  agrees := h.agrees
  closed := h.closed
  thin Rc U Ψ hΨ D hD := (h.thin Rc U Ψ hΨ D hD).trans (by
    exact_mod_cast Nat.add_le_add_left (Nat.mul_le_mul hr hk) U)
  gain om Rc i U s G Ψ h0 hG hR hi hs hΨ := by
    have := Nat.mul_le_mul hr hk
    refine (h.gain om Rc i U s G Ψ h0 hG hR hi (by omega) hΨ).trans ?_
    gcongr

theorem moves_act [DecidableEq B] {ι : Type} [Fintype ι] (K : ι → Matrix B B ℂ) (hK : ∑ o, (K o).conjTranspose * K o = 1) :
    Moves op 0 k (stack fun o => (app (K o) : St B C V → St B C V)) := by
  let A : Matrix (B × ι) B ℂ := fun z b => K z.2 z.1 b
  have hA : A.conjTranspose * A = 1 := by
    rw [← hK]
    ext a b
    rw [Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type, sum_comm]
    rfl
  exact moves_iso A hA
end Common.Walk

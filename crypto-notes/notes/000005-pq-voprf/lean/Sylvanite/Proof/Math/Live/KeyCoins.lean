import Sylvanite.Proof.Math.Live.KeyEvents
/-! A lower bound on the chance that the secrets of a KeyGen attempt pass (K1) and (K2). -/
open ENNReal Matrix Finset
namespace Sylvanite.Live
open Privacy Sylvanite.Neg Math.PkCert Params

theorem ex_swap {α β} (p : PMF α) (q : PMF β) (f : α → β → ℝ≥0∞) :
    (Ex p fun a => Ex q (f a)) = Ex q fun b => Ex p fun a => f a b := by
  simp only [Ex, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  simp only [mul_left_comm]

theorem ofReal_mul_le_ex {α} {p : PMF α} {E : α → Prop} {f c : ℝ} {g : α → ℝ≥0∞}
    (hE : Pr p (fun a => ¬ E a) ≤ ENNReal.ofReal f) (hf : 0 ≤ f) (hc : 0 ≤ c)
    (h : ∀ a, E a → ENNReal.ofReal c ≤ g a) : ENNReal.ofReal ((1 - f) * c) ≤ Ex p g := by
  classical
  rw [ENNReal.ofReal_mul' hc, ENNReal.ofReal_sub _ hf, ENNReal.ofReal_one]
  calc _ ≤ Pr p E * ENNReal.ofReal c := by
        gcongr
        rw [tsub_le_iff_right, ← Pr_add_not p E]; gcongr
    _ ≤ _ := by
        rw [pr_eq_ex, ← ex_mul_const]
        refine ex_mono _ fun a _ => ?_
        split_ifs with ha
        exacts [by simpa using h a ha, by simp]

theorem div_le_ofReal {a : ℕ} {x : ℝ} (h : (a : ℝ) / 10 ^ 6 ≤ x) :
    (a : ℝ≥0∞) / 10 ^ 6 ≤ ENNReal.ofReal x := by
  refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal h)
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_ofNat]

/-- `normTail n F (Y / 1024) ≤ f / 2^20`. -/
def normOk (n F Y f : ℕ) : Bool :=
  1024 ≤ Y && (3 * 1024 ^ 4 + 4 * Y * 1024 ^ 3 + Y ^ 4) ^ n * 1024 ^ (F + 1) * 2 ^ 20
    ≤ f * ((8 * 1024 ^ 4) ^ n * Y ^ (F + 1))

theorem normTail_le {n Y f : ℕ} {F : ℤ} (h : normOk n F.toNat Y f = true) :
    (1 : ℝ) ≤ Y / 1024 ∧ normTail n F (Y / 1024) ≤ f / 2 ^ 20 := by
  simp only [normOk, Bool.and_eq_true, decide_eq_true_eq] at h
  have h1 : (1024 : ℝ) ≤ Y := by exact_mod_cast h.1
  have h2 : ((3 * 1024 ^ 4 + 4 * Y * 1024 ^ 3 + Y ^ 4) ^ n * 1024 ^ (F.toNat + 1) * 2 ^ 20 : ℝ)
    ≤ f * ((8 * 1024 ^ 4) ^ n * Y ^ (F.toNat + 1)) := by exact_mod_cast h.2
  refine ⟨by linarith, ?_⟩
  have e : ((3 + 4 * (Y / 1024) + (Y / 1024) ^ 4) / 8 : ℝ)
      = (3 * 1024 ^ 4 + 4 * Y * 1024 ^ 3 + Y ^ 4) / (8 * 1024 ^ 4) := by ring
  have hY : (0 : ℝ) < Y := by linarith
  rw [normTail, e, div_pow, div_pow, div_div_div_eq, div_le_div_iff₀ (by positivity) (by positivity)]
  exact h2

/-- The free constants of the analysis. -/
structure KeyKnobs where
  /-- Bounds on `2^20 |t(w)|²` and on `‖t‖²`. -/
  (τ t2 : ℕ)
  /-- Chernoff parameters (times 1024) and failure bounds (times `2^20`) of the two norm tests. -/
  (Y₀ f₀ Y₁ f₁ : ℕ)
  /-- The bound on `‖t (P_r, P_u)‖²`, and square roots for (K2). -/
  (X a b : ℕ)
  (ut uk : ℚ)

namespace KeyKnobs
variable (K : KeyKnobs) (C : KeyCert) (N d n m e L CL : ℕ)

/-- Bound on the sum of `|t(w)|⁴` over all embeddings. -/
def t4 : ℚ := (∑ k ∈ range N, C.tt (k % d) ^ 2 : ℤ) / 2 ^ 40
/-- The bound on the Gram value at embedding `k`. -/
def thr (k : ℕ) : ℚ := (C.g₀.bd k - C.g₀.e) / 2 ^ C.κ
/-- The Chernoff parameter for `ne` elements at embedding `k`. -/
def par (ne k : ℕ) : ℚ := (⌊256 * (1 - ne * N / thr C k)⌋.toNat : ℚ) / 256
def spec (ne : ℕ) : ℚ :=
  ∑ k ∈ range (N / 2), gammaUp ne (par C N ne k) (par C N ne k * thr C k / N)
/-- Group 0 fails or `‖t (P_r, P_u)‖² > X`. -/
def fail₀ (ne : ℕ) : ℚ := K.f₀ / 2 ^ 20 + spec C N ne +
  expUp (quadExp 1 (K.τ / 2 ^ 20) (N * (ne * K.t2)) (ne * t4 C N d) 0 K.ut K.X)
/-- (K2) fails. -/
def fail₂ : ℚ := m * expUp (quadExp 1 (L ^ 2 * (K.τ / 2 ^ 20) + C.σ₁sq)
  (N * (2 * n * (L ^ 2 * K.t2) + K.X)) ((K.a + K.b) ^ 2)
  (2 * (C.g₂.F2 + K.τ / 2 ^ 20 * C.g₁.F2)) K.uk (CL ^ 2))

/-- `r` bounds the chance that groups 0 and 1 and (K2) pass. -/
def ok (r : ℚ) : Bool :=
  let ne := 2 * (n * ((e + 1) * m))
  0 < K.τ && (List.range d).all (fun k => C.tt k ≤ K.τ) && 0 < C.σ₁sq &&
  C.g₀.spectral && !C.g₁.spectral && !C.g₂.spectral &&
  0 ≤ C.g₀.F2 && C.g₀.F2 < 2 ^ C.g₀.fb && 0 ≤ C.g₁.F2 && C.g₁.F2 < 2 ^ C.g₁.fb &&
  C.g₂.F2 < 2 ^ C.g₂.fb &&
  (List.range (N / 2)).all (fun k => C.g₀.bd k + C.g₀.e < 2 ^ C.g₀.nb && par C N ne k < 1) &&
  normOk (ne * N) C.g₀.F2.toNat K.Y₀ K.f₀ && normOk (m * ((e + 1) * m) * N) C.g₁.F2.toNat K.Y₁ K.f₁ &&
  0 ≤ K.ut && K.ut < 1 && 0 ≤ K.uk && K.uk < 1 &&
  2 * n * (L ^ 4 * t4 C N d) ≤ K.a ^ 2 && C.σ₁sq * (N * K.X) ≤ K.b ^ 2 &&
  K.f₁ ≤ 2 ^ 20 && K.fail₂ C N n m L CL ≤ 1 &&
  r ≤ (1 - K.fail₀ C N d ne) * ((1 - K.f₁ / 2 ^ 20) * (1 - K.fail₂ C N n m L CL))

end KeyKnobs

theorem tBound {P : Params} {C : KeyCert} (hC : C.Fits P) {τ t2 : ℕ} (hτ : ∀ k < P.d, C.tt k ≤ τ)
    (h2 : nsq P.t ≤ t2) : TBound P.tz ((τ / 2 ^ 20 : ℚ) : ℝ) t2 (KeyKnobs.t4 C P.N P.d) := by
  refine ⟨hC.norm_tz_le fun k hk => ?_, ?_, ?_⟩
  · push_cast
    have : (C.tt k : ℝ) ≤ τ := by exact_mod_cast hτ k hk
    linarith
  · rw [Params.tz, Params.incl, Privacy.nsq_incl]; exact_mod_cast h2
  · obtain ⟨tl, hl, ht, -, htt, hok⟩ := hC
    simp only [KeyCert.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, hd5⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hok
    rw [KeyKnobs.t4]
    push_cast
    rw [le_div_iff₀ (by positivity), sum_mul]
    refine sum_le_sum fun k _ => ?_
    have a := norm_emb_le_of_ttOk hd5 hl htt P.t ht (Nat.mod_lt k (NeZero.pos P.d))
    rw [← KeyCert.norm_tz] at a
    refine le_trans (le_of_eq (by ring)) (pow_le_pow_left₀ (by positivity) a 2)

theorem quadBound_le {x : ℝ≥0∞} {s F V C u T : ℝ} {s' F' V' C' u' T' : ℚ} (h1 : x ≤ 1)
    (h : x ≤ ENNReal.ofReal (quadBound s F V C u T)) (e₁ : s = s') (e₂ : F = F') (e₃ : V = V')
    (e₄ : C = C') (e₅ : u = u') (e₆ : T = T') :
    x ≤ ENNReal.ofReal (expUp (quadExp 1 s' F' V' C' u' T')) := by
  subst_vars
  exact le_expUp h1 h (le_of_eq (by rw [quadExp]; push_cast; ring))

open Classical in
/-- The secrets in the order `(P_r, P_u)`, `P_v`, `k`, `(S, E)`. -/
theorem pr_keyCoins (S : Suite) (G : S.P.KeyCoins → Prop) :
    Pr S.keyCoins G = Ex ((S.ηMat _ _).bind fun a => (S.ηMat _ _).map (a, ·)) fun p =>
      Ex (S.ηMat _ _) fun v => Ex (piPMF fun _ => S.Dk) fun k =>
        Pr ((S.ηMat _ _).bind fun a => (S.ηMat _ _).map (a, ·)) fun o =>
          G ⟨o.1, o.2, p.1, p.2, v, k⟩ := by
  simp only [Suite.keyCoins, bind, pure, pr_eq_ex, ex_bind, ex_map, ex_pure]
  simp only [ex_swap (S.ηMat (Fin S.P.n) (Fin S.P.m)) (S.ηMat _ S.P.Col),
      ex_swap (S.ηMat (Fin S.P.n) (Fin S.P.m)) (piPMF fun _ : S.P.Blk => S.Dk)]

theorem cbd_eta {S : Suite} (hη : S.η = Consts.cbdElt S.P) (ι κ : Type) [Fintype ι] [Fintype κ] :
    Cbd (S.ηMat ι κ) fun M (q : ι × κ) => (M q.1 q.2 : S.P.Rz) := by
  rw [Suite.ηMat, hη]; exact cbd_mat ι κ

section
variable {S : Suite} {C : KeyCert} {K : KeyKnobs} (hη : S.η = Consts.cbdElt S.P)
include hη

theorem group₀_fail (hN : S.P.N = 2 * (S.P.N / 2)) (hT : CosTable S.P.N C.κ C.T)
    (ok₀ : C.g₀.ok (S.P.N / 2) S.P.q C.κ C.B2 = true)
    (ht : TBound S.P.tz ((K.τ / 2 ^ 20 : ℚ) : ℝ) K.t2 (KeyKnobs.t4 C S.P.N S.P.d)) (τ0 : 0 < K.τ)
    (s₀ : C.g₀.spectral = true) (F₀ : 0 ≤ C.g₀.F2) (b₀ : C.g₀.F2 < 2 ^ C.g₀.fb) {ne : ℕ}
    (hbd : ∀ k < S.P.N / 2, C.g₀.bd k + C.g₀.e < 2 ^ C.g₀.nb ∧ KeyKnobs.par C S.P.N ne k < 1)
    (n₀ : normOk (ne * S.P.N) C.g₀.F2.toNat K.Y₀ K.f₀ = true) (t0 : 0 ≤ K.ut) (t1 : K.ut < 1)
    (hne : ne = 2 * (S.P.n * ((S.P.e + 1) * S.P.m)) := by rfl) :
    Pr ((S.ηMat (Fin S.P.n) S.P.Col).bind fun a => (S.ηMat (Fin S.P.n) S.P.Col).map (a, ·))
      (fun p => ¬ (C.g₀.Test (S.P.N / 2) C.κ C.T (grp₀ p.1 p.2) ∧
        (nsqV (S.P.tz • grp₀ p.1 p.2) : ℝ) ≤ K.X)) ≤ ENNReal.ofReal (K.fail₀ C S.P.N S.P.d ne) := by
  have τ0' : (0 : ℝ) < ((K.τ / 2 ^ 20 : ℚ) : ℝ) := by push_cast; positivity
  have card₀ : Fintype.card ((Fin S.P.n × S.P.Col) ⊕ (Fin S.P.n × S.P.Col)) = ne := by
    simp [hne, two_mul]
  have c₀ := (cbd_eta hη (Fin S.P.n) S.P.Col).pair (cbd_eta hη (Fin S.P.n) S.P.Col)
  have par0 (k) : 0 ≤ KeyKnobs.par C S.P.N ne k := by unfold KeyKnobs.par; positivity
  have a := group_tail hN hT ok₀ F₀ b₀ (fun _ k hk => (hbd k hk).1) c₀ (normTail_le n₀).1
    (u := fun k => KeyKnobs.par C S.P.N ne k)
    (fun k hk => ⟨par0 k, (hbd k hk).2⟩)
  have b := quadBound_le (Pr_le_one _ _) (smul_tail c₀ ht (u := K.ut) K.X τ0' (by exact_mod_cast t0)
    (by exact_mod_cast t1)) rfl (F' := S.P.N * (ne * K.t2)) (V' := ne * KeyKnobs.t4 C S.P.N S.P.d)
    (C' := 0) (T' := K.X) (by rw [card₀]; push_cast; rfl) (by rw [card₀]; push_cast; rfl)
    (by simp) rfl (by simp)
  rw [if_pos s₀, card₀] at a
  refine (Nizk.Pr_mono' _ fun p hp => ?_).trans ((Pr_or _ _ _).trans ((add_le_add a b).trans ?_))
  · rw [not_and_or, not_le] at hp; exact hp
  · have p1 : (0 : ℝ) ≤ (K.f₀ : ℝ) / 2 ^ 20 := by positivity
    have p2 (k) : (0 : ℝ) ≤ gammaUp ne (KeyKnobs.par C S.P.N ne k)
        (KeyKnobs.par C S.P.N ne k * KeyKnobs.thr C k / S.P.N) := by
      exact_mod_cast expUp_nonneg _
    rw [KeyKnobs.fail₀, KeyKnobs.spec]
    push_cast
    rw [ENNReal.ofReal_add (add_nonneg p1 (sum_nonneg fun k _ => p2 k))
      (by exact_mod_cast expUp_nonneg _), ENNReal.ofReal_add p1 (sum_nonneg fun k _ => p2 k),
      ENNReal.ofReal_sum_of_nonneg fun k _ => p2 k]
    gcongr
    exacts [(normTail_le n₀).2, le_rfl]

theorem k2_fail {A B v k} (hw : C.K1star ⟨A, B, v, fun b => S.P.short (k b)⟩)
    (ht : TBound S.P.tz ((K.τ / 2 ^ 20 : ℚ) : ℝ) K.t2 (KeyKnobs.t4 C S.P.N S.P.d))
    (hX : (nsqV (S.P.tz • grp₀ A B) : ℝ) ≤ K.X) (τ0 : 0 < K.τ) (σ0 : 0 < C.σ₁sq)
    (ha : 2 * S.P.n * (S.P.L ^ 4 * KeyKnobs.t4 C S.P.N S.P.d) ≤ (K.a : ℚ) ^ 2)
    (hb : C.σ₁sq * (S.P.N * K.X) ≤ (K.b : ℤ) ^ 2) (k0 : 0 ≤ K.uk) (k1 : K.uk < 1) :
    Pr ((S.ηMat (Fin S.P.n) (Fin S.P.m)).bind fun a => (S.ηMat (Fin S.P.n) (Fin S.P.m)).map (a, ·))
      (fun o => ¬ (⟨o.1, o.2, A, B, v, k⟩ : S.P.KeyCoins).K2)
      ≤ ENNReal.ofReal (K.fail₂ C S.P.N S.P.n S.P.m S.P.L S.P.CL) := by
  have τ0' : (0 : ℝ) < ((K.τ / 2 ^ 20 : ℚ) : ℝ) := by push_cast; positivity
  have hc (i : Fin S.P.m) : Cbd ((S.ηMat (Fin S.P.n) (Fin S.P.m)).bind fun a =>
      (S.ηMat (Fin S.P.n) (Fin S.P.m)).map (a, ·))
      fun o => Sum.elim (fun a => o.1 a i) fun a => o.2 a i := by
    have := ((cbd_eta hη (Fin S.P.n) (Fin S.P.m)).pair (cbd_eta hη (Fin S.P.n) (Fin S.P.m))).comp
      (e := Sum.map (·, i) (·, i)) (Function.Injective.sumMap (Prod.mk_left_injective i)
        (Prod.mk_left_injective i))
    convert this using 2
    funext a; cases a <;> rfl
  have ha' : 2 * S.P.n * (S.P.L ^ 4 * (KeyKnobs.t4 C S.P.N S.P.d : ℝ)) ≤ (K.a : ℝ) ^ 2 := by
    exact_mod_cast ha
  have hb' : C.σ₁sq * (S.P.N * K.X) ≤ (K.b : ℝ) ^ 2 := by exact_mod_cast hb
  have h (i : Fin S.P.m) := quadBound_le (Pr_le_one _ _)
    (k2_tail hw ht hX τ0' (by exact_mod_cast σ0) (u := K.uk)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) ha' hb'
      (by exact_mod_cast k0) (by exact_mod_cast k1) (hc i) i)
      (s' := S.P.L ^ 2 * (K.τ / 2 ^ 20) + C.σ₁sq)
      (F' := S.P.N * (2 * S.P.n * (S.P.L ^ 2 * K.t2) + K.X)) (V' := (K.a + K.b) ^ 2)
      (C' := 2 * (C.g₂.F2 + K.τ / 2 ^ 20 * C.g₁.F2)) (T' := S.P.CL ^ 2)
      (by push_cast; ring) (by push_cast; ring) (by push_cast; ring) (by push_cast; ring) rfl
      (by push_cast; ring)
  simp only [KeyCoins.K2, not_forall, not_le]
  refine (Pr_exists_le _ _).trans ((sum_le_card_nsmul _ _ _ fun i _ =>
    le_trans (le_of_eq ?_) (h i)).trans (le_of_eq ?_))
  · congr 4
  · rw [KeyKnobs.fail₂]
    push_cast
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    simp

end

/-- **The secrets of a KeyGen attempt pass (K1) and (K2)** with probability at least
`(1 - f₂) r`, if the lifted keys are too long with probability at most `f₂`. -/
theorem keyCoins_rate {S : Suite} {C : KeyCert} (hC : C.Fits S.P) (hη : S.η = Consts.cbdElt S.P)
    {K : KeyKnobs} (h2 : nsq S.P.t ≤ K.t2) {r : ℚ}
    (hK : K.ok C S.P.N S.P.d S.P.n S.P.m S.P.e S.P.L S.P.CL r = true) {f₂ : ℝ} (hf0 : 0 ≤ f₂)
    (hf1 : f₂ ≤ 1) (hk : Pr (piPMF fun _ : S.P.Blk => S.Dk)
      (fun k => C.g₂.F2 < nsqV fun b => S.P.short (k b)) ≤ ENNReal.ofReal f₂) :
    ENNReal.ofReal ((1 - f₂) * r) ≤ Pr S.keyCoins fun c => C.Test c.wit ∧ c.K2 := by
  simp only [KeyKnobs.ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.not_eq_true'] at hK
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨τ0, hτ⟩, σ0⟩, s₀⟩, s₁⟩, s₂⟩, F₀⟩, b₀⟩, F₁⟩, b₁⟩, b₂⟩, hbd⟩, n₀⟩, n₁⟩,
    t0⟩, t1⟩, k0⟩, k1⟩, ha⟩, hb⟩, hf₁⟩, hk₂⟩, hr⟩ := hK
  have ht := tBound hC hτ h2
  obtain ⟨tl, hl, htl, hcos, htt, hok⟩ := id hC
  simp only [KeyCert.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, hN⟩, hN5⟩, -⟩, -⟩, ok₀⟩, ok₁⟩, ok₂⟩, -⟩, -⟩, -⟩ := hok
  have hT := cosTable_of_cosOk hN5 hcos
  set ne := 2 * (S.P.n * ((S.P.e + 1) * S.P.m)) with hne
  have card₁ : Fintype.card (Fin S.P.m × S.P.Col) = S.P.m * ((S.P.e + 1) * S.P.m) := by simp
  have g₀ := group₀_fail hη hN hT ok₀ ht τ0 s₀ F₀ b₀ hbd n₀ t0 t1
  have g₁ : Pr (S.ηMat (Fin S.P.m) S.P.Col) (fun v => ¬ C.g₁.Test (S.P.N / 2) C.κ C.T (grp₁ v))
      ≤ ENNReal.ofReal (K.f₁ / 2 ^ 20) := by
    have a := group_tail hN hT ok₁ F₁ b₁ (by simp [s₁]) (cbd_eta hη (Fin S.P.m) S.P.Col) (normTail_le n₁).1
      (u := fun _ => 0) fun _ _ => ⟨le_rfl, one_pos⟩
    rw [if_neg (by simp [s₁]), add_zero, card₁] at a
    exact a.trans (ENNReal.ofReal_le_ofReal (normTail_le n₁).2)
  have q₁ : (0 : ℝ) ≤ 1 - K.f₁ / 2 ^ 20 := by
    have : (K.f₁ : ℝ) ≤ 2 ^ 20 := by exact_mod_cast hf₁
    rw [sub_nonneg, div_le_one (by positivity)]; exact this
  have q₂ : (0 : ℝ) ≤ 1 - K.fail₂ C S.P.N S.P.n S.P.m S.P.L S.P.CL := by
    rw [sub_nonneg]; exact_mod_cast hk₂
  have q₃ : (0 : ℝ) ≤ 1 - f₂ := by linarith
  have z₀ : (0 : ℝ) ≤ K.fail₀ C S.P.N S.P.d ne := by
    have := sum_nonneg (s := range (S.P.N / 2)) fun k _ => expUp_nonneg (ne * negLogUp
      (KeyKnobs.par C S.P.N ne k) - KeyKnobs.par C S.P.N ne k * KeyKnobs.thr C k / S.P.N)
    exact_mod_cast add_nonneg (add_nonneg (by positivity) this) (expUp_nonneg _)
  have z₂ : (0 : ℝ) ≤ K.fail₂ C S.P.N S.P.n S.P.m S.P.L S.P.CL := by
    exact_mod_cast mul_nonneg (Nat.cast_nonneg _) (expUp_nonneg _)
  rw [pr_keyCoins]
  refine le_trans (ENNReal.ofReal_le_ofReal (q := (1 - K.fail₀ C S.P.N S.P.d ne) *
    ((1 - K.f₁ / 2 ^ 20) * ((1 - f₂) * ((1 - K.fail₂ C S.P.N S.P.n S.P.m S.P.L S.P.CL) * 1)))) ?_) ?_
  · have : (r : ℝ) ≤ (1 - K.fail₀ C S.P.N S.P.d ne) *
        ((1 - K.f₁ / 2 ^ 20) * (1 - K.fail₂ C S.P.N S.P.n S.P.m S.P.L S.P.CL)) := by
      have := (Rat.cast_le (K := ℝ)).2 hr
      push_cast at this; exact this
    exact (mul_le_mul_of_nonneg_left this q₃).trans_eq (by ring)
  refine ofReal_mul_le_ex g₀ z₀ (by positivity) fun p hp =>
    ofReal_mul_le_ex g₁ (by positivity) (by positivity) fun v hv =>
    ofReal_mul_le_ex (E := fun k => nsqV (fun b => S.P.short (k b)) ≤ C.g₂.F2)
      (by simpa only [not_le] using hk) hf0 (by positivity) fun k hk => ?_
  let w : S.P.PkWit := ⟨p.1, p.2, v, fun b => S.P.short (k b)⟩
  have hw : C.Test w := ⟨hp.1, hv, test_of_frob hN hT ok₂ b₂ (by simp [s₂])
    (by rwa [KeyCert.nsqV_incl]) (by simp [s₂])⟩
  classical
  rw [pr_eq_ex]
  refine ofReal_mul_le_ex (E := fun o => (⟨o.1, o.2, p.1, p.2, v, k⟩ : S.P.KeyCoins).K2) ?_ z₂
    zero_le_one fun o ho => by rw [if_pos ⟨hw, ho⟩, ENNReal.ofReal_one]
  exact k2_fail hη (hw.k1star hC) ht hp.2 τ0 σ0 ha hb k0 k1

end Sylvanite.Live

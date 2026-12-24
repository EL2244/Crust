import Faest.QProof.IcmAvgB
/-! Averaged one-way to hiding. -/
namespace Faest.QI
open Prog hiding pure bind
variable {S : Sig} {κ n m d : Nat} {α σ Ω : Type} {H : Fn m} {h : Handler S Sig.empty σ}

namespace Avg
open H3

def zero : QState d → QState d := fun _ _ => 0
theorem qn_zero (ψ : QState d) : qnorm (zero ψ) = 0 := by
  simp only [qn_eq, zero, Rat.mul_zero, lsum_zero]

theorem sp_one {g : QState d → QState d} (l : Lin g) (s : ∀ ψ, qnorm (g ψ) ≤ qnorm ψ) : Sp g zero :=
  ⟨l, fun _ _ _ _ => by funext w; simp only [zero, comb]; grind, fun ψ => by rw [qn_zero, Rat.add_zero]; exact s ψ⟩

theorem lin_gate (U : Fin d → Fin d → Rat) : Lin (applyGate U) := fun a ψ b φ => by
  funext i
  simp only [applyGate, comb, Prog.sumFin_eq, ← lsum_mul_left, ← lsum_add]
  exact lsum_congr fun w _ => by grind

theorem sp_cut (b : Fin d → Bool) : Sp (cut b true) (cut b false) :=
  have l v : Lin (cut b v) := fun _ _ _ _ => by funext w; simp only [cut, comb]; split <;> grind
  ⟨l _, l _, fun ψ => Std.le_of_eq (qn_cut b ψ)⟩

def coins {β : Type} : Prog Sig.empty β → (β → Tr σ κ n d) → Tr σ κ n d
  | .pure a, k => k a
  | .unif j p, k => .unif j fun i => coins (p i) k
  | .query q _, _ => nomatch q

theorem run2_coins {β : Type} {A B St T} (p : Prog Sig.empty β) (k : β → Tr σ κ n d) (ψ φ) :
    run2 A B St T (coins p k) ψ φ = p.expect fun a => run2 A B St T (k a) ψ φ := by
  induction p with
  | pure a => rfl
  | unif j p ih => simp only [coins, run2, ih, expect_unif]
  | query q => exact nomatch q

theorem coins_bud {β : Type} (p : Prog Sig.empty β) {k : β → Tr σ κ n d} {q} :
    ((∀ a, QB (k a) q) → QB (coins p k) q) ∧ ((∀ a, CB (k a) q) → CB (coins p k) q) := by
  induction p with
  | pure a => exact ⟨fun h => h a, fun h => h a⟩
  | unif j p ih => exact ⟨fun h i => (ih i).1 h, fun h i => (ih i).2 h⟩
  | query q => exact nomatch q

/-- Resolve the handler and the oracle, and answer the classical calls by `A`. -/
def tr (H : Fn m) (h : Handler S Sig.empty σ) (A : Orc σ κ n) : CP S κ n m d Bool → σ → Tr σ κ n d
  | .pure a, _ => .leaf a
  | .unif j k, s => .unif j fun i => tr H h A (k i) s
  | .query (.ask q) k, s => coins (h q s) fun r => tr H h A (k r.1) r.2
  | .query (.call c) k, s => .mark s c (tr H h A (k (A s c)) s)
  | .query (.super u) k, s => .sup s u (tr H h A (k ()) s)
  | .gate U hU k, s => .split _ _ (sp_one (lin_gate U) hU) (tr H h A k s) (.leaf false)
  | .measure b k, s => .split _ _ (sp_cut b) (tr H h A (k true) s) (tr H h A (k false) s)
  | .qquery x put hk k, s => .split (fun ψ w => ψ (put (H (x w)) w)) _
      (sp_one (fun _ _ _ _ => rfl) fun ψ => Std.le_of_eq (qn_put hk H ψ)) (tr H h A k s) (.leaf false)

variable {A : Orc σ κ n}

theorem tr_QB {B : CP S κ n m d Bool} {q}
    (hB : B.AtMost (S := S.qcipher κ n d) (fun | .super _ => true | _ => false) (fun _ => false) q) (s) :
    QB (tr H h A B s) q := by
  induction B generalizing s q with
  | pure a => trivial
  | unif j k ih => exact fun i => ih i (hB i) s
  | query z k ih =>
    cases z with
    | ask z => exact (coins_bud _).1 fun r => ih r.1 (hB r.1) r.2
    | call c => exact ih _ (hB _) s
    | super u => exact ⟨q - 1, by have := hB.1; omega, ih _ (hB.2 ()) s⟩
  | gate U hU k ih => exact ⟨ih hB s, trivial⟩
  | measure b k ih => exact ⟨ih _ (hB _) s, ih _ (hB _) s⟩
  | qquery x put hk k ih => exact ⟨ih (by simpa [QProg.AtMost] using hB) s, trivial⟩

theorem tr_CB {B : CP S κ n m d Bool} {q}
    (hB : B.AtMost (S := S.qcipher κ n d) (fun | .call _ => true | _ => false) (fun _ => false) q) (s) :
    CB (tr H h A B s) q := by
  induction B generalizing s q with
  | pure a => trivial
  | unif j k ih => exact fun i => ih i (hB i) s
  | query z k ih =>
    cases z with
    | ask z => exact (coins_bud _).2 fun r => ih r.1 (hB r.1) r.2
    | call c => exact ⟨q - 1, by have := hB.1; omega, ih _ (hB.2 _) s⟩
    | super u => exact ih _ (hB ()) s
  | gate U hU k ih => exact ⟨ih hB s, trivial⟩
  | measure b k ih => exact ⟨ih _ (hB _) s, ih _ (hB _) s⟩
  | qquery x put hk k ih => exact ⟨ih (by simpa [QProg.AtMost] using hB) s, trivial⟩

def fb : Option Bool → Rat := fun a => if a = some true then 1 else 0
def loT : Option Bool → QState d → Rat := fun a ψ => fb a * qnorm ψ

/-- Runs agree until a classical call falls in `St`. -/
theorem sandwich {Gc Gq : Orc σ κ n} {St : Stop σ κ n} (hS : ∀ s c, ¬St s c → Gc s c = A s c) (B : CP S κ n m d Bool) (s ψ) :
    run1 Gq St loT (tr H h A B s) ψ ≤ runC H h Gc Gq B s ψ Kb ∧
    runC H h Gc Gq B s ψ Kb ≤ run1 Gq St loT (tr H h A B s) ψ + run1 Gq St hitT (tr H h A B s) ψ := by
  have z1 (χ : QState d) : loT (some false) χ = 0 := by simp [loT, fb]
  have z2 (a) (χ : QState d) : hitT (some a) χ = 0 := rfl
  unfold run1
  induction B generalizing s ψ with
  | pure a =>
    have : loT (some a) ψ = Kb a s ψ := by cases a <;> simp [loT, fb, Kb, b2r]
    simp only [tr, run2, runC, z2, this, Rat.add_zero]; exact ⟨Rat.le_refl, Rat.le_refl⟩
  | unif j k ih =>
    simp only [tr, run2, runC, ← avg_add]
    exact ⟨avg_mono fun i => (ih i s ψ).1, avg_mono fun i => (ih i s ψ).2⟩
  | query z k ih =>
    cases z with
    | ask z =>
      simp only [tr, run2_coins, runC, ← expect_add]
      exact ⟨expect_mono _ fun r => (ih r.1 r.2 ψ).1, expect_mono _ fun r => (ih r.1 r.2 ψ).2⟩
    | call c =>
      simp only [tr, run2, runC]
      by_cases e : St s c
      · have q := runC_QF (H := H) (h := h) (Gc := Gc) (Gq := Gq) (fun a s => Kb_QF (d := d) a s) (k (Gc s c)) s
        have h1 := q.nonneg ψ
        have h2 := q.le ψ
        simp only [ite_eq_left e, loT, fb, hitT, reduceCtorEq, ite_false, ite_true, Rat.zero_mul, Rat.zero_add]
        exact ⟨h1, h2⟩
      · simp only [ite_eq_right e, hS s c e]; exact ih _ s ψ
    | super u => exact ih () s _
  | gate U hU k ih => simp only [tr, run2, runC, z1, z2, Rat.add_zero]; exact ih s _
  | measure b k ih =>
    have h1 := ih true s (cut b true ψ)
    have h2 := ih false s (cut b false ψ)
    simp only [tr, run2, runC]; grind
  | qquery x put hk k ih => simp only [tr, run2, runC, z1, z2, Rat.add_zero]; exact ih s _

theorem hit_never {G : Orc σ κ n} (t : Tr σ κ n d) (ψ) : run1 G never hitT t ψ = 0 := by
  unfold run1
  induction t generalizing ψ with
  | leaf a => rfl
  | unif j k ih => exact (avg_congr fun i => ih i ψ).trans avg_zero
  | split g g' sp k k' ih ih' => simp only [run2, ih, ih', Rat.add_zero]
  | sup s u k ih => exact ih _
  | mark s z k ih => simp only [run2, never, ite_false, ih]

theorem runC_eq (G : Orc σ κ n) (B : CP S κ n m d Bool) (s ψ) :
    runC H h A G B s ψ Kb = run1 G never loT (tr H h A B s) ψ := by
  have := sandwich (H := H) (h := h) (A := A) (Gc := A) (Gq := G) (St := never) (fun _ _ _ => rfl) B s ψ
  rw [hit_never] at this; grind

variable {μ : Prog Sig.empty Ω} {G : Ω → Orc σ κ n} {ε : Rat}

theorem dist_avg (hG : Rare μ G A ε) (h0 : 0 ≤ ε) (St : Ω → Stop σ κ n) {t : Tr σ κ n d} {q} (hq : QB t q) (ψ) :
    μ.expect (fun ω => run2 A (G ω) (St ω) (fun _ ψ φ => qnorm (comb 1 φ (-1) ψ)) t ψ ψ) ≤ 4 * q * q * ε * qnorm ψ := by
  have e : qnorm (comb 1 ψ (-1) ψ) = 0 := by rw [qn_comb, ← qn_ip]; grind
  have a := acc_avg hG h0 (v := fun _ χ => χ) (fun _ _ => Rat.le_refl) hq ψ
  have hq0 : (0 : Rat) ≤ q := Rat.natCast_nonneg
  have k {i : Rat} (hi : 0 < i) : μ.expect (fun ω => run2 A (G ω) (St ω) (fun _ ψ φ => qnorm (comb 1 φ (-1) ψ)) t ψ ψ) ≤
      4 * (i + q) * (q * ε * qnorm ψ) := by
    refine Rat.le_trans (expect_mono μ fun ω => dist_le hq hi ψ ψ) ?_
    simp only [e, Rat.mul_zero, Rat.zero_add, expect_mul_left]
    exact Rat.mul_le_mul_of_nonneg_left a (by grind)
  have hy : 0 ≤ q * ε * qnorm ψ := Rat.mul_nonneg (Rat.mul_nonneg hq0 h0) (qn_nonneg ψ)
  generalize μ.expect _ = X at k ⊢
  refine Rat.not_lt.1 fun c => ?_
  have hp : 0 < 4 * (q * ε * qnorm ψ) + 1 := by grind
  have c1 := Rat.mul_inv_cancel _ (Rat.ne_of_gt hp)
  have hi := Rat.mul_pos (show 0 < X - 4 * q * q * ε * qnorm ψ by grind) (Rat.inv_pos.2 hp)
  have := k hi
  generalize (4 * (q * ε * qnorm ψ) + 1)⁻¹ = r at *
  have e2 : (X - 4 * q * q * ε * qnorm ψ) * ((4 * (q * ε * qnorm ψ) + 1) * r) = X - 4 * q * q * ε * qnorm ψ := by
    rw [c1, Rat.mul_one]
  grind

/-- The case in which only the calls in superposition are answered differently. -/
theorem pure_avg (hG : Rare μ G A ε) (h0 : 0 ≤ ε) {t : Tr σ κ n d} {q} (hq : QB t q) (ψ) :
    Close (μ.expect fun ω => run1 (G ω) never loT t ψ) (run1 A never loT t ψ) (8 * ε * q * q * qnorm ψ) := by
  have fb01 a : 0 ≤ fb a ∧ fb a ≤ 1 := by unfold fb; split <;> grind
  have s1 : Sgn fb := fun a => by have := fb01 a; grind
  have s2 : Sgn fun a => -fb a := fun a => by have := fb01 a; grind
  have e0 : form fb A A t ψ ψ = run1 A never loT t ψ := by
    unfold form; rw [run2_diag]; simp only [← qn_ip]; rfl
  have neg (X Y : Orc σ κ n) : form (fun a => -fb a) X Y t ψ ψ = -1 * form fb X Y t ψ ψ := by
    have := run2_lin (A := X) (B := Y) (St := never) (-1) 0 (fun a ψ φ => fb a * ip ψ φ) (fun _ _ _ => 0) t ψ ψ
    unfold form
    rw [show (fun a (ψ φ : QState d) => -fb a * ip ψ φ) = fun a ψ φ => -1 * (fb a * ip ψ φ) + 0 * 0 by
      funext a ψ φ; grind, this]; grind
  have f1 := form_avg hG h0 s1 hq ψ ψ
  have f2 := form_avg hG h0 s2 hq ψ ψ
  simp only [neg, expect_mul_left] at f2
  have D := dist_avg hG h0 (fun _ => never) hq ψ
  have id ω : run1 (G ω) never loT t ψ = 2 * form fb A (G ω) t ψ ψ + (-1 * run1 A never loT t ψ +
      1 * run2 A (G ω) never (fun a ψ φ => fb a * qnorm (comb 1 φ (-1) ψ)) t ψ ψ) := by
    rw [← run2_snd (A := A) _ _ ψ, ← run2_fst (A := A) (B := G ω) _ _ _ ψ, ← run2_lin, ← Rat.one_mul (run2 _ _ _ (fun _ _ _ => _ + _) _ _ _),
      form, ← run2_lin]
    congr 1; funext a ψ φ
    have : ip φ ψ = ip ψ φ := lsum_congr fun _ _ => Rat.mul_comm ..
    simp only [loT, qn_comb, this]; grind
  have d0 : 0 ≤ μ.expect fun ω => run2 A (G ω) never (fun a ψ φ => fb a * qnorm (comb 1 φ (-1) ψ)) t ψ ψ :=
    expect_nonneg _ fun ω => run2_nonneg (fun a _ _ => Rat.mul_nonneg (fb01 a).1 (qn_nonneg _)) ..
  have d1 := expect_mono μ fun ω => run2_mono (A := A) (B := G ω) (St := never)
    (T := fun a ψ φ => fb a * qnorm (comb 1 φ (-1) ψ)) (T' := fun _ ψ φ => qnorm (comb 1 φ (-1) ψ)) (fun a ψ φ => by
      have := Rat.mul_le_mul_of_nonneg_right (fb01 a).2 (qn_nonneg (comb 1 φ (-1) ψ)); grind) t ψ ψ
  have p : 0 ≤ q * q * ε * qnorm ψ := Rat.mul_nonneg (Rat.mul_nonneg (sq_pos _) h0) (qn_nonneg ψ)
  simp only [id, expect_add, expect_mul_left, expect_const]
  rw [e0] at f1 f2
  constructor <;> grind

theorem hit_mixed (hG : Rare μ G A ε) (h0 : 0 ≤ ε) {t : Tr σ κ n d} {q c} (hq : QB t q) (hc : CB t c) (ψ) :
    μ.expect (fun ω => run1 (G ω) (Ne A (G ω)) hitT t ψ) ≤ (if c = 0 then 0 else 8 * ε * q * q + 2 * ε * c) * qnorm ψ := by
  split
  · next e => subst e; simp only [hit_zero hc, expect_const, Rat.zero_mul]; exact Rat.le_refl
  have h1 := hit_avg hG h0 hc ψ
  have h2 := dist_avg hG h0 (fun ω => Ne A (G ω)) hq ψ
  have k ω : run1 (G ω) (Ne A (G ω)) hitT t ψ ≤ 2 * run1 A (Ne A (G ω)) hitT t ψ +
      2 * run2 A (G ω) (Ne A (G ω)) (fun _ ψ φ => qnorm (comb 1 φ (-1) ψ)) t ψ ψ := by
    rw [← run2_snd (A := A) _ _ ψ, ← run2_fst (A := A) (B := G ω) _ _ _ ψ, ← run2_lin]
    refine run2_mono (fun a ψ φ => ?_) ..
    have a1 := qn_nonneg (comb 1 φ (-1) ψ)
    have a2 := qn_nonneg (comb 1 φ (-2) ψ)
    unfold hitT; split
    · rw [qn_comb] at *; grind
    · grind
  refine Rat.le_trans (expect_mono μ k) ?_
  simp only [expect_add, expect_mul_left]; grind

end Avg
open Avg

theorem o2h {μ : Prog Sig.empty Ω} {G : Ω → Orc σ κ n} {G0 ε} (hG : Rare μ G G0 ε)
    {B : CP S κ n m d Bool} {q c : Nat} (hB : B.Calls q c) (s ψ) :
    Close (μ.expect fun ω => runC H h (G ω) (G ω) B s ψ Kb) (runC H h G0 G0 B s ψ Kb)
      ((if c = 0 then 8 * ε * q * q else 16 * ε * q * q + 2 * ε * c) * qnorm ψ) := by
  have h0 := Avg.Rare.nonneg hG s
  have hq := tr_QB (H := H) (h := h) (A := G0) hB.1 s
  have h1 := pure_avg hG h0 hq ψ
  have h2 := hit_mixed hG h0 hq (tr_CB hB.2 s) ψ
  have a ω := sandwich (H := H) (h := h) (A := G0) (Gc := G ω) (Gq := G ω) (St := Ne G0 (G ω))
    (fun _ _ e => Classical.not_not.1 e) B s ψ
  have b ω := sandwich (H := H) (h := h) (A := G0) (Gc := G0) (Gq := G ω) (St := Ne G0 (G ω)) (fun _ _ _ => rfl) B s ψ
  simp only [runC_eq] at b
  have a1 := expect_mono μ fun ω => (a ω).1
  have a2 := expect_mono μ fun ω => (a ω).2
  have b1 := expect_mono μ fun ω => (b ω).1
  have b2 := expect_mono μ fun ω => (b ω).2
  rw [expect_add] at a2 b2
  rw [runC_eq G0]
  unfold Close at *
  split <;> next e => simp only [e, ite_true, ite_false] at h2; constructor <;> grind

theorem avgO2H : AvgO2H := by
  intro κ n m d Ω μ G E ε hε B q c hB
  obtain ⟨N, hN⟩ := expect_large μ fun ω => B.given (G ω)
  obtain ⟨N', hN'⟩ := probQROM_large (B.given E)
  obtain ⟨L, -, hL⟩ := exists_covers (N + N')
  rw [hN L (hL.mono (by omega)), hN' L (hL.mono (by omega))]
  have hG : Rare (σ := Unit) μ (fun ω => ans (G ω)) (ans E) ε := fun _ z => by
    have := hε z
    rw [prob_eq, expect_bind] at this
    simpa only [expect_pure, bne_iff_ne] using this
  have h0 := Avg.Rare.nonneg hG ()
  have hb : (0 : Rat) ≤ if c = 0 then 8 * ε * q * q else 16 * ε * q * q + 2 * ε * c := by
    have h1 := Rat.mul_nonneg h0 (sq_pos (q : Rat))
    have h2 := Rat.mul_nonneg h0 (Rat.natCast_nonneg (a := c))
    split <;> grind
  have k H := o2h (H := H) (h := roH H) hG hB () (qinit d)
  have r (H) (E : Cipher κ n) : (B.given E).run H (qinit d) b2r = runC H (roH H) (ans E) (ans E) B () (qinit d) Kb :=
    run_given ..
  have hn := Rat.mul_le_mul_of_nonneg_left (qn_qinit (d := d)) hb
  simp only [r, E0]
  constructor <;> rw [← Es_sub] <;> refine Es_le fun H => ?_
  · have := (k H).1; grind
  · have := (k H).2; grind

end Faest.QI

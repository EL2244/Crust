import Ml87.Glaze.Game.Proof.Generated.WireClosedViews
import Ml87.Glaze.Game.Proof.Generated.WireClosedParts
import Ml87.Glaze.Game.Proof.Generated.RunsRush
-- A copy of `Glaze.Game.Proof.Generated.WireClosed` at the constants of ML-DSA-87.
/-! # Key generation on signatures and a KEM: all choices made, counts, the figure, codes and a control -/
noncomputable section
namespace Glaze.Game.Generated
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open WireClosed

attribute [local irreducible] Law.Calls in
theorem closedWired_of (h₁ : Served) (h₂ : Provides) (h₃ : Seals) (h₄ : Unforged) : ClosedWired := by
  intro ρ row lt L Qa Qs q qM Γ n n' a s cap π _ C Qr R₀ _ U j A sub cnt B bound win
  obtain ⟨r, -, -, sp⟩ := written_specified row L (q := q + 2 ^ 30 * (2 * qM)) (qM := 2 * qM) a s cap
  obtain ⟨f, c₁, c₂, c₃, c₄, c₅, -⟩ := sp.caps
  have ready : Ready Γ (tried ρ) (guessed n') := ⟨⟨row, lt⟩, sp.sized, sp.rotation, ⟨unweighted_cut ρ L, checks_tried row L⟩, sp.covers,
    ⟨f, c₁, c₂, c₃, c₄, c₅, le_rfl⟩, cap, rfl⟩
  obtain ⟨i, hi⟩ : ∃ i, i ∉ C := by
    by_contra! all
    have := card_le_card ((eq_univ_iff_forall.2 all).ge.trans sub)
    rw [card_univ, Fintype.card_fin, U.2] at this
    omega
  have views : win = generated₆ (tried ρ) C n Qr R₀ R₀ A := by
    refine congrArg (Env.random laws₆).Pr (Views.same (plays hi A) ?_)
    rintro ⟨⟨x, sigs, M, σ⟩, g⟩ h
    simp only [forgedOn, le_refl, eq_true h]
  obtain ⟨a₃, c₃⟩ := h₃ Γ π _ C n Qr R₀ R₀ A row cnt
  have a₂ := h₂ Γ π R₀ C (client R₀ C (tried ρ) n Qr R₀ A)
  have a₄ := h₄ Γ _ C n' Qr R₀ R₀ U j _ ready sub c₃
  have chain {w a b p g l x y : ℝ} (e : w = a) (a₂ : a ≤ b + p) (a₃ : b ≤ g + l) (a₄ : g ≤ x + y) : w ≤ p + l + x + y := by linarith
  replace views := views.trans (h₁ Γ π _ C n Qr R₀ R₀ A)
  refine ⟨chain views a₂ a₃ a₄.1, fun o a key => Law.calls_mono (a₄.2 o a key) ?_⟩
  simp only [n', n, doubled, guessed, Numbers.proved, Numbers.total, Numbers.extracted, Numbers.realized, Numbers.calls]; omega

set_option exponentiation.threshold 600 in
theorem WireClosed.loss_le (n : Numbers) {R₀ N : ℕ} (hN : N ≤ 25) (hR : R₀ ≤ 2 ^ 40) (cap : (guessed (doubled n)).total ≤ 2 ^ 128) :
    wireLoss R₀ n N ≤ 1 / 2 ^ 75 := by
  have q : 2 * n.q + 2 ^ (N + 6) * n.qM ≤ 2 ^ 129 := by
    have := Nat.mul_le_mul_right n.qM (Nat.pow_le_pow_right two_pos (by omega) : 2 ^ (N + 6) ≤ 2 ^ 31)
    simp only [guessed, doubled, Numbers.total, Nat.reducePow] at cap this ⊢; omega
  replace q := (Nat.cast_le (α := ℝ)).2 q
  replace hR := (Nat.cast_le (α := ℝ)).2 hR
  replace hN := (Nat.cast_le (α := ℝ)).2 hN
  push_cast at q hR hN
  calc wireLoss R₀ n N ≤ 4 * 25 ^ 2 * 2 ^ 40 * 2 ^ 129 / 2 ^ 256 + (2 ^ 129) ^ 2 / 2 ^ 512 := by
        unfold wireLoss
        dsimp only
        gcongr
        exacts [hR.trans_eq (by norm_num), q.trans_eq (by norm_num), q.trans_eq (by norm_num)]
    _ ≤ _ := by norm_num

theorem wiredFigure : WiredFigure := by
  intro n R R₀ Qr N n' hN one hR cap qr qa
  have w := loss_le n hN hR cap
  have g := generationFigure n' R₀ N hN (hR.trans (by norm_num)) (cap.trans (by norm_num))
  replace cap := (Nat.cast_le (α := ℝ)).2 cap
  replace qr := (Nat.cast_le (α := ℝ)).2 qr
  replace qa := (Nat.cast_le (α := ℝ)).2 qa
  replace one := (Nat.cast_le (α := ℝ)).2 one
  push_cast at cap qr qa one
  have root {a b : ℝ} {k : ℕ} (x : ℝ) (h : x * 10 = k) (l : a ^ 10 ≤ 2 ^ k) (u : 2 ^ k ≤ b ^ 10) (hb : 0 ≤ b) :
      a ≤ (2 : ℝ) ^ x ∧ (2 : ℝ) ^ x ≤ b := by
    have e : ((2 : ℝ) ^ x) ^ 10 = 2 ^ k := by rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast]; norm_num [h]
    exact ⟨le_of_pow_le_pow_left₀ (by norm_num) (by positivity) (e ▸ l), le_of_pow_le_pow_left₀ (by norm_num) hb (e ▸ u)⟩
  have e₁ : (2 : ℝ) ^ (191.8 : ℝ) = 2 ^ 191 * 2 ^ (0.8 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_add two_pos]; norm_num
  have e₂ : (2 : ℝ) ^ (130.7 : ℝ) = 2 ^ 130 * 2 ^ (0.7 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_add two_pos]; norm_num
  have e₃ : (2 : ℝ) ^ (63.5 : ℝ) = 2 ^ 63 * 2 ^ (0.5 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_add two_pos]; norm_num
  have b₁ := (root (a := 1.74) (b := 2) (k := 8) 0.8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  have b₂ := (root (a := 1.62) (b := 2) (k := 7) 0.7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  have b₃ := (root (a := 1) (b := 1.415) (k := 5) 0.5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
  have t₁ : ((guessed n').total : ℝ) / 2 ^ (191.8 : ℝ) ≤ 2 ^ 128 / (2 ^ 191 * 1.74) := by rw [e₁]; gcongr; exact cap.trans_eq (by norm_num)
  have t₂ : (Qr : ℝ) / 2 ^ (130.7 : ℝ) ≤ 2 ^ 64 / (2 ^ 130 * 1.62) := by rw [e₂]; gcongr; exact qr.trans_eq (by norm_num)
  have t₃ : (n.Qa : ℝ) / 2 ^ 165 ≤ 2 ^ 72 / 2 ^ 165 := by gcongr; exact qa.trans_eq (by norm_num)
  have t₄ : ((guessed n').total : ℝ) / 2 ^ 198 ≤ 2 ^ 128 / 2 ^ 198 := by gcongr; exact cap.trans_eq (by norm_num)
  have t₅ : (R : ℝ) / (2 ^ 63 * 1.415) ≤ R / 2 ^ (63.5 : ℝ) := by rw [e₃]; gcongr
  have t₆ := mul_le_mul_of_nonneg_left (add_le_add (add_le_add t₁ t₂) t₃) (show (0 : ℝ) ≤ (1 + 2⁻¹ ^ 53) * R by positivity)
  refine (add_le_add (add_le_add w (g.trans t₄)) t₆).trans (le_trans ?_ t₅)
  norm_num
  linarith

theorem solverCalls_of (h : ClientCalls) : SolverCalls := by
  intro Γ π _ test C n Qr R R₀ A B
  refine ⟨fun i vk => after_closed _ fun z₀ => ?_, fun y x => after_closed _ fun z₀ => after_closed _ fun fresh => Law.calls_map.2 ?_⟩
  · refine (Law.calls_map (f := fun r : _ × _ × Option (Bytes × π.sig.Sig) => r.2.2.getD ([], default))).2 ?_
    refine calls_serve (h Γ π test C n Qr R R₀ A _ i).1 (fun x s => .map
      (calls_serving (c := fun | .sign l _ => l = i | _ => false) _ _ _ _ (fun j m => ?_) (fun _ _ => .pure _ _) x _)) _
    split
    · exact calls_closed ..
    · next e => exact .ite (.pure _ _) ((Prog.Calls.call_one _).mono (by simp [not_not.1 e]))
  · refine calls_serve (h Γ π test C n Qr R R₀ A _ y.2.2).2 (fun x s =>
      calls_serving (c := fun | .decaps l _ => l = y.2.2 | _ => false) _ _ _ _ (fun j m => calls_closed ..) (fun j c => ?_) x _) _
    split
    · next e => exact .map ((Prog.Calls.call_one _).mono (by simp [e]))
    · exact .pure _ _

theorem coded : Coded := fun ρ p _ _ =>
  let ⟨f, hf⟩ := exists_code (Party ρ × Item ρ); let ⟨g, hg⟩ := exists_code p.kem.CT
  ⟨⟨p, f, g, invFun g, hf, leftInverse_invFun hg⟩, rfl⟩

theorem needsSignatures : NeedsSignatures := fun Γ π _ test n Qr R R₀ M all => by
  have look (b) (T : Tab (Hashes₆ Γ)) : Runs.Sat (ro laws₆) (call (.inl (.inl (.inl b)))) T fun o T' => True ∧
      Runs.Keeps (fun z => T (.inl (.inl z))) (fun z => T' (.inl (.inl z))) ∧ T' (.inl (.inl (.inl b))) = some o :=
    Runs.sat_call.2 fun r hr => ⟨trivial, fun _ _ e => (Runs.ro_keeps hr).1 _ _ e, (Runs.ro_keeps hr).2.1⟩
  have wins (T) : Runs.Sat (ro laws₆) ((modelOn test _ _ _ R₀ n.Qa n.Qs Qr).game ∅ (forgedOn (fun _ vk m s => pure (π.checks vk m s)) R)
      (pretender (π := π) M)) T fun b _ => b := by
    refine Runs.sat_bind.2 (Runs.sat_true.bind fun ⟨pub, state, shared⟩ T _ => Runs.sat_serve.2 ?_)
    refine Runs.sat_forge (Γ := Γ) (tab := fun z : Config (scheme₆ π test) × Tab (Hashes₆ Γ) => fun y => z.2 (.inl (.inl y)))
      (I := fun z => z.1.log.events = []) (fun b s i => Runs.sat_under.2 (Runs.sat_map.2 ((look b s.2).mono fun _ _ c => ⟨i, c.2⟩)))
      (by simp) fun c z e zero => Runs.sat_pure.2 ?_
    refine (Runs.gives_each fun _ => Runs.sat_pure.2 ⟨rfl, rfl⟩).bind fun _ _ ⟨ok, same⟩ => ?_
    subst ok same
    refine (Runs.sat_accepts (Γ := Γ) (tab := fun T : Tab (Hashes₆ Γ) => fun y => T (.inl (.inl y))) (I := fun _ => True)
      (fun b T _ => look b T) trivial ?_ zero).bind fun _ _ ok => Runs.sat_pure.2 ⟨ok, fun _ => all .., ?_, fun i run q ⟨_, _, m⟩ => ?_⟩
    · rw [Public.pk, PK.of]
      funext i; simp [high_form, modpm]
    · simp [numbered, unsigned, e]
    · simp [e] at m
  rw [generated₆, Env.Pr, Env.law_true]
  refine (congrArg ENNReal.toReal ?_).trans ENNReal.toReal_one
  exact (mean_congr _ fun T _ => (mean_congr _ fun r hr => ind_pos (wins T r hr)).trans (mean_const ..)).trans (mean_const ..)

end Glaze.Game.Generated

import MoulinUnaided.Proof.OneKey.Split
import MoulinUnaided.Proof.OneKey.Plan
import MoulinUnaided.Proof.EngineWire.WholeBoard
import Moulin.IdealSigner.Proof.Top
/-! # The claims under one key, from their parts -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.OneKey
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open IdealSigner (Oracle)
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ} {T : Tools (Z.setup C R)} {L : EngineWire.Limits} {n : ℕ}

theorem seat_card {t a i} (h : seat (Z := Z) (C := C) (R := R) t a = some i) : Z.card i = a := by
  have {S : Finset (Fin Z.n)} (h : Z.member S a = some i) : Z.card i = a := (Finset.mem_filter.1 (Finset.mem_of_min (s := S.filter (Z.card · = a)) h)).2
  exact this h
theorem keyFor_ends (k a b a' b') (h : a ≤ b) (h' : a' ≤ b') (e : keyFor T (k, a, b) = keyFor T (k, a', b')) : a = a' ∧ b = b' := by
  have ends (a b) : (keyFor T (k, a, b)).elim (fun x => ({Z.card x.2.1, Z.card x.2.2} : Set ℕ)) (fun x => {x.2.1, x.2.2}) = {a, b} := by
    unfold keyFor
    rcases e₁ : seat (C := C) (R := R) (Z := Z) k.2 a with _ | i <;> rcases e₂ : seat (C := C) (R := R) (Z := Z) k.2 b with _ | j <;>
      simp only [Sum.elim_inl, Sum.elim_inr]
    rw [← seat_card e₁, ← seat_card e₂]
    rcases le_total i j with c | c
    exacts [by rw [min_eq_left c, max_eq_right c], by rw [min_eq_right c, max_eq_left c, Set.pair_comm]]
  rcases Set.pair_eq_pair_iff.1 ((ends a b).symm.trans (e ▸ ends a' b')) with c | c <;> omega
variable (A : Player Q T L n (Forgery τ))
theorem random_le (hB : OnBoard) {s} (hs : s ≤ 2 ^ 72) (B : Budget (τ := τ) _ T.suite (lifted A) s (2 ^ 180) 2) : random A ≤
    (Env.random Oracle.law).Pr (aside (fun _ => unif _) (EngineWire.wholeGame T.wider (rules n) L (after Q Z C R) (lower A))) +
      collision (.random Oracle.law) (fun y => pure (T.hash y)) (toHash' A) + 1 / 2 ^ 149 := by
  let E := Env.random Oracle.law
  let E' := tabled E (EngineWire.Handle (Z.setup C R) × Early (Z.setup C R)) ((Octets 32 × Engine.Dealt) × EngineWire.Pad)
  let D := openGame (board Q T L n) C (logged ((board Q T L n).unanswered 4)) (lifted A)
  let v₀ : T.suite.View := ((⟨0, .keygen ⟨0, ∅, 0⟩, none, []⟩, ∅), [])
  have e : game ((board Q T L n).unanswered 4) A = (D.via (renamed Sum.inl fun y => (keyFor T y.1, T.suite.hashed y.2))).via mix := by
    rw [via_via]; exact congrArg D.via (funext fun y => by rcases y with (_ | _) | _ <;> rfl)
  have a : random A ≤ E'.Pr (aside (fun _ => unif T.suite.Stream) (D.via (through fun y => (keyFor T y.1, T.suite.hashed y.2)))) := by
    rw [random, e]; exact (mix_le E _).trans (renamed_le E Sum.inl_injective _ D)
  have b := digests_le (τ := τ) (Γ := T.suite) E' (keyFor T) keyFor_ends (open_stray (τ := τ) _ _ _ _ : D.Calls _ 0) v₀
  have c := core_le (τ := τ) E' (board Q T L n) C (logged ((board Q T L n).unanswered 4)) B
  have d := (hB Q Z C R T L n A E').trans_eq (pr_tabled E _)
  have g : guesses (τ := τ) T.suite s (2 ^ 180) 2 ≤ 1 / 2 ^ 149 := by
    have card (n : ℕ) : Fintype.card (Octets n) = 2 ^ (8 * n) := by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_mul]; rfl
    exact figure τ rounds T.suite _ _ _ (card 32) (card 64) (card 64) le_rfl (Nat.le_of_ble_eq_true rfl) hs le_rfl
  have r : collision E' (fun v => pure (T.suite.digest v)) (toCollision (τ := τ) D v₀) ≤ collision E (fun y => pure (T.hash y)) (toHash' A) := by
    refine (running _ _ _ _ _ _ E' T.later.hash readView (toCollision (τ := τ) D v₀) readView_injective).trans ?_
    rw [collision_eq, collision_eq, toHash', Functor.map_map, Functor.map_map, pr_map_tabled]
    exact E.pr_mono_map _ fun p _ h => ⟨fun q => h.1 (Sum.inr.inj q), T.bytes.injective h.2⟩
  exact (a.trans (b.trans (add_le_add (c.trans (add_le_add d g)) r))).trans_eq (add_right_comm ..)
theorem total_mono {m q} {x y : ℝ} (h : x ≤ y) : total A m q x ≤ total A m q y := by
  have : Engine.factor n * x ≤ Engine.factor n * y := mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
  simp only [total, mul_add]; linarith
theorem toScheme (hB : OnBoard) (hA : Asking) (hS : JoinedWhole.ToScheme) : ToScheme := fun Q Z C R T L n A k s m w p b ok => by
  have a := random_le A hB b.caps.1 (hA Q Z C R T L n A k s m w p b).2
  have c := hS Q Z C R T.engine T.wider L n (lower A) m (w + p) ok (hA Q Z C R T L n A k s m w p b).1
  have d : collision (.random Oracle.law) (fun y => pure (T.engine.hash y)) (EngineWire.toHash (after Q Z C R) (EngineWire.openParts (rules n) L
      (after Q Z C R) (EngineWire.drawingParts T.wider (lower A)))) ≤ collision (.random Oracle.law) (fun y => pure (T.hash y)) (toHash A) :=
    collision_map _ T.hash Sum.inl_injective _
  have sum {r P P₁ X c₁ c₁' c₂ g e : ℝ} (a : r ≤ P + c₂ + e) (c : P₁ ≤ X + (P₁ - P + c₁ + g)) (d : c₁ ≤ c₁') : r ≤ X + (c₁' + c₂) + g + e := by
    linarith
  exact sum a c d
theorem scheme_le (hN : Counted) (hC : MoulinUnaided.Secure) {k s m w p α} (b : Bounded A k s m w p) (hQ : Q.names = 1)
    (hα : IdealSigner.Range Q.signer α) (le : k + 558 * (5 * s + 2 * m) ≤ 2 ^ 256) :
    MoulinUnaided.forgery Q C (reduce A) ≤ IdealSigner.bound Q.resharings Q.attempts α (IdealSigner.toLattices Q.signer (reduction Q C (reduce A))) +
      Q.extra k (5 * s + 2 * m) ∧ MoulinUnaided.forgery Q C (reduce A) ≤ IdealSigner.bound Q.resharings Q.attempts α
        (IdealSigner.toForgery Q.signer (reduction Q C (reduce A)) + hashed k (5 * s + 2 * m) / 2 ^ 512) + Q.extra k (5 * s + 2 * m) := by
  have c : (∀ i, Law.Calls Move.isOracle (reduce A i) k) ∧ Sends Move.isOracle (reduce A) (5 * s + 2 * m) := hN Q Z C R T L n A k s m w p b
  generalize reduce A = B at c ⊢
  exact hC Q C B α k _ ⟨hQ, hα, c.1, c.2, le⟩
theorem random_total (hS : ToScheme) {k s m w p x} (b : Bounded A k s m w p) (ok : Z.Ok C) (h : MoulinUnaided.forgery Q C (reduce A) ≤ x) :
    random A ≤ total A m (w + p) x := (hS Q Z C R T L n A k s m w p b ok).trans (total_mono A h)
theorem secure (hS : ToScheme) (hN : Counted) (hC : MoulinUnaided.Secure) : Secure := fun Q Z C R T L n A k s m w p b α ok hQ hα le => by
  obtain ⟨h₁, h₂⟩ := scheme_le A hN hC b hQ hα le
  have e : forgery A = random A + prfTerm A := by unfold forgery chance random prfTerm prfMany; ring
  exact ⟨e.trans_le (add_le_add_left (random_total A hS b ok h₁) _), e.trans_le (add_le_add_left (random_total A hS b ok h₂) _)⟩
theorem tiny : (1 : ℝ) / 2 ^ 4000 ≤ 1 / 2 ^ 400 := one_div_pow_le_one_div_pow_of_le one_le_two (by omega)
set_option exponentiation.threshold 600 in
theorem figure_of (hS : ToScheme) (hN : Counted) (hC : MoulinUnaided.Secure) (hs : JoinedReal.Small) : Figure :=
    fun Q Z C R T L n A k s m w p b ok ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, _⟩ => by
  have hs' := b.caps.1
  have h := scheme_le A (α := 4096) hN hC b h1 ⟨h4, by show 8 * Q.batches ≤ _; omega, by norm_num, by norm_num⟩ (by omega)
  generalize hM : 5 * s + 2 * m = M at h
  have M' : (M : ℝ) ≤ 2 ^ 75 := by exact_mod_cast (by omega : M ≤ 2 ^ 75)
  have k' : (k : ℝ) ≤ 2 ^ 180 := by exact_mod_cast h7
  have e0 : (0 : ℝ) ≤ hashed k M - 1 := by unfold hashed; have : (0 : ℝ) ≤ k + 462 * M + 64 * (96 * M) := by positivity
                                           linarith
  have e1 : hashed k M ≤ 2 ^ 181 := by unfold hashed; linarith
  have e3 : 0 ≤ Q.checks ∧ Q.checks ≤ (2 + 3 * 2 ^ 22 + 2 * 2 ^ 55 + 2 ^ 60) / (Moulin.P : ℝ) ^ 3 := by
    have a : (Q.resharings : ℝ) ≤ 2 ^ 22 := by exact_mod_cast h2
    have b : (Q.batches : ℝ) ≤ 2 ^ 55 := by exact_mod_cast h3
    have c : (Q.attempts : ℝ) ≤ 2 ^ 60 := by exact_mod_cast h4
    rw [Caps.checks, h1]; exact ⟨by positivity, div_le_div_of_nonneg_right (by push_cast; linarith) (by positivity)⟩
  have e4 : hashed k M * (hashed k M - 1) / 2 / 2 ^ 512 ≤ 2 ^ 181 * 2 ^ 181 / 2 / 2 ^ 512 := by gcongr; linarith
  have x0 : 0 ≤ Q.extra k M := add_nonneg (by have : 0 ≤ hashed k M := by linarith
                                              positivity) e3.1
  have x1 : Q.extra k M + 1 / 2 ^ 137 ≤ 1 / 2 ^ 71 := (add_le_add_left (add_le_add e4 e3.2) _).trans (by norm_num [Moulin.P])
  have card : Fintype.card T.engine.Tag = 2 ^ 256 := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, show (256 : ℕ) ^ 32 = (2 ^ 8) ^ 32 from rfl, ← pow_mul]
  obtain ⟨s1, s2, s3⟩ := hs _ T.engine L n m (w + p) _ h6 h5 card h8 h9 x1
  have f0 : 0 ≤ Engine.factor n := (Real.exp_pos _).le
  have one : MoulinUnaided.forgery Q C (reduce A) - Q.extra k M ≤ 1 := (sub_le_self _ x0).trans (Env.pr_le_one ..)
  have fin {Y W : ℝ} (y0 : 0 ≤ Y + 1 / 2 ^ 4000) (hW : Y + 1 / 2 ^ 4000 ≤ W)
      (hY : MoulinUnaided.forgery Q C (reduce A) ≤ IdealSigner.bound Q.resharings Q.attempts 4096 Y + Q.extra k M) :
      random A ≤ lattices A + collisions A + 1.03 * W ^ (0.9978 : ℝ) + 1 / 2 ^ 68 := by
    have u := IdealSigner.bound_figure h2 h4 one y0 hW (by linarith)
    have w0 : 0 ≤ W ^ (0.9978 : ℝ) := Real.rpow_nonneg (y0.trans hW) _
    have v := random_total A hS b ok (x := 1.02 * W ^ (0.9978 : ℝ) + (Q.extra k M + 1 / 2 ^ 137)) (by linarith)
    have z : Engine.factor n * (1.02 * W ^ (0.9978 : ℝ)) ≤ 1.03 * W ^ (0.9978 : ℝ) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right s2 (by norm_num)).trans (by norm_num)) w0
    simp only [total, lattices, mul_add, mul_sub] at v s1 ⊢
    linarith
  have t0 : 0 ≤ IdealSigner.toForgery Q.signer (reduction Q C (reduce A)) := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have t1 : hashed k M / 2 ^ 512 + 1 / 2 ^ 4000 ≤ 1 / 2 ^ 300 :=
    (add_le_add (div_le_div_of_nonneg_right e1 (by positivity)) tiny).trans (by norm_num)
  have t2 : 0 ≤ hashed k M / 2 ^ 512 := div_nonneg (by linarith) (by positivity)
  exact ⟨s3, fin (IdealSigner.positive _ _) le_rfl h.1, fin (add_nonneg (add_nonneg t0 t2) (by positivity)) ((add_assoc ..).trans_le (add_le_add_right t1 _)) h.2⟩
end MoulinUnaided.OneKey

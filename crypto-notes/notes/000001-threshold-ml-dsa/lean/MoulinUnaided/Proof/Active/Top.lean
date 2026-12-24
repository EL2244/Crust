import MoulinUnaided.Proof.Active.Split
import MoulinUnaided.Proof.Active.Clash
/-! # The claims under an active network, from their parts -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.Active
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open OneKey (Tools Stream tiny)
open EngineWire (Limits naming compileParts)
open IdealSigner (Oracle)
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ} {T : Tools (Z.setup C R)} {L : Limits} {n : ℕ} {K₀ X : Type} {κ : Capsule K₀} {σ : Slots}
  [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀] (party : Fin σ.U → Fin Z.n)
  (F₀ : K₀ → Half κ σ (KeyChain.Context (plan T) κ σ X) → Octets 32) (Ψ : MadeKeys.Storing T) (A : Player Q T L n κ σ X (Forgery τ))

omit [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀] in
attribute [local irreducible] Engine.crs EngineWire.matrix Common.each in
theorem read_fits (hF : EngineWire.Forgets) {RX : X → Type} (B : Beside (heard Q T L n) T.suite RX (Forgery τ))
    (hB : ∀ w, (B w).Calls (Sum.elim (realMoves (τ := τ) (fun y => stray (T := T) (.inl (.inl y))) false fun _ => false) fun _ => false) 0) :
    (readGame (board Q T L n) C (logged ((board Q T L n).unanswered 4)) B).Calls
      (Sum.elim (Sum.elim (fun y => stray (T := T) (.inl (.inl y))) fun _ => false) fun _ => false) 0 := by
  let o : Ora (Z.setup C R) → Bool := fun y => stray (T := T) (.inl (.inl y))
  have inn {β : Type} (p : Prog Oracle Oracle.Answer β) : (inner (G := Z.setup C R) p).Calls o 0 :=
    Prog.Calls.via (o := fun _ => false) (k := 0) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) (.none p 0)
  refine read_calls (τ := τ) (o := o) _ C _ _ ?_ (fun a w => ?_) (fun i k x c s => ?_) (fun bad c y z => ?_) hB
  · refine Prog.Calls.bind (a := 0) (b := 0) (Prog.Calls.bind (a := 0) (b := 0) ?_ fun _ _ => trivial) fun _ => trivial
    exact Prog.Calls.via (o := fun _ => false) (k := 0) (fun x => by cases x <;> first | trivial | exact fun _ => trivial) (.none _ 0)
  · exact Prog.Calls.bind (a := 0) (b := 0) (Prog.Calls.bind (a := 0) (b := 0) (inn _) fun _ => trivial) fun _ => trivial
  · exact Prog.Calls.via (o := fun _ => false) (k := 0) (fun y => by rcases y with (_ | _) | _ <;> exact ⟨le_rfl, fun _ => trivial⟩) (.none _ 0)
  · rcases y with _ | _ | _ | y
    · exact (inn _).map
    · trivial
    · trivial
    · refine .ite trivial (Prog.Calls.map (Prog.Calls.serve (k := 1) (m := 0) (fun x w => ?_) (hF _ _ _ _ _ _ _ y _).2 _))
      rcases x with x | x
      exacts [inn _, ⟨(one_mul _).ge, fun _ => trivial⟩]
attribute [local irreducible] readGame in
theorem no_stray (hR : Readers) (hF : EngineWire.Forgets) :
    (readGame (board Q T L n) C (logged ((board Q T L n).unanswered 4)) (declaring party F₀ A)).Calls stray 0 := by
  refine (Prog.Calls.or (read_fits hF (declaring party F₀ A) fun w => ?_) ((hR τ _ _ _ _ _ _ _ _ _ C _).2 _)).of_le (by rintro ((_ | _) | _) <;> simp [stray])
  refine .sample_bind fun v => Prog.Calls.map (Prog.Calls.serve (k := 1) (m := 0)
    (o := Sum.elim (realMoves (τ := τ) (fun y => stray (T := T) (.inl (.inl y))) false fun _ => false) fun _ => false) (fun y U => ?_)
    (Prog.Calls.via (o := fun _ => false) (k := 0) (fun y => ?_) (.none _ 0)) _)
  · rcases y with y | (_ | _ | ⟨j, c, x⟩) | ⟨s, a, u, c⟩
    · exact ⟨(one_mul _).ge, fun _ => trivial⟩
    · trivial
    · trivial
    · simp only [within, dealer, via_map, public_via', KeyChain.publicSide, byOrigin, Suite.lookup]
      cases Channels.slotOf (fun s => (v.2 s).1) j c none; · trivial
      simp only [Option.elim]; split; exacts [trivial, fun _ => trivial]
    · simp only [within, dealer]; split_ifs; exacts [⟨le_rfl, fun _ => trivial⟩, trivial, trivial]
  · rcases y with (_ | _ | _ | ⟨_, _ | _⟩) | _ <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | trivial
omit [AddCommGroup (Octets 32)] in
attribute [local irreducible] Prog.Same layout handed redrawn Engine.crs compileParts in
theorem net_le (hG : Gives) (hT : Translates) (ok : Z.Ok C) {Γ : EngineWire.Suite (Z.setup C R)}
    (B : EngineWire.Asker (rest Q Z C R).face Γ (Forgery τ)) : let ν := naming L (Z.setup C R)
    (Engine.Shared.game ν (rules n) (after Q Z C R)).chance (compileParts L B) ≤
      Engine.Shared.trapdoorTerms ν (rules n) (drawn Q Z C R) (compileParts L B) + Engine.soundnessError n + Engine.factor n *
        (Engine.Shared.hidingTerms ν (rules n) (drawn Q Z C R) (compileParts L B) + MoulinUnaided.forgery Q C (JoinedReal.reduceParts L n B)) := by
  have e := drawn_same (Q := Q) (R := R) hG ok
  have := JoinedReal.sharedDrawn _ (draw Q Z C R) (rules n) (naming L _) (compileParts L B) (setup_ok ok) (EngineWire.names _ L (setup_ok ok))
    (rules_ok n) (draw_right hG ok)
  refine ((JoinedReal.shared_eq (after Q Z C R) _ e ..).symm.trans_le this).trans ?_
  exact add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_right
    ((ideal_eq (after Q Z C R) _ e _).trans_le (hT Q Z C R _ ok)) _) (Real.exp_pos _).le) _
omit [AddCommGroup (Octets 32)] in
theorem card_octets (n : ℕ) : Fintype.card (Octets n) = 2 ^ (8 * n) := by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_mul]; rfl
omit [AddCommGroup (Octets 32)] in
attribute [local irreducible] game collisions Crossed.terms Crossed.faults compileParts Crossed.judged readGame Channels.Apart.game Apart.simulator
  EngineWire.Named.game EngineWire.Apart.guarded Env.Pr JoinedReal.reduceParts alone declaring in
theorem toScheme (hK : Crossed.Claim) (hR : Readers) (hF : EngineWire.Forgets) (hW : Apart.Realizes) (hB : OnBoard) (hA : Asking)
    (hE : EngineWire.Apart.Compiles) (hG : Gives) (hT : Translates) : ToScheme := by
  intro Q Z C R T L n K₀ X κ σ _ _ _ party F₀ Ψ A k s m w p d₀ b ok inj
  obtain ⟨quiet, bud, asks⟩ := hA Q Z C R T L n K₀ X κ σ party F₀ Ψ A k s m w p d₀ b
  have a := hK _ _ _ _ _ _ _ (plan T) κ σ party F₀ Ψ.prf (flat T) (game ((board Q T L n).unanswered 4) A) (.random Oracle.law) inj
    (.inr (.pad, 0, 0, (⟨0, .keygen ⟨0, ∅, 0⟩, none, []⟩, ∅), []))
  have c := clash_le party F₀ A
  have d := ((((((judged_same party F₀ ((board Q T L n).unanswered 4) A).serve Crossed.marking ⟨fun _ => False, fun _ => False, False⟩).map
    fun r => r.1 ∧ ¬ r.2.late).serve (keeps fun _ => unif Stream) fun _ => none).map Prod.fst).pr (.random Oracle.law)).trans_le
    (split_le _ (no_stray party F₀ A hR hF))
  rw [← alone_eq] at d
  have e := hW τ _ _ _ _ _ _ (board Q T L n) (env _) C (watched Q T L n) _ _ _ _ bud
  have f := (hB Q Z C R T L n _ (env _) quiet).trans_eq (env_timely (T := T) _)
  have g := hE _ _ (rest Q Z C R) (rules n) T.engine T.wider L _ _ _ (setup_ok ok) (rules_ok n) JoinedReal.blind asks
  have h := net_le (L := L) (n := n) hG hT ok (plainly party F₀ A)
  have u : guesses (τ := τ) T.suite s (2 ^ 180) 2 ≤ 1 / 2 ^ 149 :=
    figure τ rounds T.suite _ _ _ (card_octets 32) (card_octets 64) (card_octets 64) le_rfl (Nat.le_of_ble_eq_true rfl) b.caps.1 le_rfl
  have t : (Fintype.card (Octets 32) : ℝ) = 2 ^ 256 := by rw [card_octets]; norm_num
  have sum {r P c c' k₁ k₂ P₁ P₂ P₃ N Y u u' s m g t : ℝ} (a : r ≤ P + c + k₁ + k₂) (c₁ : c ≤ c') (d : P ≤ P₁) (e : P₁ ≤ P₂ + u + s / t)
    (f : P₂ ≤ P₃) (g₁ : P₃ ≤ N + g + 256 * m / t) (h : N ≤ Y) (u₁ : u ≤ u') : r ≤ Y + g + u' + (s + 256 * m) / t + c' + (k₁ + k₂) := by
    rw [add_div]; linarith
  unfold total keyTerms
  rw [← t]
  exact sum a c d e f g h u
omit [AddCommGroup (Octets 32)] in
theorem scheme_le (hC : MoulinUnaided.Secure) (B : Adversary (scheme Q) (Forgery τ)) {k M α} (c : ∀ i, Law.Calls Move.isOracle (B i) k)
    (c' : Sends Move.isOracle B M) (hQ : Q.names = 1) (hα : IdealSigner.Range Q.signer α) (le : k + 558 * M ≤ 2 ^ 256) :
    MoulinUnaided.forgery Q C B ≤ IdealSigner.bound Q.resharings Q.attempts α (IdealSigner.toLattices Q.signer (reduction Q C B)) + Q.extra k M ∧
      MoulinUnaided.forgery Q C B ≤ IdealSigner.bound Q.resharings Q.attempts α
        (IdealSigner.toForgery Q.signer (reduction Q C B) + hashed k M / 2 ^ 512) + Q.extra k M := hC Q C B α k _ ⟨hQ, hα, c, c', le⟩
theorem total_mono {s m q} {x y : ℝ} (h : x ≤ y) : total party F₀ Ψ A s m q x ≤ total party F₀ Ψ A s m q y := by
  have : Engine.factor n * x ≤ Engine.factor n * y := mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
  simp only [total, mul_add]; linarith
omit [AddCommGroup (Octets 32)] in
attribute [local irreducible] reduce forgery total Law.Calls Sends MoulinUnaided.forgery reduction in
theorem secure (hS : ToScheme) (hN : Counted) (hC : MoulinUnaided.Secure) : Secure := by
  intro Q Z C R T L n K₀ X κ σ _ _ _ party F₀ Ψ A k s m w p d₀ b α ok inj hQ hα le
  obtain ⟨c, c', -⟩ := hN Q Z C R T L n K₀ X κ σ party F₀ Ψ A k s m w p d₀ b
  obtain ⟨h₁, h₂⟩ := scheme_le (C := C) hC _ c c' hQ hα le
  have e := hS Q Z C R T L n K₀ X κ σ party F₀ Ψ A k s m w p d₀ b ok inj
  exact ⟨e.trans (total_mono party F₀ Ψ A h₁), e.trans (total_mono party F₀ Ψ A h₂)⟩
omit [AddCommGroup (Octets 32)] in
attribute [local irreducible] reduce forgery Law.Calls Sends reduction collisions Crossed.terms Crossed.Hard Crossed.faults game plainly compileParts in
set_option exponentiation.threshold 600 in
theorem figure_of (hS : ToScheme) (hN : Counted) (hC : MoulinUnaided.Secure) (hs : JoinedReal.Small) (hP : Crossed.Priced) (hF : Crossed.Numbers) : Figure := by
  intro Q Z C R T L n K₀ X κ σ _ _ _ party F₀ Ψ A k s m w p d₀ b ε ε' ok inj ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, _⟩ hn hf hγ e0' e1' hard
  have hs' := b.caps.1
  obtain ⟨c, c', -⟩ := hN Q Z C R T L n K₀ X κ σ party F₀ Ψ A k s m w p d₀ b
  have h := scheme_le (C := C) (α := 4096) hC _ c c' h1 ⟨h4, by show 8 * Q.batches ≤ _; omega, by norm_num, by norm_num⟩ (by omega)
  have v₀ := hS Q Z C R T L n K₀ X κ σ party F₀ Ψ A k s m w p d₀ b ok inj
  have kf := (hF _ κ σ _ hγ).2 hn hf le_rfl
  have kt := (hP _ _ _ _ _ _ _ (plan T) κ σ party F₀ Ψ.prf (flat T) _ _ ε ε' hard).trans
    (mul_le_mul_of_nonneg_right (show (σ.n : ℝ) ≤ 2 ^ 38 by exact_mod_cast hn) (by positivity))
  have sm : ((s : ℝ) + 256 * m) / 2 ^ 256 ≤ 1 / 2 ^ 170 := by
    have a : (s : ℝ) ≤ 2 ^ 72 := by exact_mod_cast hs'
    have b : (m : ℝ) ≤ 2 ^ 72 := by exact_mod_cast h8
    exact (div_le_div_of_nonneg_right (add_le_add a (mul_le_mul_of_nonneg_left b (by norm_num))) (by positivity)).trans (by norm_num)
  generalize hM : 5 * s + 2 * m = M at h
  have M' : (M : ℝ) ≤ 2 ^ 75 := by exact_mod_cast (by omega : M ≤ 2 ^ 75)
  have k' : (k : ℝ) ≤ 2 ^ 180 := by exact_mod_cast h7
  have e0 : (0 : ℝ) ≤ hashed k M - 1 := by
    unfold hashed; have : (0 : ℝ) ≤ k + 462 * M + 64 * (96 * M) := by positivity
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
  have x1 : Q.extra k M + 1 / 2 ^ 130 ≤ 1 / 2 ^ 71 := (add_le_add_left (add_le_add e4 e3.2) _).trans (by norm_num [Moulin.P])
  obtain ⟨s1, s2, s3⟩ := hs _ T.engine L n m (w + p) _ h6 h5 (card_octets 32) h8 h9 x1
  have f1 : 1 ≤ Engine.factor n := Real.one_le_exp (by positivity)
  have one : MoulinUnaided.forgery Q C (reduce party F₀ A) - Q.extra k M ≤ 1 := (sub_le_self _ x0).trans (Env.pr_le_one ..)
  have fin {Y W : ℝ} (y0 : 0 ≤ Y + 1 / 2 ^ 4000) (hW : Y + 1 / 2 ^ 4000 ≤ W)
      (hY : MoulinUnaided.forgery Q C (reduce party F₀ A) ≤ IdealSigner.bound Q.resharings Q.attempts 4096 Y + Q.extra k M) :
      forgery party F₀ Ψ A ≤ 2 ^ 38 * (ε + 3 * ε') + lattices party F₀ A + collisions party F₀ A + 1 / 2 ^ 68 + 1.03 * W ^ (0.9978 : ℝ) := by
    have u := IdealSigner.bound_figure h2 h4 one y0 hW (by linarith)
    have w0 : 0 ≤ W ^ (0.9978 : ℝ) := Real.rpow_nonneg (y0.trans hW) _
    have v := v₀.trans (total_mono party F₀ Ψ A (y := 1.02 * W ^ (0.9978 : ℝ) + (Q.extra k M + 1 / 2 ^ 137)) (by linarith))
    have z : Engine.factor n * (1.02 * W ^ (0.9978 : ℝ)) ≤ 1.03 * W ^ (0.9978 : ℝ) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right s2 (by norm_num)).trans (by norm_num)) w0
    have g : Engine.factor n * (1 / 2 ^ 137) + (1 / 2 ^ 170 + 1 / 2 ^ 134) ≤ Engine.factor n * (1 / 2 ^ 130) := by
      have : (1 : ℝ) / 2 ^ 170 + 1 / 2 ^ 134 ≤ 1 * (1 / 2 ^ 130 - 1 / 2 ^ 137) := by norm_num
      nlinarith [mul_le_mul_of_nonneg_right f1 (show (0 : ℝ) ≤ 1 / 2 ^ 130 - 1 / 2 ^ 137 by norm_num)]
    simp only [total, lattices, keyTerms, mul_add, mul_sub] at v s1 kt ⊢
    linarith
  have t0 : 0 ≤ IdealSigner.toForgery Q.signer (reduction Q C (reduce party F₀ A)) := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have t1 : hashed k M / 2 ^ 512 + 1 / 2 ^ 4000 ≤ 1 / 2 ^ 300 :=
    (add_le_add (div_le_div_of_nonneg_right e1 (by positivity)) tiny).trans (by norm_num)
  have t2 : 0 ≤ hashed k M / 2 ^ 512 := div_nonneg (by linarith) (by positivity)
  exact ⟨s3, fin (IdealSigner.positive _ _) le_rfl h.1, fin (add_nonneg (add_nonneg t0 t2) (by positivity)) ((add_assoc ..).trans_le (add_le_add_right t1 _)) h.2⟩
omit [AddCommGroup (Octets 32)] in
theorem sizes : Sizes := by unfold Sizes; norm_num
end MoulinUnaided.Active

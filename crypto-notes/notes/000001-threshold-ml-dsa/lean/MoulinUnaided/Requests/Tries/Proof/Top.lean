import MoulinUnaided.Requests.Tries.Proof.Kept
import MoulinUnaided.Requests.Tries.Proof.Counts
import MoulinUnaided.Requests.Many.Proof.Top
/-! # The claims on lists and many tries, from their parts -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.Requests.Tries
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open MoulinUnaided.Lists (τ' rounds' State lists)
open Active hiding Ora inner
open OneKey (tiny)
open EngineWire (Limits naming compileParts)
open IdealSigner (Oracle)
variable {G : ℕ} {Q : Caps} {Z : Members} {C : Finset ℕ} {R n : ℕ} {T : Tools (Z.setup C R)} {L : Limits}

/-! ## The engine's network over the game with many keys -/
theorem blind : EngineWire.Blind (entering G Q Z C R) := fun v e y w => by
  have key (sh) (i) : (Z.member e.t.new i).elim 0 (fun j => dealtOf e.t sh (if j ∈ e.t.new then e.given j else y j)) =
      (Z.member e.t.new i).elim 0 fun j => dealtOf e.t sh (e.given j) := by
    cases h : Z.member e.t.new i with
    | none => rfl
    | some j => exact congrArg (dealtOf e.t _) (if_pos (Finset.mem_filter.1 (Finset.mem_of_min h)).1)
  have : handed v { e with given := fun j => if j ∈ e.t.new then e.given j else y j } = handed v e := by simp only [handed, key]
  simp only [this]
theorem compiles (ok : Z.Ok C) (A : EngineWire.Apart.Cutter (rest Q Z C R).face T.engine (Forgery τ')) {m q} (hA : EngineWire.Apart.Asks A m q) :
    EngineWire.Apart.chance T.wider (rules n) L (after G Q Z C R) A ≤ (Engine.Shared.game (naming L _) (rules n) (after G Q Z C R)).chance
      (compileParts L (EngineWire.Apart.guarded T.wider A)) + EngineWire.guesses T.engine m q + 256 * m / Fintype.card T.engine.Tag :=
  (congrArg (fun t : Σ F : Engine.Face (Z.setup C R), Engine.After F (Forgery τ') => ∀ A : EngineWire.Apart.Cutter t.1 T.engine (Forgery τ'),
    EngineWire.Apart.Asks A m q → EngineWire.Apart.chance T.wider (rules n) L t.2 A ≤ (Engine.Shared.game (naming L _) (rules n) t.2).chance
      (compileParts L (EngineWire.Apart.guarded T.wider A)) + EngineWire.guesses T.engine m q + 256 * m / Fintype.card T.engine.Tag)
    (Active.Tries.anew_eq (rest Q Z C R) (entering G Q Z C R).enter layout (rest Q Z C R).last)).mp
    (fun A => engine_apart_compiles _ _ (entering G Q Z C R) (rules n) T.engine T.wider L A m q (setup_ok ok) (rules_ok n) blind) A hA
theorem handOver_eq (v e w) : (after G Q Z C R).enter v e w = (Many.later G Q Z C R).enter v e w := by
  refine (if_pos trivial).trans ?_
  show _ <$> ite (Joined.Many.Takes G Q C w.1.1.shared.1.1 v.sid (taskOf v.key e.t)) _ _ = ite (Joined.Many.Takes G Q C w.1.1.shared.1.1 v.sid (taskOf v.key e.t)) _ _
  by_cases h : Joined.Many.Takes G Q C w.1.1.shared.1.1 v.sid (taskOf v.key e.t)
  · erw [if_pos h, if_pos h]; rfl
  · erw [if_neg h, if_neg h]; rfl
theorem later_eq : Many.later G Q Z C R = { after G Q Z C R with answer := (Many.later G Q Z C R).answer } :=
  congrArg (fun e => ({ Many.later G Q Z C R with enter := e } : Engine.After (rest Q Z C R).face (Forgery τ')))
    (funext fun v => funext₂ fun e w => (handOver_eq (G := G) v e w).symm)
attribute [local irreducible] Prog.Same layout handed redrawn Engine.crs in
theorem later_same (ok : Z.Ok C) (x w) : ((Many.later G Q Z C R).answer x w).Same ((after G Q Z C R).answer x w) := by
  rcases x with x | ⟨_ | v, _ | ⟨a, u, out⟩⟩ <;> first | exact .refl _ | skip
  by_cases hc : Engine.Consistent layout w.2 a u out
  swap
  · exact .trans (.of_eq (if_neg hc)) (.of_eq (if_neg (mt And.right hc)).symm)
  have law : redrawn v a u out = (given Engine.prior (a.Agrees u)).bind fun u' => handed v (Engine.honestPart (a.entry u' out)) := by
    unfold redrawn; exact (engine_gives Z C R v _ a u out 0 ok hc).symm
  refine .trans (.of_eq (if_pos hc)) (.trans ?_ (.of_eq ((if_pos ⟨trivial, hc⟩).trans (congrArg _ (funext fun u' => handOver_eq v (a.entry u' out) w))).symm))
  by_cases h : Joined.Many.Takes G Q C w.1.1.shared.1.1 v.sid (taskOf v.key a.t)
  · refine .trans (.of_eq (if_pos h)) ?_
    rw [law, ← bind_pure_comp]
    exact (Prog.Same.sample_bind ..).trans (Prog.Same.right _ fun u' => .of_eq (if_pos h).symm)
  · exact .trans (.of_eq (if_neg h)) ((Prog.Same.sample_const ..).symm.trans (Prog.Same.right _ fun u' => .of_eq (if_neg h).symm))
attribute [local irreducible] Prog.Same layout handed redrawn Engine.crs in
theorem net_le (hT : Many.Translates) (hR : Many.Ruled) (ok : Z.Ok C) (B) : let ν := naming L (Z.setup C R); let K := Many.later G Q Z C R
    (Engine.Shared.game ν (rules n) (after G Q Z C R)).chance B ≤ Engine.Shared.trapdoorTerms ν (rules n) K B + Engine.soundnessError n + Engine.factor n *
      (Engine.Shared.hidingTerms ν (rules n) K B + Lists.Keys.forgery G Q C (Many.translate G (Z := Z) (C := C) (R := R)
        ((Engine.Shared.simulator (F := (rest Q Z C R).face) ν (rules n)).run B))) := by
  intro ν K
  have := Engine.Shared.realizes _ _ _ ν K (rules n) B (setup_ok ok) (EngineWire.names _ L (setup_ok ok)) (rules_ok n) (hR G Q Z C R ok)
  have e := JoinedReal.shared_eq (after G Q Z C R) _ (later_same ok) ν (rules n) B
  rw [← later_eq] at e
  exact (e.symm.trans_le this).trans (add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_right (hT G Q Z C R _) _) (Real.exp_pos _).le) _)

/-! ## The chain -/
variable {K₀ X : Type} {κ : Capsule K₀} {σ : Slots} [AddCommGroup (Octets 32)] {party : Fin σ.U → Fin Z.n}
  {F₀ : K₀ → Half κ σ (KeyChain.Context (plan T) κ σ X) → Octets 32} {Ψ : Storing T} {A : Player Q T L n κ σ X (Forgery τ')} {k s m w p d : ℕ}
attribute [local irreducible] game Crossed.unvoided Crossed.real Env.Pr in
theorem kept : forgery G party F₀ Ψ A = Crossed.chance party F₀ Ψ.prf (flat T) (game ((board G Q T L n).bearing.unanswered 4) (screened party A)) (.random Oracle.law) :=
  congrArg _ (Keyed.unvoided_eq party F₀ Ψ.prf (flat T) _ (Screen.never_lost _ (fun a _ => Screen.goal_calls _ a _) A))
variable [Fintype K₀] [Inhabited K₀]
attribute [local irreducible] game collisions Crossed.terms Crossed.faults compileParts Crossed.judged readGame Channels.Apart.game Apart.simulator
  EngineWire.Named.game EngineWire.Apart.guarded Env.Pr alone declaring Many.translate in
theorem to_many (hT : Many.Translates) (hR : Many.Ruled) (b : Bounded A k s m w p d) (ok : Z.Ok C) (inj : Injective party) :
    Crossed.chance party F₀ Ψ.prf (flat T) (game ((board G Q T L n).bearing.unanswered 4) A) (.random Oracle.law) ≤
      total G party F₀ Ψ A s m (w + p) (Lists.Keys.forgery G Q C (reduce G party F₀ A)) := by
  obtain ⟨quiet, bud, asks⟩ := asking (G := G) (party := party) (F₀ := F₀) apart_same_calls b
  have a := crossed_keys _ _ _ _ _ _ _ (plan T) κ σ party F₀ Ψ.prf (flat T) (game ((board G Q T L n).bearing.unanswered 4) A) (.random Oracle.law) inj
    (.inr (.pad, 0, 0, (.inl ⟨0, .keygen ⟨0, ∅, 0⟩, none, []⟩, ∅), []))
  have c := clash_le (G := G) party F₀ A
  have d' := ((((((judged_same party F₀ ((board G Q T L n).bearing.unanswered 4) A).serve Crossed.marking ⟨fun _ => False, fun _ => False, False⟩).map
    fun r => r.1 ∧ ¬ r.2.late).serve (keeps fun _ => unif Stream) fun _ => none).map Prod.fst).pr (.random Oracle.law)).trans_le
    (split_le _ (no_stray party F₀ A named_readers engine_forgets))
  rw [← alone_eq] at d'
  have e := apart_realizes τ' _ _ _ _ _ _ (board G Q T L n) (env _) C (watched G Q T L n) _ _ _ _ bud
  have f := (onBoard apart_same_calls G Q Z C R T L n _ (env _) quiet).trans_eq (env_timely (T := T) _)
  have g := compiles (G := G) (n := n) (L := L) ok _ asks
  have h := net_le (G := G) (Q := Q) (L := L) (n := n) hT hR ok (compileParts L (plainly G party F₀ A))
  have u := guessed (T := T) b.caps.1
  have t : (Fintype.card (Octets 32) : ℝ) = 2 ^ 256 := by rw [card_octets]; norm_num
  have sum {r P c c' k₁ k₂ P₁ P₂ P₃ N Y u u' s m g t : ℝ} (a : r ≤ P + c + k₁ + k₂) (c₁ : c ≤ c') (d : P ≤ P₁) (e : P₁ ≤ P₂ + u + s / t)
    (f : P₂ ≤ P₃) (g₁ : P₃ ≤ N + g + 256 * m / t) (h : N ≤ Y) (u₁ : u ≤ u') : r ≤ Y + g + u' + (s + 256 * m) / t + c' + (k₁ + k₂) := by
    rw [add_div]; linarith
  unfold total keyTerms
  rw [← t]
  exact sum a c d' e f g h u
theorem total_mono {s m q} {x y : ℝ} (h : x ≤ y) : total G party F₀ Ψ A s m q x ≤ total G party F₀ Ψ A s m q y := by
  have : Engine.factor n * x ≤ Engine.factor n * y := mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
  simp only [total, mul_add]; linarith
omit [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀] in
theorem wide (b : Bounded A k s m w p d) : Bounded (screened party A) k s m w p d := by
  have c {o m} (h : ∀ x, (A x).Calls o m) (x) : (screened party A x).Calls o m :=
    ((Prog.Calls.serve (k := 1) (Screen.screen_calls o) (h x) _).mono (one_mul m).le).map
  exact ⟨c b.oracles, c b.steps, c b.hashes, c b.messages, c b.whole, c b.parts, fun j => c (b.opens j), b.caps⟩
omit [AddCommGroup (Octets 32)]
theorem toScheme (hT : Many.Translates) (hR : Many.Ruled) : ToScheme := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ b ok inj =>
  kept.trans_le (to_many hT hR (wide b) ok inj)
attribute [local irreducible] game reduce Law.Calls Sends plainly compileParts in
theorem counted : Counted := fun G Q Z C R T L n K₀ X κ σ _ _ _ party F₀ Ψ A k s m w p d b => by
  have := crossed_solvers _ _ _ _ _ _ _ (plan T) κ σ party F₀ Ψ.prf (flat T) _ (.random Oracle.law) _ _ _ (game_asks (G := G) (wide (party := party) b))
  have c := reduce_calls (G := G) (party := party) (F₀ := F₀) apart_same_calls (wide (party := party) b) engine_apart_moves
  exact ⟨c, this, (this.clash _).map, fun g => Lists.Keys.counted G Q C _ _ _ g c.1 c.2.1⟩
attribute [local irreducible] reduce forgery total Law.Calls Sends Lists.Keys.forgery reduction in
theorem secure (hS : ToScheme) (hC : Lists.Keys.Secure) : Secure := fun G Q Z C R T L n K₀ X κ σ _ _ _ party F₀ Ψ A k s m w p d b α ok inj hQ hα le => by
  obtain ⟨c, c', -⟩ := (counted G Q Z C R T L n K₀ X κ σ party F₀ Ψ A k s m w p d b).1
  obtain ⟨h₁, h₂⟩ := hC G Q C _ α k _ hQ hα c c' le
  have e := hS G Q Z C R T L n K₀ X κ σ party F₀ Ψ A k s m w p d b ok inj
  exact ⟨e.trans (total_mono h₁), e.trans (total_mono h₂)⟩
attribute [local irreducible] reduce forgery Law.Calls Sends reduction collisions Crossed.terms Crossed.Hard Crossed.faults game plainly compileParts atKey Lists.Keys.unlist toCore in
set_option exponentiation.threshold 600 in
theorem figure (hS : ToScheme) (hC : Lists.Keys.ToCore) (hN : Lists.Keys.Counted) : Figure := by
  intro G Q Z C R T L n K₀ X κ σ _ _ _ party F₀ Ψ A k s m w p d b ε ε' B ok inj ⟨h1, h2, h3, h4, h5, h6, _, h8, _, hw, _⟩ h7 h9 hn hf hγ e0' e1' hard D
  have hs' := b.caps.1
  obtain ⟨c₁, c₂, -⟩ := (counted G Q Z C R T L n K₀ X κ σ party F₀ Ψ A k s m w p d b).1
  have c (g) := hN G Q C _ _ _ g c₁ c₂
  have h (g) := Lists.Keys.core_le (C := C) (α := 4096) ⟨h4, by show 8 * Q.batches ≤ _; omega, by norm_num, by norm_num⟩ (c g).1 (c g).2 (by omega)
  have v₀ := (hS G Q Z C R T L n K₀ X κ σ party F₀ Ψ A k s m w p d b ok inj).trans (total_mono (hC G Q C _ h1))
  have kf := (crossed_numbers _ κ σ _ hγ).2 hn hf le_rfl
  have kt := (crossed_priced _ _ _ _ _ _ _ (plan T) κ σ party F₀ Ψ.prf (flat T) _ _ ε ε' hard).trans
    (mul_le_mul_of_nonneg_right (show (σ.n : ℝ) ≤ 2 ^ 38 by exact_mod_cast hn) (by positivity))
  have sm : ((s : ℝ) + 256 * m) / 2 ^ 256 ≤ 1 / 2 ^ 170 := by
    have a : (s : ℝ) ≤ 2 ^ 72 := by exact_mod_cast hs'
    have b : (m : ℝ) ≤ 2 ^ 72 := by exact_mod_cast h8
    exact (div_le_div_of_nonneg_right (add_le_add a (mul_le_mul_of_nonneg_left b (by norm_num))) (by positivity)).trans (by norm_num)
  generalize hk : k + 2497 * (5 * s + 2 * m) = k' at h
  generalize hM : 128 * (5 * s + 2 * m) = M at h
  have M' : (M : ℝ) ≤ 2 ^ 82 := by exact_mod_cast (by omega : M ≤ 2 ^ 82)
  have k'' : (k' : ℝ) ≤ 2 ^ 190 + 2 ^ 87 := by exact_mod_cast (by omega : k' ≤ 2 ^ 190 + 2 ^ 87)
  have e0 : (0 : ℝ) ≤ hashed k' M - 1 := by
    unfold hashed; have : (0 : ℝ) ≤ k' + 462 * M + 64 * (96 * M) := by positivity
    linarith
  have e1 : hashed k' M ≤ 2 ^ 191 := by unfold hashed; linarith
  have e3 : 0 ≤ Q.checks ∧ Q.checks ≤ (2 + 3 * 2 ^ 22 + 2 * 2 ^ 55 + 2 ^ 60) / (Moulin.P : ℝ) ^ 3 := by
    have a : (Q.resharings : ℝ) ≤ 2 ^ 22 := by exact_mod_cast h2
    have b : (Q.batches : ℝ) ≤ 2 ^ 55 := by exact_mod_cast h3
    have c : (Q.attempts : ℝ) ≤ 2 ^ 60 := by exact_mod_cast h4
    rw [Caps.checks, h1]; exact ⟨by positivity, div_le_div_of_nonneg_right (by push_cast; linarith) (by positivity)⟩
  have e4 : hashed k' M * (hashed k' M - 1) / 2 / 2 ^ 512 ≤ 2 ^ 191 * 2 ^ 191 / 2 / 2 ^ 512 := by gcongr; linarith
  have x0 : 0 ≤ Q.extra k' M := add_nonneg (by have : 0 ≤ hashed k' M := by linarith
                                               positivity) e3.1
  have x1 : Q.extra k' M + 1 / 2 ^ 137 ≤ 0.99 / 2 ^ 71 := (add_le_add_left (add_le_add e4 e3.2) _).trans (by norm_num [Moulin.P])
  obtain ⟨s1, s2, s3⟩ := real_numbers _ T.engine L n m 0 (1 / 2 ^ 100) h6 h5 (card_octets 32) h8 (Nat.zero_le _) (by norm_num)
  have gs : EngineWire.guesses T.engine m (w + p) ≤ EngineWire.guesses T.engine m 0 + 1 / 2 ^ 109 := by
    have a : ((w + p : ℕ) : ℝ) ≤ 2 ^ 72 + 2 ^ 200 := by exact_mod_cast Nat.add_le_add hw h9
    have b : (m : ℝ) ≤ 2 ^ 72 := by exact_mod_cast h8
    have c : 6 * ((w + p : ℕ) + 520 * m : ℝ) ^ 2 / 2 ^ 512 ≤ 1 / 2 ^ 109 :=
      le_trans (b := 6 * (2 ^ 72 + 2 ^ 200 + 520 * 2 ^ 72) ^ 2 / 2 ^ 512) (by gcongr) (by norm_num)
    have d : (0 : ℝ) ≤ 6 * ((0 : ℕ) + 520 * m : ℝ) ^ 2 / 2 ^ 512 := by positivity
    unfold EngineWire.guesses; linarith
  have f1 : 1 ≤ Engine.factor n := Real.one_le_exp (by positivity)
  have fin {Y W : ℕ → ℝ} (y0 : ∀ g, 0 ≤ Y g + 1 / 2 ^ 4000) (hW : ∀ g, Y g + 1 / 2 ^ 4000 ≤ W g) (hY : ∀ g, (Core.game Q).chance (toCore Q C (atKey g C (Lists.Keys.unlist C (reduce G party F₀ B)))) ≤
        IdealSigner.bound Q.resharings Q.attempts 4096 (Y g) + Q.extra k' M) :
      forgery G party F₀ Ψ A ≤ 2 ^ 38 * (ε + 3 * ε') + lattices G party F₀ B + collisions G party F₀ B + 1 / 2 ^ 68 + G / 2 ^ 71 +
        1.03 * ∑ g ∈ Finset.range G, W g ^ (0.9978 : ℝ) := by
    have u (g) : (Core.game Q).chance (toCore Q C (atKey g C (Lists.Keys.unlist C (reduce G party F₀ B)))) ≤ 1.02 * W g ^ (0.9978 : ℝ) + 0.99 / 2 ^ 71 := by
      have := IdealSigner.bound_figure h2 h4 (w := (Core.game Q).chance (toCore Q C (atKey g C (Lists.Keys.unlist C (reduce G party F₀ B)))) - Q.extra k' M)
        ((sub_le_self _ x0).trans (ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact PMF.coe_le_one ..))) (y0 g) (hW g) (by linarith [hY g])
      linarith
    have w0 : 0 ≤ ∑ g ∈ Finset.range G, W g ^ (0.9978 : ℝ) := Finset.sum_nonneg fun g _ => Real.rpow_nonneg ((y0 g).trans (hW g)) _
    have v := v₀.trans (total_mono (y := 1.02 * ∑ g ∈ Finset.range G, W g ^ (0.9978 : ℝ) + G * (0.99 / 2 ^ 71)) ((Finset.sum_le_sum fun g _ => u g).trans_eq
      (by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.mul_sum])))
    generalize ∑ g ∈ Finset.range G, W g ^ (0.9978 : ℝ) = S at *
    have z : Engine.factor n * (1.02 * S) ≤ 1.03 * S := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right s2 (by norm_num)).trans (by norm_num)) w0
    have z' : Engine.factor n * (G * (0.99 / 2 ^ 71)) ≤ G / 2 ^ 71 :=
      (mul_le_mul_of_nonneg_right s2 (by positivity)).trans (by rw [mul_left_comm, div_eq_mul_one_div (G : ℝ)]; gcongr; norm_num)
    have g : (1 : ℝ) / 2 ^ 170 + 1 / 2 ^ 134 + 1 / 2 ^ 128 + 1 / 2 ^ 109 ≤ Engine.factor n * (1 / 2 ^ 100) :=
      le_trans (by norm_num) (mul_le_mul_of_nonneg_right f1 (by positivity))
    simp only [total, lattices, keyTerms, mul_add, mul_sub] at v s1 kt ⊢
    linarith
  have t0 (g) : 0 ≤ IdealSigner.toForgery Q.signer (D g) := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have t1 : hashed k' M / 2 ^ 512 + 1 / 2 ^ 4000 ≤ 1 / 2 ^ 300 :=
    (add_le_add (div_le_div_of_nonneg_right e1 (by positivity)) tiny).trans (by norm_num)
  have t2 : 0 ≤ hashed k' M / 2 ^ 512 := div_nonneg (by linarith) (by positivity)
  exact ⟨s3, fin (fun _ => IdealSigner.positive _ _) (fun _ => le_rfl) fun g => (h g).1, fin (fun g => add_nonneg (add_nonneg (t0 g) t2) (by positivity))
    (fun _ => (add_assoc ..).trans_le (add_le_add_right t1 _)) fun g => (h g).2⟩
attribute [local irreducible] Moulin.Engine.learning plainly compileParts in
theorem lattices_le : Lattices := by
  intro G Q Z C R T L n K₀ X κ σ _ _ _ party F₀ A δ h5 h6 ν ρ K B h h'
  obtain ⟨-, s2, s3⟩ := real_numbers _ T.engine L n 0 0 0 h6 h5 (card_octets 32) (Nat.zero_le _) (Nat.zero_le _) (by positivity)
  have d0 : 0 ≤ δ := (abs_nonneg _).trans (by have := h 0; unfold Moulin.Engine.learning at this; exact this)
  have f1 : 1 ≤ Engine.factor n := Real.one_le_exp (by positivity)
  have a : Engine.Shared.trapdoorTerms ν ρ K B - 128 * ν.cover.card / 2 ^ 294 ≤ (32 * ν.N.n : ℕ) * δ := by
    rw [Engine.Shared.trapdoorTerms, add_sub_cancel_right]
    exact (Finset.sum_le_card_nsmul _ _ δ fun r _ => h r).trans_eq (by rw [Finset.card_range, nsmul_eq_mul])
  have b : Engine.Shared.hidingTerms ν ρ K B - n * 2 ^ (-135 : ℝ) ≤ (2 * n * ((Finset.univ \ ν.N.C).card + 3) : ℕ) * δ := by
    rw [Engine.Shared.hidingTerms, show ρ.nb = n from rfl, add_sub_cancel_right]
    refine (Finset.sum_le_card_nsmul _ _ (2 * (((Finset.univ \ ν.N.C).card + 3) * δ)) fun i _ => (Finset.sum_le_card_nsmul _ _
      (((Finset.univ \ ν.N.C).card + 3) * δ) fun back _ => ?_).trans_eq (by simp)).trans_eq (by rw [Finset.card_range, nsmul_eq_mul]; push_cast; ring)
    obtain ⟨x₁, x₂, x₃, x₄⟩ := h' i back
    have := Finset.sum_le_card_nsmul (Finset.univ \ ν.N.C) _ δ fun x _ => x₂ x
    rw [nsmul_eq_mul] at this; linarith
  have s3 : ((32 * ν.N.n : ℕ) : ℝ) + (2 * n * ((Finset.univ \ ν.N.C).card + 3) : ℕ) ≤ 2 ^ 93 := by exact_mod_cast s3
  have e := mul_le_mul_of_nonneg_left b (zero_le_one.trans f1)
  show _ - _ + Engine.factor n * _ ≤ _
  generalize hu : ((32 * ν.N.n : ℕ) : ℝ) = u at a s3
  generalize hv : ((2 * n * ((Finset.univ \ ν.N.C).card + 3) : ℕ) : ℝ) = v at e s3
  have v0 : 0 ≤ v * δ := mul_nonneg (hv ▸ Nat.cast_nonneg _) d0
  have := mul_le_mul_of_nonneg_right s2 v0
  have := mul_le_mul_of_nonneg_right s3 d0
  have u0 : 0 ≤ u * δ := mul_nonneg (hu ▸ Nat.cast_nonneg _) d0
  calc _ ≤ u * δ + Engine.factor n * (v * δ) := add_le_add a e
    _ ≤ _ := by linarith [add_mul u v δ]
end MoulinUnaided.Requests.Tries

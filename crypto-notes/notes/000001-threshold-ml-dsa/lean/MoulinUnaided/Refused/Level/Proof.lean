import MoulinUnaided.Refused.Level.Statement
import MoulinUnaided.Refused.Active.Proof
/-! # The steps of `Refused/Active` at the wider caps -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.Active.Level
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open OneKey (Tools closed isWhole isSmall Stream tiny)
open EngineWire (Limits compileParts naming)
open EngineWire.Join
open JoinedWhole (Want isBase translate_calls calls_compileParts)
open IdealSigner (Oracle)
attribute [local irreducible] layout handed Engine.crs EngineWire.constants

variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R n : ℕ} {T : Tools (Z.setup C R)} {L : Limits} {K₀ X : Type} {κ : Capsule K₀} {σ : Slots}
  [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀] {party : Fin σ.U → Fin Z.n}
  {F₀ : K₀ → Half κ σ (KeyChain.Context (plan T) κ σ X) → Octets 32} {A : Player Q T L n κ σ X (Forgery τ)} {k s m w p : ℕ}
theorem widens : Widens := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ b =>
  ⟨b.oracles, b.steps, fun x => (b.hashes x).mono (Nat.pow_le_pow_right two_pos (by decide)), b.messages, b.whole, b.parts, b.caps⟩
section
variable (hS : Apart.SameCalls) (hA : Wide A k s m w p)
include hA
theorem alone_steps (x) : (alone party F₀ A x).Calls (Sum.elim OneKey.isStep fun _ => false) s :=
  alone_calls (o := OneKey.isStep) (fun x => by cases x <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | trivial) (fun _ => rfl)
    (fun w => (hA.steps w).of_le fun y => by rcases y with (_ | _ | _ | _) | _ <;> exact id) x
include hS
theorem lower_messages (i) : (lower party F₀ A i).Calls
    (Sum.elim (fun y : Asked Q T => y matches .inl (.begin ..) | .inl (.reply ..) | .inl (.pass ..)) fun _ => false) m :=
  lower_wants hS hA.messages (fun _ => rfl) (fun y => by rcases y with (_ | _ | _ | _ | _ | _ | _) | _ <;> exact le_rfl) i
theorem lower_whole (i) : (lower party F₀ A i).Calls (Sum.elim (fun y => isWhole (.engine y)) fun _ => false) w :=
  lower_wants hS hA.whole (fun _ => rfl) (fun _ => le_rfl) i
theorem asking : Quiet (alone party F₀ A) ∧ Apart.Budget (alone party F₀ A) s (2 ^ 190) 2 ∧ EngineWire.Apart.Asks (lower party F₀ A) m (w + p) :=
  ⟨alone_calls (o := fun _ => false) (fun x => by rcases x with _ | _ | _ | ⟨_, _ | _⟩ <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | trivial)
      (fun _ => rfl) fun x => (Prog.Calls.none _ 0).of_le fun y => by cases y <;> exact id,
    ⟨fun w => (alone_steps hA w).of_le fun y => by rcases y with (_ | _ | _ | _) | _ <;> exact id, fun x => (alone_calls (o := (· matches .ideal _ (.inr (.G ..)))) (o' := (· matches .ideal _ (.inr (.G ..))))
        (fun x => by rcases x with _ | _ | _ | ⟨_, _ | _ | _ | _⟩ <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | trivial) (fun _ => rfl)
        (fun w => (hA.hashes w).of_le fun y => by rcases y with (_ | _ | _ | ⟨_, _ | _ | _ | _⟩) | _ <;> exact id) x).of_le fun y => by
          rcases y with (_ | _ | _ | ⟨_, _ | _ | _ | _⟩) | _ <;> exact id,
      fun i k x c z => by
        rw [heard_step]
        exact Prog.Calls.via (k := 1) (o := Sum.isRight) (fun y => by rcases y with (_ | _) | _ <;> exact ⟨le_rfl, fun _ => trivial⟩)
          (JoinedWhole.acts_joined i k x c z)⟩,
    fun i => (lower_messages hS hA i).of_le fun y => by rcases y with ((_ | _ | _ | _ | _ | _ | _) | _) | _ <;> exact id,
    fun i => ((lower_whole hS hA i).or (lower_wants hS (c := fun y => isSmall (.engine y)) hA.parts (fun _ => rfl) (fun _ => le_rfl) i)).of_le
      fun y => by rcases y with ((_ | _ | _ | _ | _ | (_ | _ | _) | _) | _) | _ <;> exact id, hA.caps.2⟩
attribute [local irreducible] Law.Calls compileParts plainly in
theorem counted (hM : EngineWire.Apart.SameMoves) :
    (∀ i, Law.Calls Move.isOracle (reduce party F₀ A i) k) ∧ Sends Move.isOracle (reduce party F₀ A) (5 * s + 2 * m) := by
  have down {o : Asked Q T → Bool} {k} (ho : ∀ c r h h' s t, o (.inl (.reply c r h s t)) = o (.inl (.reply c r h' s t)))
      (h : ∀ i, (lower party F₀ A i).Calls (Sum.elim o fun _ => false) k) (i) : (plainly party F₀ A i).Calls o k := by
    unfold plainly; exact hM _ _ _ _ T.wider _ o k ho h i
  have h1 : ∀ i, (lower party F₀ A i).Calls (Sum.elim JoinedWhole.isOracle fun _ => false) k :=
    lower_calls (fun _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ _ => le_rfl)
      (fun _ y h => by rcases y with (_ | _ | _ | _ | _ | _ | _) | _ <;> first | exact absurd rfl h | exact le_rfl)
      ((hS τ _ _ _ rounds (heard Q T L n) T.suite (alone party F₀ A) 2 k).1 Sum.isLeft false (fun _ => false) (alone_calls (fun x => by
        rcases x with _ | _ | _ | ⟨_, _ | _⟩ <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | trivial) (fun _ => rfl) hA.oracles))
  let b : (rest Q Z C R).face.Q → Bool := Sum.elim (!Move.isOracle ·) fun _ => true
  let o : Asked Q T → Bool | .inl (.base x) => b x | _ => false
  have h2 : ∀ i, (lower party F₀ A i).Calls (Sum.elim o fun _ => false) (5 * s) :=
    lower_calls (fun _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ _ => le_rfl)
      (fun _ y h => by rcases y with (_ | _ | _ | _ | _ | _ | _) | _ <;> first | exact absurd rfl h | exact le_rfl)
      ((hS τ _ _ _ rounds (heard Q T L n) T.suite (alone party F₀ A) 2 s).2 fun w =>
        (alone_steps hA w).of_le fun y => by rcases y with (_ | _ | _ | _) | _ <;> exact id)
  have ms := down (fun _ _ _ _ _ _ => rfl) (lower_messages (party := party) (F₀ := F₀) hS hA)
  refine ⟨fun i => translate_calls (t := false) (fun _ _ _ => rfl) (fun i => one_mul k ▸ calls_compileParts L (k := 1) (fun x => by
      rcases x with ((_ | _ | _ | _) | _) | _ | _ | _ | _ | _ | _ <;> exact le_rfl) (fun i => (down (fun _ _ _ _ _ _ => rfl) h1 i).law) i) i,
    fun i => translate_calls (c := (!Move.isOracle ·)) (t := true) (fun _ _ _ => rfl) (fun i => law_or (o₁ := netMark b false)
      (o₂ := netMark (fun _ => false) true) (fun x => by cases x <;> first | exact .inl | exact .inr) ?_ ?_) i⟩
  · exact one_mul (5 * s) ▸ calls_compileParts L (k := 1) (o := o) (fun x => by cases x <;> first | exact (one_mul _).ge | exact le_rfl)
      (fun i => (down (fun _ _ _ _ _ _ => rfl) h2 i).law) i
  · exact calls_compileParts L (k := 2) (fun x => by cases x <;> first | exact le_rfl | exact one_le_two | exact Nat.zero_le _)
      (fun i => (ms i).law) i
end
set_option exponentiation.threshold 600 in
theorem guessed {G : Engine.Setup} {T : Tools G} (hs : s ≤ 2 ^ 72) : guesses (τ := τ) T.suite s (2 ^ 190) 2 ≤ 1 / 2 ^ 149 + 1 / 2 ^ 129 := by
  have s' : (s : ℝ) ≤ 2 ^ 72 := by exact_mod_cast hs
  unfold guesses
  rw [card_cast (k := 256) (card_octets 32), card_cast (k := 512) (card_octets 64), show ((rounds.N : ℕ) : ℝ) = 256 from rfl]
  calc _ ≤ (2 : ℝ) ^ 72 * 256 / 2 ^ 256 + 2 * (2 ^ 190 + 2 ^ 72 * (2 + 256)) ^ 2 / 2 ^ 512 + 2 * (2 ^ 190 + 2 ^ 72 * (2 + 256)) ^ 2 / 2 ^ 512 := by
        push_cast; gcongr <;> norm_num
    _ ≤ _ := by norm_num
set_option exponentiation.threshold 600 in
theorem parted {G : Engine.Setup} (Γ : EngineWire.Suite G) (hm : m ≤ 2 ^ 72) (hw : w + 0 ≤ 2 ^ 190) (hp : p ≤ 2 ^ 200) :
    EngineWire.guesses Γ m (w + p) ≤ EngineWire.guesses Γ m 0 + 1 / 2 ^ 107 := by
  have m' : (m : ℝ) ≤ 2 ^ 72 := by exact_mod_cast hm
  have q' : ((w + p : ℕ) : ℝ) ≤ 2 ^ 201 := by exact_mod_cast (by omega : w + p ≤ 2 ^ 201)
  have a : 6 * (((w + p : ℕ) : ℝ) + 520 * m) ^ 2 / 2 ^ 512 ≤ 6 * (2 ^ 201 + 520 * 2 ^ 72) ^ 2 / 2 ^ 512 := by gcongr
  have b : (0 : ℝ) ≤ 6 * (((0 : ℕ) : ℝ) + 520 * m) ^ 2 / 2 ^ 512 := by positivity
  have c : (6 : ℝ) * (2 ^ 201 + 520 * 2 ^ 72) ^ 2 / 2 ^ 512 ≤ 1 / 2 ^ 107 := by norm_num
  unfold EngineWire.guesses; linarith
attribute [local irreducible] game collisions Crossed.terms Crossed.faults compileParts Crossed.judged readGame Channels.Apart.game Apart.simulator
  EngineWire.Named.game EngineWire.Apart.guarded Env.Pr JoinedReal.reduceParts alone declaring in
theorem toScheme (Ψ : MadeKeys.Storing T) (b : Wide A k s m w p) (ok : Z.Ok C) (inj : Injective party) : Refused.forgery party F₀ Ψ A ≤
    Refused.total party F₀ Ψ A s m (w + p) (MoulinUnaided.Refused.forgery Q C (reduce party F₀ A)) + 1 / 2 ^ 129 := by
  have hK := crossed_keys; have hR := named_readers; have hF := engine_forgets; have hW := apart_realizes
  have hB := Active.onBoardBorn Joined.noName apart_same_calls
  have hE := engine_apart_compiles; have hG := engine_gives; have hT := joined_translatesBorn
  obtain ⟨quiet, bud, asks⟩ := asking (party := party) (F₀ := F₀) apart_same_calls b
  have a := hK _ _ _ _ _ _ _ (plan T) κ σ party F₀ Ψ.prf (flat T) (game ((board Q T L n).bearing.unanswered 4) A) (.random Oracle.law) inj
    (.inr (.pad, 0, 0, (⟨0, .keygen ⟨0, ∅, 0⟩, none, []⟩, ∅), []))
  have c := clash_leBorn party F₀ A
  have d := ((((((judged_same party F₀ ((board Q T L n).bearing.unanswered 4) A).serve Crossed.marking ⟨fun _ => False, fun _ => False, False⟩).map
    fun r => r.1 ∧ ¬ r.2.late).serve (keeps fun _ => unif Stream) fun _ => none).map Prod.fst).pr (.random Oracle.law)).trans_le
    (split_leBorn _ (no_strayBorn party F₀ A hR hF))
  rw [← alone_eq] at d
  have e := hW τ _ _ _ _ _ _ (board Q T L n) (env _) C (watchedBorn Q T L n) _ _ _ _ bud
  have f := (hB Q Z C R T L n _ (env _) quiet).trans_eq (env_timely (T := T) _)
  have g := hE.ending (rest Q Z C R) (Joined.Refused.last Q Z C R) (draw Q Z C R) (rules n) T.engine T.wider L _ _ _ (setup_ok ok) (rules_ok n) JoinedReal.blind asks
  have h := net_leBorn (L := L) (n := n) hG hT ok (plainly party F₀ A)
  have u := guessed (T := T) b.caps.1
  have t : (Fintype.card (Octets 32) : ℝ) = 2 ^ 256 := by rw [card_octets]; norm_num
  have sum {r P c c' k₁ k₂ P₁ P₂ P₃ N Y u u' v s m g t : ℝ} (a : r ≤ P + c + k₁ + k₂) (c₁ : c ≤ c') (d : P ≤ P₁) (e : P₁ ≤ P₂ + u + s / t)
    (f : P₂ ≤ P₃) (g₁ : P₃ ≤ N + g + 256 * m / t) (h : N ≤ Y) (u₁ : u ≤ u' + v) : r ≤ Y + g + u' + (s + 256 * m) / t + c' + (k₁ + k₂) + v := by
    rw [add_div]; linarith
  unfold Refused.total Refused.keyTerms
  rw [← t]
  exact sum a c d e f g h u
attribute [local irreducible] reduce forgery Law.Calls Sends reduction collisions Crossed.terms Crossed.Hard Crossed.faults game plainly compileParts in
set_option exponentiation.threshold 600 in
theorem figure : Figure := by
  have hC := composesBorn Moulin.IdealSigner.secure_classical; have hs := real_numbers; have hP := crossed_priced; have hF := crossed_numbers
  intro Q Z C R T L n K₀ X κ σ _ _ _ party F₀ Ψ A k s m w p ε ε' b ok inj ⟨h1, h2, h3, h4, h5, h6, _, h8, h9, _⟩ h7 hp hn hf hγ e0' e1' hard
  have hs' := b.caps.1
  obtain ⟨c, c'⟩ := counted (party := party) (F₀ := F₀) apart_same_calls b engine_apart_moves
  have h := scheme_leBorn (C := C) (α := 4096) hC _ c c' h1 ⟨h4, by show 8 * Q.batches ≤ _; omega, by norm_num, by norm_num⟩ (by omega)
  have v₀ := toScheme Ψ (F₀ := F₀) b ok inj
  have kf := (hF _ κ σ _ hγ).2 hn hf le_rfl
  have kt := (hP _ _ _ _ _ _ _ (plan T) κ σ party F₀ Ψ.prf (flat T) _ _ ε ε' hard).trans
    (mul_le_mul_of_nonneg_right (show (σ.n : ℝ) ≤ 2 ^ 38 by exact_mod_cast hn) (by positivity))
  have sm : ((s : ℝ) + 256 * m) / 2 ^ 256 ≤ 1 / 2 ^ 170 := by
    have a : (s : ℝ) ≤ 2 ^ 72 := by exact_mod_cast hs'
    have b : (m : ℝ) ≤ 2 ^ 72 := by exact_mod_cast h8
    exact (div_le_div_of_nonneg_right (add_le_add a (mul_le_mul_of_nonneg_left b (by norm_num))) (by positivity)).trans (by norm_num)
  generalize hM : 5 * s + 2 * m = M at h
  have M' : (M : ℝ) ≤ 2 ^ 75 := by exact_mod_cast (by omega : M ≤ 2 ^ 75)
  have k' : (k : ℝ) ≤ 2 ^ 190 := by exact_mod_cast h7
  have e0 : (0 : ℝ) ≤ hashed k M - 1 := by
    unfold hashed; have : (0 : ℝ) ≤ k + 462 * M + 64 * (96 * M) := by positivity
    linarith
  have e1 : hashed k M ≤ 2 ^ 191 := by unfold hashed; linarith
  have e3 : 0 ≤ Q.checks ∧ Q.checks ≤ (2 + 3 * 2 ^ 22 + 2 * 2 ^ 55 + 2 ^ 60) / (Moulin.P : ℝ) ^ 3 := by
    have a : (Q.resharings : ℝ) ≤ 2 ^ 22 := by exact_mod_cast h2
    have b : (Q.batches : ℝ) ≤ 2 ^ 55 := by exact_mod_cast h3
    have c : (Q.attempts : ℝ) ≤ 2 ^ 60 := by exact_mod_cast h4
    rw [Caps.checks, h1]; exact ⟨by positivity, div_le_div_of_nonneg_right (by push_cast; linarith) (by positivity)⟩
  have e4 : hashed k M * (hashed k M - 1) / 2 / 2 ^ 512 ≤ 2 ^ 191 * 2 ^ 191 / 2 / 2 ^ 512 := by gcongr; linarith
  have x0 : 0 ≤ Q.extra k M := add_nonneg (by have : 0 ≤ hashed k M := by linarith
                                              positivity) e3.1
  have x1 : Q.extra k M + 1 / 2 ^ 100 ≤ 1 / 2 ^ 71 := (add_le_add_left (add_le_add e4 e3.2) _).trans (by norm_num [Moulin.P])
  obtain ⟨s1, s2, -⟩ := hs _ T.engine L n m 0 _ h6 h5 (card_octets 32) h8 (Nat.zero_le _) x1
  have pt := parted T.engine h8 h9 hp
  have f1 : 1 ≤ Engine.factor n := Real.one_le_exp (by positivity)
  have one : MoulinUnaided.Refused.forgery Q C (reduce party F₀ A) - Q.extra k M ≤ 1 := (sub_le_self _ x0).trans (Env.pr_le_one ..)
  have fin {Y W : ℝ} (y0 : 0 ≤ Y + 1 / 2 ^ 4000) (hW : Y + 1 / 2 ^ 4000 ≤ W)
      (hY : MoulinUnaided.Refused.forgery Q C (reduce party F₀ A) ≤ IdealSigner.bound Q.resharings Q.attempts 4096 Y + Q.extra k M) :
      Refused.forgery party F₀ Ψ A ≤ 2 ^ 38 * (ε + 3 * ε') + Refused.lattices party F₀ A + Refused.collisions party F₀ A + 1 / 2 ^ 68 + 1.03 * W ^ (0.9978 : ℝ) := by
    have u := IdealSigner.bound_figure h2 h4 one y0 hW (by linarith)
    have w0 : 0 ≤ W ^ (0.9978 : ℝ) := Real.rpow_nonneg (y0.trans hW) _
    have v := v₀.trans (add_le_add_left (total_monoBorn party F₀ Ψ A (y := 1.02 * W ^ (0.9978 : ℝ) + (Q.extra k M + 1 / 2 ^ 137)) (by linarith)) _)
    have z : Engine.factor n * (1.02 * W ^ (0.9978 : ℝ)) ≤ 1.03 * W ^ (0.9978 : ℝ) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right s2 (by norm_num)).trans (by norm_num)) w0
    have g : Engine.factor n * (1 / 2 ^ 137) + (1 / 2 ^ 170 + 1 / 2 ^ 134 + 1 / 2 ^ 129 + 1 / 2 ^ 107) ≤ Engine.factor n * (1 / 2 ^ 100) := by
      have : (1 : ℝ) / 2 ^ 170 + 1 / 2 ^ 134 + 1 / 2 ^ 129 + 1 / 2 ^ 107 ≤ 1 * (1 / 2 ^ 100 - 1 / 2 ^ 137) := by norm_num
      nlinarith [mul_le_mul_of_nonneg_right f1 (show (0 : ℝ) ≤ 1 / 2 ^ 100 - 1 / 2 ^ 137 by norm_num)]
    simp only [Refused.total, Refused.lattices, Refused.keyTerms, mul_add, mul_sub] at v s1 kt ⊢
    linarith
  have t0 : 0 ≤ IdealSigner.toForgery Q.signer (reduction Q C (reduce party F₀ A)) := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have t1 : hashed k M / 2 ^ 512 + 1 / 2 ^ 4000 ≤ 1 / 2 ^ 300 :=
    (add_le_add (div_le_div_of_nonneg_right e1 (by positivity)) tiny).trans (by norm_num)
  have t2 : 0 ≤ hashed k M / 2 ^ 512 := div_nonneg (by linarith) (by positivity)
  exact ⟨fin (IdealSigner.positive _ _) le_rfl h.1, fin (add_nonneg (add_nonneg t0 t2) (by positivity)) ((add_assoc ..).trans_le (add_le_add_right t1 _)) h.2⟩
attribute [local irreducible] Moulin.Engine.learning plainly compileParts in
theorem lattices : Lattices := by
  intro Q Z C R T L n K₀ X κ σ _ _ _ party F₀ A δ h5 h6 ν ρ K B h h'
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
set_option exponentiation.threshold 600 in
theorem beside : Beside := by constructor <;> norm_num
theorem met : Met := by
  refine ⟨⟨fun i j _ h => h, fun ρ => ?_⟩, by decide +kernel, by decide +kernel, by decide +kernel, by norm_num [OneKey.AtCaps, seats],
    by norm_num [IdealSigner.Range, Caps.signer], by norm_num [slots], by norm_num⟩
  by_cases h : ρ < 2
  · have : ∀ ρ < 2, (seats.com ρ).parties.card = 25 ∧ ((seats.com ρ).parties.filter (· ∈ taken)).card = 16 := by decide +kernel
    obtain ⟨a, b⟩ := this ρ h
    refine .inl ⟨show 2 ≤ 17 by decide, a ▸ show 17 ≤ 25 by decide, a ▸ by decide, lt_of_eq_of_lt ?_ (show 16 < 17 by decide)⟩
    convert b
  · refine .inr ⟨Finset.image_eq_empty.2 (Finset.filter_eq_empty_iff.2 fun j _ e => ?_), show 2 ≤ 17 by decide, show 17 ≤ 128 by decide⟩
    have : j.val < 50 := j.2
    have e : j.val / 25 = ρ := e
    omega
end MoulinUnaided.Active.Level

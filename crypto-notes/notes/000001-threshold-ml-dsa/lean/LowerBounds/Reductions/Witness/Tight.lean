import LowerBounds.Reductions.Proof.Outputs
import LowerBounds.Reductions.Witness.Plain
import LowerBounds.Bytes.Spectral.Witness.Standard
/-! # The bound on short messages fails at 3,200 bytes

The stock signer, relayed to the coalition, has a plain reduction with no loss. The claim ranges over every `H` and `expandA`. Take
`H` constant at 255, on which the model's SampleInBall runs out with the empty challenge, `expandA` zero and one pass of the
loop. Then an answer is fixed by the 3,200 bytes of its nonce, a session signs with chance 3/5 or more, and the
meta-reduction never forges. So the claim for 3,159 bytes is false for 3,200. -/
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
noncomputable section
namespace LowerBounds.Reductions.Witness
open Common Classical Function
open scoped ENNReal

/-- The claim `ShortMessages` with a free length. -/
def ShortAt (bytes : ℕ) : Prop :=
  ∀ H expandA L (Msg Rep Coins : Type) (P : Protocol Key Msg Rep) (ν : PMF Coins) (n : ℕ) φ δ
    (R : Reduction Key Sig Msg Rep) (C : Lister (stock H expandA L) Msg Rep Coins) forge
    (out : Key → Transcript Msg Rep → Coins → List Bool → Sig) (Q N b : ℕ),
    Plain H expandA L P ν n φ δ R C.watcher forge → R.Makes Q N → C.follow.Reads b → L ≤ 2 ^ 64 →
    Q * (N * (b + 1)) ≤ 2 ^ 128 → (∀ k v g σ, C.kind k v g σ → ∃ x, x.length ≤ 8 * bytes ∧ σ = out k v g x) →
    (∀ k v m, chance ν (fun g => C.message k v g = m) ≤ 1 / 2 ^ 256) →
    C.watcher.finds P ν n ≤ φ ((stock H expandA L).strong (stock H expandA L).valid (C.watcher.forger ν R) +
      1 / 2 ^ 127) + δ (C.watcher.forcing forge)
theorem shortAt_claim : ShortAt 3159 ↔ ShortMessages := Iff.rfl

/-- A coalition that draws 64 bytes as the message and watches for a valid answer of the kind `E`. -/
def answerOf {PK SK Sig : Type} (S : Signer PK SK Sig) (E : Sig → Prop) (σ₀ : Sig) : Lister S Bytes (Option Sig) Dig where
  follow _ v := List.ofFn <$> call v
  start := List.tail
  shown v := ((v.headD ([], none)).1, (v.headD ([], none)).2.getD σ₀)
  message _ _ := List.ofFn
  kind _ _ _ := E
  ends k v g := ∃ σ, v = [(List.ofFn g, some σ)] ∧ S.valid k (List.ofFn g) σ ∧ E σ
  sound := by rintro k _ g ⟨σ, rfl, h1, h3⟩; exact ⟨h1, rfl, h3⟩

/-- Round the relay, the meta-reduction holds only answers of its signer. -/
theorem never_new {PK SK Sig : Type} (S : Signer PK SK Sig) (E : Sig → Prop) (σ₀ : Sig) (pk sk) (f₀ : Bytes × Sig)
    (h₀ : ¬ S.valid pk f₀.1 f₀.2) (n v T) :
    mean (runW S (unif Dig) pk sk (answerOf S E σ₀).watcher (passOn f₀ n v) (none, T) v) (fun r =>
      ind (S.valid pk (r.1.2.1.getD r.1.1).1 (r.1.2.1.getD r.1.1).2 ∧
        ((r.1.2.1.getD r.1.1).1, some (r.1.2.1.getD r.1.1).2) ∉ r.2)) ≤ 0 := by
  induction n generalizing v T with
  | zero => exact (mean_pure _ _).trans_le (ind_neg fun h => h₀ h.1).le
  | succ n ih =>
    rw [passOn, runW_move]
    refine mean_le _ fun ⟨mv, T'⟩ hr => ?_
    have l : Leaves (fun mv => ∀ f, mv = .inr f → (f.1, some f.2) ∈ v) ((answerOf S E σ₀).watcher.look pk v) := by
      rw [look_eq]
      intro g
      by_cases he : (answerOf S E σ₀).ends pk v g
      · simp only [if_pos he]
        obtain ⟨σ, rfl, -⟩ := he
        intro f e; cases e; exact List.mem_cons_self
      · simp only [if_neg he]
        exact leaves_bind (leaves_true _) fun x _ f e => nomatch e
    cases mv with
    | inr f => exact (mean_pure _ _).trans_le (ind_neg fun h => h.2 (lawWith_leaves l T _ hr f rfl)).le
    | inl m => exact (runW_sign ..).trans_le (mean_le _ fun s _ => ih _ T')

/-- A session with the relay ends on an answer as often as the signer gives a valid answer of the kind. -/
theorem finds_ge {PK SK Sig : Type} (S : Signer PK SK Sig) (E : Sig → Prop) (σ₀ : Sig) {p : ℝ≥0∞}
    (h : ∀ k ∈ S.keygen.support, ∀ m, p ≤ mean (S.sign k.2 m) fun o => ind (∃ σ, o = some σ ∧ S.valid k.1 m σ ∧ E σ)) :
    p ≤ (answerOf S E σ₀).watcher.finds (relay S) (unif Dig) 2 := by
  simp only [Watcher.finds, Protocol.chance, chance_eq, mean_bind]
  refine le_mean _ fun k hk => ?_
  have e0 : ∀ g, ¬ (answerOf S E σ₀).ends k.1 [] g := fun g ⟨_, e, _⟩ => nomatch e
  simp only [Protocol.play, look_eq, if_neg (e0 _), Prog.ask_seq, lazy, mean_bind]
  refine le_mean _ fun g _ => (h k hk (List.ofFn g)).trans ?_
  simp only [answerOf, Prog.map_eq, Prog.bind_eq, call, Prog.bind, lazy, update_self, sample, mean_bind, mean_map,
    List.tail_cons, List.tail_nil]
  refine mean_mono _ fun o _ => ?_
  by_cases e : ∃ σ, o = some σ ∧ S.valid k.1 (List.ofFn g) σ ∧ E σ
  · obtain ⟨σ, rfl, e⟩ := e
    erw [if_pos ⟨σ, rfl, e⟩]
    exact (ind_le_one _).trans ((mean_pure _ _).trans ind_true).ge
  · exact (ind_neg e).trans_le zero_le

/-- A hash value on which SampleInBall accepts no byte as a position. -/
def high255 : Out := fun _ => 255
theorem empty_challenge : sampleInBall high255 = 0 := by decide +kernel
/-- The answer on the nonce `y`. -/
def answerOn (y : Vec 5 ℤ) : Common.Sig := ⟨take 48 high255, modq y, fun _ => false⟩

theorem attempt_passes (o : Out) (A : Mat) (s : Pair) (mu : Bytes) : ∃ f : Vec 5 ℤ → Option Common.Sig,
    fixed (fun _ : Empty => ()) (Stock.attempt (fun _ => pure o) 55 A s mu) = ((boxInt 5 (-524287) 1048575).bind fun y => .pure (f y)) ∧
    ∀ y, sampleInBall o = 0 → size (centred (modq y)) < 524288 - 196 → size (lowBits (A.app (modq y))) < 261888 - 196 →
      f y = some ⟨take 48 o, modq y, fun _ => false⟩ :=
  ⟨_, rfl, fun y c h1 h2 => by
    have m : ∀ r : Vec 6 Fq, makeHint 0 r = fun _ => false := fun r => funext fun i => by simp [makeHint_form]
    simp only [c, zero_scale, add_zero, sub_zero, neg_zero, m, centred_zero, size_zero]
    exact if_pos ⟨h1, h2, by norm_num, by simp [weight]⟩⟩

theorem sign_eq (H expandA L sk m) : ∃ mu, (stock H expandA L).sign sk m = fixed (fun _ : Empty => ())
    (firstSome (Stock.attempt (fun x => pure (H x)) 55 sk.1.2 sk.2 mu) L) := ⟨_, Env.law_fixed _ _⟩

theorem answers (k) (hk : k ∈ (stock (fun _ => high255) (fun _ => 0) 1).keygen.support) (m) :
    3 / 5 ≤ mean ((stock (fun _ => high255) (fun _ => 0) 1).sign k.2 m) fun o => ind (∃ σ, o = some σ ∧
      (stock (fun _ => high255) (fun _ => 0) 1).valid k.1 m σ ∧ ∃ y ∈ (boxInt 5 (-524287) 1048575).support, σ = answerOn y) := by
  have hA : k.2.1.2 = 0 := by
    have : (stock (fun _ => high255) (fun _ => 0) 1).keygen = (unif Rho).bind fun rho => Stock.key.bind fun s =>
      .pure (((rho, 0), Common.image 0 s), (rho, 0), s) := Env.law_fixed _ _
    rw [this] at hk
    obtain ⟨rho, -, hk⟩ := (PMF.mem_support_bind_iff _ _ _).1 hk
    obtain ⟨s, -, hk⟩ := (PMF.mem_support_bind_iff _ _ _).1 hk
    cases (PMF.mem_support_pure_iff _ _).1 hk
    rfl
  obtain ⟨mu, e⟩ := sign_eq (fun _ => high255) (fun _ => 0) 1 k.2 m
  have a0 : ∀ v, Mat.app 0 v = 0 := fun v => funext fun c => by simp [Mat.app, ringMul]
  have l0 : lowBits 0 = 0 := funext fun _ => by show (decompose 0).2 = 0; decide +kernel
  obtain ⟨f, ef, hf⟩ := attempt_passes high255 0 k.2.2 mu
  rw [e, hA, firstSome_succ, fixed_seq, ef, mean_bind, mean_bind]
  refine (Bytes.Spectral.Witness.pass_rate (s := 0) (size_zero.trans_le (Nat.zero_le _))).trans (mean_mono _ fun y hy => ?_)
  rw [mean_pure, add_zero]
  by_cases t : size y < 524288 - 196
  · have t' := (size_centred_modq y).trans_lt t
    rw [hf y empty_challenge t' (by rw [a0, l0, size_zero]; norm_num)]
    refine (ind_le_one _).trans (le_mean _ fun o ho => (ind_pos ?_).ge)
    exact ⟨answerOn y, (PMF.mem_support_pure_iff _ _).1 ho, (valid_iff _ _ _).2 ⟨⟨t', rfl⟩, by simp [weight, answerOn]⟩, y, hy, rfl⟩
  · exact (ind_neg t).trans_le zero_le

/-- Each nonce of the standard's box has a name of 3,200 bytes. -/
theorem named {n : ℕ} : ∃ d : List Bool → Vec n ℤ, ∀ y ∈ (boxInt n (-524287) 1048575).support,
    ∃ x : List Bool, x.length ≤ 20 * (n * 256) ∧ y = d x := by
  obtain ⟨e⟩ : Nonempty (List.Vector Bool (20 * (n * 256)) ≃ Vec n (Fin (1048575 + 1))) :=
    Fintype.card_eq.1 (by rw [card_vector, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_bool, pow_mul]; norm_num)
  refine ⟨fun x => if h : x.length = 20 * (n * 256) then fun i => -524287 + (e ⟨x, h⟩ i).val else 0, fun y hy => ?_⟩
  obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
  refine ⟨(e.symm v).1, (e.symm v).2.le, ?_⟩
  beta_reduce
  rw [dif_pos (e.symm v).2]
  exact funext fun i => by rw [show (⟨(e.symm v).1, (e.symm v).2⟩ : List.Vector Bool _) = e.symm v from rfl, e.apply_symm_apply]

theorem passOn_calls {Sig : Type} (f₀ : Bytes × Sig) (n v) : (passOn f₀ n v).Calls (fun _ => true) (2 * n) := by
  induction n generalizing v with
  | zero => trivial
  | succ n ih =>
    refine ⟨by simp; omega, fun r => ?_⟩
    cases r with
    | inr f => trivial
    | inl m => exact ⟨by simp; omega, fun s => (ih _).mono (by simp; omega)⟩

/-- **Control:** the claim on short messages is false at 3,200 bytes. -/
theorem length_needed : ¬ ShortAt 3200 := fun h => by
  obtain ⟨d, hd⟩ := named (n := 5)
  let S := stock (fun _ => high255) (fun _ => 0) 1
  let E : Common.Sig → Prop := fun σ => ∃ y ∈ (boxInt 5 (-524287) 1048575).support, σ = answerOn y
  let f₀ : Bytes × Common.Sig := ([], ⟨[], 0, 0⟩)
  let C := answerOf S E f₀.2
  obtain ⟨forge, hP⟩ := plain_met (fun _ => high255) (fun _ => 0) 1 (unif Dig) 2 f₀ C.watcher (fun _ _ _ => trivial)
    fun _ _ _ => trivial
  have b := h _ _ 1 _ _ _ _ _ 2 _ _ _ C forge (fun _ _ _ x => answerOn (d x)) 4 4 1 hP
    (fun _ => ⟨(passOn_calls f₀ 2 []).of_le fun _ _ => rfl, (passOn_calls f₀ 2 []).of_le fun _ _ => rfl⟩) (fun _ v => (Prog.Calls.call_one v).map) (by norm_num) (by norm_num)
    (fun _ _ _ σ ⟨y, hy, e⟩ => (hd y hy).imp fun x hx => ⟨hx.1, by rw [e, ← hx.2]⟩) fun k v m => ?_
  · have z : S.strong S.valid (C.watcher.forger (unif Dig) fun _ => passOn f₀ 2 []) ≤ 0 := by
      simp only [Signer.strong, chance_eq, Signer.run, mean_bind, mean_map, Watcher.forger, mean_lawWith_map]
      refine mean_le _ fun k _ => never_new S E f₀.2 k.1 k.2 f₀ (fun v => ?_) 2 [] _
      have := congrArg List.length ((valid_iff _ _ _).1 v).1.2
      simp [f₀, take] at this
    have := (finds_ge S E f₀.2 answers).trans (b.trans (add_zero _).le)
    have := this.trans (add_le_add_left z _)
    rw [zero_add] at this
    have := ENNReal.toReal_mono (by finiteness) this
    norm_num at this
  · have := mean_unif_set {g : Dig | List.ofFn g = m} 1 (Set.encard_le_one_iff.2 fun a b ha hb =>
      List.ofFn_injective (ha.trans hb.symm))
    rw [card_Dig, Nat.cast_one] at this
    refine ((chance_eq _ _).trans_le this).trans (ENNReal.div_le_div_left ?_ _)
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by norm_num : 256 ≤ 512)

end LowerBounds.Reductions.Witness

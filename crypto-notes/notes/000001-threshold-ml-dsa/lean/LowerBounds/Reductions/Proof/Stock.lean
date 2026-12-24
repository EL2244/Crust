import Common.Tools.Verify
import Common.Ladder.Proof.StockLaw
import LowerBounds.Reductions.Proof.Chosen
import LowerBounds.Reductions.Statement.Stock
/-! # The facts on the stock signer, and the lower bounds for ML-DSA-65 -/
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000
noncomputable section
namespace LowerBounds.Reductions
open Common Classical Finset Function
open scoped ENNReal
variable {α β Z : Type} {V : Z → Type} {H : Bytes → Out} {expandA : Rho → Mat} {L ω : ℕ}

theorem fixed_seq (g : (z : Z) → V z) (p : Prog Z V α) (f : α → Prog Z V β) :
    fixed g (p >>= f) = (fixed g p).bind fun a => fixed g (f a) := by
  induction p with
  | ret a => exact (PMF.pure_bind a fun a => fixed g (f a)).symm
  | draw d k ih => exact (congrArg d.bind (funext ih)).trans (PMF.bind_bind ..).symm
  | ask x k ih => exact ih _

theorem mean_firstSome (g : (z : Z) → V z) (p : Prog Z V (Option α)) (E : α → Prop) (L : ℕ) :
    mean (fixed g (firstSome p L)) (fun o => ind (∃ a, o = some a ∧ E a)) ≤
      L * mean (fixed g p) fun o => ind (∃ a, o = some a ∧ E a) := by
  induction L with
  | zero => exact (mean_pure _ _).trans_le ((ind_neg (by simp)).trans_le zero_le)
  | succ L ih =>
    rw [firstSome_succ, fixed_seq, mean_bind, Nat.cast_succ, add_one_mul, add_comm, ← mean_add_const]
    refine mean_mono _ fun o _ => ?_
    cases o with
    | none => exact le_add_left ih
    | some a => exact (mean_pure _ _).trans_le le_self_add

theorem closed_pure (P : Prop) : Env.closed.law (pure P) = .pure True ↔ P := by
  rw [Env.law_pure]
  refine ⟨fun h => ?_, fun h => by rw [eq_true h]⟩
  have : P ∈ (PMF.pure True).support := h ▸ (PMF.mem_support_pure_iff _ _).2 rfl
  exact of_eq_true ((PMF.mem_support_pure_iff _ _).1 this)

theorem valid_iff (k : Key) (m : Bytes) (σ : Sig) : (mldsa H expandA L ω).valid k m σ ↔
    (size (centred σ.z) < 524288 - 196 ∧ σ.ct = take 48 (H (take 64 (H (take 64 (H (PK.of k.1 k.2).encode) ++ m)) ++
      w1Encode (point H k σ)))) ∧ weight σ.h ≤ ω := closed_pure _

theorem fixed_oracle (Γ : SigScheme Empty fun _ => Unit) (sk : Γ.SK) (p : WithSigner Γ.Sig α) (log) :
    fixed (fun _ => ()) ((p.via fun m => call (R := Two (fun _ : Empty => Unit) fun _ => Option Γ.Sig) (Sum.inr m)).serve
      (Γ.oracle sk) log) = lawWith ((Signer.closed Γ).oracle sk) p log := by
  induction p generalizing log with
  | ret a => rfl
  | draw d k ih => exact congrArg d.bind (funext fun b => ih b log)
  | ask m k ih =>
    refine (fixed_seq _ (Γ.oracle sk (.inr m) log) _).trans ?_
    have : fixed (fun _ => ()) (Γ.oracle sk (.inr m) log) = (Signer.closed Γ).oracle sk m log :=
      (fixed_seq _ (Γ.sign sk m) _).trans (congrArg (PMF.map _) (Env.law_fixed _ _).symm)
    rw [this]; exact congrArg (PMF.bind _) (funext fun r => ih r.1 r.2)

theorem strongIsSuf : StrongIsSuf := fun H expandA L B => by
  refine congrArg ENNReal.toReal (Eq.trans ?_ (mean_ind_true _))
  refine Eq.trans ?_ (congrArg (mean · ind) ((Env.law_fixed _ _).trans (fixed_seq _ _ _))).symm
  simp only [Signer.strong, Signer.run, chance_eq, mean_bind, mean_map]
  refine (congrArg (mean · _) (Env.law_fixed _ _)).trans (mean_congr _ fun k _ => ?_)
  refine Eq.trans ?_ (congrArg (mean · ind) (fixed_seq _ _ _)).symm
  rw [mean_bind]
  refine Eq.trans (mean_congr _ fun r _ => ?_) (congrArg (mean · _) 
    (fixed_oracle ((World.plain H expandA).mldsa true Stock.key L 55) k.2 (B k.1) []).symm)
  exact (ind_congr (and_congr_left' (valid_iff _ _ _))).trans (mean_pure _ ind).symm

theorem key_form {k} (hk : k ∈ (mldsa H expandA L ω).keygen.support) :
    k.1 = (k.2.1, Common.image k.2.1.2 k.2.2) ∧ size k.2.2.1 ≤ 4 ∧ size k.2.2.2 ≤ 4 := by
  have : (mldsa H expandA L ω).keygen = (unif Rho).bind fun rho => Stock.key.bind fun s =>
      .pure (((rho, expandA rho), Common.image (expandA rho) s), (rho, expandA rho), s) := Env.law_fixed _ _
  rw [this] at hk
  obtain ⟨rho, -, hk⟩ := (PMF.mem_support_bind_iff _ _ _).1 hk
  obtain ⟨s, hs, hk⟩ := (PMF.mem_support_bind_iff _ _ _).1 hk
  cases (PMF.mem_support_pure_iff _ _).1 hk
  exact ⟨rfl, Stock.key_short hs⟩

/-- The signature that a passing attempt with the nonce `y` and the hash value `ct` gives. -/
def made (H : Bytes → Out) (A : Mat) (s : Pair) (y : Vec 5 ℤ) (ct : Bytes) : Sig :=
  let c := sampleInBall (H ct)
  let ct0 := scale c (modq (low (Common.image A s)))
  ⟨ct, modq y + scale c (modq s.1), makeHint (-ct0) (A.app (modq y) - scale c (modq s.2) + ct0)⟩

theorem attempt_shape (g : (z : Z) → V z) (A : Mat) (s : Pair) (mu : Bytes) : ∃ f : Vec 5 ℤ → Option Sig,
    fixed g (Stock.attempt (fun x => pure (H x)) ω A s mu) = ((boxInt 5 (-524287) 1048575).bind fun y => .pure (f y)) ∧
    ∀ y σ, f y = some σ → ∃ ct, σ = made H A s y ct ∧
      size (lowBits (A.app (modq y) - scale (sampleInBall (H ct)) (modq s.2))) < 261888 - 196 ∧ weight σ.h ≤ ω ∧
      size (centred σ.z) < 524288 - 196 :=
  ⟨_, rfl, fun y σ e => by
    split_ifs at e with c
    obtain rfl := Option.some.inj e
    have c2 := c.2.1
    have c4 := c.2.2.2
    have c1 := c.1
    dsimp only at c1 c2 c4 ⊢
    refine ⟨take 48 (H (mu ++ w1Encode (highBits (A.app (modq y))))), ?_, c2, ?_, ?_⟩
    · simp only [made]
    · exact c4
    · exact c1⟩

/-- An event on answers is bounded by an event on nonces, for each of the `L` passes. -/
theorem sign_le (sk : (Rho × Mat) × Pair) (m : Bytes) (E : Sig → Prop) (Y : Vec 5 ℤ → Prop)
    (h : ∀ y ∈ (boxInt 5 (-524287) 1048575).support, ∀ ct,
      size (lowBits (sk.1.2.app (modq y) - scale (sampleInBall (H ct)) (modq sk.2.2))) < 261888 - 196 →
      weight (made H sk.1.2 sk.2 y ct).h ≤ ω → size (centred (made H sk.1.2 sk.2 y ct).z) < 524288 - 196 →
      E (made H sk.1.2 sk.2 y ct) → Y y) :
    chance ((mldsa H expandA L ω).sign sk m) (fun o => ∃ σ, o = some σ ∧ E σ) ≤
      L * chance (boxInt 5 (-524287) 1048575) Y := by
  obtain ⟨mu, e⟩ : ∃ mu, (mldsa H expandA L ω).sign sk m = fixed (fun _ : Empty => ())
      (firstSome (Stock.attempt (fun x => pure (H x)) ω sk.1.2 sk.2 mu) L) := ⟨_, Env.law_fixed _ _⟩
  rw [chance_eq, chance_eq, e]
  refine (mean_firstSome _ _ E L).trans (mul_le_mul_right ?_ _)
  obtain ⟨f, e, hf⟩ := attempt_shape (H := H) (ω := ω) (fun _ : Empty => ()) sk.1.2 sk.2 mu
  rw [e, mean_bind]
  refine mean_mono _ fun y hy => ?_
  rw [mean_pure]
  refine ind_mono ?_
  rintro ⟨σ, e, hE⟩
  obtain ⟨ct, rfl, h1, h2, h3⟩ := hf y σ e
  exact h y hy ct h1 h2 h3 hE

theorem zero_point (k : Key) {s : Pair} (h1 : size s.1 ≤ 10000) (h2 : size s.2 ≤ 1248) (e : k.2 = Common.image k.1.2 s)
    (m : Bytes) :
    ∃ σ, (mldsa H expandA L ω).valid k m σ ∧ point H k σ = 0 := by
  let ct := take 48 (H (take 64 (H (take 64 (H (PK.of k.1 k.2).encode) ++ m)) ++ w1Encode 0))
  let c := sampleInBall (H ct)
  suffices p0 : point H k ⟨ct, scale c (modq s.1), fun _ => false⟩ = 0 by
    refine ⟨⟨ct, scale c (modq s.1), fun _ => false⟩, (valid_iff _ _ _).2 ⟨⟨?_, ?_⟩, by simp [weight]⟩, p0⟩
    · exact (size_scale_challenge _ ((size_centred_modq _).trans h1)).trans_lt (by norm_num)
    · rw [p0]
  · have p : point H k ⟨ct, scale c (modq s.1), fun _ => false⟩ =
        highBits (0 + (scale c (modq (low k.2)) - scale c (modq s.2))) := by
      have : k.1.2.app (scale c (modq s.1)) - scale c (scaleUp (high k.2)) =
          0 + (scale c (modq (low k.2)) - scale c (modq s.2)) := by
        rw [verifier_point, app_scale]
        conv_lhs => rw [e, Common.image, Common.scale_add]
        rw [← Common.image, ← e]; abel
      rw [← this, highBits_fun]; rfl
    have l0 : lowBits 0 = 0 := funext fun _ => by rewrite [lowBits_form]; show (decompose 0).2 = 0; decide +kernel
    have h0 : highBits 0 = 0 := funext fun _ => by rewrite [highBits_form]; show useHint false 0 = 0; decide +kernel
    have b1 := size_challenge_low (H ct) k.2
    have b2 : size (centred (scale c (modq s.2))) ≤ 49 * 1248 := size_scale_challenge _ ((size_centred_modq _).trans h2)
    have b3 := size_sub (scale c (modq (low k.2))) (scale c (modq s.2))
    rw [p, highBits_stable (by rw [l0, size_zero]; simp only [c] at *; omega), h0]

theorem allSignable : AllSignable := fun H expandA L _ _ P hP =>
  have : Nonempty Sig := ⟨⟨[], 0, 0⟩⟩
  exists_forge P _ fun k hk m => by
    obtain ⟨s, h1, h2, e⟩ := hP k hk
    exact (zero_point k.1 h1 h2 e m).imp fun _ => And.left

theorem mostlyRegular : MostlyRegular := by
  simpa only [MostlyRegular, chance_eq, Regular, not_le, one_div] using Ladder.irregular

theorem freshPoint : FreshPoint := fun H expandA L k hk hA m u => by
  obtain ⟨e, -, h2⟩ := key_form hk
  rw [e] at hA ⊢
  refine (sign_le k.2 m _ (fun y => highBits (k.2.1.2.app (modq y)) = u) fun y _ ct h _ _ hu => ?_).trans ?_
  · rw [← hu]; exact (Stock.w1At_attempt k.2.1 h2 (modq y) (H ct) ct h).symm
  · have := Ladder.w1_mass hA u
    rw [Ladder.nonce, mean_map'] at this
    rw [chance_eq, div_eq_mul_inv]; exact mul_le_mul_right this _

theorem fewHints : FewHints := fun H expandA L sk m => by
  refine le_antisymm ((sign_le sk m (fun σ => 55 < weight σ.h) (fun _ => False) fun _ _ _ _ h _ h' => by omega).trans_eq ?_) zero_le
  rw [chance_eq, ind_false, mean_const, mul_zero]

theorem stockSet : StockSet := fun H expandA L k hk m => by
  obtain ⟨e, -, h2⟩ := key_form hk
  rw [e]
  refine le_antisymm ((sign_le k.2 m _ (fun _ => False) fun y _ ct h hw hz hE => hE ?_).trans_eq
    (by rw [chance_eq, ind_false, mean_const, mul_zero])) zero_le
  · have r := Ladder.rest_eq k.2.1.2 k.2.2 (sampleInBall (H ct)) (modq y)
    have b : size (centred (scale (sampleInBall (H ct)) (modq k.2.2.2))) ≤ 49 * 4 :=
      size_scale_challenge _ ((size_centred_modq _).trans h2)
    have s := highBits_stable (w := k.2.1.2.app (modq y) - scale (sampleInBall (H ct)) (modq k.2.2.2))
      (s := scale (sampleInBall (H ct)) (modq k.2.2.2)) (by omega)
    rw [sub_add_cancel] at s
    refine ⟨hz, ?_, (Stock.w1At_attempt k.2.1 h2 (modq y) (H ct) ct h).trans ?_, hw⟩ <;> simp only [made] <;> rw [r]
    exacts [h, s]

theorem centred_made {A : Mat} {s : Pair} (h1 : size s.1 ≤ 4) {y : Vec 5 ℤ} (hy : y ∈ (boxInt 5 (-524287) 1048575).support)
    (ct : Bytes) : size (y - centred (made H A s y ct).z) ≤ 196 := by
  have b := size_scale_challenge_int (H ct) h1
  have hy' : size y ≤ 524288 := size_le_iff.2 fun i => by have := boxInt_range hy i; omega
  have := size_add_le y (scale (sampleInBall (H ct)) s.1)
  have e : (made H A s y ct).z = modq (y + scale (sampleInBall (H ct)) s.1) := by rw [modq_add, modq_scale]; rfl
  rw [e, centred_modq _ (by simp only [q]; omega), sub_add_cancel_left, size_neg_eq]; exact b

theorem nearNonce : NearNonce := fun H expandA L E k hk m => by
  obtain ⟨e, h1, h2⟩ := key_form hk
  rw [e]
  refine sign_le k.2 m _ _ fun y hy ct h _ _ hE => ⟨_, _, hE, centred_made h1 hy ct, ?_⟩
  have b : size (centred (scale (sampleInBall (H ct)) (modq k.2.2.2))) ≤ 49 * 4 :=
    size_scale_challenge _ ((size_centred_modq _).trans h2)
  have := lowBits_stable (w := k.2.1.2.app (modq y) - scale (sampleInBall (H ct)) (modq k.2.2.2))
    (s := scale (sampleInBall (H ct)) (modq k.2.2.2)) (by omega)
  rw [sub_add_cancel] at this
  have r := Ladder.rest_eq k.2.1.2 k.2.2 (sampleInBall (H ct)) (modq y)
  simp only [made]
  rw [r, this, add_sub_cancel_left]; exact b

theorem count_narrow : (1280 : ℕ).choose 128 * (1048576 ^ 128 * 524681 ^ 1152) * 2 ^ 550 ≤ 1048576 ^ 1280 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel

theorem card_inner : #{a : Fin (1048575 + 1) | (-524287 + (a.val : ℤ)).natAbs ≤ 262340} ≤ 524681 := by
  refine (card_le_card_of_injOn (t := Ico 261947 786628) Fin.val (fun a ha => ?_) Fin.val_injective.injOn).trans (by simp)
  have := (mem_filter.1 ha).2
  simp only [coe_Ico, Set.mem_Ico]; omega

theorem few_outer {n k N w : ℕ} (hk : k ≤ n) (W : Finset (Fin N)) (hW : #W ≤ w) :
    ({v : Fin n → Fin N | #{i | v i ∉ W} ≤ k} : Set _).encard ≤ (n.choose k * (N ^ k * w ^ (n - k)) : ℕ) := by
  let U := (powersetCard k (univ : Finset (Fin n))).biUnion fun S => Fintype.piFinset fun i => if i ∈ S then univ else W
  refine (Set.encard_le_encard (t := U) fun v hv => ?_).trans ?_
  · obtain ⟨S, hS, hc⟩ := exists_superset_card_eq hv (by simpa using hk)
    refine mem_biUnion.2 ⟨S, mem_powersetCard.2 ⟨subset_univ _, hc⟩, Fintype.mem_piFinset.2 fun i => ?_⟩
    split_ifs with hi
    · exact mem_univ _
    · exact by_contra fun h => hi (hS (mem_filter.2 ⟨mem_univ _, h⟩))
  · rw [Set.encard_coe_eq_coe_finsetCard, Nat.cast_le]
    refine (card_biUnion_le_card_mul _ _ (N ^ k * w ^ (n - k)) fun S hS => ?_).trans_eq (by simp)
    have c := (mem_powersetCard.1 hS).2
    simp only [Fintype.card_piFinset, apply_ite card, card_univ, Fintype.card_fin, prod_ite, prod_const,
      filter_mem_eq_inter, univ_inter, c]
    rw [filter_notMem_eq_sdiff, card_univ_sdiff, Fintype.card_fin, c]
    gcongr

theorem frac {a b c : ℕ} (hb : 0 < b) (h : a * 2 ^ c ≤ b) : (a : ℝ≥0∞) / b ≤ (2 ^ c)⁻¹ := by
  rw [ENNReal.div_le_iff (by simpa using hb.ne') (by simp), mul_comm, ← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (.inl (by simp)) (.inl (by simp))]
  exact_mod_cast h

theorem wideResponses : WideResponses := fun H expandA L k hk m => by
  obtain ⟨-, h1, -⟩ := key_form hk
  refine (sign_le k.2 m _ (fun y => #{i | ¬ (y i).natAbs ≤ 262340} ≤ 128) fun y hy ct _ _ _ hE => ?_).trans ?_
  · refine le_trans (card_le_card fun i hi => mem_filter.2 ⟨mem_univ _, ?_⟩) hE
    have a := (mem_filter.1 hi).2
    have b := size_le_iff.1 (centred_made (H := H) (A := k.2.1.2) h1 hy ct) i
    rw [Pi.sub_apply] at b; omega
  · have := mean_unif_set _ _ (few_outer (n := 5 * 256) (k := 128) (by norm_num) _ card_inner)
    rw [chance_eq, boxInt, mean_map', div_eq_mul_inv]
    refine mul_le_mul_right (le_trans (le_of_eq (mean_congr _ fun v _ => ind_congr ?_)) (this.trans ?_)) _
    · simp only [Set.mem_ofPred_eq, mem_filter, mem_univ, true_and]
    · rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      exact frac (pow_pos (by norm_num) _) count_narrow

theorem valid_lenient {k m σ} (h : (stock H expandA L).valid k m σ) : lenient H expandA L k m σ :=
  (valid_iff _ _ _).2 ⟨((valid_iff _ _ _).1 h).1, weight_le _⟩

theorem only_mono {PK Sig Msg Rep Coins : Type} {W : Watcher PK Sig Msg Rep Coins} {E E' : PK → Bytes → Sig → Prop}
    (h : W.Only E) (i : ∀ k m s, E k m s → E' k m s) : W.Only E' := fun pk v => by
  have := leaves_bind (f := pure) (P := fun o => ∀ f, o = some f → E' pk f.1 f.2) (h pk v) fun o ho f e => i _ _ _ (ho f e)
  rwa [bind_pure] at this

theorem oneRound : OneRound := fun H expandA L _ _ _ P ν n φ δ R C forge list Q N b K κ h hR hb hK hC hκ => by
  refine (shownSignatures _ _ _ _ _ _ P _ _ ν n φ δ R _ forge h.proves h.forges h.test h.follow
    (fun _ _ _ => id) fun pk v g f e => ?_).trans ?_
  · split_ifs at e with he
    cases e; exact (C.sound pk v g he).1
  · refine add_le_add_left (φ.mono (add_le_add_right ?_ _)) _
    refine chosenKind _ _ _ _ _ _ _ ν R C (fun k => Regular k.1.2) Q N b κ _ hR hb hκ fun k hk hA v => ?_
    rw [chance_eq, mean_bind]
    refine mean_le _ fun g _ => ?_
    rw [mean_map]
    refine (mean_ind_mono _ (E' := fun o => ∃ u ∈ list k.1 v g, ∃ σ, o = some σ ∧ point H k.1 σ = u)
      fun o _ ⟨σ, e, hσ⟩ => ⟨_, hC _ _ _ _ hσ, σ, e, rfl⟩).trans ((mean_ind_exists_le _ _ _).trans ?_)
    refine (sum_le_card_nsmul _ _ _ fun u _ => (chance_eq _ _).ge.trans (freshPoint H expandA L k hk hA _ u)).trans ?_
    rw [nsmul_eq_mul]; gcongr; exact hK _ _ _

/-- No bound on the calls is needed for a kind that the signer never gives. -/
theorem never_run {PK SK Sig Msg Rep Coins : Type} (W : Watcher PK Sig Msg Rep Coins) (S : Signer PK SK Sig)
    (E : PK → Bytes → Sig → Prop) (ν : PMF Coins) (R : Reduction PK Sig Msg Rep) (hW : W.Only E)
    (hE : ∀ k ∈ S.keygen.support, ∀ m, chance (S.sign k.2 m) (fun o => ∃ s, o = some s ∧ E k.1 m s) = 0) :
    W.given S ν R = 0 := by
  simp only [Watcher.given, chance_eq, Signer.run, mean_bind, mean_map] at hE ⊢
  refine le_antisymm (mean_le _ fun k hk => (never W S E ν k.1 k.2 hW (hE k hk) (R k.1) _ _).trans ?_) zero_le
  simp

theorem hintGate : HintGate := fun H expandA L _ _ _ P ν n φ δ R W forge h hW => by
  refine (shownSignatures _ _ _ _ _ _ P _ _ ν n φ δ R W forge h.proves h.forges h.test h.follow
    (fun _ _ _ => valid_lenient) (only_mono hW fun _ _ _ => And.left)).trans_eq ?_
  rw [never_run W _ _ ν R (only_mono hW fun _ _ _ => And.right) fun k _ m => fewHints H expandA L k.2 m, add_zero]

theorem outsideStockSet : OutsideStockSet := fun H expandA L _ _ _ P ν n φ δ R W forge V h hV hW => by
  refine (shownSignatures _ _ _ _ _ _ P _ V ν n φ δ R W forge h.proves h.forges h.test h.follow hV
    (only_mono hW fun _ _ _ => And.left)).trans_eq ?_
  rw [never_run W _ _ ν R (only_mono hW fun _ _ _ => And.right) (stockSet H expandA L), add_zero]

theorem narrowResponses : NarrowResponses := fun H expandA L _ _ _ P ν n φ δ R W forge Q N h hR hW => by
  refine (shownSignatures _ _ _ _ _ _ P _ _ ν n φ δ R W forge h.proves h.forges h.test h.follow
    (fun _ _ _ => id) (only_mono hW fun _ _ _ => And.left)).trans ?_
  refine add_le_add_left (φ.mono (add_le_add_right ?_ _)) _
  exact rareKind _ _ _ _ _ _ _ _ ν R W Q N _ hR (only_mono hW fun _ _ _ => And.right) (wideResponses H expandA L)

end LowerBounds.Reductions

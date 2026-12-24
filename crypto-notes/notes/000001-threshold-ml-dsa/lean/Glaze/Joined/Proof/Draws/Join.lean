import Glaze.Joined.Statement.Programmed
import Glaze.Joined.Proof.Draws.Main
import Glaze.Joined.Proof.Fixed.Main
import Glaze.Joined.Proof.Whole.ToBoard
import Glaze.Joined.Proof.Whole.Refused
import Glaze.Joined.Proof.Whole.Secure
/-! # Corollary A1 from its parts -/
noncomputable section
namespace Glaze.Game.Joined
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest Real
open Finset hiding image
variable {Γ : Setting} {S : Session Γ}

theorem redrawn_mono {N Qt : ℕ} {ε a d d' x y : ℝ} (ha : 1 < a) (x0 : 0 ≤ x) (h : x ≤ y) : redrawn N Qt ε a d d' x ≤ redrawn N Qt ε a d d' y :=
  add_le_add_right (mul_le_mul_of_nonneg_left (rpow_le_rpow x0 h (sub_nonneg.2 ((div_le_one (by linarith)).2 ha.le))) (exp_pos _).le) _
theorem sampled_of (h : Argues) (hR : RecastCounts) : Sampled := by
  intro Γ S D oneKey d n C A ε a p p' on sound near early one few c e0 ha p0 close
  obtain ⟨a₁, c₁⟩ := seeds Γ _ _ _ (D.begins S) oneKey d (model₇ (D.argued S) n.Qa n.Qs) (.random (laws₇ (D.argued S))) C n A on.1 sound few c
  obtain ⟨a₂, c₂⟩ := names Γ (D.argued S) C n _ c₁
  have a₃ := redraws Γ S D C n.unnamed n.Qa (unnamed C n.Qa n.Qs (unseeded C A)) ε a p p' sound (hR.2 Γ C _ on) e0 ha p0 close
  rw [sameCaps] at a₃
  obtain ⟨a₄, c₄⟩ := h Γ S C n.unnamed _ on sound (nearHaarTamed _ near) early one (redrawnCounts Γ S D _ _ c₂)
  have sum {w x y r s m : ℝ} (h₁ : w ≤ x + s) (h₂ : x ≤ y + m) (h₃ : y ≤ r) : w ≤ s + m + r := by linarith
  exact ⟨sum a₁ a₂ (a₃.trans (redrawn_mono ha ENNReal.toReal_nonneg a₄)), c₄⟩
theorem Setting.Tabled.near {P T e η} (h : Γ.Tabled P T e η) (on : Γ.OnLines) : (sampling P T).Near (2⁻¹ ^ 209) 16384 (Game.price e) (70.4 * 2⁻¹ ^ 95 + η) :=
  ⟨fun t ht => priced _ (on.2 t) _ _ e h.small.1 h.small.2.1 (h.rows t ht), testPriced.1 T η h.small.2.2 h.test⟩
theorem price_nonneg (e : ℝ) : 0 ≤ Game.price e := by unfold Game.price; positivity
theorem same {S : Session Γ} {C} (n n' : Numbers) (A : Adversary (scheme₂ Γ realTest S) (Forgery (types Γ))) (e : n.Qa = n'.Qa) (e' : n.Qs = n'.Qs) :
    advantage₂ n C A = advantage₂ n' C A := by unfold advantage₂; rw [e, e']
theorem total_calls (n : Numbers) : n.unnamed.extracted.delayed.realized.calls ≤ n.total := by
  simp only [Numbers.delayed, Numbers.extracted, Numbers.unnamed, Numbers.realized, Numbers.calls, Numbers.total]; omega
theorem proofLoss_nonneg (n : Numbers) (N : ℕ) : 0 ≤ proofLoss n N := by unfold proofLoss argumentLoss; positivity
attribute [local irreducible] solver in
/-- Over the ideal session, for all near draws. The bound under the power leaves out the names. -/
theorem over_early (hB : Sampled) (hO : EarlyOrder) (hE : Early) (hW : Boarded) (D : Draws Γ.R) {oneKey d} {n : Numbers} {C} {U : PieceSet Γ.ρ} (j)
    (A : Adversary (D.protocol (early Γ) oneKey d) (Forgery (types Γ))) {ε a p p' : ℝ} (sp : Γ.Specified n) (e0 : 0 ≤ ε) (ha : 1 < a) (p0 : 0 ≤ p) (near : D.Near ε a p p')
    (sub : C ⊆ U.1) (c : Moves n A) (cap : n.total ≤ 2 ^ 180) : let B := solver n.unnamed.extracted.delayed C U j (delay C (Draws.lowered n C A))
    Draws.forgery n C A ≤ seedLoss n d Γ.ρ.N + nameLoss n + redrawn (n.Qa * (Γ.ρ.N - #C)) n.Qa ε a p p' (proofLoss n.unnamed Γ.ρ.N + n.unnamed.extracted.delayed.boarded Γ.ρ (hardness U B)) ∧
    ∀ o k, Law.Calls (fun _ => true) (B o k) (n.total + 2 ^ 34 * n.Qa) := by
  intro B
  obtain ⟨a₁, c₁⟩ := hB Γ _ D oneKey d n C A ε a p p' sp.lines sp.dealer sp.rotation rfl (hO Γ) (Joins.few sp.lines.1 sub) c e0 ha p0 near
  obtain ⟨a₂, c₂⟩ := hE Γ realTest n.unnamed.extracted C (Draws.lowered n C A)
  obtain ⟨a₃, c₄⟩ := hW Γ n.unnamed.extracted.delayed C U j _ ⟨sp.lines, sp.rotation, sp.dealer, sp.covers, sp.figures, sp.caps⟩ sub (c₂ c₁) ((total_calls n).trans cap)
  simp only [B]
  refine ⟨a₁.trans (add_le_add_right (redrawn_mono ha (add_nonneg ENNReal.toReal_nonneg (proofLoss_nonneg ..)) ((add_comm ..).trans_le (add_le_add_right ?_ _))) _),
    fun o k => Law.calls_mono (c₄ o k) (by have := total_calls n; rw [show n.unnamed.extracted.delayed.Qa = n.Qa from rfl]; omega)⟩
  exact ((same n n.unnamed.extracted _ rfl rfl).trans (a₂.trans (same _ n.unnamed.extracted.delayed _ rfl rfl))).trans_le a₃
theorem boarded_ge (hT : TrialFigures) {n : Numbers} (one : 1 ≤ n.R) (ρ : Row) (x : ℝ) : 2⁻¹ ^ 192 ≤ n.boarded ρ x := by
  have F : 1 ≤ trialFactor n.tests := one_le_exp (div_nonneg (by positivity) (mul_nonneg (by linarith [hT.1]) (by linarith [hT.2.1])))
  have pool : 0 ≤ poolLoss n ρ := by unfold poolLoss; positivity
  have big {y : ℝ} (h : 2⁻¹ ^ 192 ≤ y) : 2⁻¹ ^ 192 ≤ 2 ^ (0.52 : ℝ) * n.R * y :=
    h.trans (le_mul_of_one_le_left (le_trans (by positivity) h) (one_le_mul_of_one_le_of_one_le (one_le_rpow one_le_two (by norm_num)) one))
  have inner := (big (le_max_left _ (x + n.Qa * n.spill + (n.realized.calls + 2 ^ 114) ^ 2 / 2 ^ 513))).trans (le_add_of_nonneg_left
    (show 0 ≤ poolLoss n ρ + 9.1 * n.Qa / 2 ^ 163 + 2⁻¹ ^ 215 + (n.realized.calls : ℝ) ^ 2 / 2 ^ 508 + 46 * n.realized.calls / 2 ^ 256 by positivity))
  exact (inner.trans (le_mul_of_one_le_left (le_trans (by positivity) inner) F)).trans (le_add_of_nonneg_left (exp_pos _).le)
attribute [local irreducible] solver in
theorem withSamplers_of (hB : Sampled) (hO : EarlyOrder) (hE : Early) (hW : Boarded) (hT : TrialFigures) : WithSamplers := by
  intro Γ P T e η oneKey d n C U j A sp tabled sub c cap B
  obtain ⟨a, calls⟩ := over_early hB hO hE hW _ j A sp (by positivity) (by norm_num) (price_nonneg e) (tabled.near sp.lines) sub c cap
  have name : 0 ≤ nameLoss n := by unfold nameLoss; positivity
  have up (x : ℝ) : proofLoss n.unnamed Γ.ρ.N + n.unnamed.extracted.delayed.boarded Γ.ρ x ≤ n.inPrint x := by linarith [in_print hT sp cap x]
  simp only [B]
  exact ⟨a.trans (add_le_add_right (redrawn_mono (by norm_num) (add_nonneg (proofLoss_nonneg ..) (le_trans (by positivity)
    (boarded_ge hT (n := n.unnamed.extracted.delayed) (Joins.one_le_rate sp.dealer.rate) ..))) (up _)) _), calls⟩
attribute [local irreducible] solver in
/-- On the engine, for all near draws. -/
theorem over_engine (hB : Sampled) (hO : OnEngine.Ordered) (hE : OnEngine.ToSession) (hW : Boarded) (D : Draws Γ.R) {oneKey d r} {n : Numbers} {C} {U : PieceSet Γ.ρ} (j)
    (A : Adversary (D.protocol (OnEngine.engine Γ C r) oneKey d) (Forgery (types Γ))) {ε a p p' y : ℝ} (sp : Γ.Specified n) (e0 : 0 ≤ ε) (ha : 1 < a) (p0 : 0 ≤ p) (near : D.Near ε a p p')
    (sub : C ⊆ U.1) (c : Moves n A) (cap : n.total ≤ 2 ^ 180) : let n' := n.unnamed.extracted; let A' := Draws.lowered n C A; let B := solver n'.delayed C U j (OnEngine.reduce A')
    (OnEngine.total n' A' (n'.delayed.boarded Γ.ρ (hardness U B)) + proofLoss n.unnamed Γ.ρ.N ≤ y →
      Draws.forgery n C A ≤ seedLoss n d Γ.ρ.N + nameLoss n + redrawn (n.Qa * (Γ.ρ.N - #C)) n.Qa ε a p p' y) ∧ ∀ o k, Law.Calls (fun _ => true) (B o k) (n.total + 2 ^ 34 * n.Qa) := by
  intro n' A' B
  have few := Joins.few sp.lines.1 sub
  obtain ⟨a₁, c₁⟩ := hB Γ _ _ oneKey d n C A _ _ _ _ sp.lines sp.dealer sp.rotation rfl (hO Γ C r) few c e0 ha p0 near
  obtain ⟨a₂, c₂⟩ := hE Γ realTest C r n.unnamed.extracted A' sp.lines few
  obtain ⟨a₃, c₄⟩ := hW Γ n.unnamed.extracted.delayed C U j _ ⟨sp.lines, sp.rotation, sp.dealer, sp.covers, sp.figures, sp.caps⟩ sub (c₂ c₁) ((total_calls n).trans cap)
  simp only [B, n']
  have mono {x y : ℝ} (h : x ≤ y) : OnEngine.total n.unnamed.extracted A' x ≤ OnEngine.total n.unnamed.extracted A' y :=
    add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_right h _) (by unfold Moulin.Engine.factor; positivity)) _
  exact ⟨fun h => a₁.trans (add_le_add_right (redrawn_mono ha (add_nonneg ENNReal.toReal_nonneg (proofLoss_nonneg ..)) ((add_le_add_left
    (((same n n.unnamed.extracted _ rfl rfl).trans_le a₂).trans (mono ((same _ n.unnamed.extracted.delayed _ rfl rfl).trans_le a₃))) _).trans h)) _),
    fun o k => Law.calls_mono (c₄ o k) (by have := total_calls n; rw [show n.unnamed.extracted.delayed.Qa = n.Qa from rfl]; omega)⟩
attribute [local irreducible] solver in
theorem OnEngine.withSamplers_of (hB : Sampled) (hO : OnEngine.Ordered) (hE : OnEngine.ToSession) (hW : Boarded) : OnEngine.WithSamplers := by
  intro Γ P T e η oneKey d r n C U j A sp tabled sub c cap
  exact (over_engine hB hO hE hW _ j A sp (by positivity) (by norm_num) (price_nonneg e) (tabled.near sp.lines) sub c cap).imp_left (· le_rfl)

theorem samplerFigures : SamplerFigures := by
  intro n qa N hN x hx
  have x0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  replace qa : (n.Qa : ℝ) ≤ 2 ^ 72 := by exact_mod_cast qa
  replace hN : (N : ℝ) ≤ 25 := by exact_mod_cast hN
  have a0 : (0 : ℝ) ≤ n.Qa := Nat.cast_nonneg _
  have power : x ^ (1 - 1 / 16384 : ℝ) ≤ 2 ^ (0.01172 : ℝ) * x := by
    rw [sub_eq_add_neg, rpow_add x0, rpow_one, mul_comm]
    refine mul_le_mul_of_nonneg_right ((rpow_le_rpow_of_nonpos (by positivity) hx (by norm_num)).trans ?_) x0.le
    rw [inv_pow, ← rpow_natCast, ← rpow_neg zero_le_two, ← rpow_mul zero_le_two]
    exact rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
  have main {e η p b : ℝ} (η0 : 0 ≤ η) (hp : Game.price e ≤ p) (hb : 2 ^ 72 * 25 * p + 4096 * 2 ^ 72 * (70.4 * 2⁻¹ ^ 95 + η) ≤ 0.693147 * (b - 0.01172)) (b0 : 0.01172 ≤ b) :
      n.sampled N e η x ≤ 2⁻¹ ^ 219 + n.Qa / 2 ^ 204 + 2 ^ b * x := by
    have p0 := price_nonneg e
    refine add_le_add (add_le_add_right (by push_cast; nlinarith) _) ((mul_le_mul (show _ ≤ (2 : ℝ) ^ (b - 0.01172) from ?_) power (by positivity) (by positivity)).trans_eq ?_)
    · rw [rpow_def_of_pos two_pos]
      refine exp_le_exp.2 (le_trans (le_trans ?_ hb) (mul_le_mul_of_nonneg_right (by linarith [log_two_gt_d9]) (by linarith)))
      push_cast
      gcongr
    · rw [← mul_assoc, ← rpow_add two_pos, sub_add_cancel]
  have s₁ := Fixed.rpow_le_of (x := -0.2) (y := 0.8706) 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have s₂ := Fixed.rpow_le_of (x := -0.4) (y := 0.758) 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have s₃ := Fixed.rpow_le_of (x := -0.26) (y := 0.8352) 50 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have price {e y : ℝ} (e0 : 0 ≤ e) (h : e ≤ y) : Game.price e ≤ 1.002 * 64 * (y + 0.8706 * 2⁻¹ ^ 47) ^ 2 + 0.8352 * 2⁻¹ ^ 81 := by
    rw [Game.price, show (-47.2 : ℝ) = -0.2 - (47 : ℕ) by norm_num, show (-81.26 : ℝ) = -0.26 - (81 : ℕ) by norm_num, Fixed.split_rpow, Fixed.split_rpow]
    gcongr
  refine ⟨main (by positivity) (price (by positivity) (y := 0.758 * 2⁻¹ ^ 44) ?_) (by norm_num) (by norm_num), main (by positivity) (price (by positivity) le_rfl) (by norm_num) (by norm_num)⟩
  rw [show (-44.4 : ℝ) = -0.4 - (44 : ℕ) by norm_num, Fixed.split_rpow]
  gcongr
theorem coded_near (on : Γ.OnLines) {reciprocal root} (starts : Starts reciprocal root) (t) :
    ((coded Γ.line reciprocal root).line t).Near (Γ.line t) (2⁻¹ ^ 209) 16384 (Game.price (2 ^ (-44.4 : ℝ))) := priced _ (on.2 t) _ _ _ (by positivity) (by
  rw [inv_pow, ← rpow_natCast, ← rpow_neg zero_le_two]; exact rpow_le_rpow_of_exponent_le one_le_two (by norm_num)) (programsMeet _ (on.2 t) _ (seriesSharp _ (on.2 t) _ _ starts))
theorem withCode_of (hB : Sampled) (hO : EarlyOrder) (hE : Early) (hW : Boarded) (hT : TrialFigures) (hL : ListSound) (hN : SpecNearHaar) (hF : Figured) (hH : Heavy.Specifies) : WithCode := by
  intro ρ row L ok cut more reciprocal root starts Γ oneKey d R Qa Qs q qM C U j A n rate sub c qa qs cap
  have sp := specified hL hN hF hH row ok cut more q qM rate qa qs
  obtain ⟨a, -⟩ := over_early (Γ := Γ) hB hO hE hW _ j A sp (ε := 2⁻¹ ^ 209) (a := 16384) (by positivity) (by norm_num) (price_nonneg (2 ^ (-44.4 : ℝ)))
    ⟨fun t _ => coded_near sp.lines starts t, testPriced.1 _ (2⁻¹ ^ 94) (by positivity) testMeets⟩ sub c cap
  have b := (samplerFigures n qa (ρ.N - #C) ((Nat.sub_le ..).trans (OnLines.narrow sp.lines).2.2) _
    ((boarded_ge hT (n := n.unnamed.extracted.delayed) (Joins.one_le_rate sp.dealer.rate) ρ (hardness U (solver n.unnamed.extracted.delayed C U j (delay C (Draws.lowered n C A))))).trans
      (le_add_of_nonneg_left (proofLoss_nonneg n.unnamed ρ.N)))).1
  have name : 0 ≤ nameLoss n := by unfold nameLoss; positivity
  have one : (1 : ℝ) ≤ 2 ^ (0.15 : ℝ) := one_le_rpow one_le_two (by norm_num)
  have sum {w s m r t k y i : ℝ} (h₁ : w ≤ s + m + r) (h₂ : r ≤ t + k * y) (h₃ : m + y ≤ i) (m0 : 0 ≤ m) (k1 : 1 ≤ k) : w ≤ s + t + k * i := by nlinarith
  exact (sum a b ((add_assoc ..).symm.trans_le (in_print hT sp cap _)) name one).trans_eq (by rw [← add_assoc]; rfl)
attribute [local irreducible] solver in
theorem OnEngine.withCode_of (hB : Sampled) (hO : OnEngine.Ordered) (hE : OnEngine.ToSession) (hW : Boarded) (hT : TrialFigures) (hL : ListSound) (hN : SpecNearHaar) (hF : Figured)
    (hH : Heavy.Specifies) : OnEngine.WithCode := by
  intro ρ row L ok cut more reciprocal root starts Γ oneKey d r R Qa Qs q qM C U j A n rate sub c qa qs cap n' A'
  have sp := specified hL hN hF hH row ok cut more q qM rate qa qs
  have p := in_print hT sp cap (hardness U (solver n'.delayed C U j (reduce A')))
  have name : 0 ≤ nameLoss n := by unfold nameLoss; positivity
  have up {m p t e f k b i : ℝ} (h₂ : m + p + b ≤ i) (h₃ : 1 ≤ f) (h₄ : 0 ≤ m) (h₅ : 0 ≤ p) : t + e + f * (k + b) + p ≤ t + e + f * (k + 0) - e + e + f * i := by nlinarith
  have a := (over_engine (Γ := Γ) hB hO hE hW _ j A sp (ε := 2⁻¹ ^ 209) (a := 16384) (by positivity) (by norm_num) (price_nonneg (2 ^ (-44.4 : ℝ)))
    ⟨fun t _ => coded_near sp.lines starts t, testPriced.1 _ (2⁻¹ ^ 94) (by positivity) testMeets⟩ sub c cap).1
    ((up p (one_le_factor r) name (proofLoss_nonneg ..)).trans (le_max_right (2⁻¹ ^ 192) _))
  refine (a.trans (add_le_add_right (samplerFigures n qa (ρ.N - #C) ((Nat.sub_le ..).trans (OnLines.narrow sp.lines).2.2) _ (le_max_left ..)).1 _)).trans_eq ?_
  rw [← add_assoc, ← add_assoc]; rfl
theorem swapsDrawn : SwapsDrawn := by
  intro Γ S D oneKey d n C A
  let M : Model (D.protocol S oneKey d) := sameModel (model₇ (D.argued S) n.Qa n.Qs)
  have deaf : M.Deaf := by
    refine ⟨fun _ _ x => ?_, fun w i run x => ?_, fun _ _ => Iff.rfl⟩
    · rcases x with (_ | _ | _ | _ | _) | _ <;> rfl
    have e : requests (sameLog w.voided) = requests (sameLog w) := by
      simp only [requests, sameLog, List.filterMap_map]; exact Refused.filterMap_voided _ (fun _ _ _ _ _ _ _ => rfl) w
    have e' : responses (sameLog w.voided) = responses (sameLog w) := by
      simp only [responses, sameLog, List.filterMap_map]; exact Refused.filterMap_voided _ (fun _ _ _ _ _ _ _ => rfl) w
    simp only [M, sameModel, model₇]
    rw [e, e']
    rcases x with (_ | _ | _ | _ | _) | _ <;> rfl
  refine ⟨(Threshold.Refused.swap_exact _ _ _ _ _ _ deaf ..).trans ?_, fun u x => ⟨Refused.swap_law (fun _ _ _ => rfl) (u x).1, Refused.swap_law (fun _ _ _ => rfl) (u x).2⟩⟩
  have e (p : Prog _ _ Prop) : (Env.random (Refused.laws Γ S)).law p = (Env.random (laws₇ (D.argued S))).law (aside Ora₄.law p) := by
    refine (Env.law_random ..).trans (.trans ?_ ((Env.law_random ..).trans (ExpandA.Swap.lazy_aside (laws₇ (D.argued S)) Ora₄.law p)).symm)
    exact congrArg (lazy · p fun _ => none) (funext fun | .inl (.inl (.inl _)) => rfl | .inl (.inl (.inr _)) => rfl | .inl (.inr _) => rfl | .inr _ => rfl)
  exact congrArg (fun μ : PMF Prop => (μ True).toReal) (e _)

end Glaze.Game.Joined

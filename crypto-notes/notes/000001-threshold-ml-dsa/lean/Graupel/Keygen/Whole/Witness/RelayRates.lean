import Graupel.Keygen.Whole.Witness.RelayPath
import Graupel.Witness.RunGame
import Graupel.Proof.Games.Eng.Draw
/-! # Key generation: the rates are positive, and the counts of the coordinator's calls -/
noncomputable section
namespace Graupel.Keygen.Whole.Relay
open Classical Finset Function Common Common.Threshold
open _root_.Graupel.Keygen.Whole.Control
variable (T N : ℕ) (C : Finset Party) {E : Evaluator} (F : Primitives E)

/-! ## One point at which the sizes pass -/
namespace Rates
section
variable {α β ι : Type}
theorem mem_bind {p : PMF α} {f : α → PMF β} {a b} (h : a ∈ p.support) (h' : b ∈ (f a).support) : b ∈ (p >>= f).support :=
  (PMF.mem_support_bind_iff ..).2 ⟨a, h, h'⟩
theorem mem_pure (a : α) : a ∈ (pure a : PMF α).support := (PMF.mem_support_pure_iff ..).2 rfl
theorem mem_unif [Fintype α] [Nonempty α] (a : α) : a ∈ (unif α).support := PMF.mem_support_uniformOfFintype a
theorem mem_each {n : ℕ} {p : Fin n → PMF β} {x : Fin n → β} (h : ∀ i, x i ∈ (p i).support) : x ∈ (each n p).support := by
  rw [PMF.mem_support_iff, each_apply]; exact prod_ne_zero_iff.2 fun i _ => h i
theorem mem_indep [Fintype ι] {p : ι → PMF β} {x : ι → β} (h : ∀ i, x i ∈ (p i).support) : x ∈ (indep p).support :=
  (PMF.mem_support_map_iff ..).2 ⟨x ∘ (Fintype.equivFin ι).symm, mem_each fun _ => h _,
    funext fun i => congrArg x (Equiv.symm_apply_apply _ i)⟩
end
theorem zero_table (s K n) : 0 ∈ (tableDraw s K n).support := by
  have one := Proof.Games.Engine.one_le_Z (s := s) (K := K)
  rw [PMF.mem_support_iff, Proof.Games.Engine.draw_zero, Ne, ENNReal.ofReal_eq_zero, not_le]
  exact lt_of_lt_of_le (by positivity) Proof.Games.Engine.zero_mem.1
theorem zero_chain (i named) : 0 ∈ (chain i named).support := by
  unfold chain weightedSum
  generalize _ ++ named = ws
  induction ws using List.reverseRecOn with
  | nil => exact mem_pure 0
  | append_singleton ws k ih =>
    rw [List.foldl_append]
    exact mem_bind ih (mem_bind (zero_table _ _ _) ((PMF.mem_support_pure_iff ..).2 (by rw [mul_zero, add_zero])))
theorem zero_parts {p : PMF ℤ} (h : 0 ∈ p.support) : 0 ∈ (partsOf p).support := mem_each fun _ => mem_each fun _ => h
/-- The draw with all values 0. -/
def still : Draw := ⟨0, 0, 0, 0, 0, 0, 0⟩
theorem still_mem : still ∈ Draw.law.support := by
  have c {ι : Type} [Fintype ι] (i named) : (0 : ι → ℤ) ∈ (indep fun _ => chain i named).support :=
    mem_indep fun _ => zero_chain _ _
  refine mem_bind (c _ _) (mem_bind (c _ _) (mem_bind (mem_indep fun i => ?_) (mem_bind (c _ _) (mem_bind (c _ _) (mem_bind (c _ _)
    (mem_bind (mem_indep fun g => zero_parts ?_) (mem_pure _)))))))
  · unfold maskChain; dsimp only; split_ifs <;> exact zero_chain _ _
  · unfold errorDraw; split_ifs
    exacts [zero_chain _ _, zero_table _ _ _]
theorem still_own (x : Bare) : still.own (.bare x) = 0 := by
  rcases x with _ | _ | _ | ⟨t, k⟩ | k
  any_goals rfl
  · cases t <;> simp [Draw.own, lowered, still, join, Cells.digit_zero]
  · simp [Draw.own, Draw.gamma, still]
theorem image_zero {ι κ : Type} [Fintype ι] (v : ι → ℤ) (o : κ → ℤ) : Projection.image (0 : κ → ι → Fin 4) v o = o :=
  funext fun r => (congrArg (· + o r) (sum_eq_zero fun _ _ => zero_mul _)).trans (zero_add _)
theorem still_projected : still.projected 0 = 0 :=
  funext fun _ => (image_zero ..).trans (funext fun _ => sum_eq_zero fun _ _ => mul_zero _)
theorem weight_zero (t : Table) (u) (a : Target) (c : Cell) : a.weight t u 0 c = 0 := by
  unfold Target.weight
  split
  iterate 2 exact neg_eq_zero.2 (sum_eq_zero fun _ _ => zero_mul _)
  iterate 2 exact sum_eq_zero fun _ _ => zero_mul _
  all_goals rfl
/-- With no bits and no weights, a form reads the bare masks alone. -/
theorem form_zero (t : Table) (φ : Form) {z : Cell → ℤ} (bit : ∀ b, z (.bit b) = 0)
    (bare : ∀ x, (∀ k, x ≠ .gamma k) → z (.bare x) = 0) : ∑ c, φ.factor t 0 0 c * z c = 0 := by
  refine sum_eq_zero fun c _ => ?_
  unfold Form.factor
  split
  · rw [bit, mul_zero]
  · exact zero_mul _
  · rw [bare _ fun _ => Bare.noConfusion, mul_zero]
  · exact zero_mul _
  · exact mul_eq_zero_of_left (mul_zero _) _
  · rw [bare _ fun _ => Bare.noConfusion, mul_zero]
  · rw [weight_zero, ZMod.valMinAbs_zero, Cells.digit_zero, zero_add]
    split_ifs with e
    · rw [e, bare _ fun _ => Bare.noConfusion, mul_zero]
    · exact zero_mul _
  · exact zero_mul _
theorem lenSq_zero {n : ℕ} {v : Fin n → ℤ} (h : ∀ r, v r = 0) {b : ℤ} (hb : 0 ≤ b) : 128 * Checks.lenSq v ≤ b := by
  rwa [Checks.lenSq, sum_eq_zero fun r _ => by rw [h r, zero_pow two_ne_zero], mul_zero]
theorem sizes {κ : Made} (small : ∀ p, 2 * |κ.value p| < Checks.P') (ω A y φ) :
    Sizes T N C κ (fun _ => still) ⟨ω, A, y, 0, 0, φ⟩ := by
  unfold Sizes
  intro U o γ z form shown
  have zero (x : Form) : form x = 0 := form_zero _ x (fun _ => rfl) fun x h => by
    refine (congrArg₂ (· + ·) (sum_eq_zero fun _ _ => still_own x) ?_).trans (add_zero 0)
    cases x <;> first | rfl | exact (h _ rfl).elim
  refine ⟨fun p => ?_, fun i _ b r => ?_, fun b => lenSq_zero (fun r => ?_) (by positivity), lenSq_zero (fun r => zero _) (by positivity),
    lenSq_zero (fun r => ?_) (by positivity), fun d => by rw [zero, zero_pow two_ne_zero]; positivity⟩
  · rw [show o p = κ.value p from (congrArg (_ - ·) (sum_eq_zero fun _ _ => rfl)).trans (sub_zero _)]; exact small p
  · rw [still_projected]; exact ⟨neg_nonpos.2 (by positivity), by show (0 : ℤ) < _; positivity⟩
  · simp only [shown, still_projected, image_zero, ite_self, Pi.zero_apply, sum_const_zero, add_zero]
  · rw [zero]; rfl
theorem rate_pos {Q : Made → Prop} {κ : Made} (m : κ ∈ Made.law.support) (h : Q κ) (small : ∀ p, 2 * |κ.value p| < Checks.P') :
    0 < rate T N C Q :=
  ENNReal.toReal_pos (mem_bind m (mem_bind (mem_indep fun _ => still_mem) (mem_bind (mem_unif 0) (mem_bind (mem_unif 0)
    (mem_bind (mem_unif 0) (mem_bind (mem_unif 0) (mem_bind (mem_unif 0) (mem_bind (mem_unif 0)
      ((PMF.mem_support_pure_iff ..).2 (eq_true ⟨h, sizes T N C small ..⟩).symm))))))))) (PMF.apply_ne_top _ _)

/-! ## Two keys -/
/-- The secrets with the key s and all else 0. -/
def withKey (s : Pair) : Made := ⟨0, 0, 0, s⟩
theorem withKey_mem {s : Pair} (h : (∀ i, |s.1 i| ≤ 4) ∧ ∀ i, |s.2 i| ≤ 4) : withKey s ∈ Made.law.support := by
  have t : 0 ∈ ternary.support := (PMF.mem_support_map_iff ..).2 ⟨(false, false), mem_unif _, rfl⟩
  refine mem_bind (zero_parts ((PMF.mem_support_map_iff ..).2 ⟨2, mem_unif _, rfl⟩)) (mem_bind (mem_each fun _ => t)
    (mem_bind (mem_each fun _ => mem_each fun i => ?_) (mem_bind (Proof.Sign.mem_stockKey.2 h) (mem_pure _))))
  split_ifs
  exacts [t, mem_pure _]
theorem withKey_square (s a k) : (withKey s).value (.square a k) = 0 := by
  have : RingSk.element 0 ^ 2 = RingSk.element 0 := by rw [Proof.Rows.elt_zero, zero_pow two_ne_zero]
  show invFun RingSk.element (RingSk.element 0 ^ 2) a k = 0
  rw [this, leftInverse_invFun Proof.Rows.elt_bijective.1]; rfl
theorem withKey_product (s j k) : (withKey s).value (.product j k) = 0 := by
  have : ∀ x, x * RingOk.element 0 = RingOk.element 0 := fun x => by rw [Proof.Bind.elt_zero, mul_zero]
  rw [Made.value, withKey]
  rw [this, leftInverse_invFun RingOk.element_bijective.1]; rfl
theorem abs_auto {a : Fin 256 → ℤ} (h : ∀ i, |a i| ≤ 4) (k) : |polyMul a (polyConj a) k| ≤ 4096 := by
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ (4 * 4) fun e _ => ?_).trans (by simp))
  rw [abs_mul, polyConj]
  refine mul_le_mul ?_ ?_ (abs_nonneg _) (by norm_num) <;> split_ifs <;> simp only [abs_neg, h]
theorem withKey_small {s : Pair} (h : (∀ i, |s.1 i| ≤ 4) ∧ ∀ i, |s.2 i| ≤ 4) (p) : 2 * |(withKey s).value p| < Checks.P' := by
  have sum {n : ℕ} {v : Vec n ℤ} (h : ∀ i, |v i| ≤ 4) (k) : |∑ j, polyMul (part v j) (polyConj (part v j)) k| ≤ n * 4096 :=
    (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ _ fun j _ => abs_auto (fun _ => h _) k).trans (by simp))
  suffices |(withKey s).value p| ≤ 10 ^ 6 by simp only [Checks.P']; omega
  rcases p with _ | _ | _ | _ | _ | i | i | k
  · exact abs_zero.trans_le (by norm_num)
  · rw [withKey_square]; norm_num
  · exact abs_zero.trans_le (by norm_num)
  · exact abs_zero.trans_le (by norm_num)
  · rw [withKey_product]; norm_num
  · exact (h.1 i).trans (by norm_num)
  · exact (h.2 i).trans (by norm_num)
  · have a := abs_le.1 (sum h.1 (k.castLE (by decide))); have b := abs_le.1 (sum h.2 (k.castLE (by decide)))
    refine abs_le.2 ?_
    simp only [Made.value, correlation, withKey]
    omega
end Rates
open Rates

theorem rate_bits : 0 < rate T N C (·.bit = 1) := by
  have h : (∀ i, |(0 : Pair).1 i| ≤ 4) ∧ ∀ i, |(0 : Pair).2 i| ≤ 4 := ⟨fun _ => by simp, fun _ => by simp⟩
  have auto (k) : (withKey 0).value (.auto k) = 0 := by simp [Made.value, correlation, withKey, polyMul, part]
  refine rate_pos T N C (withKey_mem h) (funext fun b => if_pos ?_) (withKey_small h)
  have : (withKey 0).tested b = 0 := by
    unfold Made.tested
    simp only [withKey_square, auto, zero_pow two_ne_zero, sum_const_zero, mul_zero, add_zero]
    fin_cases b <;> rfl
  rw [this, Int.cast_zero, ZMod.val_zero]; exact Nat.zero_le _
theorem rate_keys : 0 < rate T N C (¬ KeyTest ·.s) := by
  let s : Pair := (fun _ => 4, fun _ => 4)
  have h : (∀ i, |s.1 i| ≤ 4) ∧ ∀ i, |s.2 i| ≤ 4 := ⟨fun _ => le_rfl, fun _ => le_rfl⟩
  have one : polyMul (fun _ => 4) (polyConj fun _ => 4) 0 = 4096 := by decide +kernel
  have auto : correlation 1 36 s s 0 = 905216 :=
    (congrArg₂ (1 * · + 36 * ·) (sum_congr rfl fun _ _ => one) (sum_congr rfl fun _ _ => one)).trans (by simp)
  refine rate_pos T N C (withKey_mem h) (fun test : KeyTest s => ?_) (withKey_small h)
  rw [KeyTest, auto] at test
  have := Real.sqrt_nonneg (1250 * sideSum (correlation 1 36 s s · ^ 2))
  push_cast at test
  linarith
/-- Six linear claims do not see some vector other than 0. -/
theorem unseen (w : Checks.Weights layout) : ∃ δ : Vec 6 Fq, δ ≠ 0 ∧ ∀ c, ∑ r, w.2.1 c r * δ r = 0 := by
  have key {m n : ℕ} (lt : m < n) (u : Fin m → Fin n → Fq) : ∃ δ : Fin n → Fq, δ ≠ 0 ∧ ∀ c, ∑ r, u c r * δ r = 0 := by
    obtain ⟨x, y, ne, e⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun (δ : Fin n → Fq) c => ∑ r, u c r * δ r) (by
      simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]
      exact Nat.pow_lt_pow_right (by decide) lt)
    exact ⟨x - y, sub_ne_zero.2 ne, fun c => by simp only [Pi.sub_apply, mul_sub, sum_sub_distrib, sub_eq_zero]; exact congrFun e c⟩
  exact key (by decide) w.2.1
theorem opens {κ : Made} (h : κ ∈ Made.law.support) (ρ A) : Graupel.Control.Opens ⟨ρ, A, high (image A κ.s)⟩ (modq κ.s.1) := by
  have r : (∀ i, |κ.s.1 i| ≤ 4) ∧ ∀ i, |κ.s.2 i| ≤ 4 := by
    iterate 3 obtain ⟨_, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    obtain ⟨_, m, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    obtain rfl := (PMF.mem_support_pure_iff ..).1 h
    exact Proof.Sign.mem_stockKey.1 m
  generalize κ.s = s at r
  have short {n : ℕ} {v : Vec n ℤ} (h : ∀ i, |v i| ≤ 4) : size (centred (modq v)) ≤ 4 :=
    Graupel.Control.size_modq (size_le_iff.2 fun i => by have := abs_le.1 (h i); omega)
  refine ⟨(short r.1).trans (by decide), ?_⟩
  have e : (A.app (modq s.1) - fun i => ((high (image A s) i).val * 2 ^ 13 : Fq)) =
      (fun i => image A s i - ((high (image A s) i).val * 2 ^ 13 : Fq)) + -modq s.2 := by
    funext i; simp only [Common.image, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]; ring
  have low : size (centred fun i => image A s i - ((high (image A s) i).val * 2 ^ 13 : Fq)) ≤ 4096 := size_le_iff.2 (low_short _)
  have := short r.2
  exact e ▸ (size_add ..).trans (by rw [size_neg]; omega)

/-! ## Counts -/
namespace Rates
variable {T N F} {o : Call T N F ⊕ Names → Bool} {a b : ℕ}
/-- The calls of oracles that the reply to a round needs. -/
def cost (ι : ℕ) : ℕ := if ι = 23 then 3 else if ι = 25 ∨ ι = 27 ∨ ι = 29 then 1 else 0
theorem take_calls (v : View) (ι x) : ((v.take ι x).getD (pure v)).Calls (fun _ => true) (cost ι) := by
  unfold View.take
  split <;> first
    | trivial
    | exact ⟨le_rfl, fun _ => trivial⟩
    | exact ⟨Nat.le_add_left 1 2, fun _ => ⟨Nat.le_add_left 1 1, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩
theorem asks_calls (ask : ∀ z, (o (.inl (.inl (.oracle z)))).toNat ≤ b) (stream : ∀ z, (o (.inl (.inr (.inl z)))).toNat ≤ b)
    {α : Type} {p : Code α} {n} (h : p.Calls (fun _ => true) n) : (asks T N F p).Calls o (b * n) := by
  refine Prog.Calls.via ?_ h
  rintro (z | z)
  exacts [(Prog.Calls.call _).mono ((ask z).trans (mul_one b).ge), (Prog.Calls.call _).mono ((stream z).trans (mul_one b).ge)]
theorem relay_calls {c : ℕ} (name : ∀ σ, (o (.inr σ)).toNat ≤ c) (step : ∀ x, (o (.inl (.inr (.inr x)))).toNat ≤ a)
    (ask : ∀ z, (o (.inl (.inl (.oracle z)))).toNat ≤ b) (stream : ∀ z, (o (.inl (.inr (.inl z)))).toNat ≤ b) (edit) :
    (Control.relay T N C F edit).Calls o (c + 1280 * a + 6 * b) := by
  have one (ι v r) : (deliver T N F ι v r).Calls o (128 * a + b * cost ι) := by
    unfold deliver
    refine Prog.Calls.bind (Prog.Calls.each fun i => ⟨step (i, r i), fun _ => trivial⟩) fun _ => ?_
    exact Prog.Calls.bind (b := 0) (asks_calls ask stream (take_calls ..)) fun _ => Prog.Calls.pure ..
  unfold Control.relay
  refine (((Prog.Calls.call _).mono (name _)).bind fun _ => (one 22 ..).bind fun _ => (one 23 ..).bind fun _ =>
    (one 24 ..).bind fun _ => (one 25 ..).bind fun _ => (one 26 ..).bind fun _ => (one 27 ..).bind fun _ =>
    (one 28 ..).bind fun _ => (one 29 ..).bind fun _ => (one 30 ..).bind fun _ => (one 31 ..).map).mono ?_
  simp [cost]; omega
theorem breaker_calls (ask : ∀ z, (o (.inl (.inl (.oracle z)))).toNat ≤ b) (pk msg) :
    ((Graupel.Control.breaker F T N pk msg).via fun x => call (Sum.inl (Sum.inl x)) : Player T N F _).Calls o (4 * b) :=
  Prog.Calls.mono (((Prog.Calls.call _).mono (ask _)).bind fun _ => ((Prog.Calls.call _).mono (ask _)).bind fun _ =>
    ((Prog.Calls.call _).mono (ask _)).bind fun _ => ((Prog.Calls.call _).mono (ask _)).bind (b := 0) fun _ => Prog.Calls.pure ..)
    (by omega)
variable (T N F)
theorem relay_oracle : (Control.relay T N C F honestly).Calls (isOracle T N F) 6 :=
  relay_calls C (c := 0) (a := 0) (b := 1) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) _
theorem relay_other : (Control.relay T N C F honestly).Calls (!isOracle T N F ·) 1281 :=
  relay_calls C (c := 1) (a := 1) (b := 0) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) _
end Rates
theorem counted_ending : Counted T N C (fun _ => True) F (ending T N F (Control.relay T N C F honestly)) 6 1281 :=
  ⟨(relay_oracle T N C F).map.law, (relay_other T N C F).map.law⟩
theorem counted_forging (msg) : Counted T N C (fun _ => True) F (forging T N C F msg) 10 1281 :=
  ⟨((relay_oracle T N C F).bind fun _ => breaker_calls (b := 1) (fun _ => le_rfl) _ msg).law,
    ((relay_other T N C F).bind fun _ => breaker_calls (b := 0) (fun _ => le_rfl) _ msg).law⟩
/-- A signature with the nonce 0 under the vector s. -/
def signing (pk : PK) (s : Vec 5 Fq) (msg : Bytes) : Code (Forgery types) :=
  let H (x : Bytes) : Code Out := call (Sum.inl (Oracle.H x))
  do let ct := take 48 (← H ((← digest H pk msg) ++ w1Encode 0))
     pure ⟨⟨pk, committee T N⟩, msg, ⟨ct, scale (sampleInBall (← H ct)) s, fun _ => false⟩⟩
theorem reading_eq (msg) : reading T N C F msg () =
    Control.relay T N C F honestly >>= fun v => asks T N F (signing T N v.table.pk (modq (pairOf v.opened).1) msg) := rfl
theorem signing_calls (pk s msg) : (signing T N pk s msg).Calls (fun _ => true) 4 :=
  ⟨Nat.le_add_left 1 3, fun _ => ⟨Nat.le_add_left 1 2, fun _ => ⟨Nat.le_add_left 1 1, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩
theorem counted_reading (msg) : Counted T N C (fun _ => True) F (reading T N C F msg) 10 1281 := by
  constructor <;> rw [reading_eq]
  · exact ((relay_oracle T N C F).bind fun _ => asks_calls (b := 1) (fun _ => le_rfl) (fun _ => le_rfl) (signing_calls ..)).law
  · exact ((relay_other T N C F).bind fun _ => asks_calls (b := 0) (fun _ => le_rfl) (fun _ => le_rfl) (signing_calls ..)).law
/-- The parties' own tests. -/
abbrev own : Tests := fun s i v v' n => s.Passes T N C (fun _ => True) i v v' n
theorem answer_eq : (under T N C F (own T N C)).answer = (host T N C (fun _ => True) F).answer := by
  funext x u
  obtain ⟨s, g, l⟩ := u
  rcases x with x | z | ⟨i, r⟩ <;> rfl
theorem _root_.Graupel.Keygen.Whole.Control.same : Control.Same := fun T N C _ F =>
  congrArg (fun a => { host T N C (fun _ => True) F with answer := a }) (answer_eq T N C F)
end Graupel.Keygen.Whole.Relay

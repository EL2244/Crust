import Cost.Statement.Controls
import Cost.Proof.Control.Search
import Cost.Proof.Control.Loop
import Cost.Proof.Control.Cell
import Cost.Proof.Circuit.Paid
import Cost.Proof.Forward
import Cost.Proof.ShapeVec
import Cost.Proof.Mat
import Common.Ladder.Proof.Law
/-! # The controls, in the form of their statements -/
noncomputable section
set_option linter.unusedVariables false
set_option exponentiation.threshold 2000
namespace Cost.Controls
open Classical Common Common.Ladder Val Circuit Shape
open Data (code)
open scoped ENNReal

/-! ## An unbounded distinguisher -/
/-- The vector is the image of a stock secret. -/
def Near (A : Mat) (t : Vec 6 Fq) : Prop := ∃ v : Vec 5 (Fin 9) × Vec 6 (Fin 9),
  image A (fun i => -4 + ((v.1 i).val : ℤ), fun i => -4 + ((v.2 i).val : ℤ)) = t
theorem real_mem (A : Mat) {s : Pair} (h : s ∈ Stock.key.support) : Near A (image A s) := by
  obtain ⟨s₁, h₁, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
  obtain ⟨s₂, h₂, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
  obtain ⟨v₁, -, e₁⟩ := (PMF.mem_support_map_iff _ _ _).1 h₁
  obtain ⟨v₂, -, e₂⟩ := (PMF.mem_support_map_iff _ _ _).1 h₂
  have e : s = (s₁, s₂) := (PMF.mem_support_pure_iff _ _).1 h
  exact ⟨(v₁, v₂), congrArg (image A) (e ▸ Prod.ext e₁ e₂)⟩
theorem range_mass {α β : Type} [Fintype α] [Fintype β] [Nonempty β] (f : α → β) (k : ℕ)
    (h : Fintype.card α * 2 ^ k ≤ Fintype.card β) : (unif β).toOuterMeasure {t | ∃ v, f v = t} ≤ .ofReal (1 / 2 ^ k) := by
  have card : Fintype.card {t | ∃ v, f v = t} ≤ Fintype.card α := by convert Fintype.card_range_le f; rfl
  have e : ((Fintype.card {t | ∃ v, f v = t} * 2 ^ k : ℕ) : ℝ≥0∞) ≤ Fintype.card β :=
    Nat.cast_le.2 ((Nat.mul_le_mul_right _ card).trans h)
  rw [PMF.toOuterMeasure_uniformOfFintype_apply, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one,
    ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  refine ENNReal.div_le_of_le_mul ?_
  rw [one_div, mul_comm, ← div_eq_mul_inv]
  exact (ENNReal.le_div_iff_mul_le (.inl (by positivity)) (.inl (by finiteness))).2 (by exact_mod_cast e)
theorem counts (n k : ℕ) (h : k ≤ 102 * n) : 9 ^ (5 * n) * 9 ^ (6 * n) * 2 ^ k ≤ q ^ (6 * n) :=
  calc 9 ^ (5 * n) * 9 ^ (6 * n) * 2 ^ k ≤ 9 ^ (11 * n) * 2 ^ (102 * n) := by
        rw [← pow_add]; exact Nat.mul_le_mul (le_of_eq (congrArg _ (by omega))) (Nat.pow_le_pow_right two_pos h)
    _ = (9 ^ 11 * 2 ^ 102) ^ n := by rw [mul_pow, ← pow_mul, ← pow_mul]
    _ ≤ (q ^ 6) ^ n := Nat.pow_le_pow_left (by norm_num) _
    _ = _ := (pow_mul _ _ _).symm
theorem cards (n k : ℕ) (h : k ≤ 102 * n) :
    Fintype.card ((Fin (5 * n) → Fin 9) × (Fin (6 * n) → Fin 9)) * 2 ^ k ≤ Fintype.card (Fin (6 * n) → Fq) := by
  simpa only [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin] using counts n k h
theorem few_images (A : Mat) {k : ℕ} (h : k ≤ 26000) : (unif (Vec 6 Fq)).toOuterMeasure {t | Near A t} ≤ .ofReal (1 / 2 ^ k) :=
  range_mass _ k (cards 256 k (by omega))
theorem breaks (W : World) {k : ℕ} (hk : k ≤ 26000) : ∃ D : W.Distinguisher (Vec 6 Fq),
    (∀ a t, (D a t).Calls (fun _ => true) 0) ∧ 1 - 1 / 2 ^ k ≤ W.mlwe65 D := by
  refine ⟨fun a t => pure (Near a.2 t), fun _ _ => trivial, ?_⟩
  have one : W.env.Pr (W.matrix >>= fun _ => pure True) = 1 := by
    rw [pr_eq]
    have : ∀ s, win W.env.answer (W.matrix >>= fun _ => pure True) s = 1 := fun s => win_eq_one _ fun r hr => by
      rw [Ladder.lawWith_bind] at hr
      obtain ⟨y, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
      obtain rfl : r = _ := (PMF.mem_support_pure_iff _ _).1 hr
      trivial
    simp only [this, mul_one, PMF.tsum_coe, ENNReal.toReal_one]
  have zero : W.env.Pr (W.matrix >>= fun _ => pure False) = 0 := by
    rw [pr_eq]
    have : ∀ s, win W.env.answer (W.matrix >>= fun _ => pure False) s = 0 := fun s => win_eq_zero _ fun r hr => by
      rw [Ladder.lawWith_bind] at hr
      obtain ⟨y, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
      obtain rfl : r = _ := (PMF.mem_support_pure_iff _ _).1 hr
      exact id
    simp only [this, mul_zero, tsum_zero, ENNReal.toReal_zero]
  have real : W.env.Pr (W.matrix >>= fun a => sample Stock.key >>= fun s => pure (Near a.2 (image a.2 s))) = 1 :=
    one ▸ (Same.right _ fun a => (Same.sample_right _ fun s hs => .of_eq (by rw [eq_true (real_mem a.2 hs)])).trans
      (Same.sample_const _ _)).pr _
  have ideal : W.env.Pr (W.matrix >>= fun a => sample (unif (Vec 6 Fq)) >>= fun t => pure (Near a.2 t)) ≤ 0 + 1 / 2 ^ k := by
    rw [← zero]
    refine pr_le_add_const _ (by positivity) fun s => win_bind_le_add_const _ _ s _ fun r _ => ?_
    rw [win_sample_bind, win_pure, if_neg id, zero_add]
    refine le_trans (le_of_eq ?_) (few_images r.1.2 hk)
    rw [PMF.toOuterMeasure_apply]
    refine tsum_congr fun t => ?_
    rw [win_pure]
    by_cases h : Near r.1.2 t
    · rw [if_pos h, mul_one, Set.indicator_of_mem (s := {t | Near r.1.2 t}) h]
    · rw [if_neg h, mul_zero, Set.indicator_of_notMem (s := {t | Near r.1.2 t}) h]
  change _ ≤ W.env.Pr _ - W.env.Pr _
  linarith
theorem unbounded : Unbounded := fun W => breaks W le_rfl

/-! ## The machine -/
theorem finite_reductions (s : ℕ) : Finite {M : Reduction // M.size ≤ s} := by
  let C := {c : Code // c.size ≤ s}
  let f (M : {M : Reduction // M.size ≤ s}) : C × C × C × C := have h := M.2
    (⟨M.1.first, by unfold Reduction.size at h; omega⟩, ⟨M.1.ans, by unfold Reduction.size at h; omega⟩,
      ⟨M.1.host, by unfold Reduction.size at h; omega⟩, ⟨M.1.last, by unfold Reduction.size at h; omega⟩)
  exact .of_injective f fun ⟨⟨_, _, _, _⟩, _⟩ ⟨⟨_, _, _, _⟩, _⟩ e => by
    simp only [f, C, Prod.mk.injEq, Subtype.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl, rfl⟩ := e; rfl
theorem advice : Advice := ⟨fun s => ⟨finite_reductions s, card_reductions s⟩, fun E g _ _ h => no_short_table E g h⟩
theorem calls : Calls := fun E hE c v => (calls_le_steps E hE c v 0).mono fun _ _ h => by simpa using h
theorem oracleSearch : OracleSearch :=
  ⟨fun E hE c v N t => ⟨search_costs E hE c v N t, search_chance E hE c v t⟩, search, fun E _ t g => search_decides E t g⟩
theorem library_local (O : Ladder.Oracles) : O.library.Local := fun N g τ h j =>
  match j with
  | 0 => h.snd.whole.mono (by show _ ≤ 2 * ((τ g).snd.size + 1); omega) fun _ e =>
      ⟨congrArg (fun u => O.library.law 0 (pair (num 0) u)) e, congrArg Val.size e⟩
  | j + 1 => h.snd.nat.mono (by omega) fun _ e => ⟨congrArg (fun n => O.library.law 1 (pair (num 0) (num n))) e, e⟩
theorem path_iff {α : Type} (G : Val ⊕ ℕ × Val → Val) (p : Run α) (a : α) :
    a ∈ (fixed G p).support ↔ ∃ l, (∀ y ∈ l, y.2 = G y.1) ∧ Path p l a := by
  induction p with
  | ret b => exact ⟨fun h => ⟨[], nofun, rfl, (PMF.mem_support_pure_iff _ _).1 h⟩, fun ⟨_, _, h⟩ => (PMF.mem_support_pure_iff _ _).2 h.2⟩
  | draw l k ih =>
    refine (PMF.mem_support_bind_iff _ _ _).trans ⟨fun ⟨x, hx, h⟩ => ?_, fun ⟨l', h, x, hx, h'⟩ => ⟨x, hx, (ih x).2 ⟨l', h, h'⟩⟩⟩
    obtain ⟨l', h, h'⟩ := (ih x).1 h; exact ⟨l', h, x, hx, h'⟩
  | ask x k ih =>
    refine (ih (G x)).trans ⟨fun ⟨l, h, h'⟩ => ⟨(x, G x) :: l, List.forall_mem_cons.2 ⟨rfl, h⟩, _, _, rfl, h'⟩, ?_⟩
    rintro ⟨_, h, r, l, rfl, h'⟩
    obtain ⟨e, h⟩ := List.forall_mem_cons.1 h
    exact ⟨l, h, (show r = G x from e) ▸ h'⟩
theorem heldSearch : HeldSearch := fun O c hc N G h r hr =>
  let ⟨l, hl, p⟩ := (path_iff G _ r).1 hr
  quantifier_costs' O.library (library_local O) c hc shaped_code G
    (fun g l w m hl p => h g (w, m) ((path_iff G _ _).2 ⟨l, hl, p⟩)) l r.1 r.2 hl p
theorem loops : Loops := by
  refine ⟨fun _ _ _ _ _ _ _ v h => loop_costs h v 0, fun _ R' _ _ E ρ I Q α I' α' R _ _ _ _ _ _ _ _ M o A b ι T ok h hρ i hi =>
    ⟨input_is_paid E M o A ι ρ b T ok h i hi hρ, fun test rest e none => ?_⟩, fun _ _ _ _ E _ _ _ _ P h => junk_call_refused E h P⟩
  have := exhaust_secrets 5 4 test rest M e o A b ι T ok h i hi hρ none
  rwa [card_box] at this
theorem growth : Growth := numbers_grow_slowly
theorem sharing : Sharing := shared_costs
theorem codes : Codes := ⟨Faithful.inj, Faithful.inj, Faithful.inj, Faithful.inj, mlwe_code, fun _ _ _ => trivial⟩

/-! ## The circuit count -/
theorem sound : Sound := fun _ _ _ _ _ _ _ F => ⟨fun _ _ _ _ _ _ hz => lay_sound F hz, run_back F⟩
theorem refused : Refused := fun _ _ _ _ _ _ _ =>
  ⟨fun b c j => Circuit.refused b c j, fun _ => put_known, fun h => ⟨known_unread h, long_key h⟩⟩
theorem paid : Paid := fun L a g t x y u d T hd =>
  ⟨fun _ _ h hu => call_pays h hu hd, fun h hu _ hz => get_pays h hz hu hd, fun h e _ hz => eq_wires (.inr h) hz e,
    fun _ _ _ h h' _ hz => steps_paid h h' hz, fun b c c' w k hk e z hz hu => by
      obtain ⟨z₁, h₁, z₂, h₂, h⟩ := (places_add (b := b) hd hu).2.2 k hk w x y e hz
      exact ⟨z₁, h₁, z₂, h₂, by omega⟩,
    fun _ _ _ _ C hC h => cells_paid C hC h⟩
theorem duties : Duties := by
  refine ⟨fun f => ⟨⟨fun _ _ => .pure (num 0), fun _ v => .ret (f v), fun _ _ => 0, fun _ => 0⟩, fun v => ⟨le_rfl, rfl⟩⟩,
    fun E c => ⟨⟨5, rfl⟩, fun x _ r hr => absurd hr (by simp [Data.code, Val.size])⟩, fun T u L g => ⟨_, rfl, fun d => ?_⟩,
    fun L a g => ⟨rfl, _, rfl, fun d => ?_⟩, fun i => (Small.out i).trans (by decide +kernel), fun O => O.reply_fits⟩
  · simp only [laid]
    split <;> simp_all [Shape.whole, Shape.right, bits, Shape.text, Val.size]
  · simp [lay, laid, Shape.part, Shape.left, Shape.both, Shape.value]
    split <;> simp_all
end Cost.Controls

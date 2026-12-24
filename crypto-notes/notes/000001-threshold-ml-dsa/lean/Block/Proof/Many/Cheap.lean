import Block.Proof.Many.Top
import Block.Proof.Composed
/-! # The counts of the reduction to one key, and the joined bound -/
noncomputable section
namespace Block.Many
open Common Common.Threshold Common.Channels Moulin MoulinUnaided.Many Classical Function Finset Prog.Calls
open MoulinUnaided hiding Slot
open IdealSigner (Oracle)
open MoulinTracked.Signer (Kit Slot row noise)
set_option linter.unusedSectionVars false
variable [kit : Kit]
variable {G : ℕ} {Q : Caps} {C : Finset ℕ}

theorem calls_prep {σ : Type} {D : Kind σ} {c : Oracle → Bool} (bad caller y z) : (Prep.answer Q bad (D.draw bad) toss caller y z).Calls c 0 := by
  obtain ⟨b, k⟩ := z
  cases y with
  | name => cases caller <;> trivial
  | join => cases caller <;> trivial
  | coin => cases caller <;> simp only [Prep.answer] <;> exact Prog.Calls.ite (fun _ => trivial) trivial
  | fetch sid t new =>
    cases caller with
    | none => trivial
    | some i =>
      simp only [Prep.answer]
      cases b.may bad i sid t new; · trivial
      cases b.drawn sid; exacts [fun _ _ => trivial, trivial]
theorem calls_ideal {c : Oracle → Bool} (bad caller y z) : ((many G Q).ideal bad caller y z).Calls c 0 := by
  rcases y with (_ | _ | _ | _) | y | y
  exacts [trivial, (calls_prep (D := all G Q bad) ..).map, by cases caller <;> trivial,
    (calls_prep (D := all G Q bad) bad caller (.coin _) z.1).map,
    trivial, trivial]
theorem calls_answer (x : Move (many G Q)) (u) : ((capped _ Q).answer x u).Calls (fun _ => true) 39 := by
  cases x <;> simp only [Model.answer]
  · exact (call_one _).map.mono (by omega)
  · rename_i i n x
    let c : Oracle ⊕ (many G Q).Ask → Bool := Sum.isLeft
    have h₀ := Machine.calls_step (c := fun y => y matches .inl (.inl _)) (a := 1) (b := 0) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl)
      i n (u.state i) x
    have h₁ : ((many G Q).step i n x () (u.state i)).Calls c (1 * (39 * 1 + 2 * 0)) :=
      Prog.Calls.via (fun y => by rcases y with (y | y) | y <;> exact ⟨(one_mul _).ge, fun _ => trivial⟩) (Prog.Calls.ite trivial h₀)
    refine Prog.Calls.ite (sample_bind fun _ => bind_le (Prog.Calls.serve (k := 1) (fun y s => ?_) h₁ _) (fun _ => pure _ 0) le_rfl) trivial
    cases y; exacts [(call_one _).map, calls_ideal ..]
  · trivial
  · exact Prog.Calls.ite ((calls_ideal ..).map.mono (by omega)) trivial
theorem calls_keyHost {c : Move (scheme Q) → Bool} {a b : ℕ} (ha : ∀ z, (c (.oracle z)).toNat ≤ a) (hb : ∀ y, y.isOracle = false → (c y).toNat ≤ b)
    (g x) (u : Cfg G Q) : (keyHost g x u).Calls c (39 * a + 2 * b) := by
  have h (y) : (here y u).Calls c (a * 39) := Prog.Calls.via (g := fun z => pass (.oracle z))
    (fun z => (Prog.Calls.call _).mono (by simpa using ha z)) (calls_answer y u)
  have p (y) (e : y.isOracle = false) : (pass y).Calls c b := ⟨hb y e, fun _ => trivial⟩
  unfold keyHost
  split
  · refine Prog.Calls.ite (bind_le (h _) (fun _ => ?_) (b := b) (by omega)) (Prog.Calls.ite
      (bind_le (p _ rfl) (fun _ => bind (p _ rfl) fun _ => pure _ 0) (by omega)) ((h _).mono (by omega)))
    exact Prog.Calls.ite (bind (p _ rfl) fun _ => pure _ 0) trivial
  · exact bind_le (h _) (fun _ => Prog.Calls.ite (bind (p _ rfl) fun _ => pure _ 0) trivial) (b := b + 0) (by omega)
  · exact Prog.Calls.ite ((p _ rfl).map.mono (by omega)) ((h _).mono (by omega))
  · exact Prog.Calls.ite ((p _ rfl).map.mono (by omega)) ((h _).mono (by omega))
  · exact Prog.Calls.ite ((p _ rfl).map.mono (by omega)) ((h _).mono (by omega))
  · exact bind_le (p _ rfl) (fun _ => h _) (by omega)
  · exact (h _).mono (by omega)
omit kit in
theorem cheapKeys : CheapKeys := fun G Q g =>
  ⟨fun x h => (by cases x <;> first | exact ⟨.oracle _, id, rfl, fun _ => rfl⟩ | cases h),
    fun x s => calls_keyHost (a := 1) (b := 0) (fun _ => le_rfl) (fun y h => by simp [h]) g x s,
    fun x s => calls_keyHost (a := 0) (b := 1) (fun _ => le_rfl) (fun y _ => Bool.toNat_le _) g x s⟩
theorem atKey_counts (g) {A : Adversary (many G Q) (Forgery τ)} {n M} (hn : ∀ i, Law.Calls Move.isOracle (A i) n) (hM : Sends Move.isOracle A M) :
    (∀ i, Law.Calls Move.isOracle (atKey g C A i) (n + 39 * M)) ∧ Sends Move.isOracle (atKey g C A) (2 * M) := by
  refine ⟨fun i k _ => law_map Prod.fst (law_mono (law_serve (k := 1) (k' := 39) (fun x s => ?_) (hn _) (hM _) _) (by omega)),
    fun i k _ => law_map Prod.fst (law_mono (law_serve (k := 0) (k' := 2) (fun x s => ?_) (hn _) (hM _) _) (by omega))⟩
  · split_ifs with e
    · obtain ⟨y, f, -, hy⟩ := (cheapKeys G Q g).forward x e; rw [hy]; exact (call_one y).map
    · exact (cheapKeys G Q g).oracles x s
  · split_ifs with e
    · obtain ⟨y, f, hy', hy⟩ := (cheapKeys G Q g).forward x e; rw [hy]; exact (call_zero (by simp [hy']) 0).map
    · exact (cheapKeys G Q g).messages x s
theorem endings_of {A : Adversary (many G Q) (Forgery τ)} {b : ℝ → ℝ} {μ x : ℝ} (mono : ∀ Y Z, 0 ≤ Y → Y ≤ Z → b Y ≤ b Z) (μ0 : 0 ≤ μ)
    (each : ∀ g, let B := reduction Q C (atKey g C A); forgery Q C (atKey g C A) ≤ b (MoulinTracked.Signer.toLattices Q.signer B) + x ∧
      forgery Q C (atKey g C A) ≤ b (MoulinTracked.Signer.toForgery Q.signer B + μ) + x) : Endings C A b μ (G * x) := by
  have sum {f : ℕ → ℝ} (h : ∀ g, forgery Q C (atKey g C A) ≤ f g + x) : forgeryMany G Q C A ≤ ∑ g ∈ Finset.range G, f g + G * x :=
    (manyKeys G Q C A).trans ((sum_le_sum fun g _ => h g).trans_eq (by rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]))
  exact ⟨sum fun g => (each g).1, sum fun g => (each g).2, fun pre S N L l l' => sum fun g => (each g).2.trans (add_le_add (mono _ _
    (add_nonneg (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) μ0)
    (add_le_add (MoulinTracked.Signer.Main.to_stock _ _ pre S N L l l') le_rfl)) le_rfl)⟩
omit kit in
theorem manyComposes : ManyComposes := fun N l l₁ l₂ l₃ s G Q C A α n M ⟨hb, ha, h1, hn, hM⟩ a1 a2 cap =>
  endings_of (fun _ _ => MoulinTracked.Signer.bound_mono l₁ l₂ l₃ _ a1) (by unfold hashed; positivity) fun g =>
    s Q C (atKey g C A) α _ _ hb ha ⟨h1, a1, a2, (atKey_counts g hn hM).1, (atKey_counts g hn hM).2, by omega⟩
omit kit in
theorem manyLines (a : Lines) (b : WideLines) : ManyLines :=
  ⟨⟨@manyComposes MoulinTracked.Signer.lines18 _ _ (by norm_num) (by norm_num) (by norm_num) a.1,
    @manyComposes MoulinTracked.Signer.lines18 _ _ (by norm_num) (by norm_num) (by norm_num) a.2⟩,
    @manyComposes wide18 _ _ (by norm_num) (by norm_num) (by norm_num) b.1, @manyComposes wide18 _ _ (by norm_num) (by norm_num) (by norm_num) b.2⟩
omit kit in
theorem manySmall : ManySmall := fun G Q n M h1 a b c d => by
  rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left (small Q _ _ h1 a b c (by omega)) G.cast_nonneg
theorem manyInNumbers {N E : ℕ} {k p : ℝ} (m : kit.m = 238) (hN : N ≤ 2 ^ 64) (k0 : 0 ≤ k) (p0 : 0 ≤ p) (H : InNumbers N k p E) :
    ManyInNumbers N k p E := fun G Q C A n M ⟨hb, ha, h1, hn, hM⟩ hr cap => by
  have mono (Y Z : ℝ) (y : 0 ≤ Y) (h : Y ≤ Z) : k * Y ^ p ≤ k * Z ^ p := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow y h p0) k0
  refine endings_of (fun Y Z y h => mono _ _ (by positivity) (add_le_add h le_rfl)) (by positivity) fun g => ?_
  obtain ⟨a, b⟩ := H Q C (atKey g C A) _ _ hr hb ha
    ⟨h1, by norm_num, by norm_num, (atKey_counts g hn hM).1, (atKey_counts g hn hM).2, by omega⟩ (by omega)
  have s := small Q (n + 39 * M) (2 * M) h1 hr (m ▸ hb.trans hN) ha (by omega)
  have c := mono _ _ (add_nonneg (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (by positivity))
    (le_add_of_nonneg_right (a := MoulinTracked.Signer.toForgery Q.signer (reduction Q C (atKey g C A)) + 1 / 2 ^ 300) (b := 1 / 2 ^ 4000) (by positivity))
  exact ⟨a.trans ((add_assoc ..).trans_le (add_le_add le_rfl (add_le_add le_rfl s))),
    b.trans ((add_assoc ..).trans_le (add_le_add c (add_le_add le_rfl s)))⟩
omit kit in
theorem manyFigure (f : Figure) : ManyFigure :=
  ⟨⟨@manyInNumbers MoulinTracked.Signer.lines18 _ _ _ _ rfl (by norm_num) (by norm_num) (by norm_num) f.1.1,
    @manyInNumbers MoulinTracked.Signer.lines18 _ _ _ _ rfl le_rfl (by norm_num) (by norm_num) f.1.2⟩,
    @manyInNumbers wide18 _ _ _ _ rfl (by norm_num) (by norm_num) (by norm_num) f.2.1,
    @manyInNumbers wide18 _ _ _ _ rfl le_rfl (by norm_num) (by norm_num) f.2.2⟩
omit kit in
theorem allResharings : AllResharings := fun l Y c0 e y => by
  unfold MoulinTracked.Signer.bound
  have e1 : (2 : ℝ) ^ 132 ≤ Real.exp ((1 + ((2 ^ 35 : ℕ) : ℝ)) * 4096 / 10 ^ 12) := by
    have : (2 : ℝ) ^ 132 ≤ Real.exp 1 ^ 132 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
    refine this.trans ?_
    rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.2 (by push_cast; norm_num)
  have p := mul_nonneg c0 (Real.rpow_nonneg y (((l.a : ℝ) - 1) / l.a))
  generalize l.c * (Y + 1 / 2 ^ 4000) ^ (((l.a : ℝ) - 1) / l.a) = z at p
  have t0 : (0 : ℝ) < 1 / 2 ^ 131 := by positivity
  have lo : (1 : ℝ) / 2 ^ 131 ≤ 1.0001 * (z + l.e) + 1 / 2 ^ 198 := le_add_of_le_of_nonneg (by linarith) (by positivity)
  have r : (1 : ℝ) / 2 ^ 131 ≤ (1.0001 * (z + l.e) + 1 / 2 ^ 198) ^ (1 - 1 / (4096 : ℝ)) := by
    refine le_trans ?_ (Real.rpow_le_rpow t0.le lo (by norm_num))
    conv_lhs => rw [← Real.rpow_one ((1 : ℝ) / 2 ^ 131)]
    exact Real.rpow_le_rpow_of_exponent_ge t0 (by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)) (by norm_num)
  calc (1 : ℝ) < 2 ^ 132 * (1 / 2 ^ 131) := by norm_num
    _ ≤ _ := mul_le_mul e1 (le_add_of_le_of_nonneg r (by positivity)) t0.le (Real.exp_pos _).le
end Block.Many

import Quantum.Lift.Proof.AloneTools
import Quantum.Lift.Proof.BallInverse
/-! # The solver with one oracle alone -/
noncomputable section
namespace Quantum.Cells
open Classical Common Common.Ladder Finset Function Lifting Borrow
attribute [local irreducible] Common.Ball Ranking.nth Ranking.index Ranking.count Common.sampleInBall BallInverse.sample

/-! ## Names -/
theorem ones : ∀ {n m : ℕ} {x y : Bytes}, List.replicate n 1 ++ 0 :: x = List.replicate m 1 ++ 0 :: y → n = m ∧ x = y
  | 0, 0, _, _, e => ⟨rfl, (List.cons.inj e).2⟩
  | 0, _ + 1, _, _, e => absurd (List.cons.inj e).1 (by decide)
  | _ + 1, 0, _, _, e => absurd (List.cons.inj e).1 (by decide)
  | _ + 1, _ + 1, _, _, e => (ones (List.cons.inj e).2).imp_left (congrArg (· + 1))
theorem coefficient_inj {a b : ℤ} {x y : Bytes} (e : coefficient a ++ x = coefficient b ++ y) : a = b ∧ x = y := by
  simp only [coefficient, List.cons_append, List.append_assoc, List.nil_append, List.cons.injEq] at e
  obtain ⟨s, e⟩ := e
  obtain ⟨n, e⟩ := ones e
  refine ⟨?_, e⟩
  split_ifs at s
  · omega
  · exact absurd s (by decide)
  · exact absurd s (by decide)
  · omega
theorem coefficients_inj : ∀ {l l' : List ℤ} {x y : Bytes}, l.length = l'.length →
    l.flatMap coefficient ++ x = l'.flatMap coefficient ++ y → l = l' ∧ x = y
  | [], [], _, _, _, e => ⟨rfl, e⟩
  | a :: l, b :: l', _, _, h, e => by
    rw [List.flatMap_cons, List.flatMap_cons, List.append_assoc, List.append_assoc] at e
    have u := coefficient_inj e
    have v := coefficients_inj (Nat.succ.inj h) u.2
    exact ⟨by rw [u.1, v.1], v.2⟩
theorem nameOf_inj : Injective nameOf := by
  rintro ⟨⟨x, _ | c⟩, i⟩ ⟨⟨y, _ | c'⟩, i'⟩ e <;> obtain ⟨e₁, e₂⟩ := List.cons.inj e <;> obtain ⟨e₂, e₃⟩ := List.cons.inj e₂
  · rw [Fin.castLE_injective _ e₁, e₃]
  · exact absurd e₂ (by decide)
  · exact absurd e₂ (by decide)
  · obtain ⟨a, b⟩ := coefficients_inj (List.length_ofFn.trans List.length_ofFn.symm) e₃
    rw [Fin.castLE_injective _ e₁, b, List.ofFn_injective a]
theorem roomy : Roomy := by
  have s := spacious _ ⟨nameOf, nameOf_inj⟩
  rintro (x | c) (y | c') e
  · have u := Prod.mk.inj e
    exact congrArg _ (Prod.ext (longer_inj _ u.1) u.2)
  · cases @s (.inl x.1) (.inr c') (congrArg Prod.fst e)
  · cases @s (.inr c) (.inl y.1) (congrArg Prod.fst e)
  · exact congrArg _ (Sum.inr_injective (@s (.inr c) (.inr c') (congrArg Prod.fst e)))

/-! ## Challenges as numbers -/
theorem ball_mem {r : ℕ} (h : r < #Ball) : Ranking.nth r ∈ Ball := mem_coe.1 (Ranking.ranks.1.1 (Set.mem_Iio.2 h))
def number : Challenge ≃ Fin #Ball where
  toFun c := ⟨Ranking.index 256 49 c.1, rank_lt c.2⟩
  invFun r := ⟨Ranking.nth r, ball_mem r.2⟩
  left_inv c := Subtype.ext (Ranking.ranks.2.1 c.1 c.2)
  right_inv r := Fin.ext (Ranking.ranks.2.2.1 r r.2)
theorem symm_val (k : ℕ) (h : k < #Ball) : (number.symm ⟨k, h⟩).1 = Ranking.nth k := rfl
theorem number_val (c : Challenge) : (number c : ℕ) = Ranking.index 256 49 c.1 := rfl
set_option exponentiation.threshold 5000 in
theorem share {B : ℕ} (h : 2 ^ 2475 ≤ B) : 256 ^ 256 ≤ B ∧ (256 ^ 256 / B : ℝ) ≤ 1 / 2 ^ 427 := by
  refine ⟨le_trans (by norm_num) h, ?_⟩
  have : (2 ^ 2475 : ℝ) ≤ B := by exact_mod_cast h
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity) this).trans (le_of_eq ?_)
  rw [show (256 : ℝ) = 2 ^ 8 by norm_num, ← pow_mul, show 2475 = 8 * 256 + 427 from rfl, pow_add]
  field_simp
theorem eleven {B : ℕ} (h : 2 ^ 225 ≤ B) : 2 ^ 2475 ≤ B ^ 11 := (pow_mul 2 225 11).trans_le (Nat.pow_le_pow_left h 11)
theorem spelled_close {α O : Type} [Fintype α] [Nonempty α] {B : ℕ} (hB : 2 ^ 225 ≤ B) (e : α ≃ Fin B) {ν : PMF O} {f : ℕ → O} {ε : ℝ}
    (h : ∀ (M : ℕ) [NeZero M], 256 ^ 256 ≤ M → Close ν ((unif (Fin M)).map fun m : Fin M => f m.val) (256 ^ 256 / M) ε)
    {sp : (Fin 11 → α) → ℕ} (hsp : ∀ cs, sp cs = ∑ i, (e (cs i) : ℕ) * B ^ (i : ℕ)) :
    Close ν ((fun cs => f (sp cs)) <$> each 11 fun _ => unif α) (1 / 2 ^ 427) ε := by
  have : NeZero (B ^ 11) := ⟨(Nat.pow_pos (lt_of_lt_of_le (by positivity) hB)).ne'⟩
  have s := share (eleven hB)
  rw [funext hsp, spelled 11 e f]
  exact (h _ s.1).mono s.2
variable [Nonempty Challenge]
theorem spell_eq (cs : Fin 11 → Challenge) : spell cs = ∑ i, (number (cs i) : ℕ) * #Ball ^ (i : ℕ) := by
  rw [spell]
  exact sum_congr rfl fun i _ => by rw [number_val]
theorem cells_close (apart : Roomy) (z : Place) :
    Close (two.cell z) ((room apart).cell (unif Challenge) z) (1 / 2 ^ 427) (1 / 2 ^ 400) :=
  spelled_close le_card_Ball number (fun M _ h => reads BallInverse.near BallInverse.asTables M h z) spell_eq
theorem challenge_near (N : ℕ) [NeZero N] (hN : 256 ^ 256 ≤ N) : Near (unif Challenge)
    ((unif (Fin N)).map fun m : Fin N => number.symm ⟨m.val % #Ball, Nat.mod_lt _ ball_pos⟩) (256 ^ 256 / N) := by
  have le : #Ball ≤ 256 ^ 256 := ball_small.trans (Nat.pow_le_pow_right (by omega) (by omega))
  refine (near_enum N #Ball ball_pos (le.trans hN) (fun m => number.symm ⟨m % #Ball, Nat.mod_lt _ ball_pos⟩) (fun c => number c)
    (fun _ => True) (fun m c => by rw [Equiv.symm_apply_eq, Fin.ext_iff, true_and]) (fun c _ => (number c).2) _ fun c => ?_).mono
    (div_le_div_of_nonneg_right (by exact_mod_cast le) N.cast_nonneg)
  rw [PMF.uniformOfFintype_apply, Fintype.card_congr number, Fintype.card_fin, if_pos trivial, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, one_div]
theorem untyped (ζ : ℕ) (C : Mat × Vec 6 Fq → Prog (Bytes × Vec 6 Fq) (fun _ => Challenge) _) :
    stmsisOne uniformBall ζ (fun M t => (C (M, t)).via asChallenge) = stmsisTyped ζ C := by
  rw [typed_eq]
  refine congrArg (stmsisTyped ζ) (funext fun i => (via_via _ _ _).trans (.trans (congrArg (Prog.via · _) (funext fun m => ?_)) (via_self _)))
  exact congrArg (Prog.ask m) (funext fun c => congrArg Prog.ret (dif_pos c.2))
theorem sprp_le {Y K : Type} [Fintype Y] [Nonempty Y] [Fintype K] [Nonempty K] (E : K → Equiv.Perm Y)
    {D D' : Prog (Y ⊕ Y) (fun _ => Y) Prop} {e : ℝ} (h : ∀ g, |(Env.fixed g).Pr D' - (Env.fixed g).Pr D| ≤ e) :
    TwoStep.sprp E D ≤ TwoStep.sprp E D' + 2 * e := by
  have a := Range.avg_near fun k => h (Sum.elim (E k) (E k).symm)
  have b := Range.avg_near fun π : Equiv.Perm Y => h (Sum.elim π π.symm)
  simp only [Range.avg] at a b
  simp only [TwoStep.sprp]
  rw [abs_le] at a b
  refine abs_le.2 ⟨?_, ?_⟩
  · linarith [a.1, a.2, b.1, b.2, neg_abs_le ((∑ k, (Env.fixed (R := fun _ => Y) (Sum.elim (E k) (E k).symm)).Pr D') / Fintype.card K -
      (∑ π : Equiv.Perm Y, (Env.fixed (R := fun _ => Y) (Sum.elim π π.symm)).Pr D') / Fintype.card (Equiv.Perm Y))]
  · linarith [a.1, a.2, b.1, b.2, le_abs_self ((∑ k, (Env.fixed (R := fun _ => Y) (Sum.elim (E k) (E k).symm)).Pr D') / Fintype.card K -
      (∑ π : Equiv.Perm Y, (Env.fixed (R := fun _ => Y) (Sum.elim π π.symm)).Pr D') / Fintype.card (Equiv.Perm Y))]
omit [Nonempty Challenge] in
theorem same_aside' {Q Z α : Type} {R : Q → Type} {W : Z → Type} (ν : (z : Z) → PMF (W z)) {p p' : Prog (Q ⊕ Z) (Two R W) α}
    (u : Ladder.Same p p') : Ladder.Same (aside ν p) (aside ν p') := .left (same_serve u _ _) _
omit [Nonempty Challenge] in
theorem sum_le {D : ℝ} (h : 2 ≤ D) : cost (2 * D + 1) (1 / 2 ^ 427) (1 / 2 ^ 400) + 2 * cost (3 * D) (1 / 2 ^ 427) (1 / 2 ^ 400) +
    D ^ 2 / 2 ^ 397 ≤ D ^ 2 / 2 ^ 392 := by
  have a : (1 / 2 ^ 427 : ℝ) ≤ 1 / 2 ^ 400 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by omega))
  have e₁ : D ^ 2 / 2 ^ 397 = 8 * D ^ 2 * (1 / 2 ^ 400) := by rw [show 400 = 397 + 3 from rfl, pow_add]; field_simp; norm_num
  have e₂ : D ^ 2 / 2 ^ 392 = 256 * D ^ 2 * (1 / 2 ^ 400) := by rw [show 400 = 392 + 8 from rfl, pow_add]; field_simp; norm_num
  have p : (0 : ℝ) ≤ 1 / 2 ^ 400 := by positivity
  rw [e₁, e₂, cost, cost]
  generalize (1 / 2 ^ 427 : ℝ) = x at *
  generalize (1 / 2 ^ 400 : ℝ) = y at *
  have b : (16 * D + 2) * x ≤ (16 * D + 2) * y := mul_le_mul_of_nonneg_left a (by linarith)
  have c : 0 ≤ (72 * D ^ 2 - 48 * D - 10) * y := mul_nonneg (by nlinarith) p
  nlinarith
theorem solver_step (ζ : ℕ) (apart : Roomy) (B : Attacker (Mat × Vec 6 Fq) ((Bytes × Vec 6 Fq) ⊕ Place)
    (Two (fun _ => Challenge) fun _ => Out) (Bytes × Vec 6 Fq × Vec 5 Fq × (Fin 256 → ℤ))) {j q d n : ℕ}
    (c : B.Caps (fun _ => true) j q d n) : stmsisTyped ζ (fun i => aside two.cell (B.shadow i)) ≤
      stmsisTyped ζ (B.inside ((room apart).code _ fun r => (longer 2000 r.1, r.2))).shadow +
        cost (2 * j * q + (0 + n + 1 : ℕ)) (1 / 2 ^ 427) (1 / 2 ^ 400) := by
  have solver := borrowed (room apart) (unif Challenge) two.cell _ c (n₁ := 0) (n₂ := 1)
    (sample (unif Mat) >>= fun M => sample (unif (Vec 6 Fq)) >>= fun t => pure ((M, t), M, t))
    (fun r i => call (R := Two (fun _ => Challenge) fun _ => Out) (.inl (r.1, r.2.1 + i.1.app r.2.2.1 + scale r.2.2.2 i.2)) >>= fun o =>
      pure (size (centred r.2.1) ≤ ζ ∧ size (centred r.2.2.1) ≤ ζ ∧ size r.2.2.2 ≤ ζ ∧ o.1 = r.2.2.2))
    (fun _ _ _ _ => trivial) (fun _ _ => ⟨le_rfl, fun _ => trivial⟩) (by positivity) (by positivity) (cells_close apart)
  refine le_of_eq_of_le (congrArg (Env.Pr _) ?_) (solver.trans (le_of_eq (congrArg (· + _) (congrArg (Env.Pr _) ?_))))
  · exact congrArg (Prog.draw _) (funext fun M => congrArg (Prog.draw _) (funext fun t =>
      (aside_seq _ _ fun ⟨_, _, _, _⟩ _ => rfl).symm))
  · refine congrArg (Prog.draw _) (funext fun M => congrArg (Prog.draw _) (funext fun t => ?_))
    refine (TwoStep.via_bind _ (B.shadow (M, t)) _).trans
      (Eq.trans ?_ (congrArg (· >>= _) (shadow_via (room apart).lend _ B (M, t))))
    rw [bind_map_left]
    exact congrArg (_ >>= ·) (funext fun _ => rfl)
theorem teller_core {Y K M Z C C' O U : Type} [Fintype Y] [Nonempty Y] [Fintype K] [Nonempty K] [Fintype C'] [Fintype O]
    (E : K → Equiv.Perm Y) (υ : PMF U) (κ : PMF C') (ν : Z → PMF O) (v : C' → C) (r₁ : U → C') (r₂ : Z → U → O)
    (tl : (z : M ⊕ Z) → U → Two (fun _ => C) (fun _ => O) z) (h₁ : ∀ y k, tl (.inl y) k = v (r₁ k)) (h₂ : ∀ z k, tl (.inr z) k = r₂ z k)
    {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (n₁ : Close κ (υ.map r₁) δ ε) (n₂ : ∀ z, Close (ν z) (υ.map (r₂ z)) δ ε)
    (T : Attacker Unit ((Y ⊕ Y) ⊕ M ⊕ Z) (Two (fun _ => Y) (Two (fun _ => C) fun _ => O)) Prop)
    {j q d n : ℕ} (c : T.Caps (fun _ => true) j q d n) :
    TwoStep.sprp E (aside (laws (fun _ => κ.map v) ν) (T.shadow ())) ≤ TwoStep.sprp E (aside (fun _ => υ)
      ((T.inside (reading (W' := fun _ => U) id tl)).shadow ())) + 2 * cost (2 * j * q + n) δ ε := by
  let : ∀ z : M ⊕ Z, Fintype (Two (fun _ => C') (fun _ => O) z) := fun
    | .inl _ => (inferInstance : Fintype C')
    | .inr _ => (inferInstance : Fintype O)
  let m : (z : M ⊕ Z) → Two (fun _ => C') (fun _ => O) z → Two (fun _ => C) (fun _ => O) z := fun | .inl _ => v | .inr _ => id
  let r : (z : M ⊕ Z) → U → Two (fun _ => C') (fun _ => O) z := fun | .inl _ => r₁ | .inr z => r₂ z
  have e₁ : tl = fun z => m z ∘ r z := funext fun | .inl y => funext (h₁ y) | .inr z => funext (h₂ z)
  have e₂ : laws (fun _ : M => κ.map v) ν = fun z => (laws (fun _ => κ) ν z).map (m z) :=
    funext fun | .inl _ => rfl | .inr _ => (PMF.map_id _).symm
  rw [e₁, e₂]
  exact sprp_le E fun g => reread g υ _ m r T c hδ hε fun | .inl _ => n₁ | .inr z => n₂ z
theorem teller_step {K : Type} [Fintype K] [Nonempty K] (E : K → Equiv.Perm Seed) (N : ℕ) [NeZero N] (hN : 256 ^ 512 ≤ N)
    (T : Attacker Unit ((Seed ⊕ Seed) ⊕ (Bytes × Vec 6 Fq) ⊕ Place) (Two (fun _ => Seed) (Two (fun _ => Fin 256 → ℤ) fun _ => Out)) Prop)
    {j q d n : ℕ} (c : T.Caps (fun _ => true) j q d n) :
    TwoStep.sprp E (aside (laws (fun _ => uniformBall) two.cell) (T.shadow ())) ≤ TwoStep.sprp E (aside (fun _ => unif (Fin N))
      ((T.inside (reading (W' := fun _ => Fin N) id (told N))).shadow ())) + 2 * cost (2 * j * q + n) (1 / 2 ^ 427) (1 / 2 ^ 400) := by
  have p₂ : (0 : ℝ) ≤ 1 / 2 ^ 400 := by positivity
  have s := share (B := N) (le_trans (by decide +kernel) hN)
  rw [← unif_val]
  have n₁ := ((challenge_near N s.1).mono s.2).close p₂
  have n₂ (z) := (reads BallInverse.near BallInverse.asTables N s.1 z).mono s.2
  have h₁ (y k) : told N (.inl y) k = (number.symm ⟨k.val % #Ball, Nat.mod_lt _ ball_pos⟩).1 := by rw [told, symm_val]
  have h₂ (z k) : told N (.inr z) k = read z k.val := by rw [told]
  exact teller_core (M := Bytes × Vec 6 Fq) E (unif (Fin N)) (unif Challenge) two.cell Subtype.val
    (fun k => number.symm ⟨k.val % #Ball, Nat.mod_lt _ ball_pos⟩) (fun z m => read z m.val) (told N) h₁ h₂ (by positivity) p₂ n₁ n₂ T c
theorem toSingles (ζ) (C : Attacker (Mat × Vec 6 Fq) (Bytes × Vec 6 Fq) (fun _ => Challenge) _) {j q d n}
    (c : C.Caps (fun _ => true) j q d n) {V : Type} [Fintype V] [AddCommGroup V] (code : (x : Bytes × Vec 6 Fq) → Challenge → V)
    (inj : ∀ x, Injective (code x)) : let U := C.unrolled (fun _ => true) code j
    U.Usual (fun _ => true) code (2 * j * q) (2 * j * d) n ∧ stmsisOne uniformBall ζ (fun M t => (C.shadow (M, t)).via asChallenge) =
      stmsisOne uniformBall ζ fun M t => (U.shadow (M, t)).via asChallenge := by
  intro U
  obtain ⟨u, s⟩ := unrolls _ _ _ _ _ C _ _ code j q d _ (fun y _ => inj y) c
  refine ⟨u, ?_⟩
  rw [untyped, untyped]
  refine pr_same (o := fun _ => true) ((mixtures.1 _ _ _).2 _) ?_
  exact same_bind (same_refl _) fun M => same_bind (same_refl _) fun t => same_bind (s (M, t)) fun _ => same_refl _
omit [Nonempty Challenge] in
theorem alone : Alone := by
  intro ζ K _ _ _ E A q d h N _ apart b hζ hN c D A' B C T
  obtain ⟨bound, eq, wB, -, wT⟩ := oneOracleQuantum ζ Ranking.nth K E A q d h hζ Ranking.ranks.1 c
  obtain ⟨cB, sB⟩ := trims _ _ _ _ B _ _ _ _ _ b wB
  obtain ⟨cT, sT⟩ := trims _ _ _ _ _ _ _ _ _ _ False wT
  have cC : C.Caps (fun _ => true) 22 q d (44 + 22 * h) := by
    have := ((circuit _ _ _ _ _ _ _ (room apart) (fun r => (longer 2000 r.1, r.2)) _ q d _).2.1 2 cB).1
    rwa [show max 1 (room apart).k = 11 from rfl, show 11 * (4 + 2 * h) = 44 + 22 * h by ring] at this
  refine ⟨?_, cC, fun V _ _ code inj => toSingles ζ C cC code inj, caps_reading _ _ cT⟩
  have left := solver_step ζ apart _ cB
  have right := teller_step E N hN _ cT
  have e₁ : stmsisTyped ζ (fun i => aside two.cell (B.shadow i)) =
      stmsisTyped ζ fun i => aside two.cell ((B.trimmed (fun _ => true) b (4 + 2 * h)).shadow i) :=
    Ladder.Same.pr (.right _ fun M => .right _ fun t => .left (same_aside' _ (sB (M, t))) _) _
  have e₂ := sprp_le E (e := 0) fun g => (congrArg abs (sub_eq_zero.2
    ((same_aside' (laws (fun _ => uniformBall) two.cell) (sT ())).pr (Env.fixed g)).symm)).trans_le abs_zero.le
  rw [show (2 * (2 : ℕ) * q + (0 + (4 + 2 * h) + 1 : ℕ) : ℝ) = 2 * D + 1 by simp only [D]; push_cast; ring] at left
  rw [show (2 * (3 : ℕ) * q + (6 + 3 * h : ℕ) : ℝ) = 3 * D by simp only [D]; push_cast; ring] at right
  have := sum_le (D := D) (by simp only [D]; linarith [q.cast_nonneg (α := ℝ), h.cast_nonneg (α := ℝ)])
  rw [eq, e₁, show (two.teller named (unif _) (good ζ) uniformBall).ν = laws (fun _ => uniformBall) two.cell from
    funext fun z => by cases z <;> rfl] at bound
  rw [untyped]
  refine bound.trans ((add_le_add_left (add_le_add_left (add_le_add_left
    (add_le_add left (e₂.trans (add_le_add_left right _))) _) _) _).trans ?_)
  have fin {a b c₁ c₂ x y y' z : ℝ} (u : c₁ + 2 * c₂ + y ≤ y') : a + c₁ + (b + 2 * c₂ + 2 * 0) + x + y + z ≤ a + b + x + y' + z := by
    linarith
  exact fin this
omit [Nonempty Challenge] in
set_option exponentiation.threshold 500 in
theorem aloneSizes : AloneSizes := ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
end Quantum.Cells

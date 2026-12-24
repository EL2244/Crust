import OneRun.OracleLift
import OneRun.Instances
/-! Instances with an oracle: one query in superposition, a planted value, polynomials and a commitment. -/
open Finset QuantumRewinding
noncomputable section
namespace OneRun
open Classical

/-- A surjective homomorphism of finite groups carries the uniform law to the uniform law. -/
theorem unif_hom {G H : Type} [AddCommGroup G] [AddCommGroup H] [Fintype G] [Fintype H] (φ : G →+ H)
    (hφ : Function.Surjective φ) (f : H → ℝ) : (Law.unif G).ex (fun g => f (φ g)) = (Law.unif H).ex f := by
  have e : ∀ h, (Law.unif G).ex (fun g => f (φ g + h)) = (Law.unif G).ex fun g => f (φ g) := fun h => by
    obtain ⟨g, rfl⟩ := hφ h
    simp only [Law.unif_ex, ← map_add]
    exact congrArg _ (Equiv.sum_comp (Equiv.addRight g) fun g => f (φ g))
  have e' : ∀ h, (Law.unif H).ex (fun k => f (h + k)) = (Law.unif H).ex f := fun h => by
    simp only [Law.unif_ex]
    exact congrArg _ (Equiv.sum_comp (Equiv.addLeft h) f)
  have c := (Law.unif G).ex_comm (Law.unif H) fun g h => f (φ g + h)
  simp only [e, e', Law.ex_const] at c
  exact c.symm

/-- The law of g(a) for a drawn from μ. -/
def Law.map {α β : Type} (μ : Law α) (g : α → β) : Law β := { μ with val := fun i => g (μ.val i) }

/-! ### Polynomials -/

/-- A uniform polynomial with d coefficients over a finite field, as a table. -/
def poly (K : Type) [Field K] [Fintype K] (d : ℕ) : Law (K → K) :=
  (Law.unif (Fin d → K)).map fun c x => ∑ i, c i * x ^ (i : ℕ)

theorem poly_agree (K : Type) [Field K] [Fintype K] (d : ℕ) : (poly K d).Agree (.unif _) d := by
  intro s l f
  let φ : (Fin d → K) →+ (s → K) := .mk' (fun c x => ∑ i, c i * x.1 ^ (i : ℕ)) fun a b => by
    ext x; simp [add_mul, Finset.sum_add_distrib]
  let ψ : (K → K) →+ (s → K) := .mk' (fun h x => h x) fun _ _ => rfl
  have hψ : Function.Surjective ψ := fun g => ⟨fun x => if h : x ∈ s then g ⟨x, h⟩ else 0, by ext x; simp [ψ]⟩
  refine (unif_hom φ (fun g => ?_) f).trans (unif_hom ψ hψ f).symm
  obtain ⟨h, rfl⟩ := hψ g
  have m : Lagrange.interpolate s id h ∈ Polynomial.degreeLT K d := Polynomial.mem_degreeLT.2
    ((Lagrange.degree_interpolate_lt h (Set.injOn_id _)).trans_le (by exact_mod_cast l))
  refine ⟨Polynomial.degreeLTEquiv K d ⟨_, m⟩, funext fun x => ?_⟩
  exact (Polynomial.eval_eq_sum_degreeLTEquiv m x.1).symm.trans (Lagrange.eval_interpolate_at_node h (Set.injOn_id _) x.2)

/-! ### A planted value -/

section plant
variable {X Y W : Type} [Fintype X] [Fintype Y] [AddCommGroup Y]

/-- Inverting f at a uniform point. -/
def invert (f : W → Y) : Trial Y W := ⟨.coin (.unif Y) fun y => .ask y fun w => .done (f w = y), id⟩

/-- The reduction draws a table from ν, plants its challenge at x, supplies the oracle and forwards the answer. -/
def plant (ν : Law (X → Y)) (x : X) : Reduction ((X → Y) × Unit) W Y W where
  S := Unit
  s₀ := ()
  step _ y := .coin ν fun h => .ask (Function.update h x y, ()) fun w => .done ((), w)

theorem planted (𝒜 : OAttacker X Y Unit W) {t : ℕ} (b : 𝒜.Budget 1 t) {ν : Law (X → Y)} (a : ν.Agree (.unif _) (2 * t))
    (f : W → Y) (x : X) : (Law.unif (X → Y)).ex (fun h => (𝒜.fix h).pr (.ask () .done) fun w => f w = h x) =
      (invert f).qu ((plant ν x).around 𝒜.shown) := by
  let g : (X → Y) → Y → ℝ := fun h y => (𝒜.fix h).pr (.ask () fun w => .done (f w = y)) id
  have e1 : (invert f).qu ((plant ν x).around 𝒜.shown) =
      (Law.unif Y).ex fun y => ν.ex fun h => g (Function.update h x y) y := by
    rw [Reduction.around_qu]
    refine (Attacker.pr_coin _ _ _ _).trans (Law.ex_congr _ fun y => (Attacker.pr_coin _ _ _ _).trans
      (Law.ex_congr _ fun h => ?_))
    exact 𝒜.pr_under _ (.ask () fun w => .done (f w = _)) id
  have e2 : ∀ y, ν.ex (fun h => g (Function.update h x y) y) =
      (Law.unif (X → Y)).ex fun h => g (Function.update h x y) y := fun y =>
    𝒜.few_points (.ask () fun w => .done (f w = y)) b (r := 0) ⟨one_pos, fun _ => trivial⟩
      (μ := ν.map fun h => Function.update h x y) (ν := (Law.unif _).map fun h => Function.update h x y)
      (fun s l F => by
        have := a s l fun v => F fun z => if z.1 = x then y else v z
        simp only [Law.ex, Law.map, Function.update_apply] at this ⊢
        convert this <;> rfl) id
  let φ : Y × (X → Y) →+ (X → Y) := .mk' (fun p => Function.update p.2 x p.1) fun p q => by
    ext z; by_cases e : z = x <;> simp [Function.update_apply, e]
  have e3 := unif_hom φ (fun h => ⟨(h x, h), Function.update_eq_self _ _⟩) fun h => g h (h x)
  have e4 : ∀ h, (𝒜.fix h).pr (.ask () .done) (fun w => f w = h x) = g h (h x) := fun h => by
    simp only [g, Attacker.pr_v, Attacker.v_ask, Attacker.v_done]; rfl
  simp only [e1, e2, e4, ← e3]
  simp [Law.unif_ex, Fintype.sum_prod_type, φ, Finset.mul_sum, mul_assoc, mul_left_comm]

omit [Fintype X] in
/-- The attacker sends n + 1 candidates, and wins if one of them inverts f. -/
def several (f : W → Y) (n : ℕ) : Trial Y (Fin (n + 1) → W) :=
  ⟨.coin (.unif Y) fun y => .ask y fun w => .done (∃ i, f (w i) = y), id⟩

/-- The reduction forwards one candidate at random. -/
def pick (Y W : Type) (n : ℕ) : Reduction Y (Fin (n + 1) → W) Y W where
  S := Unit
  s₀ := ()
  step _ y := .ask y fun w => .coin (.unif (Fin (n + 1))) fun i => .done ((), w i)

theorem pick_chain (f : W → Y) (n : ℕ) :
    Chain (several f n) .never fun 𝒜 => (n + 1) * (invert f).adv .never ((pick Y W n).around 𝒜) := by
  have := Chain.linear (ι := Unit) (several f n) .never _ _ (fun _ => (n + 1 : ℝ)) 0 (fun _ => by positivity)
    (fun σ => ?_) fun _ => .reduce (pick Y W n) (invert f) .never
  · simpa using this
  have z : ((pick Y W n).on .never).cl σ = 0 := never_cl σ
  simp only [Finset.univ_unique, Finset.sum_singleton, never_cl, z, sub_zero, add_zero]
  simp only [Trial.cl, Strategy.pr_ind, several, invert, pick, Reduction.on, Reduction.inside, Game.bind, Game.val,
    ← Law.ex_cmul]
  refine Law.ex_mono _ fun y => ?_
  rw [Law.ex_cmul, Law.unif_ex, Fintype.card_fin, ← mul_assoc, Nat.cast_succ, mul_inv_cancel₀ (by positivity), one_mul]
  by_cases e : ∃ i, f (σ [] ((Law.unif Y).val y) i) = (Law.unif Y).val y
  · obtain ⟨i, hi⟩ := e
    refine (ind_pos ⟨i, hi⟩).trans_le ((ind_pos hi).ge.trans ?_)
    exact Finset.single_le_sum (f := fun i => ind (f (σ [] ((Law.unif Y).val y) i) = (Law.unif Y).val y))
      (fun _ _ => ind_nonneg _) (mem_univ i)
  · exact (ind_neg e).trans_le (Finset.sum_nonneg fun _ _ => ind_nonneg _)
end plant

/-! ### A commitment under the oracle -/

section binding
variable {X Y : Type} [Fintype X] [Fintype Y] [AddCommGroup Y]

/-- The attacker sends the contents of a commitment twice. It wins if they differ and have one hash. -/
def reopen (h : X → Y) : Game Unit X Prop := .ask () fun a => .ask () fun b => .done (a ≠ b ∧ h a = h b)

/-- The same game, with its two reads of the oracle. -/
def reopenReads : OGame X Y Unit X Prop :=
  .ask () fun a => .ask () fun b => .look a fun y => .look b fun z => .done (a ≠ b ∧ y = z)

/-- Finding a collision in the oracle. -/
def collide (h : X → Y) : Game Unit (X × X) Prop := .ask () fun m => .done (m.1 ≠ m.2 ∧ h m.1 = h m.2)

/-- The reduction listens to both messages and hands them over. -/
def listen : OReduction X Y Unit X Unit (X × X) where
  S := Unit
  s₀ := ()
  step _ _ := .ask () fun a => .ask () fun b => .done ((), a, b)

theorem listen_pr (𝒜 : OAttacker X Y Unit X) (h : X → Y) :
    (𝒜.fix h).pr (reopen h) id = ((listen.around 𝒜).fix h).pr (collide h) id :=
  (𝒜.pr_under h _ _).symm.trans ((listen.shown.around_qu 𝒜.shown ⟨(collide h).under h, id⟩).symm.trans
    ((listen.pass 𝒜 _).trans ((listen.around 𝒜).pr_under h _ _)))

omit [AddCommGroup Y] in
theorem listen_budget (𝒜 : OAttacker X Y Unit X) {t : ℕ} (b : 𝒜.Budget 2 t) : (listen.around 𝒜).Budget 1 t := fun i =>
  listen.around_within 𝒜 1 (n := 2) (r := 0) (fun _ => ⟨two_pos, fun _ => ⟨one_pos, fun _ => trivial⟩⟩) (b i)

/-- The attacker also wins if its first message is a uniform point that it is never shown. -/
def reopenOr [Nonempty X] (h : X → Y) : Game Unit X Prop :=
  .coin (.unif X) fun x => .ask () fun a => .ask () fun b => .done (a ≠ b ∧ h a = h b ∨ x = a)

omit [Fintype Y] [AddCommGroup Y] in
theorem reopenOr_near [Nonempty X] (h : X → Y) (σ : Strategy Unit X) (S : Prop → Prop) :
    σ.pr (reopenOr h) S ≤ σ.pr (reopen h) S + (Fintype.card X : ℝ)⁻¹ := by
  simp only [Strategy.pr_ind, reopenOr, reopen, Game.val]
  generalize σ [((), σ [] ())] () = b
  generalize σ [] () = a
  refine (Law.ex_mono _ (g := fun x => ind (S (a ≠ b ∧ h a = h b)) + ind (x = a)) fun x =>
    ind_le fun p n => by_contra fun e => n (by rwa [or_iff_left e |> propext] at p)).trans_eq ?_
  rw [Law.ex_add, Law.ex_const, Law.unif_ex, Finset.sum_eq_single a (fun _ _ n => ind_neg n) (by simp)]; simp

/-- Inverting the oracle at the value of a uniform point. -/
def preimage [Nonempty X] : OGame X Y Y X Prop :=
  .coin (.unif X) fun x => .look x fun y => .ask y fun a => .look a fun z => .done (z = y)

/-- A reduction that, for each reply, asks the attacker for a point and reads the oracle there. -/
def lookUp : OReduction X Y Unit X Unit Y where
  S := Unit
  s₀ := ()
  step _ _ := .ask () fun a => .look a fun y => .done ((), y)

omit [Fintype X] [Fintype Y] [AddCommGroup Y] in
theorem lookUp_within [Inhabited X] [Inhabited Y] : ∀ k n r, (lookUp (X := X) (Y := Y)).Within () k n r ↔ k ≤ n ∧ k ≤ r
  | 0, n, r => by simp [OReduction.Within]
  | k + 1, n, r => by
    have := lookUp_within k (n - 1) (r - 1)
    exact ⟨fun h => by
      have a := (h ()).1; have b := (h ()).2 default; have c := b.1; have d := this.1 (b.2 default); omega,
      fun h _ => ⟨by omega, fun _ => ⟨by omega, fun _ => this.2 (by omega)⟩⟩⟩
end binding

/-! ### One query in superposition -/

theorem sum_two {M : Type} [AddCommMonoid M] (f : ZMod 2 → M) : ∑ x, f x = f 0 + f 1 := Fin.sum_univ_two f

/-- Measuring the input register in the basis |+⟩, |−⟩. -/
def signs (a : ZMod 2) : Reg (ZMod 2 × ZMod 2) ℂ →ₗ[ℂ] Reg (ZMod 2 × ZMod 2) ℂ where
  toFun ξ := WithLp.toLp 2 fun p => (ξ p + (if a = 0 then 1 else -1) * ξ (p.1 + 1, p.2)) / 2
  map_add' ξ η := by ext p; by_cases h : a = 0 <;> simp [h] <;> ring
  map_smul' c ξ := by ext p; by_cases h : a = 0 <;> simp [h] <;> ring

theorem signs_ap (a : ZMod 2) (ξ : Reg (ZMod 2 × ZMod 2) ℂ) (p) :
    signs a ξ p = (ξ p + (if a = 0 then 1 else -1) * ξ (p.1 + 1, p.2)) / 2 := rfl
theorem two_facts : (1 : ZMod 2) + 1 = 0 ∧ (1 : ZMod 2) ≠ 0 ∧ (0 : ZMod 2) - 1 = 1 ∧ -(1 : ZMod 2) = 1 := by decide

/-- Deutsch's algorithm: from |+⟩|−⟩, query once and measure the input register. -/
def deutsch : OAttacker (ZMod 2) (ZMod 2) Unit (ZMod 2) where
  F := ℂ
  M := Unit
  start := .one () (LinearMap.toSpanSingleton ℂ _ (WithLp.toLp 2 fun p => if p.2 = 0 then 1 / 2 else -1 / 2))
  unit := by
    simp [Prog.wt, PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type, sum_two, two_facts]; norm_num
  step _ _ := .query (.act (.meas id signs) (fun ψ => by
    simp [Prog.wt, PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type, sum_two, two_facts, signs_ap, Complex.sq_norm,
      Complex.normSq_apply]; ring) fun a => .ret ((), a))

theorem deutsch_pr (h : ZMod 2 → ZMod 2) (P : ZMod 2 → Prop) :
    (deutsch.fix h).pr (.ask () .done) P = ind (P (h 0 + h 1)) := by
  let ψ : Reg (ZMod 2 × ZMod 2) ℂ := WithLp.toLp 2 fun p => if p.2 = 0 then 1 / 2 else -1 / 2
  have e : (deutsch.fix h).pr (.ask () .done) P = ∑ a, ‖signs a (oracle h ψ)‖ ^ 2 * ind (P a) := by
    refine (Attacker.pr_v _ _ _).trans ((Fintype.sum_unique (ι := Unit) _).trans ((mean_bind _ _ _ _).trans ?_))
    show ((Prog.one () (oracle h)).bind fun _ => (Prog.meas id signs).bind fun a =>
      Prog.one ((), a) (1 : Module.End ℂ (Reg (ZMod 2 × ZMod 2) ℂ))).ex
      (fun r φ => mean (Prog.one (r.2, r.1) (1 : Module.End ℂ (Reg (ZMod 2 × ZMod 2) ℂ))) (fun r => ind (P r.1)) φ) ((1 : ℂ) • ψ) = _
    simp [mean_one]
  have o : ∀ p, oracle h ψ p = if p.2 - h p.1 = 0 then 1 / 2 else -1 / 2 := fun _ => rfl
  have c : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide
  rw [e]
  simp only [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type, sum_two, signs_ap, o]
  rcases c (h 0) with a | a <;> rcases c (h 1) with b | b <;> simp [a, b, two_facts] <;> norm_num

theorem deutsch_within : ∀ n t, deutsch.Within () n t ↔ n ≤ t
  | 0, t => by simp [OAttacker.Within]
  | n + 1, t => by
    have := deutsch_within n (t - 1)
    exact ⟨fun h => by have a := (h ()).1; have b := this.1 ((h ()).2 (0 : ZMod 2)); omega,
      fun h _ => ⟨by omega, fun _ => this.2 (by omega)⟩⟩
theorem deutsch_budget (n t : ℕ) : deutsch.Budget n t ↔ n ≤ t :=
  ⟨fun h => (deutsch_within n t).1 (h ()), fun h _ => (deutsch_within n t).2 h⟩

/-- The two constant tables, and the two balanced ones. -/
def constant : Law (ZMod 2 → ZMod 2) := (Law.unif (ZMod 2)).map fun c _ => c
def balanced : Law (ZMod 2 → ZMod 2) := (Law.unif (ZMod 2)).map fun c x => c + x

theorem constant_balanced : constant.Agree balanced 1 := by
  intro s l f
  rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact Finset.sum_congr rfl fun _ _ => congrArg (_ * f ·) (Subsingleton.elim _ _)
  · have e : ∀ z : s, z.1 = x := fun z => Finset.card_le_one.1 l _ z.2 _ hx
    show (Law.unif (ZMod 2)).ex (fun c => f fun _ => c) = (Law.unif (ZMod 2)).ex fun c => f fun z => c + z.1
    simp only [e, Law.unif_ex]
    exact congrArg _ (Equiv.sum_comp (Equiv.addRight x) fun c => f fun _ => c).symm

theorem deutsch_tells : constant.ex (fun h => (deutsch.fix h).pr (.ask () .done) (· = 1)) = 0 ∧
    balanced.ex (fun h => (deutsch.fix h).pr (.ask () .done) (· = 1)) = 1 := by
  simp only [deutsch_pr]
  refine ⟨(Law.ex_congr constant (f := fun h => ind (h 0 + h 1 = 1)) (g := fun _ => 0) fun c => ind_neg ?_).trans
    (Law.ex_const _ _),
    (Law.ex_congr balanced (f := fun h => ind (h 0 + h 1 = 1)) (g := fun _ => 1) fun c => ind_pos ?_).trans
    (Law.ex_const _ _)⟩
  · exact (by decide : ∀ c : ZMod 2, ¬c + c = 1) c
  · exact (by decide : ∀ c : ZMod 2, c + 0 + (c + 1) = 1) c

theorem blind_half (σ : Strategy Unit (ZMod 2)) :
    (Law.unif _).ex (fun h : ZMod 2 → ZMod 2 => σ.pr (.ask () .done) (· = h 0 + h 1)) = 1 / 2 := by
  let φ : (ZMod 2 → ZMod 2) →+ ZMod 2 := .mk' (fun h => h 0 + h 1) fun a b => by simp; ring
  refine (unif_hom φ (fun y => ⟨fun x => x * y, by simp [φ]⟩) fun y => ind (σ [] () = y)).trans ?_
  rcases (by decide : ∀ y : ZMod 2, y = 0 ∨ y = 1) (σ [] ()) with e | e <;> simp [Law.unif_ex, sum_two, e]

/-- The attacker names a point, is shown the value there, and then answers. -/
def oneRead (h : ZMod 2 → ZMod 2) : Game (Option (ZMod 2)) (ZMod 2) (ZMod 2) :=
  .ask none fun x => .ask (some (h x)) .done

theorem read_half (σ : Strategy (Option (ZMod 2)) (ZMod 2)) :
    (Law.unif _).ex (fun h : ZMod 2 → ZMod 2 => σ.pr (oneRead h) (· = h 0 + h 1)) = 1 / 2 := by
  let x := σ [] none
  let φ : (ZMod 2 → ZMod 2) →+ ZMod 2 × ZMod 2 := .mk' (fun h => (h x, h 0 + h 1)) fun a b => by simp; ring
  have s : ∀ (x : ZMod 2) (p : ZMod 2 × ZMod 2), ∃ h : ZMod 2 → ZMod 2, (h x, h 0 + h 1) = p := by decide
  refine (unif_hom φ (s x) fun p => ind (σ [(none, x)] (some p.1) = p.2)).trans ?_
  have c : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide
  rcases c (σ [(none, x)] (some 0)) with e | e <;> rcases c (σ [(none, x)] (some 1)) with e' | e' <;>
    simp [Law.unif_ex, Fintype.sum_prod_type, sum_two, e, e'] <;> norm_num

end OneRun

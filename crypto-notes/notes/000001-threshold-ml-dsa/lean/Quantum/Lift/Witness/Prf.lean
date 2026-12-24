import Quantum.Lift.Proof.PrfBlocks
/-! # A keyed function in place of private oracles: a witness and three controls -/
noncomputable section
namespace Quantum.PrfWitness
open Classical Common

def regs : Regs := { X := Bool, V := Fin 256 → ZMod 256, W := Unit, K := 1 }
/-- One layer with one query, on answers of 256 bytes. -/
def asker (ψ : regs.Basis → ℂ) : Attacker Unit Bytes (fun _ => Fin 256 → ZMod 256) Unit :=
  ⟨regs, ψ, fun _ => .layer Finset.univ (fun x : Bool => call (if x then [0] else [1])) (.ret ())⟩
/-- A layer that answers each call from a private oracle on all strings. -/
def holds : Layer Unit (fun _ : Bytes => Fin 256 → ZMod 256) Unit Unit (fun _ : Empty => Unit) Prop :=
  ⟨Unit, Bytes, fun _ => Fin 256 → ZMod 256, fun _ => unif _, fun i => pure (i, ()),
    fun x s => (·, s) <$> call (R := Two (fun _ : Empty => Unit) fun _ : Bytes => Fin 256 → ZMod 256) (Sum.inr x), fun _ _ => pure True⟩
/-- The premises of `Keyed` are met with one query in superposition. -/
def Met : Prop := ∀ ψ, mass ψ = 1 → (asker ψ).Caps (fun _ => true) 1 1 1 0 ∧ Law.Pointwise (fun _ => true) (ownCalls _ _) 1 holds.host
def one : Regs := { X := Unit, V := Unit, W := Unit, K := 0 }
def idle : Attacker Unit Empty (fun _ => Unit) Unit := ⟨one, fun _ => 1, fun _ => .ret ()⟩
def reads (Y : Type) [Fintype Y] [Nonempty Y] : Layer Unit (fun _ : Empty => Unit) Unit Unit (fun _ : Empty => Unit) Y :=
  ⟨Y, Unit, fun _ => Y, fun _ => unif Y, fun _ => .ask (Sum.inr ()) fun v : Y => .ret ((), v), fun x => x.elim, fun _ v => .ret v⟩
def hands (Y : Type) : Code Unit (fun _ : Empty => Unit) Y Unit (fun _ : Y => Prop) Prop :=
  ⟨Unit, fun _ => .ret ((), ()), fun x => x.elim, fun v _ => call v⟩
/-- The environment tests whether some key gives the value. -/
def tester {Y : Type} (F : Family fun _ : Unit => Y) : Env Y fun _ => Prop := Env.fixed fun v => ∀ k, F.value k () ≠ v
/-- The term is needed, and counts alone do not bound it: with a costly test it is near 1 for each family with few keys. -/
def Needed : Prop := ∀ (Y : Type) [Fintype Y] [Nonempty Y] (F : Family fun _ : Unit => Y) [Fintype F.κ],
  1 - (Fintype.card F.κ : ℝ) / Fintype.card Y ≤ told (tester F) idle (reads Y) F (hands Y) 1
/-- A family whose key is the whole table has the term 0. -/
def TableFree : Prop := ∀ (G Z : Type) (RG : G → Type) (W : Z → Type) [Fintype Z] [∀ z, Fintype (W z)] [∀ z, Nonempty (W z)] (E : Env G RG) D,
  (⟨(z : Z) → W z, unif _, id⟩ : Family W).gap E (fun z => unif (W z)) D = 0
/-- No map from bytes gives a uniform field element exactly. -/
def NotExact : Prop := ∀ (n : ℕ) (m : (Fin n → Fin 256) → Fq), (unif (Fin n → Fin 256)).map m ≠ unif Fq
/-- A game that passes each call on, and a layer that adds the answer below to a private value. -/
def pass : Code Unit (fun _ : Bytes => Fin 256 → ZMod 256) Unit Unit (fun _ : Bytes => Fin 256 → ZMod 256) Prop :=
  ⟨Unit, fun _ => pure ((), ()), fun x s => .ask x fun r => .ret (r, s), fun _ _ => pure True⟩
def adds : Layer Unit (fun _ : Bytes => Fin 256 → ZMod 256) Unit Unit (fun _ : Bytes => Fin 256 → ZMod 256) Unit :=
  ⟨Unit, Bytes, fun _ => Fin 256 → ZMod 256, fun _ => unif _, fun i => pure (i, ()), fun x s => .ask (Sum.inl x) fun (u : Fin 256 → ZMod 256) =>
    .ask (Sum.inr x) fun (w : Fin 256 → ZMod 256) => .ret (u + w, s), fun a _ => pure a⟩
/-- All premises of the first clause of `Beside` are met, with one query in superposition that is passed on. -/
def Passed : Prop := ∀ ψ, let mark : Bytes ⊕ (adds.comp pass.layer).Z → Bool := Sum.elim (fun _ => true) fun _ => true
  Law.Pointwise (fun _ => true) mark 2 (adds.comp pass.layer).host ∧ (adds.comp pass.layer).Own (fun _ => true) mark (asker ψ).shadow 0

theorem passed : Passed := fun ψ => by
  intro mark
  have mine (p : Prog Bytes (fun _ => Fin 256 → ZMod 256) Unit) (s) : (adds.comp pass.layer).Mine (fun _ => true) mark p s 0 := by
    induction p with
    | ret a => trivial
    | draw l k ih => exact fun b _ => ih b
    | ask x k ih => exact (if_pos rfl).mpr ih
  exact ⟨fun x s _ => ⟨.ask (Sum.inl x) fun (u : Fin 256 → ZMod 256) => .ask (Sum.inr (.inl x)) fun (w : Fin 256 → ZMod 256) => .ret (u + w),
    ⟨rfl, two_pos, fun _ => ⟨rfl, one_pos, fun _ => trivial⟩⟩, rfl⟩, fun _ => mine ((asker ψ).shadow ()) ((), ())⟩
theorem met : Met := fun _ hψ =>
  ⟨⟨hψ, fun _ => ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, (Finset.card_le_univ _).trans (Fintype.card_fin 1).le, le_rfl, trivial⟩⟩,
    fun x _ _ => ⟨call (R := Two (fun _ : Empty => Unit) fun _ : Bytes => Fin 256 → ZMod 256) (Sum.inr x),
      And.intro rfl (And.intro one_pos fun _ => trivial), rfl⟩⟩
theorem mass_one : mass (S := one) (fun _ => 1) = 1 := by
  have : Fintype.card one.Basis = 1 := Fintype.card_eq_one_iff.2 ⟨(fun i => i.elim0, fun i => i.elim0, ()),
    fun y => Prod.ext (funext fun i => i.elim0) (Prod.ext (funext fun i => i.elim0) rfl)⟩
  simp [mass, this]
theorem miss {Y : Type} [Fintype Y] [Nonempty Y] (F : Family fun _ : Unit => Y) [Fintype F.κ] :
    1 - (Fintype.card F.κ : ℝ) / Fintype.card Y ≤ (((unif Y).map fun v => ∀ k, F.value k () ≠ v) True).toReal := by
  simp only [PMF.map_apply, PMF.uniformOfFintype_apply, tsum_fintype]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv]
  have hY : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  rw [← div_eq_mul_inv, le_div_iff₀ hY, sub_mul, one_mul, div_mul_cancel₀ _ hY.ne', sub_le_iff_le_add]
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Y)) (fun v => True = ∀ k, F.value k () ≠ v)
  have h2 : (Finset.univ.filter fun v : Y => ¬ (True = ∀ k, F.value k () ≠ v)).card ≤ Fintype.card F.κ := by
    refine le_trans (Finset.card_le_card (t := Finset.univ.image fun k => F.value k ()) fun v hv => ?_) Finset.card_image_le
    simpa using hv
  rw [Finset.card_univ] at h
  exact_mod_cast h ▸ Nat.add_le_add_left h2 _
theorem needed : Needed := by
  intro Y _ _ F _
  have K := ((Lifting.Prf.keyed_holds _ _ _ _ _ _ _ _ (reads Y) F).1 idle (fun _ => false) 0 0 0 0 ⟨mass_one, fun _ => trivial⟩
    (fun x => x.elim)).1 _ _ (tester F) (hands Y) 1
    (fun _ => And.intro le_rfl fun _ => And.intro (Nat.zero_le _) fun _ => trivial)
  have a : (tester F).law ((hands Y).run ((reads Y).run idle.shadow) ()) = (unif Y).map fun v => ∀ k, F.value k () ≠ v := by
    simp only [Env.law, tester, Env.fixed, PMF.pure_bind]
    show PMF.map Prod.fst ((unif Y).bind fun v => (PMF.pure _).bind _) = _
    simp only [PMF.pure_bind, PMF.map_bind]
    exact congrArg _ (funext fun v => PMF.pure_map _ _)
  have b : (tester F).law ((hands Y).run ((keyed (reads Y) F).run idle.shadow) ()) = PMF.pure False := by
    rw [show (keyed (reads Y) F).run idle.shadow = _ from funext (Lifting.Prf.run_keyed (reads Y) F idle.shadow)]
    simp only [Env.law, tester, Env.fixed, PMF.pure_bind]
    show PMF.map Prod.fst (F.key.bind fun k => (PMF.pure _).bind _) = _
    simp only [PMF.pure_bind, PMF.map_bind]
    rw [← PMF.bind_const F.key (PMF.pure False)]
    exact congrArg _ (funext fun k => (PMF.pure_map _ _).trans (congrArg _ (eq_false fun h => h k rfl)))
  have e := K.2
  unfold Env.Pr at e
  rw [a, b] at e
  have m := miss F
  rw [e] at m
  simpa using m
theorem tableFree : TableFree := by
  intro G Z RG W _ _ _ E D
  have u := same_whole (i := fun a b => propDecidable (a = b)) (RG := RG) (V := W) D
  have := Prog.Same.pr (p := .draw (unif ((z : Z) → W z)) fun g => fixSide g D) (p' := aside (fun z => unif (W z)) D) u E
  unfold Family.gap
  rw [← this]
  exact sub_self _
theorem notExact : NotExact := fun n m h => by
  have e := congrArg (fun p : PMF Fq => p 0) h
  simp only [PMF.map_apply, PMF.uniformOfFintype_apply, tsum_fintype] at e
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at e
  set c := (Finset.univ.filter fun b : Fin n → Fin 256 => 0 = m b).card
  have hB : (Fintype.card (Fin n → Fin 256) : ENNReal) ≠ 0 := by simp
  have hY : (Fintype.card Fq : ENNReal) ≠ 0 := by simp
  have e2 : (c : ENNReal) * Fintype.card Fq = Fintype.card (Fin n → Fin 256) := by
    have := congrArg (fun t => t * (Fintype.card (Fin n → Fin 256) : ENNReal) * (Fintype.card Fq : ENNReal)) e
    beta_reduce at this
    rwa [mul_assoc (c : ENNReal), ENNReal.inv_mul_cancel hB (by simp), mul_one, mul_right_comm,
      ENNReal.inv_mul_cancel hY (by simp), one_mul] at this
  have d : Fintype.card Fq ∣ Fintype.card (Fin n → Fin 256) := ⟨c, by rw [mul_comm]; exact_mod_cast e2.symm⟩
  simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card] at d
  have hp : Nat.Prime 8380417 := by norm_num
  exact absurd (Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow d)) (by norm_num)
theorem all : Met ∧ Passed ∧ Needed ∧ TableFree ∧ NotExact := ⟨met, passed, needed, tableFree, notExact⟩
end Quantum.PrfWitness

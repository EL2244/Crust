import Quantum.Proof.Bridge
import Quantum.Witness.IndependentClaims
import Quantum.Textbook.Statement
import Quantum.Proof.IndependentTop
import Quantum.Proof.BaseTop
import Common.OracleGames.Proof.ReprogramWhole
import Common.OracleGames.Proof.Relabel
import Common.OracleGames.Proof.WholeTop
/-! # Probabilities, stateless hosts, whole tables and independent functions -/
noncomputable section
namespace Quantum.Textbook
open Classical Common Function
open scoped ENNReal
variable {Q Q' α β : Type} {R : Q → Type} {R' : Q' → Type}

/-- The indicator of an event. -/
def ind (E : α → Prop) (a : α) : ℝ≥0∞ := if E a then 1 else 0
theorem ind_le (E : α → Prop) (a : α) : ind E a ≤ 1 := by unfold ind; split <;> simp
theorem measure_eq (p : PMF α) (E : α → Prop) : p.toOuterMeasure {a | E a} = avg p (ind E) := by
  rw [PMF.toOuterMeasure_apply]
  exact tsum_congr fun a => by by_cases h : E a <;> simp [ind, h]
theorem pr_eq (p : PMF α) (E : α → Prop) : pr p E = (avg p (ind E)).toReal := congrArg ENNReal.toReal (measure_eq p E)
theorem avg_le_one (p : PMF α) {φ : α → ℝ≥0∞} (h : ∀ a, φ a ≤ 1) : avg p φ ≤ 1 :=
  (ENNReal.tsum_le_tsum fun a => mul_le_of_le_one_right' (h a)).trans p.tsum_coe.le
theorem avg_ne_top (p : PMF α) (E : α → Prop) : avg p (ind E) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (avg_le_one p (ind_le E))
theorem pr_nonneg (p : PMF α) (E : α → Prop) : 0 ≤ pr p E := ENNReal.toReal_nonneg
theorem avg_map (p : PMF α) (f : α → β) (φ : β → ℝ≥0∞) : avg (p.map f) φ = avg p fun a => φ (f a) := by
  rw [PMF.map, avg_bind]; exact tsum_congr fun a => congrArg _ (avg_pure _ _)
theorem avg_true (p : PMF Bool) : avg p (ind (· = true)) = p true := by simp [avg, ind]
theorem pr_true (p : PMF Bool) : pr p (· = true) = (p true).toReal := by rw [pr_eq, avg_true]

theorem via_bind (h : (x : Q) → Prog Q' R' (R x)) (p : Prog Q R α) (f : α → Prog Q R β) :
    (p.bind f).via h = (p.via h).bind fun a => (f a).via h := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext ih)
  | ask x k ih => simp only [Prog.bind, Prog.via, Law.bind_assoc, ih]
theorem serve_via (h : (x : Q) → Prog Q' R' (R x)) (p : Prog Q R α) (K : α × Unit → Prog Q' R' β) :
    (p.serve (fun x _ => (·, ()) <$> h x) ()).bind K = (p.via h).bind fun a => K (a, ()) := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext ih)
  | ask x k ih => simp only [Prog.serve, Prog.via, Law.bind_assoc, Law.map_bind, ih]
theorem fst_serve (h : (x : Q) → Prog Q' R' (R x)) (p : Prog Q R α) :
    Prod.fst <$> p.serve (fun x _ => (·, ()) <$> h x) () = p.via h :=
  (serve_via h p _).trans (bind_ret _)
theorem fixed_via {g : (x : Q') → R' x} {h : (x : Q) → Prog Q' R' (R x)} {v : (x : Q) → R x}
    (e : ∀ x, fixed g (h x) = .pure (v x)) (p : Prog Q R α) : fixed g (p.via h) = fixed v p := by
  induction p with
  | ret a => rfl
  | draw p k ih => simp only [Prog.via, fixed, ih]
  | ask x k ih => rw [Prog.via, fixed_bind', e, PMF.pure_bind, ih, fixed]
/-- Renaming points by an injection, with a map of the values that keeps their laws, keeps the law. -/
theorem lazy_rename (ν : (x : Q) → PMF (R x)) (ν' : (x : Q') → PMF (R' x)) (e : Q → Q') (m : (x : Q) → R' (e x) → R x)
    (he : Injective e) (hm : ∀ x, (ν' (e x)).map (m x) = ν x) (p : Prog Q R α) :
    lazy ν' (p.via fun x => m x <$> call (e x)) (fun _ => none) = lazy ν p fun _ => none := by
  rw [← relabelled Q Q' α R R' ν ν' e m p he hm, ← fst_serve]; rfl

theorem lazy_whole {X Y : Type} [Fintype X] [Fintype Y] [Nonempty Y] (p : Program X Y α) (T : X → Option Y) :
    lazy (fun _ => unif Y) p T = (unif (X → Y)).bind fun H => fixed (cover (V := fun _ => Y) T H) p := by
  induction p generalizing T with
  | ret a => simp only [lazy, fixed, PMF.bind_const]
  | draw p k ih => simp only [lazy, fixed, ih]; exact PMF.bind_comm _ _ _
  | ask x k ih =>
    cases h : T x with
    | some y =>
      have e (g : X → Y) : cover (V := fun _ => Y) T g x = y := by simp [cover, h]
      simp only [lazy_ask_some k h, fixed, e, ih]
    | none =>
      rw [lazy_ask_none k h, ← Reprogram.unif_update x]
      refine congrArg _ (funext fun y => ?_)
      rw [ih]
      refine congrArg _ (funext fun g => ?_)
      have e : cover (V := fun _ => Y) T (update g x y) x = y := by simp [cover, h]
      rw [fixed, e, cover_update h]
theorem randomFunction : RandomFunction := fun _ Y _ _ _ p =>
  ⟨fun {_} => lazy_whole p _, fun _ e => lazy_rename (R := fun _ => Y) (R' := fun _ => Y) _ _ e (fun _ y => y) e.injective
    (fun _ => PMF.map_id _) p⟩

theorem classicalCase : ClassicalCase := fun _ _ _ _ p _ hp =>
  ⟨⟨{ X := Unit, V := Unit, W := Unit, K := 0 }, fun _ => 1, fun z => after (p z) .ret⟩,
    ⟨by simp [mass], fun z => caps_after.2 (Law.calls_iff.1 (hp z))⟩, funext fun z => (shadow_after _ _ _).trans (bind_ret _)⟩

theorem independent : Independent := fun _ _ Y _ _ _ _ _ _ _ _ _ _ z hA hw =>
  Wise.closed (V := fun _ => Y) (hA.2 z) hA.1 (by simpa using hw)

theorem map_pi {T F Y : Type} [Fintype T] [Fintype F] [Nonempty F] [Fintype Y] [Nonempty Y] (π : F → Y)
    (h : (unif F).map π = unif Y) : (unif (T → F)).map (fun v z => π (v z)) = unif (T → Y) := by
  ext w
  have each (z : T) : ∑ a : F, (if w z = π a then (Fintype.card F : ℝ≥0∞)⁻¹ else 0) = (Fintype.card Y : ℝ≥0∞)⁻¹ := by
    simpa only [PMF.map_apply, PMF.uniformOfFintype_apply, tsum_fintype] using congrArg (· (w z)) h
  have := Finset.prod_congr (s₁ := Finset.univ) rfl fun z _ => each z
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ] at this
  simp only [Finset.prod_ite_zero, Finset.mem_univ, forall_true_left, Finset.prod_const, Finset.card_univ] at this
  simpa only [PMF.map_apply, PMF.uniformOfFintype_apply, tsum_fintype, Fintype.card_fun, Nat.cast_pow, ENNReal.inv_pow,
    funext_iff] using this
theorem polynomials : Polynomials := by
  refine ⟨fun F X Y _ _ _ _ e π D hπ T hT => ?_, fun X Y _ _ _ n b _ hn hX hY hb => ?_⟩
  · have := congrArg (PMF.map fun v z => π (v z)) (Wise.polys F X e D e.injective T hT)
    rw [PMF.map_comp] at this
    refine this.trans ?_
    convert map_pi (T := T) π hπ
  · obtain ⟨e⟩ : Nonempty (X ↪ GaloisField 2 n) := Function.Embedding.nonempty_of_card_le (by
      rw [← Nat.card_eq_fintype_card (α := GaloisField 2 n), GaloisField.card 2 n hn.ne']; exact hX)
    let B := (Module.finBasisOfFinrankEq (ZMod 2) (GaloisField 2 n) (GaloisField.finrank 2 hn.ne')).equivFun
    let L := ((LinearMap.funLeft (ZMod 2) (ZMod 2) (Fin.castLE hb)).comp B.toLinearMap).toAddMonoidHom
    let c : (Fin b → ZMod 2) ≃ Y := Fintype.equivOfCardEq (by simp [hY])
    refine ⟨e, c ∘ L, ?_⟩
    rw [← PMF.map_comp, Wise.map_unif L
      ((LinearMap.funLeft_surjective_of_injective (ZMod 2) (ZMod 2) _ (Fin.castLE_injective hb)).comp B.surjective)]
    exact (Reprogram.unif_equiv c PMF.pure).trans (PMF.bind_pure _)
end Quantum.Textbook

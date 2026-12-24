import Honest.Chance
import Model.PE.LawMain
import Model.PE.Shift
/-! Uniform laws by symmetry. -/
namespace Threshold.Moulin.Hon
open E2E hiding Head
open E2E.RO E2E.Hon Fields MM Spec Classical Skel
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
open E2E.PE

theorem avg_shift {α β : Type} [FinT α] [FinT β] [Nonempty β] (τ τ' : β → α → α)
    (h1 : ∀ δ a, τ' δ (τ δ a) = a) (h2 : ∀ δ a, τ δ (τ' δ a) = a) (F : α → Rat) :
    (unifT α).E F = (unifT α).E fun a => (unifT β).E fun δ => F (τ δ a) := by
  rw [Dist.E_comm, Dist.E_congr (g := fun _ => (unifT α).E F) _ fun δ => unifT_bij (τ δ) (τ' δ) (h1 δ) (h2 δ) F,
    Dist.E_const, unifT_mass, Rat.one_mul]
/-- The same on an event that the bijections keep. -/
theorem le_of_shift {α β : Type} [FinT α] [FinT β] [Nonempty α] [Nonempty β] (ψ : α → Prop) [DecidablePred ψ] (f : α → β)
    (τ τ' : β → α → α) (act act' : β → β → β) (h1 : ∀ δ a, τ' δ (τ δ a) = a) (h2 : ∀ δ a, τ δ (τ' δ a) = a)
    (hψ : ∀ δ a, ψ (τ δ a) → ψ a) (hf : ∀ δ a, ψ a → f (τ δ a) = act (f a) δ)
    (h3 : ∀ b δ, act' b (act b δ) = δ) (h4 : ∀ b δ, act b (act' b δ) = δ) (G : β → Rat) (hG : ∀ b, 0 ≤ G b) :
    (unifT α).E (fun a => if ψ a then G (f a) else 0) ≤ (unifT β).E G := by
  rw [avg_shift τ τ' h1 h2]
  have e : (unifT β).E G = (unifT α).E fun _ => (unifT β).E G := by rw [Dist.E_const, unifT_mass, Rat.one_mul]
  rw [e]
  refine Dist.E_mono _ fun a => ?_
  rw [← unifT_bij (act (f a)) (act' (f a)) (h3 _) (h4 _) G]
  refine Dist.E_mono _ fun δ => ?_
  by_cases c : ψ (τ δ a)
  · rw [if_pos c, hf δ a (hψ δ a c)]; try exact Rat.le_refl
  · rw [if_neg c]; exact hG _
theorem bitOf_neg {a : FP} (h : a ≠ 0) : bitOf (-a) = !bitOf a := by
  have y : a * a ≠ 0 := by grind
  have s := LK.sign_pm rfl y
  have two : (2 : FP) ≠ 0 := by decide +kernel
  unfold bitOf
  rw [show -a * -a = a * a by grind]
  generalize LK.lowRoot (a * a) = r at s
  have d : a / r = a * r⁻¹ := Lean.Grind.Field.div_eq_mul_inv a r
  rw [d] at s
  generalize hz : a * r⁻¹ = z at s
  rw [show -a * r⁻¹ = -z by grind]
  rcases s with rfl | rfl
  · have : ¬ (-1 : FP) = 1 := fun e => two (by grind)
    simp [this]
  · have : ¬ (-1 : FP) = 1 := fun e => two (by grind)
    have e : (- -1 : FP) = 1 := by grind
    simp [this, e]

/-- A map that carries a family of bijections to all translations has a uniform value. -/
theorem unif_of_shift {α β : Type} [FinT α] [FinT β] [Nonempty α] [Nonempty β] (f : α → β) (τ τ' : β → α → α) (act act' : β → β → β)
    (h1 : ∀ δ a, τ' δ (τ δ a) = a) (h2 : ∀ δ a, τ δ (τ' δ a) = a) (hf : ∀ δ a, f (τ δ a) = act (f a) δ)
    (h3 : ∀ b δ, act' b (act b δ) = δ) (h4 : ∀ b δ, act b (act' b δ) = δ) (G : β → Rat) :
    (unifT α).E (fun a => G (f a)) = (unifT β).E G := by
  rw [avg_shift τ τ' h1 h2, Dist.E_congr (g := fun _ => (unifT β).E G) _ fun a => by
    rw [← unifT_bij (act (f a)) (act' (f a)) (h3 _) (h4 _) G]; exact Dist.E_congr _ fun δ => by rw [hf],
    Dist.E_const, unifT_mass, Rat.one_mul]
/-- Values that are not 0 have fair and independent signs. -/
theorem signs_le (n : Nat) (G : (Fin n → Bool) → Rat) (hG : ∀ b, 0 ≤ G b) :
    (unifT (Fin n → FP)).E (fun a => if ∀ i, a i ≠ 0 then G (fun i => bitOf (a i)) else 0) ≤ (unifT (Fin n → Bool)).E G := by
  haveI : Nonempty (Fin n → FP) := ⟨fun _ => 0⟩
  haveI : Nonempty (Fin n → Bool) := ⟨fun _ => false⟩
  have inv : ∀ (s : Fin n → Bool) (a : Fin n → FP),
      (fun i => if s i then (if s i then a i else - a i) else - (if s i then a i else - a i)) = a := fun s a => funext fun i => by
    cases s i <;> simp <;> grind
  refine le_of_shift (fun a : Fin n → FP => ∀ i, a i ≠ 0) (fun a i => bitOf (a i)) (fun s a i => if s i then a i else - a i)
    (fun s a i => if s i then a i else - a i) (fun b s i => if s i then b i else !b i) (fun b c i => decide (c i = b i))
    inv inv (fun s a x i e => x i ?_) (fun s a x => funext fun i => ?_) (fun b s => funext fun i => ?_)
    (fun b c => funext fun i => ?_) G hG
  · simp only [e]; split <;> grind
  · cases s i
    · simp only [Bool.false_eq_true, if_false]; exact bitOf_neg (x i)
    · simp
  · exact (by decide : ∀ x y : Bool, decide ((if x = true then y else !y) = y) = x) (s i) (b i)
  · first | (cases c i <;> cases b i <;> rfl) | (dsimp only; cases c i <;> cases b i <;> rfl)
/-- The first n values of the deal plain of a key generation are uniform. -/
theorem dealtK_unif {R : Par} (h : AllHonest R) (k : R.kind = .keygen) (n : Nat) (hn : n ≤ 2 ^ 22) (G : (Fin n → FP) → Rat) :
    (unifT (Ix → FP)).E (fun w => G fun i => dealtK R w i) = (unifT (Fin n → FP)).E G := by
  haveI : Nonempty (Fin n → FP) := ⟨fun _ => 0⟩
  haveI : Nonempty (Ix → FP) := ⟨fun _ => 0⟩
  let D := fun (δ : Fin n → FP) => dealD R fun (v : Val) (_ : FP) => match v with | .inl m => ofFin δ 0 m | .inr _ => 0
  have hC : R.C = fun _ => false := funext h.2
  have wd : 0 < R.wd := by have := D_len h.1; unfold Par.wd; omega
  refine unif_of_shift (fun w (i : Fin n) => dealtK R w i) (fun δ => trF (D δ)) (fun δ => trF fun l a b m => - D δ l a b m)
    (fun b δ i => b i + δ i) (fun b c i => c i - b i) (fun δ w => funext fun x => by simp only [trF]; grind)
    (fun δ w => funext fun x => by simp only [trF]; grind) (fun δ w => funext fun i => ?_)
    (fun b δ => funext fun i => by grind) (fun b δ => funext fun i => by grind) G
  have adm : Adm R fun (v : Val) (_ : FP) => match v with | .inl m => ofFin δ 0 m | .inr _ => 0 := fun kept m =>
    ⟨IsPoly.const _ _, fun c _ x => by rw [h.2] at x; cases x⟩
  have q : Quiet (fun _ => false) (D δ) := hC ▸ dealD_quiet h.1 adm
  have hι : i.val / R.wd < 2 ^ 22 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.lt_of_lt_of_le i.isLt hn)
  have hp : 256 < P := by decide
  have ex := dU_extract (δ := fun (v : Val) (_ : FP) => match v with | .inl m => ofFin δ 0 m | .inr _ => 0) h.1 hp false
    (i.val / R.wd) (Nat.mod_lt i.val wd) 0 (D_nodup h.1) fun j hj => (HW_mem hj).1
  rw [Nat.div_add_mod] at ex
  have e2 : ofFin δ 0 i.val = δ i := dif_pos i.isLt
  show dealtK R (trF (D δ) w) i = dealtK R w i + δ i
  unfold dealtK
  rw [← e2]
  refine Eq.trans (MM.lsum_congr fun j hj => ?_) ((MM.lsum_add _ _ _).trans (congrArg _ ex))
  have sh : Sh IsDeal j (D δ) (lane w j) (lane (trF (D δ) w) j) := fun l _ => mix_trF q _ _ j w _ l trivial
  rw [dpoly_sh h.1 hp adm sh false hι hj 0]; grind
end Threshold.Moulin.Hon

import Ogive.Proof.Plan.PairsMoves
import Common.Tools.Mean
/-! # Replies whose entries in a region are uniform -/
noncomputable section
namespace Ogive.Pairs.Sym.Flat
open Classical Function Common
open scoped ENNReal

/-- An additive map onto a finite group keeps the uniform law. -/
theorem mean_hom {G H : Type} [AddGroup G] [AddGroup H] [Fintype G] [Fintype H] (f : G →+ H) (onto : Surjective f) (φ : H → ℝ≥0∞) :
    (mean (unif G) fun g => φ (f g)) = mean (unif H) φ := by
  have e (h : H) : (mean (unif G) fun g => φ (f g)) = mean (unif G) fun g => φ (h + f g) := by
    obtain ⟨g₀, rfl⟩ := onto h
    simpa only [Equiv.coe_addLeft, map_add] using (mean_unif_equiv (Equiv.addLeft g₀) fun g => φ (f g)).symm
  calc _ = mean (unif H) fun h => mean (unif G) fun g => φ (h + f g) := by simp only [← e, mean_const]
    _ = mean (unif G) fun g => mean (unif H) fun h => φ (h + f g) := mean_comm ..
    _ = _ := by
      have (g : G) : (mean (unif H) fun h => φ (h + f g)) = mean (unif H) φ := mean_unif_equiv (Equiv.addRight (f g)) φ
      simp only [this, mean_const]
/-- The entries of u in the region, and those of o elsewhere. -/
def mix (P : Fin 64 → Prop) (Q : Fin 8 → Prop) (u o : Bodies) : Bodies :=
  (fun e => if P e then u.1 e else o.1 e, fun e => if P e then u.2.1 e else o.2.1 e, fun e => if Q e then u.2.2 e else o.2.2 e)
variable {P M : Fin 64 → Prop} {Q N : Fin 8 → Prop} (φ : Bodies → ℝ≥0∞)
theorem bodies_ext {a b : Bodies} (h₁ : ∀ e, a.1 e = b.1 e) (h₂ : ∀ e, a.2.1 e = b.2.1 e) (h₃ : ∀ e, a.2.2 e = b.2.2 e) : a = b :=
  Prod.ext (funext h₁) (Prod.ext (funext h₂) (funext h₃))
theorem mix_congr {P' : Fin 64 → Prop} {Q' : Fin 8 → Prop} (h : ∀ e, P e ↔ P' e) (h' : ∀ e, Q e ↔ Q' e) : mix P Q = mix P' Q' := by
  rw [funext fun e => propext (h e), funext fun e => propext (h' e)]
theorem mix_mix (v u o : Bodies) : mix P Q v (mix M N u o) = mix (fun e => P e ∨ M e) (fun e => Q e ∨ N e) (mix P Q v u) o := by
  refine bodies_ext (fun e => ?_) (fun e => ?_) fun e => ?_ <;> simp only [mix] <;> split_ifs <;> first | rfl | tauto
theorem mean_mix : (mean (unif Bodies) fun u => mean (unif Bodies) fun v => φ (mix P Q v u)) = mean (unif Bodies) φ := by
  let f : Bodies × Bodies →+ Bodies := AddMonoidHom.mk' (fun x => mix P Q x.2 x.1) fun x y => by
    refine bodies_ext (fun e => ?_) (fun e => ?_) fun e => ?_ <;> simp only [mix, Prod.fst_add, Prod.snd_add, Pi.add_apply] <;> split_ifs <;> rfl
  have onto : Surjective f := fun b => ⟨(b, b), bodies_ext (fun e => ite_self _) (fun e => ite_self _) fun e => ite_self _⟩
  exact (mean_unif_prod fun x => φ (f x)).symm.trans (mean_hom f onto φ)
/-- Two uniform draws on two regions are one draw on their union. -/
theorem mean_merge (o : Bodies) : (mean (unif Bodies) fun u => mean (unif Bodies) fun v => φ (mix P Q v (mix M N u o))) =
    mean (unif Bodies) fun v => φ (mix (fun e => P e ∨ M e) (fun e => Q e ∨ N e) v o) := by
  simp only [mix_mix]; exact mean_mix fun v => φ (mix _ _ v o)
/-- A body under its pad and a slot under its cover are uniform. -/
theorem mean_put (Φ : (Bodies → Bodies) → ℝ≥0∞) (m used : ℕ) (sent full flag : Bool) (key : Key) (c : Slot) :
    (mean (unif (ZMod 2 × Key)) fun pad => mean (unif Slot) fun cover => Φ fun b => put b m used sent full flag pad key (c + cover)) =
    mean (unif Bodies) fun u => Φ (mix (fun e => sent ∧ e.val = m) (fun e => full ∧ e.val = used) u) := by
  let e₀ : Fin 64 := ⟨m % 64, Nat.mod_lt _ (by norm_num)⟩
  let f₀ : Fin 8 := ⟨used % 8, Nat.mod_lt _ (by norm_num)⟩
  let π : Bodies →+ (ZMod 2 × Key) × Slot := AddMonoidHom.mk' (fun u => ((u.1 e₀, u.2.1 e₀), u.2.2 f₀)) fun _ _ => rfl
  have onto : Surjective π := fun x => ⟨(fun _ => x.1.1, fun _ => x.1.2, fun _ => x.2), rfl⟩
  let G (x : (ZMod 2 × Key) × Slot) (b : Bodies) : Bodies := (fun e => if sent ∧ e.val = m then x.1.1 else b.1 e,
    fun e => if sent ∧ e.val = m then x.1.2 else b.2.1 e, fun e => if full ∧ e.val = used then x.2 else b.2.2 e)
  have r (u : Bodies) : mix (fun e => sent ∧ e.val = m) (fun e => full ∧ e.val = used) u = G (π u) := funext fun b => by
    refine bodies_ext (fun e => ?_) (fun e => ?_) fun e => ?_ <;> simp only [mix, G] <;> split_ifs with h
    · rw [show e = e₀ from Fin.ext (by have := e.2; simp only [e₀]; omega)]; rfl
    · rfl
    · rw [show e = e₀ from Fin.ext (by have := e.2; simp only [e₀]; omega)]; rfl
    · rfl
    · rw [show e = f₀ from Fin.ext (by have := e.2; simp only [f₀]; omega)]; rfl
    · rfl
  simp only [r]
  rw [mean_hom π onto fun x => Φ (G x), ← mean_unif_equiv (Equiv.addLeft (((if flag then 1 else 0), key), c)), mean_unif_prod (α := ZMod 2 × Key) (β := Slot)]
  simp only [Equiv.coe_addLeft, G, Prod.fst_add, Prod.snd_add, put]
theorem mean_late [DecidablePred P] (b : Bodies) : (mean (unif (Word × (Fin 64 → Key))) fun u =>
      φ (fun e => if P e then u.1 e else b.1 e, fun e => if P e then u.2 e else b.2.1 e, b.2.2)) =
    mean (unif Bodies) fun v => φ (mix P (fun _ => False) v b) := by
  let π : Bodies →+ Word × (Fin 64 → Key) := AddMonoidHom.mk' (fun u => (u.1, u.2.1)) fun _ _ => rfl
  have onto : Surjective π := fun x => ⟨(x.1, x.2, 0), rfl⟩
  rw [← mean_hom π onto]
  exact congrArg _ (funext fun v => congrArg φ (bodies_ext (fun _ => by simp only [mix]; split_ifs <;> rfl)
    (fun _ => by simp only [mix]; split_ifs <;> rfl) fun _ => (if_neg id).symm))
theorem put_mix {b u : Bodies} {m used : ℕ} {sent full flag : Bool} {pad key slot} (h : ∀ e, P e → e.val ≠ m) (h' : ∀ e, Q e → full → e.val ≠ used) :
    put (mix P Q u b) m used sent full flag pad key slot = mix P Q u (put b m used sent full flag pad key slot) := by
  refine bodies_ext (fun e => ?_) (fun e => ?_) fun e => ?_ <;> simp only [mix, put]
  · by_cases c : P e
    · rw [if_neg fun x => h e c x.2, if_pos c, if_pos c]
    · rw [if_neg c, if_neg c]
  · by_cases c : P e
    · rw [if_neg fun x => h e c x.2, if_pos c, if_pos c]
    · rw [if_neg c, if_neg c]
  · by_cases c : Q e
    · rw [if_neg fun x => h' e c x.1 x.2, if_pos c, if_pos c]
    · rw [if_neg c, if_neg c]
theorem put_empty {b : Bodies} {m used : ℕ} {sent flag : Bool} {pad key slot slot'} :
    put b m used sent false flag pad key slot = put b m used sent false flag pad key slot' := by simp only [put, Bool.false_eq_true, false_and, if_false]
theorem fill_eq (n w : ℕ) (y : Bodies) : ((below n y.1, below n y.2.1, below w y.2.2) : Bodies) = mix (·.val < n) (·.val < w) y 0 :=
  bodies_ext (fun e => by simp only [below, mix]; split_ifs <;> rfl) (fun e => by simp only [below, mix]; split_ifs <;> rfl)
    fun e => by simp only [below, mix]; split_ifs <;> rfl
end Ogive.Pairs.Sym.Flat

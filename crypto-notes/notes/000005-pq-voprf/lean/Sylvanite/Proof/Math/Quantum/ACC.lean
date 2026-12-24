import Sylvanite.Proof.Math.Quantum.CC
/-! Closeness in amplitude in every bounded quantum context. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Quantum
open Sylvanite.Comp hiding pure
open Privacy Suite Seeds
variable {Q : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  {α β γ : Type} {ε δ : ℝ≥0∞} {M : Reg Q} (rel : Q → Prop)

/-- `QLe` in amplitude. -/
def ALe (δ : ℝ≥0∞) (TL TK : ℕ) (c c' : Game R M α) : Prop :=
  ∀ (γ : Type) (K : α → Game R M γ), (∀ a, (K a).Cost (wq rel) TK) → ∀ g : γ → ℝ≥0∞,
    (∀ a, g a ≤ 1) → ∀ L ψ, Supp rel TL L ψ →
      rt (cval (c >>= K) g L ψ) ≤ rt (cval (c' >>= K) g L ψ) + δ * rt (nsq ψ)

def ACC (δ : ℝ≥0∞) (TL TK : ℕ) (c c' : Game R M α) : Prop :=
  ALe rel δ TL TK c c' ∧ ALe rel δ TL TK c' c

variable {rel} {TL TK : ℕ}

theorem ACC.qcc {c c' : Game R M α} (e : ACC rel δ TL TK c c') : QCC rel (2 * δ) TL TK c c' :=
  ⟨fun γ K hK g hg L ψ h => le_add_of_rt' (e.1 γ K hK g hg L ψ h) (cval_le _ hg _ _),
    fun γ K hK g hg L ψ h => le_add_of_rt' (e.2 γ K hK g hg L ψ h) (cval_le _ hg _ _)⟩

theorem ALe.trans {a b c : Game R M α} (e : ALe rel ε TL TK a b) (e' : ALe rel δ TL TK b c) :
    ALe rel (ε + δ) TL TK a c := fun γ K hK g hg L ψ h => by
  grw [e γ K hK g hg L ψ h, e' γ K hK g hg L ψ h, add_mul, add_assoc, add_comm (δ * _)]

theorem ALe.mono {a b : Game R M α} (e : ALe rel ε TL TK a b) (le : ε ≤ δ) : ALe rel δ TL TK a b :=
  fun γ K hK g hg L ψ h => by grw [e γ K hK g hg L ψ h, le]

theorem ALe.left {c c' : Game R M α} {f : α → Game R M β} {m : ℕ} (e : ALe rel ε TL (m + TK) c c')
    (hf : ∀ a, (f a).Cost (wq rel) m) : ALe rel ε TL TK (c >>= f) (c' >>= f) :=
  fun γ K hK g hg L ψ h => by
    rw [bind_assoc', bind_assoc']; exact e γ _ (fun a => (hf a).bind hK) g hg L ψ h

theorem ALe.right {c : Game R M α} {f f' : α → Game R M β} {m : ℕ} (hc : c.Cost (wq rel) m)
    (e : ∀ a, ALe rel ε (TL + m) TK (f a) (f' a)) : ALe rel ε TL TK (c >>= f) (c >>= f') :=
  fun γ K hK g hg L ψ h => by
    rw [bind_assoc', bind_assoc', cval_bind, cval_bind]
    refine (rt_wp_le (g := fun o φ => cval (f' o.1 >>= K) g o.2 φ) (e := fun _ φ => ε ^ 2 * nsq φ)
      (always_imp (fun o φ ho => ?_) (supp_run rel hc h))).trans ?_
    · rw [rt_mul, rt_of_sq]; exact e o.1 γ K hK g hg o.2 φ ho
    · gcongr
      rw [wp_const_mul, rt_mul, rt_of_sq]
      gcongr
      exact rt_mono (wp_nsq_le (Sub.sim co_sub c L) ψ)

theorem WE.acc {c c' : Game R M α} (e : WE c c') : ACC rel ε TL TK c c' :=
  ⟨fun γ K _ g _ L ψ _ => by rw [cval_bind, cval_bind, e]; exact le_self_add,
    fun γ K _ g _ L ψ _ => by rw [cval_bind, cval_bind, e]; exact le_self_add⟩

theorem ACC.trans {a b c : Game R M α} (e : ACC rel ε TL TK a b) (e' : ACC rel δ TL TK b c) :
    ACC rel (ε + δ) TL TK a c := ⟨e.1.trans e'.1, add_comm δ ε ▸ e'.2.trans e.2⟩
theorem ACC.mono {a b : Game R M α} (e : ACC rel ε TL TK a b) (le : ε ≤ δ) : ACC rel δ TL TK a b :=
  ⟨e.1.mono le, e.2.mono le⟩
theorem ACC.left {c c' : Game R M α} {f : α → Game R M β} {m : ℕ} (e : ACC rel ε TL (m + TK) c c')
    (hf : ∀ a, (f a).Cost (wq rel) m) : ACC rel ε TL TK (c >>= f) (c' >>= f) :=
  ⟨e.1.left hf, e.2.left hf⟩
theorem ACC.right {c : Game R M α} {f f' : α → Game R M β} {m : ℕ} (hc : c.Cost (wq rel) m)
    (e : ∀ a, ACC rel ε (TL + m) TK (f a) (f' a)) : ACC rel ε TL TK (c >>= f) (c >>= f') :=
  ⟨.right hc fun a => (e a).1, .right hc fun a => (e a).2⟩

theorem ACC.forFin {c : Game R M α} {p : PMF α} (hc : c.Cost (wq rel) 1) (n : ℕ)
    (e : ∀ m ≤ n, ACC rel ε TL (m + TK) c (coin p)) :
    ACC rel (n * ε) TL TK (forFin fun _ : Fin n => c) (coin (piPMF fun _ => p)) := by
  induction n with
  | zero =>
    rw [show (piPMF fun _ : Fin 0 => p) = PMF.pure Fin.elim0 from by
      rw [← piPMF_pure]; congr; exact Subsingleton.elim _ _]
    have := (WE.coin_pure (M := M) (R := R) (Fin.elim0 : Fin 0 → α) Comp.pure).symm
    exact this.acc
  | succ n ih =>
    rw [forFin_succ]
    have h1 := (e n n.le_succ).left (f := fun a => Suite.forFin (fun _ : Fin n => c) >>=
      fun r => Comp.pure (Fin.cons a r : Fin (n + 1) → α)) fun a =>
        (cost_forFin fun _ => hc).bind' (m := 0) (fun _ => Cost.pure _ _) (by omega)
    have h2 := ACC.right (c := coin p) (TL := TL) (Cost.coin _ 0) fun a =>
      ACC.left (m := 0) (f := fun r => Comp.pure (Fin.cons a r : Fin (n + 1) → α))
        (by simpa using ih fun m hm => e m (by omega)) fun _ => Cost.pure _ _
    refine ((h1.trans h2).trans (δ := 0) (WE.acc (WE.pi_succ p Comp.pure).symm)).mono
      (le_of_eq (by push_cast; ring))

end Sylvanite.Quantum

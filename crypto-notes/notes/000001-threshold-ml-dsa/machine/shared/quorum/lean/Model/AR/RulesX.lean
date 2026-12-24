import Model.AR.Rules
import Model.AR.FaceX
/-! Rules for laws on the left, and for one program of the labels on both sides. -/
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
variable {K : Kem1} {c : Cx} {α β γ δ : Type} {x : SB K} {z : RW K} {D D' : α → SB K → Prop} {Q Q' : α → SB K → β → RW K → Prop}

theorem tri_iff {T : BP K α} {T' : M K β} : Tri c D T T' x z Q ↔ TriD c D (T.run (c.st K) x) T' z Q := Iff.rfl
namespace TriD
variable {d d' : Dist (α × SB K)} {T' T'' : M K β}
theorem mono (h : TriD c D d T' z Q) (H : ∀ a y b v, Q a y b v → Q' a y b v) (HD : ∀ a y, D a y → D' a y) : TriD c D' d T' z Q' :=
  fun f g H1 H2 H3 H4 => h f g (fun r r' q => H1 r r' (H _ _ _ _ q)) (fun r e => H2 r (HD _ _ e)) H3 H4
theorem congr (h : TriD c D d T' z Q) (e : ∀ f, d'.E f = d.E f) (e' : ∀ g, (runR c T'' z).E g = (runR c T' z).E g) : TriD c D d' T'' z Q :=
  fun f g H1 H2 H3 H4 => by rw [e, e']; exact h f g H1 H2 H3 H4
theorem same (h : TriD c D d T' z Q) (e : T'' z.x = T' z.x) : TriD c D d T'' z Q :=
  h.congr (fun _ => rfl) fun g => by rw [Fr.E_runR, Fr.E_runR, e]
theorem bind {k : α × SB K → Dist (γ × SB K)} {k' : β → M K δ} {F : γ → SB K → Prop} {S : γ → SB K → δ → RW K → Prop}
    (h : TriD c (fun a y => ∀ r, (k (a, y)).Supp r → F r.1 r.2) d T' z Q) (H : ∀ a y b v, Q a y b v → TriD c F (k (a, y)) (k' b) v S) :
    TriD c F (d.bind k) (T'.bind k') z S := fun f g H1 H2 H3 H4 => by
  rw [E_bind, Fr.runR_bind]
  exact h _ _ (fun r r' q => H _ _ _ _ q f g H1 H2 H3 H4) (fun r e => E_le_const _ Rat.le_refl fun u hu => H2 u (e u hu))
    (fun _ => E_nonneg _ H3) fun b z => Fr.stable_run (k' b) g H4 z
theorem bind' {k : α × SB K → Dist (γ × SB K)} {k' : β → M K δ} {F : γ → SB K → Prop} {S : γ → SB K → δ → RW K → Prop}
    (h : TriD c No d T' z Q) (H : ∀ a y b v, Q a y b v → TriD c F (k (a, y)) (k' b) v S) : TriD c F (d.bind k) (T'.bind k') z S :=
  bind (h.mono (fun _ _ _ _ q => q) fun _ _ e => e.elim) H
theorem bindR {e : Dist (γ × SB K)} {k' : β → M K δ} {F : γ → SB K → Prop} {R : β → RW K → Prop} {S : γ → SB K → δ → RW K → Prop}
    (h : Tri c No (.ret ()) T' x z fun _ _ b v => R b v) (H : ∀ b v, R b v → TriD c F e (k' b) v S) : TriD c F e (T'.bind k') z S :=
  (bind' (k := fun _ => e) (tri_iff.1 h) fun _ _ b v q => H b v q).congr (fun f => by simp only [Prog.run, E_bind, E_pure]) fun _ => rfl
theorem post (h : TriD c D d T' z Q) {P : α → SB K → Prop} (hP : ∀ r, d.Supp r → P r.1 r.2) :
    TriD c D d T' z fun a y b v => Q a y b v ∧ P a y := fun f g H1 H2 H3 H4 => by
  have := h (fun r => if P r.1 r.2 then f r else 0) g (fun r r' q => by
    by_cases p : P r.1 r.2
    · simp only [p, if_true]; exact H1 r r' ⟨q, p⟩
    · simp only [p, if_false]; exact H3 r') (fun r d => by
    by_cases p : P r.1 r.2
    · simp only [p, if_true]; exact H2 r d
    · simp only [p, if_false]; exact Rat.le_refl) H3 H4
  rwa [E_congr_supp (g := f) fun r hr => by simp only [hP r hr, if_true]] at this
/-- Results and stores are mapped on both sides. -/
theorem map {φ : α × SB K → γ × SB K} {ψ : β × SB K → δ × SB K} {F : γ → SB K → Prop} {S : γ → SB K → δ → RW K → Prop}
    (h : TriD c (fun a y => F (φ (a, y)).1 (φ (a, y)).2) d T' z Q)
    (H : ∀ a y b v, Q a y b v → S (φ (a, y)).1 (φ (a, y)).2 (ψ (b, v.x)).1 { v with x := (ψ (b, v.x)).2 }) :
    TriD c F (d.map φ) (fun u => (T' u).map ψ) z S := fun f g H1 H2 H3 H4 => by
  have e : (runR c (fun u => (T' u).map ψ) z).E g = (runR c T' z).E fun r => g ((ψ (r.1, r.2.x)).1, { r.2 with x := (ψ (r.1, r.2.x)).2 }) := by
    refine (Fr.runR_bind T' (fun b u => .ret (ψ (b, u))) z g).trans (E_congr _ fun r => ?_)
    simp only [runR, Prog.via, Prog.run, E_map, E_pure]
  rw [E_map, e]
  exact h _ _ (fun r r' q => H1 _ (_, _) (H _ _ _ _ q)) (fun r q => H2 _ q) (fun _ => H3 _) fun b v => H4 (ψ (b, v.x)).1 { v with x := (ψ (b, v.x)).2 }
end TriD

end E2E.AR

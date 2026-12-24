import LargeTables.Proof.Wire.Ends.Kept
import Common.Tools.Calls

/-! # Weakest preconditions beside the record, fairness and counts -/
noncomputable section
namespace LargeTables.Wire.Ends
open Common Common.KeyOnly Finset Function Classical
open MoulinTables (Shares)
variable {p : Profile} {R : Rings p} {C : Finset p.Party}

namespace Wp
variable {P P' : Rec R → Post R → Prop} {ok ok' : Rec R → (x : Post R) → x.Reply → Prop} {α β : Type} {B : Rec R}
theorem pure_iff {a : α} {Φ : α → Rec R → Prop} : Wp C P ok (pure a) B Φ ↔ Φ a B := Iff.rfl
theorem mono' {D : Env R α} {Φ Ψ : α → Rec R → Prop} (h : Wp C P ok D B Φ) (hP : ∀ B x, P B x → P' B x) (hk : ∀ B x r, ok' B x r → ok B x r)
    (e : ∀ a B, Φ a B → Ψ a B) : Wp C P' ok' D B Ψ := by
  induction D generalizing B with
  | ret a => exact e _ _ h
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨hP _ _ h.1, fun r hr => ih r (h.2 r (hk _ _ _ hr))⟩
theorem mono {D : Env R α} {Φ Ψ : α → Rec R → Prop} (h : Wp C P ok D B Φ) (e : ∀ a B, Φ a B → Ψ a B) : Wp C P ok D B Ψ :=
  h.mono' (fun _ _ a => a) (fun _ _ _ a => a) e
theorem bind_iff {D : Env R α} {f : α → Env R β} {Φ : β → Rec R → Prop} :
    Wp C P ok (D >>= f) B Φ ↔ Wp C P ok D B fun a B' => Wp C P ok (f a) B' Φ := by
  induction D generalizing B with
  | ret a => exact Iff.rfl
  | draw l k ih => exact forall₂_congr fun b _ => ih b
  | ask x k ih => exact and_congr_right fun _ => forall₂_congr fun r _ => ih r
theorem map_iff {D : Env R α} {f : α → β} {Φ : β → Rec R → Prop} : Wp C P ok (f <$> D) B Φ ↔ Wp C P ok D B fun a B' => Φ (f a) B' := bind_iff
theorem sample_iff {l : PMF α} {Φ : α → Rec R → Prop} : Wp C P ok (sample l) B Φ ↔ ∀ b ∈ l.support, Φ b B := Iff.rfl
theorem post_iff {x : Post R} {Φ : x.Reply → Rec R → Prop} : Wp C P ok (post x) B Φ ↔ P B x ∧ ∀ r, ok B x r → Φ r (B.after C x r) := Iff.rfl
theorem ite_iff {c : Prop} [Decidable c] {D D' : Env R α} {Φ : α → Rec R → Prop} :
    Wp C P ok (if c then D else D') B Φ ↔ (c → Wp C P ok D B Φ) ∧ (¬ c → Wp C P ok D' B Φ) := by split_ifs with e <;> simp [e]
theorem elim_iff {γ : Type} {o : Option γ} {D : Env R α} {f : γ → Env R α} {Φ : α → Rec R → Prop} :
    Wp C P ok (o.elim D f) B Φ ↔ (o = none → Wp C P ok D B Φ) ∧ ∀ c, o = some c → Wp C P ok (f c) B Φ := by cases o <;> simp
/-- Two facts on one program. -/
theorem and {D : Env R α} {Φ Ψ : α → Rec R → Prop} (h : Wp C P ok D B Φ) (h' : Wp C P' ok' D B Ψ) :
    Wp C (fun B x => P B x ∧ P' B x) (fun B x r => ok B x r ∧ ok' B x r) D B fun a B => Φ a B ∧ Ψ a B := by
  induction D generalizing B with
  | ret a => exact ⟨h, h'⟩
  | draw l k ih => exact fun b hb => ih b (h b hb) (h' b hb)
  | ask x k ih => exact ⟨⟨h.1, h'.1⟩, fun r hr => ih r (h.2 r hr.1) (h'.2 r hr.2)⟩
theorem serve {X σ : Type} {Y : X → Type} {h : (x : X) → σ → Env R (Y x × σ)} {I : σ → Rec R → Prop}
    (step : ∀ x s B, I s B → Wp C P ok (h x s) B fun r B' => I r.2 B') (A : Prog X Y α) {s : σ} (i : I s B) :
    Wp C P ok (A.serve h s) B fun r B' => I r.2 B' := by
  induction A generalizing s B with
  | ret a => exact i
  | draw l k ih => exact fun b _ => ih b i
  | ask x k ih => exact (bind_iff (D := h x s)).2 ((step x s B i).mono fun r B' e => ih r.1 e)
end Wp

theorem fair_of {α : Type} {D : Env R α} {B : Rec R} {Φ : α → Rec R → Prop} (h : Strictly C D B Φ) : Fair C D B := by
  induction D generalizing B with
  | ret a => trivial
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1.1, h.1.2, fun r hr => ih r (h.2 r hr)⟩

theorem partFair (a : PartAlways) (b : PartStrictly) : PartFair := fun p R C C' Q W ν start A g F => by
  refine fair_of (Φ := fun _ _ => True) (Wp.bind_iff.2 fun y _ => Wp.bind_iff.2 ?_)
  exact (Wp.serve (I := fun s B => Inv g C C' y.1 s B ∧ Tight C y.1 s B) (fun x s B i => (b p R C C' Q ν g y.1 F).2 x s B i.1 i.2) (A y.2)
    ⟨(a p R C C' Q ν g y.1 F).1, (b p R C C' Q ν g y.1 F).1⟩).mono fun _ _ _ _ _ => trivial

end LargeTables.Wire.Ends

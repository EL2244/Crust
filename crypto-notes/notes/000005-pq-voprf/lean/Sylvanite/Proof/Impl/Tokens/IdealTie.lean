import Sylvanite.Proof.Impl.Tokens.UnlinkTie
import Sylvanite.Proof.Math.Tokens.TieIdeal
/-! The ideal game on the Rust is the ideal game on the model. -/
open Aeneas Aeneas.Std sylvanite_tokens
namespace Sylvanite.Impl.Tok.Un
open Sylvanite.Tok Sylvanite.Tok.Client Cl Final Final.Model Final.Scheme
variable {Q : Type} {R : Q → Type} {Leak : Type} (S : Scheme Q R Leak) {M : Model Q R}

theorem bis_under {G G' σ α β : Type} {RG : G → Type} {RG' : G' → Type} {Φ : α → β → Prop}
    (k : ∀ q, σ → M.Adv G' RG' (RG q × σ)) {c : M.Adv G RG α} {c' : M.Adv G RG β} (h : Bis Φ c c') (s : σ) :
    Bis (fun o o' => Φ o.1 o'.1 ∧ o.2 = o'.2) (wrap k c s) (wrap k c' s) := by
  rw [wrap_eq, wrap_eq]
  induction h generalizing s with
  | pure h => exact .pure ⟨h, rfl⟩
  | query q _ ih => exact .same _ fun o => ih o.1 o.2
  | sample p _ ih => exact .sample p fun r => ih r s

theorem ideal_rel (h : Refined) (k lim) (q : UQ) (w : World × Notes) (t : Unit × Pub.BWorld pd × Notes)
    (hw : WRel w.1 t.2.1 ∧ w.2 = t.2.2) :
    Bis (fun o o' => o.1 = o'.1 ∧ WRel o.2.1 o'.2.2.1 ∧ o.2.2 = o'.2.2.2) (idealClients S (M := M) k lim q w)
      ((fun o => (o.1.1, o.1.2, o.2)) <$> wrap (Pub.plainI S Usize.max k) (trans q t.1) t.2) := by
  obtain ⟨w, s⟩ := w
  obtain ⟨u, w', _⟩ := t
  obtain ⟨hw, rfl⟩ := hw
  have e : (fun o => (o.1.1, o.1.2, o.2)) <$> wrap (Pub.plainI S (M := M) Usize.max k) (trans q u) (w', s) =
      wrap blank ((fun o => (o.1.1, o.1.2, o.2)) <$> wrap (Pub.plain Usize.max k false) (trans q u) w') s >>= fun o =>
        (·, o.1.2.1, o.1.2.2, o.2) <$> alone (hon (renewAll S o.2 q o.1.1)) := by
    cases q <;> simp only [trans]
    case new => split <;> simp [Pub.plainI, Pub.renewM, renewAll, Comp.map_def]
    case start | step => simp [Pub.plainI, Pub.renewM, renewAll, Comp.map_def]
    all_goals
      simp only [Pub.plainI, Comp.map_def, wrap_bind, wrap_call, wrap_pure, Comp.bind_assoc', Comp.pure_bind']
      congr 1; funext ⟨⟨a, _⟩, _⟩; cases a <;> rfl
  rw [e]
  refine (bis_under blank (call_rel h k lim false q w (u, w') hw) s).bind ?_
  rintro ⟨⟨a, x⟩, s⟩ ⟨⟨_, _, y⟩, _⟩ ⟨⟨rfl, hx⟩, rfl⟩
  exact (Bis.refl _).map fun _ _ e => ⟨e, hx, rfl⟩

theorem ideal_eq_plain (h : Refined) (k lim) (A : M.Adv UQ (UQ.Ans Leak) Bool) :
    idealTokens S k lim A =
      Prod.fst <$> wrap (Pub.plainI S Usize.max k) (toModel A) ({ wallets := fun _ => [] }, {}) := by
  rw [idealTokens, Bis.wrap_fst (fun w (t : Unit × Pub.BWorld pd × Notes) => WRel w.1 t.2.1 ∧ w.2 = t.2.2)
    (ideal_rel S h k lim) A (t := ((), { wallets := fun _ => [] }, {})) ⟨⟨.nil, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩,
    toModel, wrap_map, wrap_wrap]
  simp

end Sylvanite.Impl.Tok.Un

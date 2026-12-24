import Glaze.Game.Quantum.Statement.Whole
import Glaze.Game.Fixed.Main
import Quantum.Proof.BaseTop
/-! # Samplers against calls in superposition -/
noncomputable section
namespace Glaze.Game.Quantum.Whole
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest _root_.Quantum

section
variable {Q Q' Z α : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}
/-- A host that renames the calls below and passes the private ones on may stand on either side of the private oracles. -/
theorem aside_rename (ν : (z : Z) → PMF (V z)) {k : (x : Q) → Prog Q' R' (R x)}
    {H : (y : Q ⊕ Z) → Unit → Prog (Q' ⊕ Z) (Two R' V) (Two R V y × Unit)}
    (below : ∀ x T, (H (.inl x) ()).serve (Common.keeps ν) T = (fun r => ((r, ()), T)) <$> k x)
    (side : ∀ z, H (.inr z) () = (·, ()) <$> call (R := Two R' V) (.inr z)) (p : Prog (Q ⊕ Z) (Two R V) α) :
    aside ν ((p.serve H ()).bind fun r => pure r.1) = (aside ν p).via k := by
  have all (T) : ((p.serve H ()).bind fun r => pure r.1).serve (Common.keeps ν) T = (p.serve (Common.keeps ν) T).via k := by
    induction p generalizing T with
    | ret a => rfl
    | draw l f ih => exact congrArg _ (funext fun b => ih b T)
    | ask y f ih =>
      rcases y with x | z
      · rw [Prog.serve, Law.bind_assoc, Law.serve_bind, below, Law.map_bind]
        exact congrArg (k x).bind (funext fun r => ih r T)
      · rw [Prog.serve, side]
        show (Common.keeps ν (.inr z) T).bind _ = Prog.via k ((Common.keeps ν (.inr z) T).bind _)
        simp only [Common.keeps]
        split
        · exact ih ..
        · exact congrArg _ (funext fun v => ih ..)
  rw [aside, aside, all, via_map]
/-- A host that answers each marked call by at most one marked call keeps the count. -/
theorem calls_served {σ : Type} {c : Q → Bool} {c' : Q' → Bool} {H : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (one : ∀ x s, Law.Calls c' (H x s) (c x).toNat) {p : Prog Q R α} {n : ℕ} (h : Law.Calls c p n) (s : σ) :
    Law.Calls c' ((p.serve H s).bind fun r => pure r.1) n := by
  induction p generalizing n s with
  | ret a => trivial
  | draw l f ih => exact fun b hb => ih b (h b hb) s
  | ask x f ih =>
    rw [Prog.serve, Law.bind_assoc, Law.calls_bind]
    exact Law.spends_of_calls (one x s) h.1 fun r m l => Law.calls_mono (ih r.1 (h.2 r.1) r.2) l
end
variable {Γ : Setting} {Z : Type} {V : Z → Type} {D : Draws Γ.ρ Γ.R}
theorem plays_recast (𝒜 : Quantal D.scheme V) (ν) : (recast 𝒜).plays ν = D.recast (𝒜.plays ν) := funext fun ⟨pub, st⟩ => by
  refine (congrArg (aside ν) (shadow_serve_eq _ (every_true _ stays_unit) _ ()).symm).trans (aside_rename ν (fun x T => ?_) (fun _ => rfl) _)
  cases x <;> rfl
theorem counts_recast {𝒜 : Quantal D.scheme V} {q d h M : ℕ} (c : 𝒜.Counts q d h M) : (recast 𝒜).Counts q d h M := by
  refine ⟨⟨c.1.1, fun x => caps_of_skel (caps_serve _ (c.1.2 _) (fun f s u => (plain_served (k := 1) ?_ u s).mono le_rfl) _) ?_⟩, fun x => ?_⟩
  · rintro ((y | _ | _ | _) | z) s hx
    · exact ⟨.ask (.inl (.oracle y)) .ret, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
    any_goals cases hx
    exact ⟨.ask (.inr z) .ret, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
  · refine (congrArg (Law.Calls _ · h) (skel_served ..)).mpr (calls_served ?_ (c.1.2 _).skel ())
    rintro ((_ | _ | _ | _) | _) _ <;> first | trivial | exact ⟨le_rfl, fun _ => trivial⟩
  · refine (congrArg (Law.Calls _ · M) (skel_served ..)).mpr (calls_served ?_ (c.2 _) ())
    rintro ((_ | _ | _ | _) | _) _ <;> first | trivial | exact ⟨le_rfl, fun _ => trivial⟩
theorem sampled : Sampled := fun Γ P e C n Qr _ _ ν 𝒜 _ _ _ _ row sound e0 e1 meets c =>
  ⟨plays_recast 𝒜 ν ▸ Fixed.Main.redrawn Γ _ C n Qr _ _ _ _ sound (by positivity) (by norm_num) (Fixed.price_nonneg e)
    (Fixed.Main.priced _ row _ P e e0 e1 meets), counts_recast c⟩

end Glaze.Game.Quantum.Whole

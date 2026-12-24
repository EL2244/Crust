import Sylvanite.Proof.Math.Final.Basic
/-! Two programs that run in step on one model, until a bad result on the left. -/
namespace Sylvanite.Final
open _root_.Sylvanite.Comp
variable {Q : Type} {R : Q → Type} {M : Model Q R} {α β γ δ : Type}

/-- From equal states of the model, the results are related and the states stay equal, or the left
result is bad. -/
def Track (bad : α → Prop) (Φ : α → β → Prop) (c : M.Prog α) (c' : M.Prog β) : Prop :=
  ∀ t, Lift (fun o o' => bad o.1 ∨ Φ o.1 o'.1 ∧ o.2 = o'.2) 0 (c.run M.step t) (c'.run M.step t)

namespace Track
variable {bad : α → Prop} {bad' : γ → Prop} {Φ : α → β → Prop} {Ψ : γ → δ → Prop}

theorem pure {a : α} {b : β} (h : Φ a b) : Track (M := M) bad Φ (.pure a) (.pure b) :=
  fun _ => Lift.pure (by exact .inr ⟨h, rfl⟩) _

theorem stop {a : α} (h : bad a) (c' : M.Prog β) : Track bad Φ (.pure a) c' :=
  fun _ => Lift.of_forall (fun o ho _ _ => by
    simp only [run_pure, PMF.mem_support_pure_iff] at ho; exact .inl (ho ▸ h)) _

theorem weaken {c : M.Prog α} {c' : M.Prog β} (h : Track (fun _ => False) (fun a b => bad a ∨ Φ a b) c c') :
    Track bad Φ c c' := fun t => (h t).mono (fun _ _ e => by tauto) le_rfl

theorem refl (c : M.Prog α) : Track (fun _ => False) Eq c c :=
  fun _ => Lift.refl _ (fun _ _ => .inr ⟨rfl, rfl⟩) _

theorem bind {c : M.Prog α} {c' : M.Prog β} {k : α → M.Prog γ} {k' : β → M.Prog δ}
    (h : Track (fun _ => False) Φ c c') (hk : ∀ a b, Φ a b → Track bad' Ψ (k a) (k' b)) :
    Track bad' Ψ (c >>= k) (c' >>= k') := fun t => by
  rw [run_bind, run_bind]
  simpa using (h t).bind fun a _ b _ hab => by
    obtain ⟨e, e'⟩ := hab.resolve_left id
    exact e' ▸ hk _ _ e _

theorem same (c : M.Prog α) {k : α → M.Prog γ} {k' : α → M.Prog δ}
    (hk : ∀ a, Track bad' Ψ (k a) (k' a)) : Track bad' Ψ (c >>= k) (c >>= k') :=
  (refl c).bind fun a _ e => e ▸ hk a

theorem map {c : M.Prog α} {c' : M.Prog β} {f : α → γ} {g : β → δ} (h : Track bad Φ c c')
    (hb : ∀ a, bad a → bad' (f a)) (hf : ∀ a b, Φ a b → Ψ (f a) (g b)) :
    Track bad' Ψ (f <$> c) (g <$> c') := fun t => by
  rw [run_map, run_map]
  exact Lift.map_iff ((h t).mono (fun a b e => e.imp (hb _) fun e => ⟨hf _ _ e.1, e.2⟩) le_rfl)

/-- Under a fixed hash function, hash queries on the right can be skipped. -/
theorem skip {H : ∀ q, R q} {τ : Type} {e : ∀ x : M.E, τ → PMF (M.RE x × τ)} {t₀ : τ} {c : M.Prog γ}
    (d : Comp Q R α) {k : α → M.Prog δ} (h : ∀ a, Track (M := M.at H e t₀) bad' Ψ c (k a)) :
    Track (M := M.at H e t₀) bad' Ψ c ((Model.hon d : M.Prog α) >>= k) := fun t => by
  rw [run_bind, Model.at_hon, PMF.bind_map]
  exact Lift.bind_right fun a _ => h a t

variable {X σ τ : Type} {RX : X → Type} {h : ∀ q, σ → M.Prog (RX q × σ)} {h' : ∀ q, τ → M.Prog (RX q × τ)}

theorem sim (I : σ → τ → Prop)
    (step : ∀ q s t, I s t → Track (fun _ => False) (fun o o' => o.1 = o'.1 ∧ I o.2 o'.2) (h q s) (h' q t))
    (c : Comp X RX α) {s t} (hs : I s t) :
    Track (fun _ => False) (fun o o' => o.1 = o'.1 ∧ I o.2 o'.2) (c.sim h s) (c.sim h' t) := by
  induction c generalizing s t with
  | pure a => exact pure ⟨rfl, hs⟩
  | query q k ih =>
    exact (step q s t hs).bind fun a b e => by rw [← e.1]; exact ih _ e.2
  | sample p k ih => exact fun u => Lift.bind_same p fun b _ => ih b hs u

/-- A whole run, when bad states stay bad. -/
theorem run (I : σ → τ → Prop) (B : σ → Prop)
    (hB : ∀ q s u, B s → ∀ o ∈ ((h q s).run M.step u).support, B o.1.2)
    (step : ∀ q s t, I s t → ¬ B s →
      Track (fun o => B o.2) (fun o o' => o.1 = o'.1 ∧ I o.2 o'.2) (h q s) (h' q t))
    (c : Comp X RX α) {s t} (hs : I s t) :
    Lift (fun o o' => B o.2 ∨ o.1 = o'.1) 0 (M.run (c.sim h s)) (M.run (c.sim h' t)) := by
  refine Model.run_lift_of fun u => ?_
  rw [run_sim, run_sim]
  refine Lift.map_iff ((run_until_bad (h := compose h M.step) (h' := compose h' M.step)
    (fun a b => I a.1 b.1 ∧ a.2 = b.2) (fun a => B a.1) (fun _ => False) ?_ (by simp) ?_ c
    (s := (s, u)) (t := (t, u)) ⟨hs, rfl⟩).mono (fun a b e => ?_) le_rfl)
  · intro q s hb o ho
    simp only [compose, PMF.support_map] at ho
    obtain ⟨x, hx, rfl⟩ := ho
    exact hB q _ _ hb x hx
  · rintro q ⟨s, u⟩ ⟨t, u'⟩ ⟨e, rfl⟩ hb -
    exact Lift.map_iff ((step q s t e hb _).mono
      (fun a b e => e.imp_right fun e => .inr ⟨e.1.1, e.1.2, e.2⟩) le_rfl)
  · exact e.imp_right fun e => (e.resolve_left id).1

end Track
end Sylvanite.Final

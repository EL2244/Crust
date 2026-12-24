import Frm.StdMain
import Frm.StdGuardDef
import Frm.CmaAbs
namespace Frm.Std
open Skel Skel.Prog Skel.Dist Comp Classical
variable {Q A σ α β : Type} {st : Step σ Q A} {bad : σ → Q → A → Prop}

noncomputable def till (st : Step σ Q A) (bad : σ → Q → A → Prop) : Prog Q A α → σ → (α × σ → Rat) → Rat
  | .ret x, s, G => G (x, s)
  | .ask q k, s, G => (st s q).E fun r => if bad s q r.1 then 1 else till st bad (k r.1) r.2 G
  | .coin d k, s, G => d.E fun b => till st bad (k b) s G

theorem till_bind (T : Prog Q A α) (f : α → Prog Q A β) (s : σ) (G) :
    till st bad (T.bind f) s G = till st bad T s fun r => till st bad (f r.1) r.2 G := by
  induction T generalizing s with
  | ret x => rfl
  | ask q k ih => simp only [Prog.bind, till, ih]
  | coin d k ih => simp only [Prog.bind, till, ih]
theorem till_map (T : Prog Q A α) (f : α → β) (s : σ) (G) : till st bad (T.map f) s G = till st bad T s fun r => G (f r.1, r.2) :=
  till_bind T _ s G
theorem hit_eq (T : Prog Q A α) (s : σ) : hit st bad T s = till st bad T s fun _ => 0 := by
  induction T generalizing s with
  | ret x => rfl
  | ask q k ih => simp only [hit, till, ih]
  | coin d k ih => simp only [hit, till, ih]
theorem till_test {G : α × σ → Rat} (hG : Test G) (T : Prog Q A α) (s : σ) : 0 ≤ till st bad T s G ∧ till st bad T s G ≤ 1 := by
  induction T generalizing s with
  | ret x => exact hG _
  | ask q k ih =>
    have : Test fun r : A × σ => if bad s q r.1 then 1 else till st bad (k r.1) r.2 G := fun r => by
      dsimp only; split
      · exact ⟨by decide, Rat.le_refl⟩
      · exact ih _ _
    exact ⟨E_nonneg _ fun r => (this r).1, E_test_le_one _ this⟩
  | coin d k ih => exact ⟨E_nonneg _ fun r => (ih r s).1, E_test_le_one _ fun r => ih r s⟩
theorem test_zero : Test fun _ : α => (0 : Rat) := fun _ => ⟨Rat.le_refl, (by decide : (0 : Rat) ≤ 1)⟩
theorem till_mono {G G' : α × σ → Rat} (h : ∀ r, G r ≤ G' r) (T : Prog Q A α) (s : σ) : till st bad T s G ≤ till st bad T s G' := by
  induction T generalizing s with
  | ret x => exact h _
  | ask q k ih => exact E_mono _ fun r => by split; exact Rat.le_refl; exact ih _ _
  | coin d k ih => exact E_mono _ fun r => ih r s
theorem run_le_till {G : α × σ → Rat} (hG : Test G) (T : Prog Q A α) (s : σ) : (T.run st s).E G ≤ till st bad T s G := by
  induction T generalizing s with
  | ret x => exact le_of_eq' (E_ret _ _ _ _)
  | ask q k ih => rw [E_ask]; exact E_mono _ fun r => by split; exact E_test_le_one _ hG; exact ih _ _
  | coin d k ih => rw [E_coin]; exact E_mono _ fun r => ih r s
theorem till_le {G : α × σ → Rat} (hG : Test G) (T : Prog Q A α) (s : σ) :
    till st bad T s G ≤ (T.run st s).E G + hit st bad T s := by
  induction T generalizing s with
  | ret x => rw [E_ret]; exact ar1 Rat.le_refl Rat.le_refl
  | ask q k ih =>
    rw [E_ask, hit, ← E_add]
    refine E_mono _ fun r => ?_
    split
    · have := E_nonneg ((k r.1).run st r.2) fun x => (hG x).1
      grind
    · exact ih _ _
  | coin d k ih => rw [E_coin, hit, ← E_add]; exact E_mono _ fun r => ih r s

variable {H B C A' C' M : Type}
def stepOf (S : Simu A' C' A C) (t : S.τ) : H ⊕ A' → Prog (H ⊕ A) (B ⊕ C) ((B ⊕ C') × S.τ)
  | .inl h => (inL (call h)).map fun b => (.inl b, t)
  | .inr a => (inR (S.step t a)).map fun r => (.inr r.1, r.2)
theorem absorb_of (S : Simu A' C' A C) (T : Prog (H ⊕ A') (B ⊕ C') α) : S.absorb T = (T.via (stepOf S) S.t0).map Prod.fst := by
  unfold Simu.absorb; congr 2
theorem step_run (S : Simu A' C' A C) (I : Res H B A C) (t : S.τ) (s : I.σ) (q) (f) : ((S.on I).sys.step (t, s) q).E f =
    ((stepOf S t q).run I.sys.step s).E fun r => f (r.1.1, (r.1.2, r.2)) := by
  rcases q with h | a <;> simp only [stepOf, E_map, E_wrap, E_run_map]
  · exact (call_inL I _ _ _).symm
  · exact (run_inR I _ _ _).symm
theorem till_inR (I : Res H B A C) (bad : I.σ → H ⊕ A → B ⊕ C → Prop) (U : Prog A C α) (s : I.σ) (G) :
    till I.sys.step bad (inR U) s G = till I.adv (fun s q a => bad s (.inr q) (.inr a)) U s G := by
  induction U generalizing s with
  | ret x => rfl
  | ask q k ih => simp only [inR, till, E_map, ih]
  | coin d k ih => simp only [inR, till, ih]
/-- One call of the distinguisher, with the value 1 at a bad answer. -/
noncomputable def stepTill (S : Simu A' C' A C) (I : Res H B A C) (bad : I.σ → H ⊕ A → B ⊕ C → Prop) (s : S.τ × I.σ) (q : H ⊕ A')
    (f : (B ⊕ C') × (S.τ × I.σ) → Rat) : Rat := till I.sys.step bad (stepOf S s.1 q) s.2 fun r => f (r.1.1, (r.1.2, r.2))
theorem stepTill_adv (S : Simu A' C' A C) (I : Res H B A C) (bad) (s : S.τ × I.σ) (a) (f) : stepTill S I bad s (.inr a) f =
    till I.adv (fun s q a => bad s (.inr q) (.inr a)) (S.step s.1 a) s.2 fun r => f (.inr r.1.1, (r.1.2, r.2)) :=
  (till_map _ _ _ _).trans (till_inR I _ _ _ _)
theorem step_le_till (S : Simu A' C' A C) (I : Res H B A C) (bad) (s : S.τ × I.σ) (q) {f} (hf : Test f) :
    ((S.on I).sys.step s q).E f ≤ stepTill S I bad s q f :=
  Rat.le_trans (le_of_eq' (step_run S I s.1 s.2 q f)) (run_le_till (fun _ => hf _) _ _)

theorem till_ghost {R : Res H B A' C'} {S : Simu A' C' A C} {I : Res H B A C} (bad : I.σ → H ⊕ A → B ⊕ C → Prop)
    (κ : M → Dist R.σ) (Rel : M → S.τ × I.σ → Rat → Prop) (δ : Rat)
    (Good : (R.σ → Rat) → Prop) (nn : ∀ m s c, Rel m s c → 0 ≤ c)
    (good : ∀ (α : Type) (T : Prog (H ⊕ A') (B ⊕ C') α) (g : α → Rat), Good fun s => (T.run R.sys.step s).E fun r => g r.1)
    (init : ∀ (f : R.σ → Rat) (f' : S.τ × I.σ → Rat), (∀ m s c, Rel m s c → (κ m).E f ≤ f' s + c) →
      R.init.E f ≤ I.init.E (fun s => f' (S.t0, s)) + δ)
    (step : ∀ m s c q, Rel m s c → ∀ (f : (B ⊕ C') × R.σ → Rat) (f' : (B ⊕ C') × (S.τ × I.σ) → Rat),
      (Good fun u => (R.sys.step u q).E f) → (∀ a, Good fun t => f (a, t)) → Test f' → (∀ a m t c, Rel m t c → (κ m).E (fun u => f (a, u)) ≤ f' (a, t) + c) →
      (κ m).E (fun u => (R.sys.step u q).E f) ≤ stepTill S I bad s q f' + c) (T : Prog (H ⊕ A') (B ⊕ C') α) :
    Close (δ + hits I.sys bad (S.absorb T)) (T.out R.sys) ((S.absorb T).out I.sys) := fun g hg => by
  have key : ∀ (T : Prog (H ⊕ A') (B ⊕ C') α) m s c, Rel m s c → (κ m).E (fun u => (T.run R.sys.step u).E fun r => g r.1) ≤
      till I.sys.step bad (T.via (stepOf S) s.1) s.2 (fun r => g r.1.1) + c := by
    intro T
    induction T with
    | ret x =>
      intro m s c h
      simp only [Prog.run, E_pure, via, till]
      exact ar1 ((κ m).E_le_const (f := fun _ => g x) (hg x).1 fun _ _ => Rat.le_refl) (nn m s c h)
    | ask q k ih =>
      intro m s c h
      simp only [Prog.run, E_bind, via, till_bind]
      exact step m s c q h _ (fun r => till I.sys.step bad ((k r.1).via (stepOf S) r.2.1) r.2.2 fun r => g r.1.1)
        (by have := good α (.ask q k) g; simp only [Prog.run, E_bind] at this; exact this) (fun a => good α (k a) g)
        (fun r => till_test (fun _ => hg _) _ _) fun a m t c h => ih a m t c h
    | coin d k ih =>
      intro m s c h
      simp only [Prog.run, E_bind, via, till]
      rw [E_comm]
      refine Rat.le_trans (E_mono _ fun b => ih b m s c h) ?_
      rw [E_add]
      exact ar2 (d.E_le_const (f := fun _ => c) (nn m s c h) fun _ _ => Rat.le_refl)
  rw [E_out, E_out]
  refine Std.ar4 (init _ (fun s => till I.sys.step bad (T.via (stepOf S) s.1) s.2 fun r => g r.1.1) (key T)) ?_
  unfold hits
  rw [← E_add]
  refine E_mono _ fun s => Rat.le_trans (le_of_eq' ?_) (till_le (G := fun r => g r.1) (fun _ => hg _) (S.absorb T) s)
  rw [absorb_of, till_map]

end Frm.Std

import Frm.KeyReshA
namespace Frm.Key
open Skel Skel.Prog Skel.Dist Comp Classical
variable {Pt Pb X H B A C : Type}
attribute [local irreducible] Dist.bind

theorem of_kernel {R R' : Res H B A C} (κ : R'.σ → Dist R.σ) (init : ∀ G, R.init.E G = R'.init.E fun s => (κ s).E G)
    (step : ∀ s q (G : (B ⊕ C) × R.σ → Rat) (F : (B ⊕ C) × R'.σ → Rat), (∀ a t, (κ t).E (fun u => G (a, u)) ≤ F (a, t)) →
      (κ s).E (fun u => (R.sys.step u q).E G) ≤ (R'.sys.step s q).E F) : Le 0 R R' := fun α T g hg => by
  have key : ∀ (T : Prog (H ⊕ A) (B ⊕ C) α) s, (κ s).E (fun u => (T.run R.sys.step u).E fun r => g r.1) ≤
      (T.run R'.sys.step s).E fun r => g r.1 := fun T => by
    induction T with
    | ret x => exact fun s => by simp only [Prog.run, E_pure]; exact E_le_const _ (hg x).1 fun _ _ => Rat.le_refl
    | ask q k ih => intro s; simp only [Prog.run, E_bind]; exact step s q _ _ fun a t => ih a t
    | coin d k ih => intro s; simp only [Prog.run, E_bind]; rw [E_comm]; exact E_mono _ fun b => ih b s
  rw [Rat.add_zero, E_out, E_out, init]
  exact E_mono _ fun s => key T s

/-- S beside a mask that is drawn at the start. -/
noncomputable def eager (D : Dist X) (p : Pb) (S : Src Pt Pb X A C) : Src Pt Pb X (Pt ⊕ A) (Unit ⊕ C) where
  σ := X × List Pt × S.σ
  init := S.init.bind fun s => D.map fun x => (x, [], s)
  hon u q := match q.2 with
    | 0 => .pure (if q.1 ∈ u.2.1 then some (p, u.1) else none, u)
    | g + 1 => (S.hon u.2.2 (q.1, g)).map fun r => (r.1, (u.1, u.2.1, r.2))
  adv u q := match q with
    | .inl i => .pure (.inl (), (u.1, i :: u.2.1, u.2.2))
    | .inr a => (S.adv u.2.2 a).map fun r => (.inr r.1, (u.1, u.2.1, r.2))
def orD (D : Dist X) : Option X → Dist X | some x => Dist.pure x | none => D
noncomputable def fill (D : Dist X) {σ : Type} (s : Mk Pt X × σ) : Dist (X × List Pt × σ) :=
  (orD D s.1.1).map fun x => (x, s.1.2, s.2)
theorem E_fill (D : Dist X) {σ : Type} (o : Option X) (h : List Pt) (s : σ) (G) :
    (fill D ((o, h), s)).E G = (orD D o).E fun x => G (x, h, s) := E_map _ _ _

theorem eager_le (D : Dist X) (p : Pb) (S : Src Pt Pb X A C) : Le 0 (eager D p S) ((masked D p).on S) := by
  refine of_kernel (R := eager D p S) (R' := (masked D p).on S) (fill D) (fun G => ?_) ?_
  · refine (E_bind _ _ _).trans (Eq.trans ?_ (E_map _ _ _).symm); rfl
  · rintro ⟨⟨o, h⟩, s⟩ q G F hf
    have k : ∀ a o h' s', ((orD D o).E fun x => G (a, (x, h', s'))) ≤ F (a, ((o, h'), s')) :=
      fun a o h' s' => le2 (E_fill D o h' s' fun u => G (a, u)).symm rfl (hf a ((o, h'), s'))
    refine le2 (E_fill D o h s _) rfl ?_
    rcases q with ⟨i, _ | g⟩ | i | a
    · refine le2 (E_congr _ fun x => (E_map _ _ _).trans (E_pure _ _)) (E_map _ _ _) ?_
      by_cases c : i ∈ h
      · simp only [if_pos c]
        cases o with
        | some x => exact le2 ((E_pure _ _).trans (E_pure x fun y => G (.inl (some (p, x)), (y, h, s))).symm) (lo_some D p S i s x h c _) (k _ _ h s)
        | none => exact le2 rfl (lo_none D p S i s h c _) (E_mono _ fun x =>
            le2 (E_pure x fun y => G (.inl (some (p, x)), (y, h, s))).symm rfl (k _ (some x) h s))
      · simp only [if_neg c]; exact le2 rfl (lo_not D p S i s (o, h) c _) (k _ _ h s)
    · refine le2 ((E_congr _ fun x => E_map2 _ _ _ _).trans (E_comm (orD D o) (S.hon s (i, g)) fun x r => G (.inl r.1, (x, h, r.2))))
        ((E_map _ _ _).trans (lo_src D p S i s (o, h) g _)) (E_mono _ fun r => k _ _ h r.2)
    · exact le2 (E_congr _ fun x => (E_map _ _ _).trans (E_pure _ _))
        ((E_map2 _ _ _ _).trans ((E_wrap _ _ _ _ _ _).trans (E_ret _ _ _ _))) (k _ _ _ s)
    · exact le2 ((E_congr _ fun x => E_map2 _ _ _ _).trans (E_comm (orD D o) (S.adv s a) fun x r => G (.inr (.inr r.1), (x, h, r.2))))
        (E_map2 _ _ _ _) (E_mono _ fun r => k _ _ h r.2)
end Frm.Key

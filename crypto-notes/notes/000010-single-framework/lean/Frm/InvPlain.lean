import Frm.PreInv
import Frm.InvGame
namespace Frm.Inv
open Skel Skel.Prog Skel.Dist Comp Classical

theorem le_of_kernel {H B A C : Type} {R R' : Res H B A C} {δ : Rat} (κ : R'.σ → Dist R.σ) (pot : R'.σ → Rat) (p0 : ∀ s, 0 ≤ pot s)
    (init : ∀ (f : R.σ → Rat) (f' : R'.σ → Rat), (∀ t, (κ t).E f ≤ f' t + pot t) → R.init.E f ≤ R'.init.E f' + δ)
    (step : ∀ t q (f : (B ⊕ C) × R.σ → Rat) (f' : (B ⊕ C) × R'.σ → Rat), Test f → Test f' →
      (∀ a t, (κ t).E (fun s => f (a, s)) ≤ f' (a, t) + pot t) →
      (κ t).E (fun s => (R.sys.step s q).E f) ≤ (R'.sys.step t q).E f' + pot t) : Le δ R R' := by
  intro α T g hg
  rw [E_out, E_out]
  refine init _ _ fun t => ?_
  induction T generalizing t with
  | ret x =>
    simp only [Prog.run, E_pure]
    have := E_le_const (κ t) (f := fun _ => g x) (hg x).1 fun _ _ => Rat.le_refl
    have := p0 t; grind
  | ask q k ih =>
    simp only [Prog.run, E_bind]
    exact step t q _ _ (fun r => ⟨E_nonneg _ fun y => (hg y.1).1, E_le_const _ (by decide) fun y _ => (hg y.1).2⟩)
      (fun r => ⟨E_nonneg _ fun y => (hg y.1).1, E_le_const _ (by decide) fun y _ => (hg y.1).2⟩) fun a t => ih a t
  | coin d k ih =>
    simp only [Prog.run, E_bind]
    rw [E_comm]
    refine Rat.le_trans (E_mono _ fun b => ih b t) ?_
    rw [E_add, E_const]
    have := Rat.mul_le_mul_of_nonneg_right d.mass_le_one (p0 t); grind

variable {Pt Ky Pk In X O Out HX HY : Type} {D : Cls Ky Pk Unit In X O HX HY} (L : Plain D Out) (P : Pol Pt) (n : Nat) (uY : List HY)
abbrev RS (Pt Ky In HX HY : Type) := List Nat × (Ky × Table HX HY × List (Appr Pt In) × List Pt)
noncomputable def law (D : Cls Ky Pk Unit In X O HX HY) (k : Ky) (u : List Nat) (j : Nat) : Dist (Unit × X) :=
  if j ∈ u then .pure ((), D.x0) else D.slot k
noncomputable def ker (D : Cls Ky Pk Unit In X O HX HY) (n : Nat) (t : RS Pt Ky In HX HY) : Dist (GSt Pt Ky Unit In X HX HY) :=
  (prodF (law D t.2.1 t.1) (fun _ => (D.s0, D.x0)) (List.range n)).map fun xs => ⟨t.2.1, xs, t.2.2.1, t.2.2.2.1, t.2.2.2.2, t.1⟩
theorem left_cons {n a : Nat} {u : List Nat} (h : a < n) (hu : a ∉ u) : Pre.left n (a :: u) + 1 ≤ Pre.left n u := by
  unfold Pre.left
  have e : (List.range n).filter (· ∉ a :: u) = ((List.range n).filter (· ∉ u)).filter (· ≠ a) := by
    rw [List.filter_filter]; congr 1; funext x; simp [List.mem_cons]
  rw [e]
  exact List.length_filter_lt_length_iff_exists.2 ⟨a, by simp [h, hu], by simp⟩

theorem fix_le {σ σ' β γ : Type} (κ : Dist σ) (d : Dist β) (F : σ → β → Rat) (F' : β → Rat) (p : Rat) (hp : 0 ≤ p)
    (h : ∀ b, d.Supp b → κ.E (fun s => F s b) ≤ F' b + p) : κ.E (fun s => d.E (F s)) ≤ d.E F' + p := by
  rw [E_comm]
  refine Rat.le_trans (E_mono_supp h) ?_
  rw [E_add, E_const]
  have := Rat.mul_le_mul_of_nonneg_right d.mass_le_one hp; grind

noncomputable def rstep (t : RS Pt Ky In HX HY) (q : SH Pt In HX ⊕ GA Pt In HX) :
    Dist ((SB (Pub Pt Pk Unit) HY ⊕ GC Pt Pk Unit In O HY) × RS Pt Ky In HX HY) :=
  ((L.simB n).on ((L.alg (Pt := Pt)).res P true uY)).sys.step t q
theorem p0 {ε : Rat} (hε : 0 ≤ ε) (u : List Nat) : 0 ≤ (Pre.left n u : Rat) * ε := Rat.mul_nonneg (by exact_mod_cast Nat.zero_le _) hε

theorem step_le {ε : Rat} (hε : 0 ≤ ε) (h : L.Hides ε) (u : List Nat) (k : Ky) (hk : D.gen.Supp k) (τ : Table HX HY) (ap : List (Appr Pt In)) (gv : List Pt) (q)
    (f : _ × GSt Pt Ky Unit In X HX HY → Rat) (f' : _ × RS Pt Ky In HX HY → Rat) (tf' : Test f')
    (K' : ∀ a τ ap gv u, (prodF (law D k u) (fun _ => (D.s0, D.x0)) (List.range n)).E (fun xs => f (a, ⟨k, xs, τ, ap, gv, u⟩)) ≤
        f' (a, (u, k, τ, ap, gv)) + Pre.left n u * ε) :
    (prodF (law D k u) (fun _ => (D.s0, D.x0)) (List.range n)).E
      (fun xs => ((D.single P n uY).sys.step ⟨k, xs, τ, ap, gv, u⟩ q).E f) ≤ (rstep L P n uY (u, k, τ, ap, gv) q).E f' + Pre.left n u * ε := by
  have p0 := p0 n hε
  unfold rstep
  rcases q with (x | a | i) | (x | _ | _ | i | a | ⟨a, m⟩)
  case inr.run =>
    by_cases c : a < n ∧ a ∉ u ∧ P.Signed true ap m
    · dsimp only [Alg.res, Plain.alg, wrap]
      simp only [E_map, if_pos (And.intro c.1 c.2.1), Prog.run, E_bind, if_pos c.2.2, if_pos c, E_pure]
      refine fix_le (γ := Unit) (σ' := Unit) _ _ _ _ _ (p0 u) fun r hr => ?_
      simp only [E_lazy_some (lazy_keep uY hr).1, Prog.run, E_bind, E_pure]
      rw [prodF_extract _ _ List.nodup_range (List.mem_range.2 c.1) ((), D.x0)]
      have l1 : setAt (law D k u) a (.pure ((), D.x0)) = law D k (a :: u) := funext fun j => by
        unfold setAt law; by_cases z : j = a <;> simp [z]
      have l2 : law D k u a = D.slot k := by simp [law, c.2.1]
      rw [l1, l2]
      have := h k hk m r.1 (fun l => f' (.inr (.vals l), (a :: u, k, r.2, ap, gv))) fun _ => tf' _
      rw [E_map, E_bind] at this
      have b : (D.slot k).E (fun x => (prodF (law D k (a :: u)) (fun _ => (D.s0, D.x0)) (List.range n)).E fun e =>
          f (.inr (.vals (D.go k (setAt e a x a) m r.1 D.d [])), ⟨k, setAt (setAt e a x) a ((setAt e a x a).1, D.x0), r.2, ap, gv, a :: u⟩)) ≤
          (D.slot k).E (fun x => f' (.inr (.vals (D.go k x m r.1 D.d [])), (a :: u, k, r.2, ap, gv))) + Pre.left n (a :: u) * ε := by
        refine Rat.le_trans (le_of_eq' (E_comm _ _ _)) (fix_le (γ := Unit) (σ' := Unit) _ _ _ _ _ (p0 _) fun x _ => ?_)
        refine Rat.le_trans (le_of_eq' (E_congr_supp fun e he => ?_)) (K' _ _ _ _ _)
        have := prodF_supp he a (List.mem_range.2 c.1)
        rw [show law D k (a :: u) a = .pure ((), D.x0) by simp [law]] at this
        have ea := supp_pure this
        have : setAt e a ((), D.x0) = e := funext fun j => by unfold setAt; split <;> simp_all
        simp only [setAt_self, setAt_setAt, this]
      have lc : (Pre.left n (a :: u) : Rat) * ε + ε ≤ Pre.left n u * ε := by
        have : ((Pre.left n (a :: u) + 1 : Nat) : Rat) ≤ Pre.left n u := by exact_mod_cast left_cons c.1 c.2.1
        have := Rat.mul_le_mul_of_nonneg_right this hε
        rw [Rat.natCast_add] at this; grind
      refine Rat.le_trans b ?_; grind
    · have z : ∀ d : Dist ((SB (Pub Pt Pk Unit) HY ⊕ GC Pt Pk Unit In O HY) × RS Pt Ky In HX HY), 0 ≤ d.E f' + Pre.left n u * ε := fun d => by
        have := E_nonneg d fun r => (tf' r).1; have := p0 u; grind
      refine Rat.le_trans (le_of_eq' ?_) (z _)
      simp only [if_neg c, E_map, E_zero_dist, E_zero]
  case inl.hash | inr.hash =>
    dsimp only [Alg.res, Plain.alg, wrap]
    simp only [E_map, Prog.run, E_bind, E_pure]
    exact fix_le (γ := Unit) (σ' := Unit) _ _ _ _ _ (p0 u) fun r _ => K' _ _ _ _ _
  all_goals
    dsimp only [Alg.res, Plain.alg, wrap]
    simp only [E_map, Prog.run, E_bind, E_pure]
    exact K' _ _ _ _ _

theorem single_plain {ε : Rat} (hε : 0 ≤ ε) (h : L.Hides ε) :
    Realizes (n * ε) (D.single P n uY) (L.simB n) ((L.alg (Pt := Pt)).res P true uY) := by
  refine le_of_kernel (R := D.single P n uY) (R' := (L.simB n).on ((L.alg (Pt := Pt)).res P true uY)) (ker D n)
    (fun t => if D.gen.Supp t.2.1 then Pre.left n t.1 * ε else 1) (fun t => by split; exact p0 n hε t.1; decide) (fun f f' hf => ?_) ?_
  · have e : Pre.left n [] = n := by unfold Pre.left; rw [List.filter_eq_self.2 (by simp), List.length_range]
    have l0 : ∀ k, law D k [] = fun _ => D.slot k := fun k => funext fun j => by simp [law]
    have r : ((L.simB n).on ((L.alg (Pt := Pt)).res P true uY)).init.E f' = D.gen.E fun k => f' ([], (k, [], [], [])) :=
      (E_map _ _ _).trans (by dsimp only [Alg.res, Plain.alg]; exact E_map _ _ _)
    rw [r]
    refine Rat.le_trans (le_of_eq' (E_bind _ _ _)) (Rat.le_trans (E_mono_supp (g := fun k => f' ([], (k, [], [], [])) + n * ε) fun k hk => ?_) ?_)
    · have := hf ([], (k, [], [], []))
      simp only [ker, l0, e, if_pos hk] at this; exact this
    · rw [E_add, E_const]
      have := Rat.mul_le_mul_of_nonneg_right D.gen.mass_le_one (e ▸ p0 n hε []); grind
  · rintro ⟨u, k, τ, ap, gv⟩ q f f' tf tf' hf
    have one : ∀ a : Rat, 0 ≤ a → 1 ≤ a + 1 := fun a h => by grind
    by_cases hk : D.gen.Supp k
    · refine Rat.le_trans ?_ (le_of_eq' (congrArg (_ + ·) (if_pos hk).symm))
      exact Rat.le_trans (le_of_eq' (E_map _ _ _)) (step_le L P n uY hε h u k hk τ ap gv q f f' tf' fun a τ ap gv u =>
        Rat.le_trans (le_of_eq' (E_map _ _ fun s => f (a, s)).symm)
          (Rat.le_trans (hf a (u, k, τ, ap, gv)) (le_of_eq' (congrArg (_ + ·) (if_pos hk)))))
    · refine Rat.le_trans ?_ (le_of_eq' (congrArg (_ + ·) (if_neg hk).symm))
      exact Rat.le_trans (E_le_const _ (c := 1) (by decide) fun s _ => E_le_const _ (by decide) fun y _ => (tf y).2)
        (one _ (E_nonneg _ fun r => (tf' r).1))

/-- **The ideal execution realizes the plain algorithm.** -/
theorem ideal_plain {ε : Rat} (hε : 0 ≤ ε) (h : L.Hides ε) :
    Realizes (n * ε) (ideal D.prg P D.x0 uY (D.src n)) ((simA P n).comp (L.simB n)) ((L.alg (Pt := Pt)).res P true uY) :=
  Le.mono ((ideal_single D P n uY).trans (single_plain L P n uY hε h)) (le_of_eq' (Rat.zero_add _))

end Frm.Inv

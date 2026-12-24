import Frm.ConNetMid
import Frm.ConRevStep
namespace Frm.Con
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind Frm.Sig

theorem le_early {H B A C M : Type} {R R' : Res H B A C} (κ : M → Dist R'.σ) (Rel : R.σ → M → Prop)
    (mass : ∀ s m, Rel s m → (κ m).mass = 1)
    (init : ∀ (f : R.σ → Rat) (f' : R'.σ → Rat), (∀ s m, Rel s m → f s ≤ (κ m).E f') → R.init.E f ≤ R'.init.E f')
    (step : ∀ s m q, Rel s m → ∀ (f : (B ⊕ C) × R.σ → Rat) (f' : (B ⊕ C) × R'.σ → Rat),
      (∀ a t m, Rel t m → f (a, t) ≤ (κ m).E fun u => f' (a, u)) →
      (R.sys.step s q).E f ≤ (κ m).E fun u => (R'.sys.step u q).E f') : Le 0 R R' := fun α T g hg => by
  have key : ∀ (T : Prog (H ⊕ A) (B ⊕ C) α) s m, Rel s m →
      (T.run R.sys.step s).E (fun r => g r.1) ≤ (κ m).E fun u => (T.run R'.sys.step u).E fun r => g r.1 := by
    intro T
    induction T with
    | ret x =>
      intro s m h
      simp only [Prog.run, E_pure]
      rw [E_const, mass s m h, Rat.one_mul]; exact Rat.le_refl
    | ask q k ih =>
      intro s m h
      simp only [Prog.run, E_bind]
      exact step s m q h _ _ fun a t m h => ih a t m h
    | coin d k ih =>
      intro s m h
      simp only [Prog.run, E_bind]
      rw [E_comm]
      exact E_mono _ fun b => ih b s m h
  rw [E_out, E_out, Rat.add_zero]
  exact init _ _ (key T)

theorem prodF_split {J E β : Type} [DecidableEq J] {k : J → Dist E} (e0 : J → E) {l : List J} (hn : l.Nodup) {j : J} (hj : j ∈ l)
    (d : Dist β) (k' : β → J → Dist E) (h : ∀ G, (k j).E G = d.E fun b => (k' b j).E G) (h' : ∀ b i, i ≠ j → k' b i = k i)
    (G : (J → E) → Rat) : (prodF k e0 l).E G = d.E fun b => (prodF (k' b) e0 l).E G := by
  rw [prodF_extract _ _ hn hj (e0 j) G, h]
  refine E_congr _ fun b => ?_
  rw [prodF_extract _ _ hn hj (e0 j) G]
  refine E_congr _ fun v => prodF_congr _ (fun i _ => ?_) _
  by_cases c : i = j
  · subst c; rw [setAt_self, setAt_self]; exact fun _ => rfl
  · rw [setAt_ne _ _ c, setAt_ne _ _ c, h' b i c]; exact fun _ => rfl

variable {K X Y In HX HY Pt : Type} [CommRing K] [Mod K X] [Mod K Y] (S : Sigma K X Y In HX HY) (P : Pol Pt)
/-- The nonces of a session: those that are revealed are fixed, the others uniform. -/
noncomputable def restS (op : Sess Pt In → Pt → Bool) (kk : Sess Pt In → Pt → X) (s : Sess Pt In) : Dist (Option (Pt → X)) :=
  (prodF (fun j => if op s j then .pure (kk s j) else unif S.uX) (fun _ => 0) (hon P s.2.1)).map some
noncomputable def rest (op : Sess Pt In → Pt → Bool) (kk : Sess Pt In → Pt → X) (l : List (Sess Pt In)) : Dist (KK Pt In X) :=
  prodF (restS S P op kk) (fun _ => none) l
variable {S P} {op : Sess Pt In → Pt → Bool} {kk : Sess Pt In → Pt → X} {l : List (Sess Pt In)}
theorem rest_mass (hX : S.uX ≠ []) : (rest S P op kk l).mass = 1 :=
  prodF_mass _ (fun s => (Unif.map_mass _ _).trans (prodF_mass _ (fun j => by
    split
    · exact mass_pure _
    · exact mass_unif hX) _)) _
theorem rest_supp {k} (h : (rest S P op kk l).Supp k) {s} (hs : s ∈ l) :
    ∃ v, k s = some v ∧ ∀ j ∈ hon P s.2.1, op s j = true → v j = kk s j := by
  obtain ⟨v, hv, e⟩ := supp_map (prodF_supp h s hs)
  refine ⟨v, e, fun j hj o => ?_⟩
  have := prodF_supp hv j hj
  simp only [o, if_true] at this; exact supp_pure this
theorem rest_draw (hn : l.Nodup) {s} (hs : s ∈ l) (hW : s.2.1.Nodup) {i} (hi : i ∈ hon P s.2.1) (o : op s i = false) (G) :
    (rest S P op kk l).E G = (unif S.uX).E fun k =>
      (rest S P (put op s (put (op s) i true)) (put kk s (put (kk s) i k)) l).E G := by
  refine prodF_split _ hn hs _ _ (fun G => ?_) (fun b s' c => by simp only [restS, put_ne _ _ c]) G
  simp only [restS, E_map, put_self]
  refine prodF_split _ (hW.filter _) hi _ _ (fun G => ?_) (fun b j c => by simp only [put_ne _ _ c]) _
  simp only [o, put_self, if_true, E_pure, Bool.false_eq_true, if_false]
theorem rest_cons {s} (o : ∀ j, op s j = false) (G) : (rest S P op kk (s :: l)).E G =
    (rest S P op kk l).E fun k => (coins S (hon P s.2.1)).E fun v => G (setAt k s (some v)) := by
  rw [E_comm]; simp only [rest, prodF, restS, o, E_bind, E_map, coins, Bool.false_eq_true, if_false]

end Frm.Con

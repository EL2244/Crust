import Frm.ConNetCrGen
namespace Frm.Con
open Skel Skel.Dist Comp Classical Lean.Grind Frm.Sig Frm.Lss
variable {K X Y V In HX HY Pt : Type} [CommRing K] [Mod K X] [Mod K Y] (S : Sigma K X Y In HX HY) (P : Pol Pt) (Z : Shr Pt K)
  (uY : List HY)

def opened (st : Sess Pt In → Pt → Stage Pt Y) (s : Sess Pt In) (j : Pt) : Bool := (st s j).open
@[reducible] def LC.fill (u : LC Pt In X Y HX HY) (x : X) (k : KK Pt In X) : CrSt Pt In X Y HX HY := (⟨u.x, u.a, u.given, u.appr, k, u.st⟩, x, u.τ)
noncomputable def keyOf : Option X → Dist X | some x => .pure x | none => S.gen
noncomputable def mix (u : LC Pt In X Y HX HY) (l : List (Sess Pt In)) (G : CrSt Pt In X Y HX HY → Rat) : Rat :=
  (keyOf S u.x).E fun x => (rest S P (opened u.st) u.kk l).E fun k => G (u.fill x k)
structure InvC (st : Sess Pt In → Pt → Stage Pt Y) (l : List (Sess Pt In)) : Prop where
  nd : l.Nodup
  act : ∀ s i, st s i ≠ .idle → s ∈ l ∧ s.2.1.Nodup ∧ i ∈ hon P s.2.1

variable {S P}
theorem opened_put (st : Sess Pt In → Pt → Stage Pt Y) (s i g) :
    opened (put st s (put (st s) i g)) = put (opened st) s (put (opened st s) i g.open) := by
  funext s' j
  by_cases e : s' = s
  · subst e; by_cases e' : j = i
    · subst e'; simp only [opened, put_self]
    · simp only [opened, put_self, put_ne _ _ e']
  · simp only [opened, put_ne _ _ e]
theorem opened_same (st : Sess Pt In → Pt → Stage Pt Y) (s i g) (h : g.open = (st s i).open) :
    opened (put st s (put (st s) i g)) = opened st := by
  rw [opened_put, h]; exact (congrArg (put _ s) (put_id (opened st s) i)).trans (put_id _ _)
theorem InvC.to {st : Sess Pt In → Pt → Stage Pt Y} {l} (h : InvC P st l) {s i} (c : s ∈ l ∧ s.2.1.Nodup ∧ i ∈ hon P s.2.1) (g) :
    InvC P (put st s (put (st s) i g)) l := ⟨h.nd, fun s' j n => by
  by_cases e : s' = s
  · subst e; by_cases e' : j = i
    · exact e' ▸ c
    · exact h.act _ j (by simpa only [put_self, put_ne _ _ e'] using n)
  · exact h.act s' j (by simpa only [put_ne _ _ e] using n)⟩

variable (S P)
theorem early_net (hW : ∀ W, P.ok W → W.Nodup) (u : LC Pt In X Y HX HY) (l) (h : InvC P u.st l) (q : RA Pt In X Y)
    (f : RC Pt In X Y × LC Pt In X Y HX HY → Rat) (f' : RC Pt In X Y × CrSt Pt In X Y HX HY → Rat)
    (hf : ∀ a t l, InvC P t.st l → f (a, t) ≤ mix S P t l fun v => f' (a, v)) :
    (lateNet S P Z uY u q).E f ≤ mix S P u l fun v => (stp S P Z uY true v q).E f' := by
  obtain ⟨x, a, gv, ap, st, kk, τ⟩ := u
  have keep := fun c => hf c ⟨x, a, gv, ap, st, kk, τ⟩ l h
  cases x with
  | none =>
    cases q <;> simp only [lateNet, stp, mix, LC.fill, E_pure] at keep ⊢
    case name a' =>
      rw [E_map]
      refine E_mono _ fun x => ?_
      have := hf (.bit true) ⟨some x, a', gv, ap, st, kk, τ⟩ l h
      simpa only [mix, keyOf, E_pure, LC.fill] using this
    all_goals exact keep _
  | some x =>
    cases q <;> simp only [lateNet, stp, mix, LC.fill, keyOf, E_pure] at keep ⊢
    case give i => simpa only [mix, keyOf, E_pure, LC.fill] using hf (.bit true) ⟨some x, a, i :: gv, ap, st, kk, τ⟩ l h
    case begin i s =>
      by_cases c : P.cor i = false ∧ i ∈ gv ∧ P.ok s.2.1 ∧ i ∈ s.2.1 ∧ Approved ap i s.2.1 s.2.2 ∧ st s i = .idle
      · simp only [if_pos c, E_pure]
        have hi : i ∈ hon P s.2.1 := by simp [hon, c.1, c.2.2.2.1]
        have e := opened_same st s i .com (by rw [c.2.2.2.2.2]; rfl)
        by_cases m : s ∈ l
        · have := hf (.bit true) (LC.to ⟨some x, a, gv, ap, st, kk, τ⟩ s i .com) l (h.to ⟨m, hW _ c.2.2.1, hi⟩ _)
          simp only [mix, keyOf, E_pure, LC.fill, LC.to, e] at this
          refine Rat.le_trans this (le_of_eq' (E_congr_supp fun k hk => ?_))
          obtain ⟨v, hv, -⟩ := rest_supp hk m
          rw [if_neg (by simp [hv]), E_pure]; rfl
        · have i2 : InvC P st (s :: l) := ⟨List.nodup_cons.2 ⟨m, h.nd⟩, fun s' j n =>
            ⟨List.mem_cons_of_mem _ (h.act s' j n).1, (h.act s' j n).2⟩⟩
          have := hf (.bit true) (LC.to ⟨some x, a, gv, ap, st, kk, τ⟩ s i .com) (s :: l)
            (i2.to ⟨List.mem_cons_self, hW _ c.2.2.1, hi⟩ _)
          simp only [mix, keyOf, E_pure, LC.fill, LC.to, e] at this
          rw [rest_cons fun j => by
            have : st s j = .idle := byContradiction fun n => m (h.act s j n).1
            simp only [opened, this]; rfl] at this
          refine Rat.le_trans this (le_of_eq' (E_congr_supp fun k hk => ?_))
          rw [if_pos ⟨trivial, prodF_off hk m⟩, E_map]; simp only [RSt.to, put_eq]
      · simp only [if_neg c, E_pure]; exact keep _
    case list i s d =>
      by_cases c : st s i = .com
      · simp only [if_pos c, E_pure]
        have := hf (.bit true) (LC.to ⟨some x, a, gv, ap, st, kk, τ⟩ s i (.listed d)) l (h.to (h.act s i (by simp [c])) _)
        simpa only [mix, keyOf, E_pure, LC.fill, LC.to, RSt.to, opened_same st s i (.listed d) (by rw [c]; rfl)] using this
      · simp only [if_neg c, E_pure]; exact keep _
    case reveal i s =>
      cases hs : st s i
      case listed d =>
        have m := h.act s i (by simp [hs])
        simp only []
        by_cases c : ∀ j ∈ hon P s.2.1, (st s j).list = some d
        · rw [if_pos c, E_map, rest_draw h.nd m.1 m.2.1 m.2.2 (by simp only [opened, hs]; rfl)]
          refine E_mono _ fun k0 => ?_
          have := hf (.img (S.φ k0)) (LC.to ⟨some x, a, gv, ap, st, put kk s (put (kk s) i k0), τ⟩ s i (.shown d)) l (h.to m _)
          simp only [mix, keyOf, E_pure, LC.fill, LC.to, opened_put] at this
          refine Rat.le_trans this (le_of_eq' (E_congr_supp fun k hk => ?_))
          obtain ⟨v, hv, e⟩ := rest_supp hk m.1
          have := e i m.2.2 (by simp only [put_self]; rfl)
          simp only [put_self] at this
          simp only [hv]; rw [if_pos c, E_pure, this]; rfl
        · rw [if_neg c, E_pure]
          refine Rat.le_trans (keep _) (le_of_eq' (E_congr_supp fun k hk => ?_))
          obtain ⟨v, hv, -⟩ := rest_supp hk m.1
          simp only [hv]; rw [if_neg c, E_pure]
      all_goals (simp only [E_pure]; exact keep _)
    case resp i s =>
      cases hs : st s i
      case shown d =>
        have m := h.act s i (by simp [hs])
        simp only []
        by_cases c : ∀ j ∈ hon P s.2.1, (st s j).open = true
        · rw [if_pos c, E_map]
          refine Rat.le_trans (E_mono _ fun r => hf _ (LC.to ⟨some x, a, gv, ap, st, kk, r.2⟩ s i (.done d)) l (h.to m _)) ?_
          simp only [mix, keyOf, E_pure, LC.fill, LC.to, opened_same st s i (.done d) (by rw [hs]; rfl)]
          rw [E_comm]
          refine le_of_eq' (E_congr_supp fun k hk => ?_)
          obtain ⟨v, hv, e⟩ := rest_supp hk m.1
          have t : total S P s.2.1 v d = total S P s.2.1 (kk s) d :=
            congrArg (· + _) (msum_congr fun j hj => by rw [e j hj (c j hj)])
          simp only [hv]; rw [if_pos c, E_map, t, e i m.2.2 (c i m.2.2)]; rfl
        · rw [if_neg c, E_pure]
          refine Rat.le_trans (keep _) (le_of_eq' (E_congr_supp fun k hk => ?_))
          obtain ⟨v, hv, -⟩ := rest_supp hk m.1
          simp only [hv]; rw [if_neg c, E_pure]
      all_goals (simp only [E_pure]; exact keep _)
    all_goals exact keep _

theorem crV_step (f : V → Y) (u : CrSt Pt In X Y HX HY) (q) (G) : ((crV S P Z f uY).sys.step u q).E G =
    ((crD S P Z uY true).sys.step u (match q with
      | .inl h => .inl h | .inr (.inl q) => .inr (.inl (q.under f)) | .inr (.inr z) => .inr (.inr z))).E G := by
  rcases q with h | q | z
  · exact Eq.trans rfl (sys_eq S P Z uY u (.inl h) G)
  · exact Eq.trans rfl (sys_eq S P Z uY u (.inr (.inl (q.under f))) G)
  · exact Eq.trans rfl (sys_eq S P Z uY u (.inr (.inr z)) G)
theorem mix_congr (u : LC Pt In X Y HX HY) (l) {G G' : CrSt Pt In X Y HX HY → Rat} (h : ∀ v, G v = G' v) :
    mix S P u l G = mix S P u l G' := congrArg _ (funext h)

theorem late_cr (f : V → Y) (uY : List HY) (hX : S.uX ≠ []) (hg : S.gen.mass = 1) (hW : ∀ W, P.ok W → W.Nodup) :
    Le 0 (lateC S P Z f uY) (crV S P Z f uY) := by
  let κ : LC Pt In X Y HX HY × List (Sess Pt In) → Dist (CrSt Pt In X Y HX HY) := fun m =>
    (keyOf S m.1.x).bind fun x => (rest S P (opened m.1.st) m.1.kk m.2).map (m.1.fill x)
  have eκ : ∀ u l G, (κ (u, l)).E G = mix S P u l G := fun u l G => (E_bind _ _ _).trans (E_congr _ fun _ => E_map _ _ _)
  refine le_early (R := lateC S P Z f uY) (R' := crV S P Z f uY) κ (fun u m => m.1 = u ∧ InvC P m.1.st m.2)
    (fun u m _ => ?_) (fun g g' hf => ?_) fun u m q h g g' hf => ?_
  · refine mass_bind_supp ?_ fun _ _ => (Unif.map_mass _ _).trans (rest_mass hX)
    cases m.1.x with
    | none => exact hg
    | some x => exact mass_pure _
  · refine le2 (E_pure _ _) (init_cr S P Z uY g') (Rat.le_trans (hf _ (_, []) ⟨rfl, List.nodup_nil, fun _ _ c => absurd rfl c⟩) ?_)
    refine le_of_eq' ((eκ _ _ _).trans (E_congr _ fun x => E_pure _ _))
  · obtain ⟨u, l⟩ := m
    obtain ⟨rfl, h⟩ := h
    have hf' : ∀ a t l, InvC P t.st l → g (a, t) ≤ mix S P t l fun v => g' (a, v) := fun a t l i =>
      Rat.le_trans (hf a t (t, l) ⟨rfl, i⟩) (le_of_eq' (eκ _ _ _))
    refine le2 rfl ((eκ _ _ _).trans (mix_congr S P u l fun v => crV_step S P Z uY f v q g')) ?_
    rcases q with (x | a | i) | q | z | x
    · refine le2 (E_map _ _ _) (mix_congr S P u l fun v => d_hash S P Z uY _ v g' x) ?_
      dsimp only [lateC]; rw [E_map]
      exact Rat.le_trans (E_mono _ fun r => hf' _ { u with τ := r.2 } l h)
        (le_of_eq' (by
          unfold mix
          exact (E_comm (lazy uY u.τ x) (keyOf S u.x) _).trans (E_congr _ fun _ => E_comm (lazy uY u.τ x) (rest S P (opened u.st) u.kk l) _)))
    · exact le2 ((E_map _ _ _).trans (E_pure _ _)) (mix_congr S P u l fun v => d_appr S P Z uY _ v g' a)
        (hf' _ { u with appr := a :: u.appr } l h)
    · exact le2 ((E_map _ _ _).trans (E_pure _ _)) (mix_congr S P u l fun v => d_key S P Z uY _ v g' i) (hf' _ u l h)
    · refine le2 (E_map _ _ _) (mix_congr S P u l fun v => d_net S P Z uY _ v g' _) ?_
      dsimp only [lateC]; rw [E_map]
      exact (early_net S P Z uY hW u l h _ (fun r => g (.inr (.inl r.1), r.2)) (fun r => g' (.inr (.inl r.1), r.2))
          fun a t l i => hf' _ t l i)
    · exact z.elim
    · refine le2 (E_map _ _ _) (mix_congr S P u l fun v => dr_adv S P Z uY _ v g' x) ?_
      dsimp only [lateC]; rw [E_map]
      exact Rat.le_trans (E_mono _ fun r => hf' _ { u with τ := r.2 } l h)
        (le_of_eq' (by
          unfold mix
          exact (E_comm (lazy uY u.τ x) (keyOf S u.x) _).trans (E_congr _ fun _ => E_comm (lazy uY u.τ x) (rest S P (opened u.st) u.kk l) _)))

end Frm.Con

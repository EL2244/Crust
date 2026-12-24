import Frm.PreCall
namespace Frm.Pre
open Skel Skel.Prog Skel.Dist Comp
variable {Pt Pb Pp In X O Out HX HY : Type} {uY : List HY}
  {Γ : Prg Pt Pb In Nat X O HX HY} {F : Two X Pb Pp In Out HX HY} {mk : List Pt → Pp → Pb} {P : Pol Pt} {d n : Nat} {x0 : X}
  {sim : Nat → List Pb → In → Out → Prog HX HY (List O)}
  {e : ESt Pt Pb In Nat X O} {s : PSt Pt Pp X} {τ : Table HX HY} {t : MSt Pt Pb In O} {u : GSt Pt Pp In X HX HY}

theorem hon_step (h : Inv Γ F mk P d n (e, (s, τ)) (t, u)) (q) (f f') (c : Rat) (hc : 0 ≤ c)
    (hf : ∀ a l r, Inv Γ F mk P d n l r → r.2.used = u.used → f (a, l) ≤ f' (a, r) + c) :
    (lHon Γ F mk P x0 n uY (e, (s, τ)) q).E f ≤ (rHon Γ F mk P n uY sim (t, u) q).E f' + c := by
  have hτ : u.τ = τ := h.τ
  cases q with
  | hash x => rw [l_hash, r_hash, hτ]; exact avg hc _ _ _ fun r hr => hf _ _ _ (h.table (Run.lazy_ext hr).2) rfl
  | approve a =>
    rw [l_approve, r_approve]
    exact hf _ _ _ { h with
      appr := congrArg (a :: ·) h.appr
      run := fun g m vs hp => let ⟨x, y⟩ := h.run g m vs hp; ⟨signed_cons a x, y⟩ } rfl
  | key i =>
    have g' : u.given = s.given := h.giv'
    have k' : u.k = s.k := h.k
    rw [l_key, r_key, g', k']
    by_cases c : i ∈ s.given
    · rw [if_pos c, show rd F mk s i 0 = some (F.pub s.k, s.k) from if_pos c]
      have := h.keep 0 (F.pub s.k, s.k) (fun _ => rfl) (fun _ z => by cases z) e.held fun _ z => .inl z
      have e1 : ({ t with held := e.held } : MSt Pt Pb In O) = t := by have : t.held = e.held := h.held; rw [← this]
      rw [e1] at this
      dsimp only; rw [keep_val e.c 0 _ h.c0]
      exact hf _ _ _ this rfl
    · rw [if_neg c, show rd F mk s i 0 = none from if_neg c]; exact hf _ _ _ h rfl

theorem src_step (h : Inv Γ F mk P d n (e, (s, τ)) (t, u)) (q) (f f') (c : Rat) (hc : 0 ≤ c)
    (hf : ∀ a l r, Inv Γ F mk P d n l r → r.2.used = u.used → f (a, l) ≤ f' (a, r) + c) :
    (lAdv Γ F mk P x0 n uY (e, (s, τ)) (.inr q)).E f ≤ (rAdv Γ F mk P n uY sim (t, u) (.inr q)).E f' + c := by
  have hτ : u.τ = τ := h.τ
  have k' : u.k = s.k := h.k
  rcases q with q | x
  · rw [l_src, r_src]
    rcases q with _ | i | ⟨g, W⟩ | ⟨g, i⟩
    · refine Rat.le_trans (le_of_eq' (E_pure _ _)) ?_
      rw [simS, E_getPub, E_ret, k']; exact hf _ _ _ h rfl
    · refine Rat.le_trans (le_of_eq' (E_pure _ _)) ?_
      rw [simS, E_ask, ga_give, E_pure, E_ret]
      exact hf _ _ _ { h with giv := congrArg (i :: ·) h.giv, giv' := congrArg (i :: ·) h.giv' } rfl
    · have w : t.ws g = none ↔ s.slot g = none := by have := h.ws g; dsimp only at this; rw [this]; simp
      rw [simS]
      by_cases c1 : g < n ∧ s.slot g = none
      · have z : u.slot g = none := by have := h.slot g; dsimp only at this; rw [this, c1.2]; rfl
        rw [if_pos ⟨c1.1, w.2 c1.2⟩, E_ask, ga_pre _ _ z, E_map, show F.pre (F.leaf g u.k) = F.pre (F.leaf g s.k) from by rw [k'],
          show (preSrc F mk n).adv s (.new g W) = _ from if_pos c1]
        refine Rat.le_trans (le_of_eq' (E_map _ _ _)) (avg hc _ _ _ fun y hy => ?_)
        simp only [E_ret]
        refine hf _ _ _ ?_ rfl
        · have old : ∀ g' w, s.slot g' = some w → put s.slot g (some (W, y)) g' = some w := fun g' w a => by
            rw [put_ne _ _ fun b => by subst b; rw [c1.2] at a; cases a]; exact a
          exact { h with
            ws := fun g' => by
              by_cases b : g' = g
              · subst b; simp [put]
              · simp only [put_ne _ _ b]; exact h.ws g'
            slot := fun g' => by
              by_cases b : g' = g
              · subst b; simp [put]
              · simp only [put_ne _ _ b]; exact h.slot g'
            supp := fun g' w a => by
              by_cases b : g' = g
              · subst b; simp only [put_self] at a; cases a; exact ⟨c1.1, hy⟩
              · simp only [put_ne _ _ b] at a; exact h.supp g' w a
            c1 := fun g' z a => let ⟨w, b, c⟩ := h.c1 g' z a; ⟨w, old _ _ b, c⟩
            tr := fun g' a b => let ⟨m, vs, w, p1, p2, p3⟩ := h.tr g' a b; ⟨m, vs, w, p1, old _ _ p2, p3⟩ }
      · rw [if_neg fun z => c1 ⟨z.1, w.1 z.2⟩, E_ret, show (preSrc F mk n).adv s (.new g W) = _ from if_neg c1]
        exact Rat.le_trans (le_of_eq' (E_pure _ _)) (hf _ _ _ h rfl)
    · have w : (∃ w, t.ws g = some w ∧ i ∈ w.1) ↔ ∃ z, s.slot g = some z ∧ i ∈ z.1 := by
        have := h.ws g; dsimp only at this; rw [this]; cases s.slot g <;> simp
      rw [simS]
      by_cases c1 : ∃ z, s.slot g = some z ∧ i ∈ z.1
      · rw [if_pos (w.2 c1), E_ret, show (preSrc F mk n).adv s (.hand g i) = _ from if_pos c1]
        exact Rat.le_trans (le_of_eq' (E_pure _ _)) (hf _ _ _ { h with handed := congrArg ((g, i) :: ·) h.handed } rfl)
      · rw [if_neg (mt w.1 c1), E_ret, show (preSrc F mk n).adv s (.hand g i) = _ from if_neg c1]
        exact Rat.le_trans (le_of_eq' (E_pure _ _)) (hf _ _ _ h rfl)
  · rw [l_orc, r_orc, hτ]; exact avg hc _ _ _ fun r hr => hf _ _ _ (h.table (Run.lazy_ext hr).2) rfl

theorem hold_step (h : Inv Γ F mk P d n (e, (s, τ)) (t, u)) (i g) (f : _ → Rat) (f' : _ → Rat) (c : Rat)
    (hf : ∀ a l r, Inv Γ F mk P d n l r → r.2.used = u.used → f (a, l) ≤ f' (a, r) + c) :
    (lAdv Γ F mk P x0 n uY (e, (s, τ)) (.inl (.hold i g))).E f ≤ (rAdv Γ F mk P n uY sim (t, u) (.inl (.hold i g))).E f' + c := by
  have k' : u.k = s.k := h.k
  have hh : t.held = e.held := h.held
  rw [l_net, r_net]
  refine Rat.le_trans (le_of_eq' ((E_run_map _ _ _ _ _).trans (E_read _ _ _ _ _ _))) ?_
  cases g with
  | zero =>
    have g' : t.given = s.given := h.giv
    rw [simE, g']
    by_cases c1 : i ∈ s.given
    · rw [if_pos c1, show rd F mk s i 0 = some (F.pub s.k, s.k) from if_pos c1, E_getPub, E_ret, k', hh]
      simp only [keep_val e.c 0 _ h.c0, Option.map, Option.isSome, if_true]; rw [← g']
      exact hf _ _ _ (h.keep 0 _ (fun _ => rfl) (fun _ z => by cases z) _ fun _ z =>
        (List.mem_cons.1 z).symm.imp id fun a => by rw [a]) rfl
    · rw [if_neg c1, show rd F mk s i 0 = none from if_neg c1, E_ret]; exact hf _ _ _ h rfl
  | succ g =>
    have g' : t.handed = s.handed := h.handed
    have w : t.ws g = (s.slot g).map fun z => (z.1, mk z.1 z.2.1) := h.ws g
    rw [simE, g', w]
    by_cases c1 : (g, i) ∈ s.handed
    · rw [if_pos c1, show rd F mk s i (g + 1) = (s.slot g).map fun z => (mk z.1 z.2.1, z.2.2) from if_pos c1]
      cases hz : s.slot g with
      | none => simp only [Option.map, E_ret]; exact hf _ _ _ h rfl
      | some z =>
        have kv : e.c.keep (g + 1) (mk z.1 z.2.1, z.2.2) (g + 1) = some (mk z.1 z.2.1, z.2.2) := keep_val _ _ _ fun y hy => by
          obtain ⟨w', a, b⟩ := h.c1 g y hy
          have : s.slot g = some w' := a
          rw [hz] at this; cases this; exact b
        simp only [Option.map, kv, Option.isSome, if_true]
        rw [E_ret, hh, ← g']
        exact hf _ _ _ (h.keep (g + 1) _ (fun a => by cases a) (fun g2 a => by cases a; exact ⟨z, hz, rfl⟩) _ fun _ z =>
          (List.mem_cons.1 z).symm.imp id fun a => by rw [a]) rfl
    · rw [if_neg c1, show rd F mk s i (g + 1) = none from if_neg c1]
      simp only [E_ret]; exact hf _ _ _ h rfl

end Frm.Pre

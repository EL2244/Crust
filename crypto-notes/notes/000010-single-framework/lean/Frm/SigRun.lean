import Frm.SigInv
namespace Frm.Sig
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind
section generic
variable {H B A C H' B' N D HX HY β : Type} (π : Proto H' B' N D (H ⊕ HX) (B ⊕ HY)) (R : Res H B A C) (uY : List HY)
  (t : π.τ) (s : R.σ) (τ : Table HX HY)
theorem g_hon (h : H') (G) : ((π.on (R.par (oracle uY))).sys.step (t, (s, τ)) (.inl h)).E G =
    ((π.hon t h).run (R.par (oracle uY)).hon (s, τ)).E fun r => G (.inl r.1.1, (r.1.2, r.2)) :=
  (E_map _ _ _).trans (E_wrap _ _ _ _ _ _)
theorem g_net (n : N) (G) : ((π.on (R.par (oracle uY))).sys.step (t, (s, τ)) (.inr (.inl n))).E G =
    ((π.net t n).run (R.par (oracle uY)).hon (s, τ)).E fun r => G (.inr (.inl r.1.1), (r.1.2, r.2)) := by
  show (Dist.map (fun r => (Sum.inr r.1, r.2)) (Dist.map (fun r => (Sum.inl r.1, r.2))
      (wrap π.net (R.par (oracle uY)).hon (t, (s, τ)) n))).E G = _
  rw [E_map, E_map, E_wrap]
theorem g_src (a : A) (G) : ((π.on (R.par (oracle uY))).sys.step (t, (s, τ)) (.inr (.inr (.inl a)))).E G =
    (R.adv s a).E fun r => G (.inr (.inr (.inl r.1)), (t, (r.2, τ))) := by
  show (Dist.map (fun r => (Sum.inr r.1, r.2)) (Dist.map (fun r => (Sum.inr r.1, (t, r.2)))
      (Dist.map (fun r : C × R.σ => ((.inl r.1 : C ⊕ HY), (r.2, τ))) (R.adv s a)))).E G = _
  exact (E_map _ _ _).trans ((E_map _ _ _).trans (E_map _ _ _))
theorem g_hash (x : HX) (G) : ((π.on (R.par (oracle uY))).sys.step (t, (s, τ)) (.inr (.inr (.inr x)))).E G =
    (lazy uY τ x).E fun r => G (.inr (.inr (.inr r.1)), (t, (s, r.2))) := by
  show (Dist.map (fun r => (Sum.inr r.1, r.2)) (Dist.map (fun r => (Sum.inr r.1, (t, r.2)))
      (Dist.map (fun r : HY × Table HX HY => ((.inr r.1 : C ⊕ HY), (s, r.2))) (lazy uY τ x)))).E G = _
  exact (E_map _ _ _).trans ((E_map _ _ _).trans (E_map _ _ _))
theorem g_inL (U : Prog H B β) (G) : ((inL U).run (R.par (oracle uY)).hon (s, τ)).E G = (U.run R.hon s).E fun r => G (r.1, (r.2, τ)) :=
  E_inL (st := (R.par (oracle uY)).hon) (fun s => (s, τ)) (fun _ _ _ => E_map _ _ _) U s G
theorem g_inR (U : Prog HX HY β) (G) : ((inR U).run (R.par (oracle uY)).hon (s, τ)).E G =
    (U.run (lazy uY) τ).E fun r => G (r.1, (s, r.2)) :=
  E_inR (st := (R.par (oracle uY)).hon) (s1 := lazy uY) (fun τ => (s, τ)) (fun _ _ _ => E_map _ _ _) U τ G
end generic
theorem run_eq {σ Q A β : Type} {st : Step σ Q A} {U V : Prog Q A β} (h : U = V) (s : σ) (G) : (U.run st s).E G = (V.run st s).E G :=
  h ▸ rfl
section ex
variable {Pt Pb In Sl X O HX HY : Type} (Γ : Prg Pt Pb In Sl X O HX HY) (P : Pol Pt) (x0 : X) (s : ESt Pt Pb In Sl X O) (a : Sl) (m : In)
theorem ex_none (h : s.ph (Γ.name a m) = none) : (exec Γ P x0).net s (.opn a m) = .ret (.val none, s) := by simp only [exec, h]
theorem ex_some {m' vs p} (h : s.ph (Γ.name a m) = some (m', vs)) (h' : pubs s.c (Γ.G a) = some p) :
    (exec Γ P x0).net s (.opn a m) = (inR (Γ.next a p m' vs).prog).map fun o => match o with
      | some φ => (.val (some (φ (s.c.val x0))), { s with ph := put s.ph (Γ.name a m) (some (m', vs ++ [φ (s.c.val x0)])) })
      | none => (.val none, s) := by simp only [exec, h, h']; rfl
end ex

variable {K X Y In HX HY Pt : Type} [CommRing K] [Mod K X] [Mod K Y] (S : Sigma K X Y In HX HY)
  (P : Pol Pt) (uY : List HY) (n : Nat)
noncomputable def stL : Step (LSt Pt X Y In HX HY) (Qy Pt In HX) (An Pt X Y In HY) := (idl S (seeded S) P uY even n).sys.step
noncomputable def stR (y : Y) : Step (BSt Pt X Y In HX HY × Table HX HY) (Qy Pt In HX) (An Pt X Y In HY) :=
  wrap (implB S P uY n y) (lazy uY)
variable (p : PP Pt X Y In HX HY) (ks : List X) (G : An Pt X Y In HY × LSt Pt X Y In HX HY → Rat)

theorem read_eq (i : Pt) (g : Nat) (F) : ((read1 (cacheL S p ks) i g).run (src S even n).hon (mkL S p ks).2.1).E F =
    if p.b.has i g then F ((some (pubL S p ks g), cacheL S { p with fl := put p.fl g true } ks), (mkL S p ks).2.1)
    else F ((none, cacheL S p ks), (mkL S p ks).2.1) := by
  have e : cacheL S { p with fl := put p.fl g true } ks g = some (pubL S p ks g, valL (K := K) p ks g) := by
    simp only [cacheL, put_self]; cases g <;> rfl
  refine (E_ask _ _ _ _ _).trans ((E_pure _ _).trans ?_)
  cases g with
  | zero =>
    by_cases c : i ∈ p.b.given
    · have := keep_eq (S := S) (p := p) ks 0
      simp only [mkL, BSt.has, c, if_true, pubL, valL] at this e ⊢; rw [this, e]; exact E_ret _ _ _ _
    · simp only [mkL, BSt.has, c, if_false]; exact E_ret _ _ _ _
  | succ g =>
    by_cases c : (g, i) ∈ p.b.hand
    · have := keep_eq (S := S) (p := p) ks (g + 1)
      simp only [mkL, BSt.has, c, if_true, pubL, valL] at this e ⊢; rw [this, e]; exact E_ret _ _ _ _
    · simp only [mkL, BSt.has, c, if_false]; exact E_ret _ _ _ _

theorem l_key (i : Pt) : (stL S P uY n (mkL S p ks) (.inl (.key i))).E G = if i ∈ p.b.given then
    G (.inl (.key (some (.key (S.φ p.x)))), mkL S { p with fl := put p.fl 0 true } ks) else G (.inl (.key none), mkL S p ks) := by
  refine (g_hon _ _ _ _ _ _ _ _).trans ((E_run_map _ _ _ _ _).trans ((g_inL _ _ _ _ _ _).trans ((read_eq S n p ks i 0 _).trans ?_)))
  by_cases c : i ∈ p.b.given
  · rw [if_pos (show p.b.has i 0 from c), if_pos c]; rfl
  · rw [if_neg (show ¬ p.b.has i 0 from c), if_neg c]; rfl
theorem l_hold (i : Pt) (g : Nat) : (stL S P uY n (mkL S p ks) (.inr (.inl (.hold i g)))).E G = if p.b.has i g then
    G (.inr (.inl (.pub (some (pubL S p ks g)))), mkL S { p with fl := put p.fl g true, b := { p.b with held := (i, g) :: p.b.held } } ks)
    else G (.inr (.inl (.pub none)), mkL S p ks) := by
  refine (g_net _ _ _ _ _ _ _ _).trans ((E_run_map _ _ _ _ _).trans ((g_inL _ _ _ _ _ _).trans ((read_eq S n p ks i g _).trans ?_)))
  split <;> rfl
theorem l_hash (x : HX) : (stL S P uY n (mkL S p ks) (.inl (.hash x))).E G =
    (lazy uY p.b.τ x).E fun r => G (.inl (.y r.1), mkL S { p with b := { p.b with τ := r.2 } } ks) :=
  (g_hon _ _ _ _ _ _ _ _).trans ((E_run_map _ _ _ _ _).trans ((g_inR _ _ _ _ _ _).trans (E_call _ _ _ _)))
theorem l_hash' (x : HX) : (stL S P uY n (mkL S p ks) (.inr (.inr (.inr x)))).E G =
    (lazy uY p.b.τ x).E fun r => G (.inr (.inr (.inr r.1)), mkL S { p with b := { p.b with τ := r.2 } } ks) := g_hash _ _ _ _ _ _ _ _
theorem l_approve (a) : (stL S P uY n (mkL S p ks) (.inl (.approve a))).E G =
    G (.inl .unit, mkL S { p with b := { p.b with appr := a :: p.b.appr } } ks) := (g_hon _ _ _ _ _ _ _ _).trans (E_ret _ _ _ _)
theorem l_appr : (stL S P uY n (mkL S p ks) (.inr (.inl .appr))).E G = G (.inr (.inl (.appr p.b.appr)), mkL S p ks) :=
  (g_net _ _ _ _ _ _ _ _).trans (E_ret _ _ _ _)
theorem l_bind (a : Nat) (m : In) : (stL S P uY n (mkL S p ks) (.inr (.inl (.bind a m)))).E G =
    if p.b.ph (a, none) = none ∧ (mkL S p ks).1.Ready (seeded S) P a m then
      G (.inr (.inl (.bit true)), mkL S { p with b := { p.b with ph := put p.b.ph (a, none) (some (m, [])) } } ks)
    else G (.inr (.inl (.bit false)), mkL S p ks) := by
  refine (g_net _ _ _ _ _ _ _ _).trans ?_
  by_cases c : p.b.ph (a, none) = none ∧ (mkL S p ks).1.Ready (seeded S) P a m
  · rw [if_pos c]; exact (run_eq (if_pos c) _ _).trans (E_ret _ _ _ _)
  · rw [if_neg c]; exact (run_eq (if_neg c) _ _).trans (E_ret _ _ _ _)
theorem l_src (q : SA Pt) : (stL S P uY n (mkL S p ks) (.inr (.inr (.inl q)))).E G =
    ((src S even n).adv (mkL S p ks).2.1 q).E fun r => G (.inr (.inr (.inl r.1)), ((mkL S p ks).1, (r.2, p.b.τ))) :=
  g_src _ _ _ _ _ _ _ _
theorem l_opn_none (a : Nat) (m : In) (h : p.b.ph (a, none) = none) :
    (stL S P uY n (mkL S p ks) (.inr (.inl (.opn a m)))).E G = G (.inr (.inl (.val none)), mkL S p ks) := by
  refine (g_net _ _ _ _ _ _ _ _).trans ?_
  exact (run_eq (ex_none (seeded S) P 0 (mkL S p ks).1 a m h) _ _).trans (E_ret _ _ _ _)
theorem l_opn (a : Nat) (m m' : In) (vs) (h : p.b.ph (a, none) = some (m', vs)) (f0 : p.fl 0 = true) (f1 : p.fl (2 * a + 1) = true)
    (f2 : p.fl (2 * a + 2) = true) : (stL S P uY n (mkL S p ks) (.inr (.inl (.opn a m)))).E G =
    (((seeded S).next a [pubL S p ks 0, pubL S p ks (2 * a + 1), pubL S p ks (2 * a + 2)] m' vs).prog.run (lazy uY) p.b.τ).E fun r =>
      match r.1 with
      | some φ => G (.inr (.inl (.val (some (φ ((cacheL S p ks).val 0))))), mkL S { p with b :=
          { p.b with τ := r.2, ph := put p.b.ph (a, none) (some (m', vs ++ [φ ((cacheL S p ks).val 0)])) } } ks)
      | none => G (.inr (.inl (.val none)), mkL S { p with b := { p.b with τ := r.2 } } ks) := by
  refine (g_net _ _ _ _ _ _ _ _).trans ?_
  have e1 : p.b.ph ((seeded (Pt := Pt) S).name a m) = some (m', vs) := h
  have e2 : pubs (cacheL S p ks) ((seeded (Pt := Pt) S).G a) = some [pubL S p ks 0, pubL S p ks (2 * a + 1), pubL S p ks (2 * a + 2)] := by
    simp [seeded, pubs, cacheL, f0, f1, f2]
  refine (run_eq (ex_some (seeded S) P 0 (mkL S p ks).1 a m e1 e2) _ _).trans ?_
  refine (E_run_map _ _ _ _ _).trans ((g_inR _ _ _ _ _ _).trans (E_congr _ fun r => ?_))
  obtain ⟨o, τ⟩ := r
  cases o <;> rfl
theorem val_eq {g : Nat} (h : p.fl g = true) : (cacheL S p ks).val 0 g = valL (K := K) p ks g := by simp [Cache.val, cacheL, h]

end Frm.Sig

import Frm.MacBare
namespace Frm.Mac
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind Frm.Lss
variable {Pt R K Pb L X O A C σ : Type} [CommRing K] [Mod K X] [Mod K O]

abbrev YH (Pt : Type) := (Pt × Nat) ⊕ Pt
abbrev YB (Pt R K Pb X : Type) := Option (Pb × Hold Pt R X) ⊕ (Pt → Nat → K)
def wipe1 (K : Type) [CommRing K] [Mod K X] (b : Bool) (o : Option (Pb × Hold Pt R X)) : Option (Pb × Hold Pt R X) :=
  if b then o.map fun z => (z.1, hold0 K) else o
def wipe (cor : Pt → Bool) : YH Pt → YB Pt R K Pb X → YB Pt R K Pb X
  | .inl q, .inl o => .inl (wipe1 K (cor q.1) o)
  | .inr j, .inr a => .inr (if cor j then fun _ _ => 0 else a)
  | _, b => b
/-- The source Y of shares with MACs, in which the honest interface gives only public data for corrupt parties. -/
@[reducible] def blank (cor : Pt → Bool) (Y : Res (YH Pt) (YB Pt R K Pb X) A C) : Res (YH Pt) (YB Pt R K Pb X) A C :=
  ⟨Y.σ, Y.init, fun s q => (Y.hon s q).map fun r => (wipe cor q r.1, r.2), Y.adv⟩

def wst (cor : Pt → Bool) (st : Step σ (YH Pt) (YB Pt R K Pb X)) : Step σ (YH Pt) (YB Pt R K Pb X) :=
  fun s q => (st s q).map fun r => (wipe cor q r.1, r.2)
def wc (K : Type) [CommRing K] [Mod K X] (b : Bool) (c : Cache Pb (Hold Pt R X)) : Cache Pb (Hold Pt R X) := fun g => wipe1 K b (c g)
def wp (K : Type) [CommRing K] [Mod K X] (cor : Pt → Bool) (ps : Pt → St Pt R Pb L X O) : Pt → St Pt R Pb L X O :=
  fun j => { ps j with sh := wc K (cor j) (ps j).sh }
variable {cor : Pt → Bool} (st : Step σ (YH Pt) (YB Pt R K Pb X))
theorem wc_false (c : Cache Pb (Hold Pt R X)) : wc K false c = c := rfl
theorem wc_keep (c : Cache Pb (Hold Pt R X)) (g x) : (wc K true c).keep g (x.1, hold0 K) = wc K true (c.keep g x) := by
  funext a
  unfold Cache.keep
  by_cases h : (c g).isSome <;> by_cases e : a = g <;> simp [wc, wipe1, h, e, put]
theorem wipe_read (c : Cache Pb (Hold Pt R X)) (i g s G) : ((inL (read1 (wc K (cor i) c) i g)).run (wst cor st) s).E G =
    ((inL (read1 c i g)).run st s).E fun r => G ((r.1.1, wc K (cor i) r.1.2), r.2) := by
  simp only [read1, inL, E_ask, wst, E_map]
  refine E_congr _ fun r => ?_
  rcases r with ⟨(_ | x) | a, t⟩
  · simp only [wipe, wipe1, Option.map_none, ite_self, inL, E_ret]
  · cases h : cor i with
    | false => simp only [wipe, wipe1, h, Bool.false_eq_true, if_false, inL, E_ret, wc_false]
    | true =>
      simp only [wipe, wipe1, h, if_true, Option.map_some, inL, E_ret, wc_keep]
      simp only [wc, wipe1, if_true, Option.map_map]; rfl
  · simp only [wipe, E_run_fail]
theorem wipe_readAll {i : Pt} (h : cor i = false) (l : List Nat) : ∀ (c : Cache Pb (Hold Pt R X)) s G,
    ((inL (readAll i l c)).run (wst cor st) s).E G = ((inL (readAll i l c)).run st s).E G := by
  have ib : ∀ {α β : Type} (P : SP Pt Pb (Hold Pt R X) α) (f : α → SP Pt Pb (Hold Pt R X) β),
      (inL (P.bind f) : Prog (YH Pt) (YB Pt R K Pb X) β) = (inL P).bind fun x => inL (f x) := fun P f => by
    induction P with
    | ret x => rfl
    | ask q k ih => simp only [Prog.bind, inL]; congr 1; funext a; cases a with
      | inl y => exact ih y
      | inr y => simp only [Prog.fail, Prog.bind]; congr 1; funext e; exact e.elim
    | coin d k ih => simp only [Prog.bind, inL, ih]
  induction l with
  | nil => intro c s G; rfl
  | cons g l ih =>
    intro c s G
    have := wipe_read (cor := cor) st c i g s
    rw [h] at this
    simp only [readAll, ib, E_run_bind, wc_false] at this ⊢
    rw [this]
    exact E_congr _ fun r => by split; exact ih _ _ _; rfl
omit [Mod K O] in
theorem wp_put (ps : Pt → St Pt R Pb L X O) (i t) : wp K cor (put ps i t) = put (wp K cor ps) i { t with sh := wc K (cor i) t.sh } := by
  funext j; by_cases e : j = i
  · subst e; simp only [wp, put_self]
  · simp only [wp, put_ne _ _ e]
omit [Mod K O] in
theorem wp_hon (ps : Pt → St Pt R Pb L X O) {i} (h : cor i = false) : wp K cor ps i = ps i := by simp only [wp, h, wc_false]

variable (S : Par Pt R K) (B : BoxPar Pt X O) (lam : Nat) (V : Req Pt L X O → Prop)
theorem wipe_hon (n ps s) (T : List (Pt × Msg Pt R L X O)) (q G) :
    (wrap (paH S B) (both (wst B.cor st) (tgH B.cor)) ((n, wp K B.cor ps), s, T) q).E G =
    (wrap (paH S B) (both st (tgH B.cor)) ((n, ps), s, T) q).E fun r => G (r.1, (r.2.1.1, wp K B.cor r.2.1.2), r.2.2) := by
  cases q with
  | info i g =>
    simp only [wrap, paH, onCall, who, E_map, E_run_map, E_bothL, wp_put]
    exact wipe_read st _ i g s _
  | opn i r =>
    simp only [wrap, paH, onCall, who, E_map, E_run_map]
    split
    · rename_i ok
      simp only [E_run_bind, E_bothL, wp_hon ps ok.1, wipe_readAll st ok.1]
      refine E_congr _ fun x => ?_
      split
      · simp only [E_run_map, E_bothR, wp_put, ok.1, wc_false]
      · simp only [E_ret, wp_put, ok.1, wc_false]
    · simp only [E_ret, put_id]
  | get i r => simp only [wrap, paH, onCall, who, E_map, E_run_map, E_ret, put_id]; rfl
theorem wipe_net (n ps s) (T : List (Pt × Msg Pt R L X O)) (q G) :
    (wrap (paV S B lam V) (both (wst B.cor st) (tgH B.cor)) ((n, wp K B.cor ps), s, T) q).E G =
    (wrap (paV S B lam V) (both st (tgH B.cor)) ((n, ps), s, T) q).E fun r => G (r.1, (r.2.1.1, wp K B.cor r.2.1.2), r.2.2) := by
  simp only [wrap, paV, paN, E_map]
  split
  · split
    · simp only [E_run_fail]
    · split
      · simp only [E_ret]
      · rename_i h
        have h : B.cor q.1 = false := by simpa using h
        simp only [E_run_map, onList, E_run_bind, E_bothL, wp_hon ps h, call, inR, E_ask, wst, E_map]
        refine E_congr _ fun r => ?_
        rcases r with ⟨o | a, t⟩
        · simp only [wipe, E_run_fail]
        · simp only [wipe, h, Bool.false_eq_true, if_false, inR, E_ret]
          split
          · simp only [E_run_map, E_bothR, E_checkEach, wp_put, h, wc_false]
          · simp only [E_ret, wp_put, h, wc_false]
  · simp only [E_ret]

/-- **The parties do not use the holdings of corrupt parties**: the MPC layer on Y and on blank Y are the same system. -/
theorem engineV_blank (n : Nat) (Y : Res (YH Pt) (YB Pt R K Pb X) A C) :
    Le 0 (engineV S B lam n V Y) (engineV S B lam n V (blank B.cor Y)) ∧
    Le 0 (engineV S B lam n V (blank B.cor Y)) (engineV S B lam n V Y) := by
  have e : ∀ Y : Res (YH Pt) (YB Pt R K Pb X) A C, (engineV S B lam n V Y).hon = wrap (paH S B) (both Y.hon (tgH B.cor)) ∧
      (engineV S B lam n V Y).adv = onAdv (paV S B lam V) (both Y.hon (tgH B.cor)) (both Y.adv tgA) := fun Y =>
    ⟨congrArg (wrap (paH S B)) (par_hon _ _), (on_adv _ _).trans (by rw [par_hon, par_adv]; rfl)⟩
  let φ : (engineV S B lam n V Y).σ → (engineV S B lam n V (blank B.cor Y)).σ := fun s => ((s.1.1, wp K B.cor s.1.2), s.2)
  have i : ∀ G, (engineV S B lam n V (blank B.cor Y)).init.E G = (engineV S B lam n V Y).init.E fun s => G (φ s) := fun G => by
    refine (E_map _ _ _).trans ((E_congr _ fun s => congrArg G ?_).trans (E_map _ _ fun s => G (φ s)).symm)
    exact congrArg (fun x => ((n, x), s)) (funext fun j => by
      simp only [wp]; congr 1; funext g; simp only [wc, wipe1]; split <;> rfl)
  have h : ∀ s q G, ((engineV S B lam n V (blank B.cor Y)).hon (φ s) q).E G =
      ((engineV S B lam n V Y).hon s q).E fun r => G (r.1, φ r.2) := fun s q G => by
    rw [(e _).1, (e _).1]; exact wipe_hon Y.hon S B _ _ _ _ q G
  have a : ∀ s q G, ((engineV S B lam n V (blank B.cor Y)).adv (φ s) q).E G =
      ((engineV S B lam n V Y).adv s q).E fun r => G (r.1, φ r.2) := fun s q G => by
    rw [(e _).2, (e _).2]
    cases q with
    | inl q => refine (E_map _ _ _).trans ((wipe_net Y.hon S B lam V _ _ _ _ q _).trans (Eq.symm ?_)); exact E_map _ _ _
    | inr q => refine (E_map _ _ _).trans (Eq.symm ?_); exact E_map _ _ _
  exact ⟨Le.of_map φ i h a, Le.of_map' φ i h a⟩
theorem engineV_all (n : Nat) (Y : Res (YH Pt) (YB Pt R K Pb X) A C) :
    engineV (L := L) S B lam n (fun _ => True) Y = engine S B lam n Y := by
  have : partiesV (L := L) (Pb := Pb) S B lam n (fun _ => True) = parties S B lam n := by
    unfold partiesV parties; congr 1; funext s q; simp only [paV, if_true]; rfl
  unfold engineV engine; rw [this]

end Frm.Mac

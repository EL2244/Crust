import Frm.DlMacServe
import Frm.LssServeBare
namespace Frm.Mac
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind Frm.Lss
set_option linter.unusedSectionVars false
variable {Pt R K Pb L X O A C A' C' : Type} [CommRing K] [Mod K X] [Mod K O]

/-- Openings behind a network that delivers the requests in V, with at most n deliveries, and only learns the value of the others. -/
noncomputable def fairV (B : BoxPar Pt X O) (V : Req Pt L X O → Prop) (n : Nat) :
    Proto (BH Pt L X O) (BB Pb O) (Req Pt L X O) O (Pt × Nat) (Option (Pb × X)) :=
  ⟨_, (⟨fun _ => none, [], []⟩, 0), fairH B, fun s r =>
    if honest B.cor r.W ≠ [] ∧ (∀ j ∈ honest B.cor r.W, s.1.Asked j r) ∧ s.2 + (getters B.cor V r).length ≤ n then
      .ret (r.fn (s.1.c.val B.x0), ({ s.1 with allowed := (getters B.cor V r).map (·, r) ++ s.1.allowed }, s.2 + (getters B.cor V r).length))
    else Prog.fail⟩
noncomputable def relayStepV (S : Par Pt R K) (cor : Pt → Bool) (V : Req Pt L X O → Prop)
    (own : Req Pt L X O → Prog A' C' (Pt → (R → O) × Tri Pt R O)) (pass : A → Prog A' C' C) (_ : Unit) :
    Req Pt L X O ⊕ A → Prog (EA Pt R L X O A') (EC Pt R L X O C') ((O ⊕ C) × Unit)
  | .inl r => (inR (inR (call ()))).bind fun T => (inR (inL (own r))).bind fun w =>
      let e := fun j => if cor j then w j else (posted T j r).getD (w j)
      match honest cor r.W with
      | [] => Prog.fail
      | i :: _ => (deliver r e (getters cor V r)).map fun _ => (.inl (S.value (S.com i) r.W fun j => (e j).1), ())
  | .inr a => (inR (inL (pass a))).map fun c => (.inr c, ())
/-- The honest network delivers the lists of the checked requests, and takes the value of each request from its list. -/
noncomputable def relayV (S : Par Pt R K) (cor : Pt → Bool) (V : Req Pt L X O → Prop)
    (own : Req Pt L X O → Prog A' C' (Pt → (R → O) × Tri Pt R O)) (pass : A → Prog A' C' C) :
    Simu (Req Pt L X O ⊕ A) (O ⊕ C) (EA Pt R L X O A') (EC Pt R L X O C') := ⟨Unit, (), relayStepV S cor V own pass⟩

variable {S : Par Pt R K} {B : BoxPar Pt X O} {lam : Nat} {V : Req Pt L X O → Prop}
theorem deliver_V {σ : Type} (st : Step σ (MH Pt R L X O) (MB Pt R K Pb X)) (ad) {r : Req Pt L X O} (h : V r) (e) : ∀ (l : List Pt) s G,
    ((deliver (A' := A') (C' := C') r e l).run (onAdv (paV S B lam V) st ad) s).E G = ((deliver r e l).run (onAdv (paN S B lam) st ad) s).E G
  | [], _, _ => rfl
  | i :: l, s, G => by
    simp only [deliver, E_run_bind, deliver_V st ad h e l, E_ask, onAdv, wrap, paV, h, if_true, E_ret]
variable {Z : Src Pt Pb X A C} {Y : Res ((Pt × Nat) ⊕ Pt) (Option (Pb × Hold Pt R X) ⊕ (Pt → Nat → K)) A' C'}
  {own : Req Pt L X O → Prog A' C' (Pt → (R → O) × Tri Pt R O)} {pass : A → Prog A' C' C} (D : Gives S B.cor B.x0 Z Y own pass)
theorem serveV_net (hS : S.Hides B.cor) (hQ : Sets S B.Q) {n} (s s') (r : Req Pt L X O) (h : Link D n s s') (f : _ → Rat)
    (f' : _ → Rat) (hf : ∀ a t t', Link D n t t' → f (a, t) ≤ f' (.inl a, t')) (h0 : ∀ r, 0 ≤ f' r) :
    ((((fairV (Pb := Pb) B V n).net s.1 r).run Z.hon s.2).E fun r => f (r.1.1, (r.1.2, r.2))) ≤
      ((relayStepV S B.cor V own pass () (.inl r)).run (onAdv (paV S B lam V) (both Y.hon (tgH B.cor)) (both Y.adv tgA)) s').E
        fun r => f' (r.1.1, r.2) := by
  obtain ⟨⟨m, ps⟩, y, T⟩ := s'
  obtain ⟨⟨b, u⟩, z⟩ := s
  obtain ⟨e, ω, v, sv, j, h⟩ := h
  dsimp only at e j h
  simp only [fairV]
  split
  case isFalse => rw [E_run_fail]; exact E_nonneg _ fun _ => h0 _
  rename_i ok
  obtain ⟨ne, all, cap⟩ := ok
  have mem : ∀ i, i ∈ honest B.cor r.W ↔ i ∈ r.W ∧ B.cor i = false := fun i => by simp [honest]
  have all' : ∀ i ∈ r.W, B.cor i = false → b.Asked i r := fun i a o => all i ((mem i).2 ⟨a, o⟩)
  cases hV : honest B.cor r.W with
  | nil => exact absurd hV ne
  | cons i l =>
    have hi := (mem i).1 (hV ▸ List.mem_cons_self ..)
    obtain ⟨w0, lg⟩ := all' i hi.1 hi.2
    obtain ⟨lin, -, q, held, -⟩ := h.log _ lg
    obtain ⟨k, hk, -⟩ := hQ _ q
    obtain ⟨w, ew, hw⟩ := D.own ω b.c v z y r j lin fun g hg j' hj' => by
      have := h.core.held i g (held g hg)
      exact ⟨this.1, by rw [hk j' hj', ← hk i hi.1]; exact this.2.1⟩
    have he : True' S B.cor sv r (r.fn (b.c.val B.x0)) fun j => if B.cor j then w j else (posted T j r).getD (w j) := fun j' hj' => by
      cases o : B.cor j' with
      | true =>
        refine ⟨nofun, fun k' hk' => ?_⟩
        simp only [o, if_true, tru, hS j' o k' hk', Mod.zero_smul, madd_zero, visE, visM, ← h.core.link]
        exact hw j' hj' o k' hk'
      | false =>
        obtain ⟨m', e1, e2⟩ := h.posted (all' j' hj' o)
        simp only [o, Bool.false_eq_true, if_false, e1, Option.getD_some]
        exact ⟨fun _ => trivial, fun k' hk' => ⟨by simp only [tE, hk', if_true], e2 k' hk'⟩⟩
    have val := (h.passes hS (fun x _ e => hQ _ (e ▸ x)) (h.simOk (lam := lam) hS hQ he all' hi.1 hi.2)).2
    dsimp only at val
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + (getters B.cor V r).length := ⟨m - (getters B.cor V r).length, by omega⟩
    obtain ⟨ps', h', e'⟩ := E_deliver (lam := lam) Y.hon Y.adv hS hQ (fun i _ => D.key _ y i j) he all' h (getters B.cor V r) m'
      fun i a => by unfold getters at a; split at a; exact (mem i).1 a; cases a
    have e'' : ∀ G, ((deliver r (fun j => if B.cor j then w j else (posted T j r).getD (w j)) (getters B.cor V r)).run
        (onAdv (paV S B lam V) (both Y.hon (tgH B.cor)) (both Y.adv tgA)) ((m' + (getters B.cor V r).length, ps), (y, T))).E G =
        G ((), ((m', ps'), (y, T))) := fun G => by
      by_cases x : V r
      · rw [deliver_V _ _ x, e']
      · rw [← e' G]; simp only [getters, x, if_false, deliver, E_ret]
    simp only [relayStepV, E_ret, E_run_bind, E_onAdvR, E_bothR, E_bothL, E_call, tgA, E_pure, ew, hV, E_run_map, e'', val]
    exact hf _ _ _ ⟨by dsimp only; omega, ω, v, sv, j, h'⟩
include D in
/-- **MAC openings with unchecked openings serve.** Below the cap, checked requests are delivered, and the true opening shares of
any request give its value, with any members corrupt. -/
theorem mixed_serves (hS : S.Hides B.cor) (hQ : Sets S B.Q) (hL : Linear K B) (n : Nat) :
    Realizes 0 ((fairV B V n).on Z) (relayV S B.cor V own pass) (engineV S B lam n V Y) := by
  have ea : (engineV S B lam n V Y).adv = onAdv (paV S B lam V) (both Y.hon (tgH B.cor)) (both Y.adv tgA) := by
    refine (on_adv _ _).trans ?_
    rw [par_hon, par_adv]; rfl
  have eh : (engineV S B lam n V Y).hon = wrap (paH S B) (both Y.hon (tgH B.cor)) := by
    show wrap _ (Y.par _).hon = _
    rw [par_hon]; rfl
  refine Le.of_sim (R' := (relayV S B.cor V own pass).on (engineV S B lam n V Y)) (fun s s' => Link D n s s'.2) (fun f f' hf _ => ?_)
    (fun s s' q h f f' hf h0 => ?_) fun s s' q h f f' hf h0 => ?_
  · refine Rat.le_trans (le_of_eq' (E_map _ _ _)) (Rat.le_trans (D.init _ (fun y => f' ((), (n, fun _ => {}), y, []))
      fun ω v s y j => hf _ _ ⟨rfl, ω, v, v, j, Inv.start v⟩) (le_of_eq' (Eq.symm ?_)))
    exact (E_map _ _ _).trans ((E_map _ _ _).trans ((E_bind _ _ _).trans (E_congr _ fun _ => (E_map _ _ _).trans (E_pure _ _))))
  · refine Rat.le_trans (le_of_eq' ((E_wrap _ _ _ _ _ _).trans (E_run_map _ _ _ _ _))) (Rat.le_trans ?_ (le_of_eq' (E_map _ _ _).symm))
    rw [eh]
    exact serve_hon D hL s s'.2 q h f _ (fun a t t' k => hf a t ((), t') k) fun _ => h0 _
  · refine Rat.le_trans ?_ (le_of_eq' (E_wrap _ _ _ _ _ _).symm)
    rw [ea]
    cases q with
    | inl q =>
      refine Rat.le_trans (le_of_eq' ((E_map _ _ _).trans (E_wrap _ _ _ _ _ _))) ?_
      exact serveV_net D hS hQ s s'.2 q h (fun r => f (.inl r.1, r.2)) (fun r => f' (r.1, (), r.2))
        (fun a t t' k => hf _ t ((), t') k) fun _ => h0 _
    | inr a =>
      refine Rat.le_trans (le_of_eq' (E_map _ _ _)) (Rat.le_trans (serve_pass (lam := lam) D s s'.2 a h (fun r => f (.inr r.1, r.2))
        (fun r => f' (r.1, (), r.2)) fun a t t' k => hf _ t ((), t') k) (le_of_eq' ?_))
      obtain ⟨_, t, y⟩ := s'
      refine ((E_run_map ..).trans (E_onAdvR ..)).trans (Eq.symm ?_)
      exact (E_run_map ..).trans (E_onAdvR ..)
end Frm.Mac

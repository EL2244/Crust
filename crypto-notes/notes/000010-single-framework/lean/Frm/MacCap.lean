import Frm.LssTagInst
import Frm.MacMutEcho
import Frm.RunFor
namespace Comp
open Skel Skel.Prog Skel.Dist
variable {H B A C Q Z H' B' N D α : Type} {δ : Rat} {n : Nat}

/-- R with a counter: a call of the adversary that would take the costs above n stops the resource. -/
@[reducible] def capped (c : A → Nat) (n : Nat) (R : Res H B A C) : Res H B A C where
  σ := Nat × R.σ
  init := R.init.map fun s => (n, s)
  hon s q := (R.hon s.2 q).map fun r => (r.1, (s.1, r.2))
  adv s q := if c q ≤ s.1 then (R.adv s.2 q).map fun r => (r.1, (s.1 - c q, r.2)) else .zero
/-- The program up to the first call that would take the costs above n. -/
def cut (c : Q → Nat) : Prog Q Z α → Nat → Prog Q Z α
  | .ret x, _ => .ret x
  | .ask q k, n => if c q ≤ n then .ask q fun a => cut c (k a) (n - c q) else Prog.fail
  | .coin d k, n => .coin d fun b => cut c (k b) n
theorem budget_cut (c : Q → Nat) (T : Prog Q Z α) : ∀ n, Budget c (cut c T n) n := by
  induction T with
  | ret x => exact fun _ => trivial
  | ask q k ih => intro n; unfold cut; split; exact ⟨‹_›, fun a => ih a _⟩; exact budget_fail _ _
  | coin d k ih => exact fun n b _ => ih b n
theorem cut_le {σ : Type} (c : Q → Nat) (st : Step σ Q Z) {g : α × σ → Rat} (hg : ∀ r, 0 ≤ g r) (T : Prog Q Z α) :
    ∀ n s, ((cut c T n).run st s).E g ≤ (T.run st s).E g := by
  induction T with
  | ret x => exact fun _ _ => Rat.le_refl
  | ask q k ih =>
    intro n s; unfold cut; split
    · rw [E_ask, E_ask]; exact E_mono _ fun r => ih _ _ _
    · rw [E_run_fail]; exact E_nonneg _ hg
  | coin d k ih => intro n s; unfold cut; rw [E_coin, E_coin]; exact E_mono _ fun b => ih b n s
theorem le_self (R : Res H B A C) : Le 0 R R := fun _ _ _ _ => le_of_eq' (Rat.add_zero _).symm
theorem run_capped (c : A → Nat) (R : Res H B A C) (g : α → Rat) (T : Prog (H ⊕ A) (B ⊕ C) α) : ∀ m s,
    (T.run (capped c n R).sys.step (m, s)).E (fun r => g r.1) = ((cut (advCost H c) T m).run R.sys.step s).E fun r => g r.1 := by
  induction T with
  | ret x => intro m s; simp only [cut, E_ret]
  | coin d k ih => intro m s; simp only [cut, E_coin, ih]
  | ask q k ih =>
    intro m s
    cases q with
    | inl q => simp only [cut, Sum.elim_inl, Nat.zero_le, if_true, E_ask, E_map, capped, Nat.sub_zero]; exact E_congr _ fun r => ih _ _ _
    | inr q =>
      by_cases h : c q ≤ m
      · simp only [cut, Sum.elim_inr, h, if_true, E_ask, E_map, capped]; exact E_congr _ fun r => ih _ _ _
      · simp only [cut, Sum.elim_inr, h, if_false, E_ask, E_map, capped, E_run_fail, E_zero_dist]
/-- **A budget of the adversary is a cap of the resource**: the bound against distinguishers within the budget n is the bound
against all distinguishers for the resource that stops beyond n. -/
theorem leB_capped {c : A → Nat} {R R' : Res H B A C} : LeB c n δ R R' ↔ Le δ (capped c n R) R' := by
  refine ⟨fun h α T g hg => ?_, fun h => ?_⟩
  · have a := h α _ (budget_cut _ T n) g hg
    have b : ((cut (advCost H c) T n).out R'.sys).E g ≤ (T.out R'.sys).E g := by
      rw [E_out, E_out]; exact E_mono _ fun s => cut_le _ _ (fun r => (hg r.1).1) T n s
    have e : (T.out (capped c n R).sys).E g = ((cut (advCost H c) T n).out R.sys).E g := by
      rw [E_out, E_out]; exact (E_map _ _ _).trans (E_congr _ fun s => run_capped c R g T n s)
    grind
  · have := (LeB.of_count (c := c) (n := n) (R := R) (R' := capped c n R) Prod.mk (fun G => E_map _ _ _) (fun m s q G => E_map _ _ _)
      fun m s q G k => by simp only [capped, k, if_true, E_map]).trans h
    rwa [Rat.zero_add] at this
/-- A list of calls is within the budget n exactly if its costs add up to at most n. -/
theorem budget_calls [Nonempty Z] (c : Q → Nat) : ∀ (l : List Q) (n : Nat),
    Budget c (Frm.Lss.calls (Z := Z) l) n ↔ (l.map c).sum ≤ n
  | [], n => by simp [Frm.Lss.calls, Budget]
  | q :: l, n => by
    simp only [Frm.Lss.calls, Budget, budget_calls c l, forall_const, List.map_cons, List.sum_cons]; omega
theorem counter_cap {π π' : Proto H' B' N D H B} (φ : Nat → π.τ → π'.τ) (c : N → Nat) (U : Res H B A C) (init : π'.t0 = φ n π.t0)
    (hon : ∀ m t q s G, ((π'.hon (φ m t) q).run U.hon s).E G = ((π.hon t q).run U.hon s).E fun r => G ((r.1.1, φ m r.1.2), r.2))
    (net : ∀ m t q s G, c q ≤ m →
      ((π'.net (φ m t) q).run U.hon s).E G = ((π.net t q).run U.hon s).E fun r => G ((r.1.1, φ (m - c q) r.1.2), r.2))
    (stop : ∀ m t q, m < c q → π'.net (φ m t) q = Prog.fail) :
    Le 0 (π'.on U) (capped (Sum.elim c fun _ => 0) n (π.on U)) :=
  Le.of_sim (R := π'.on U) (R' := capped (Sum.elim c fun _ => 0) n (π.on U)) (fun s' s => s' = (φ s.1 s.2.1, s.2.2))
    (fun f f' hf _ => by simp only [capped, E_map, init]; exact E_mono _ fun s => hf _ _ rfl)
    (fun s' s q e f f' hf _ => by subst e; simp only [capped, wrap, E_map, hon]; exact E_mono _ fun r => hf _ _ _ rfl)
    fun s' s q e f f' hf h0 => by
      subst e
      cases q with
      | inr q => simp only [capped, Sum.elim_inr, Nat.zero_le, if_true, E_map]; exact E_mono _ fun r => hf _ _ _ rfl
      | inl q =>
        by_cases h : c q ≤ s.1
        · simp only [capped, Sum.elim_inl, h, if_true, wrap, E_map, net s.1 s.2.1 q s.2.2 _ h]; exact E_mono _ fun r => hf _ _ _ rfl
        · simp only [wrap, E_map, stop s.1 s.2.1 q (Nat.lt_of_not_le h), E_run_fail]; exact E_nonneg _ fun _ => h0 _
end Comp

namespace Frm
open Skel Skel.Prog Comp Frm.Std
variable {Pt Pb In Sl X O Out HX HY A C A' C' : Type} {δ ε : Rat} {c : A' → Nat} {q : Nat}
/-- The cost of the layer's calls, at the interface of the scheme. -/
abbrev upCost (Pt Sl In HX : Type) (c : A' → Nat) : (Pt × Act Sl In) ⊕ (A' ⊕ HX) → Nat := Sum.elim (fun _ => 0) (Sum.elim c fun _ => 0)
/-- **Realization theorem under a budget**: a layer that realizes F_open within the budget q gives the ideal execution within q. -/
theorem engine_ideal_leB (Γ : Prg Pt Pb In Sl X O HX HY) (P : Pol Pt) (B : BoxPar Pt X O) (hc : B.cor = P.cor) (hB : B.Reads)
    (uY : List HY) {S : Src Pt Pb X A C} {R : Res (BH Pt (Lab Sl In) X O) (BB Pb O) A' C'} {σ : Simu A' C' _ _}
    (h : LeB c q δ R (σ.on ((box B).on S))) : LeB (upCost Pt Sl In HX c) q δ (scheme Γ P uY R)
      ((((σ.left HX HY).right _ _).comp (simRun Γ P B A C)).on (ideal Γ P B.x0 uY S)) := by
  have a : LeB (upCost Pt Sl In HX c) q 0 (scheme Γ P uY R) (scheme Γ P uY (capped c q R)) :=
    ((leB_capped.2 (le_self _)).parL (oracle uY)).proto (run Γ P)
  have := a.trans (engine_ideal Γ P B hc hB uY (leB_capped.1 h))
  rwa [Rat.zero_add] at this
theorem budget_viaHash {α : Type} (c : A → Nat) (U : Prog HX HY α) (n : Nat) :
    Budget (advCost (SH Pt In HX) c) (viaHash U : Prog _ (SB Pb HY ⊕ C) α) n := by
  induction U generalizing n with
  | ret x => trivial
  | ask q k ih => unfold viaHash; exact ⟨Nat.zero_le _, fun a => by dsimp only; split; exact ih _ _; exact budget_fail _ _⟩
  | coin d k ih => exact fun b _ => ih b n
theorem forge_leB (P : Pol Pt) (once : Bool) (vf : Pb → In → Out → Prog HX HY Bool) {R R' : Res (SH Pt In HX) (SB Pb HY) A' C'}
    (h : LeB c q δ R R') {T} (hT : Budget (advCost _ c) T q) : forge P once vf R T ≤ forge P once vf R' T + δ := by
  refine h _ _ ?_ _ fun _ => ⟨ind_nonneg _, ind_le_one _⟩
  refine Prog.Budget.bind (m := 0) (Prog.Budget.via (fun _ _ => ?_) hT _) fun r => ⟨Nat.zero_le _, fun a => ?_⟩
  · exact ⟨Nat.le_refl _, fun _ => trivial⟩
  · dsimp only; split
    · split; trivial; exact budget_viaHash _ _ _
    · trivial
/-- **Forgery under a budget**: on such a layer over the standard source, a forger within the budget q is bounded by EUF-CMA. -/
theorem Ev.engine_cma_leB {Γ : Prg Pt Pb In Sl X O HX HY} {F : Alg X Pb In Out HX HY} {D mk idx d} {uY : List HY} {sim} (P : Pol Pt)
    (B : BoxPar Pt X O) (hc : B.cor = P.cor) (hB : B.Reads) (n : Nat) (hY : uY ≠ []) (hε : 0 ≤ ε) (hs : Shape Γ idx d)
    (h : OutSim Γ F D mk idx d uY sim ε) {R : Res (BH Pt (Lab Sl In) X O) (BB Pb O) A' C'} {σ : Simu A' C' _ _}
    (hR : LeB c q δ R (σ.on ((box B).on (stdSrc F.gen F.pub D mk n)))) (vf : Pb → In → Out → Prog HX HY Bool) {T}
    (hT : Budget (advCost _ (upCost Pt Sl In HX c)) T q) :
    forge P Γ.once vf (scheme Γ P uY R) T ≤ cma F vf uY (Ev.toCma
      (((((σ.left HX HY).right _ _).comp (simRun Γ P B _ _)).comp (simStd Γ P mk idx n sim)).absorb T)) + (δ + n * ε) := by
  have a := forge_leB P Γ.once vf (((leB_capped.2 (le_self (capped c q R))).parL (oracle uY)).proto (run Γ P)) hT
  rw [Rat.add_zero] at a
  exact Rat.le_trans a (Ev.engine_cma_at P B hc hB n hY hε hs h vf T (Realizes.at (leB_capped.1 hR) _))
end Frm

namespace Frm.Mac
open Skel.Prog Comp Lean.Grind Frm.Lss
section
variable {Pt R K Pb L X O A C : Type} [CommRing K] [Mod K X] [Mod K O]
/-- **The cap of the parties is the budget of deliveries**, in both directions. -/
theorem uncapped_iff (S : Par Pt R K) (B : BoxPar Pt X O) (lam n : Nat)
    (Y : Res ((Pt × Nat) ⊕ Pt) (Option (Pb × Hold Pt R X) ⊕ (Pt → Nat → K)) A C) {δ : Rat} {J} :
    LeB deliveries n δ (uncapped (L := L) S B lam Y) J ↔ Le δ (engine S B lam n Y) J :=
  ⟨fun h => Le.zero_trans (counter_cap (π := partiesU S B lam) (π' := parties S B lam n) Prod.mk _ _ rfl
    (fun m t q s G => by simp only [parties, partiesU, E_run_map]; exact E_run_map ..) (fun m t q s G h => by
      have : m ≠ 0 := fun e => by subst e; cases h
      simp only [parties, partiesU, this, if_false]
      split <;> simp only [E_run_map, E_ret]
      · exact E_ret ..
      · exact E_run_map ..) fun m t q h => if_pos (Nat.lt_one_iff.1 h)) (leB_capped.1 h),
   fun h => Rat.zero_add δ ▸ (uncapped_le S B lam n Y).trans h⟩
end
/-- **The error of Mac.openings_le is exact.** In its setting, if a set of f + 1 parties with a corrupt and an honest member may open
the echo, each simulator errs by at least n |K|^(-lam) against distinguishers with n ≤ |K|^lam deliveries. -/
theorem openings_exact {Pt F Pb L X O A C : Type} [Field F] [Mod F X] [Mod F O] {f lam n : Nat} {pt : Pt → F} {B : BoxPar Pt X O} {all uK u}
    (s : Setting f pt B all uK u) {Y : Src Pt Pb X A C} (hY : Y.init.mass = 1) (Z : Dl.Born Y.init Y.hon Y.adv) {r : Req Pt L X O}
    (hG : r.G = []) (hl : r.W.length = f + 1) (hq : B.Q r.W) (ha : B.adm r.G r.fn) {v : O} (hv : v ≠ 0) {i j : Pt} (mi : i ∈ r.W)
    (ci : B.cor i = false) (mj : j ∈ r.W) (cj : B.cor j = true) (hn : n ≤ uK.length ^ lam) {δ : Rat} {τ : Simu _ _ _ _}
    (h : LeB deliveries n δ (openings f lam pt B all uK u Z L) (τ.on ((box B).on Y))) : n * ((uK.length : Rat)⁻¹) ^ lam ≤ δ :=
  have few := Dl.few_field (cor := fun _ => false) (f := 0) (bad := []) s.nz
    (fun i j e => Classical.byContradiction fun n => s.inj i j n e) (Nat.le_refl _) nofun
  attained_dealer (c := 0) few.inv (fun i j e _ => few.dif i j e) hG (s.sets _ hq).1 (fun _ _ => rfl) hl hq ha (s.lin _ _ ha) hv mi ci mj cj
    s.pts.1 s.pts.2 s.fld.1 (List.ne_nil_of_mem (s.fld.2 0)) (Nat.le_refl n) hn _ hY Z ((uncapped_iff _ B lam n _).1 h)
end Frm.Mac

import Moulin.Proof.Chain.BridgeAll
import Moulin.Proof.Chain.DitherAll
import Moulin.Proof.Chain.GateAll
import Moulin.Proof.Chain.LawAll
import Moulin.Proof.Chain.MoveAll
import Moulin.Proof.Chain.OneAll
import Moulin.Proof.Chain.PlantLaw
import Moulin.Proof.Chain.SetAll
import Moulin.Proof.Chain.TopNum
import Moulin.Proof.Chain.TopSecret
import MoulinUnaided.Proof.Whole.Signer.Solve
open Common.Hop Shared.Gauss Moulin.Proof.Chain
noncomputable section
namespace MoulinUnaided.KeyOnly
open Classical Finset Shared.Games Moulin.Proof Common Moulin.Proof.Chain Moulin.Proof.Box Real
open Common (Gains Layer)
open Common.Hop (tools)
open Shared.Gauss (Key)
open Shared.Gauss.Tidy Shared.Gauss.Four
open Common.ExpandA (narrow)
set_option exponentiation.threshold 6000
variable (C : Caps)

theorem tidy_of {Q α : Type} {R : Q → Type} {E : α → Prop} {p : Prog Q R α} (h : Leaves E p) : Tidy (fun _ => True) E p := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨trivial, fun y => ih y (h y)⟩
def Stock (o : Output) : Prop := ∀ f ∈ o.forgery, weight f.2.2.h ≤ 55
theorem light_core (κ : ℕ) {B : Box.Caller} (hB : ∀ i, Leaves Stock (B i)) (A : Mat) :
    Tidy (fun _ => True) (Light true) ((toCore C).run ((toOne C κ).run B) A) := by
  have one : ∀ i, Leaves Stock ((toOne C κ).run B i) := leaves_run (toOne C κ) hB fun o s h f hf => by
    obtain ⟨y, hy, e⟩ := Option.bind_eq_some_iff.1 hf
    split_ifs at e; cases e; exact h y hy
  refine tidy_of (leaves_run (toCore C) (P' := Light true) one (fun o s h => And.intro (fun f hf => ?_) nofun) A)
  obtain ⟨y, hy, e⟩ := Option.bind_eq_some_iff.1 hf
  split_ifs at e; cases e; exact h y hy
theorem nma_nonneg (B) : 0 ≤ nma B := ENNReal.toReal_nonneg
theorem recover_nonneg (B) : 0 ≤ recover B := ENNReal.toReal_nonneg
theorem ends' {B : Box.Caller} (hB : ∀ A, Tidy (fun _ => True) (Light true) ((toCore C).run B A)) (v : Gains) (N : ℕ)
    (hv : v.Bounds Chain.Ask.isOra ((toCore C).run B)) (hN : Sends Chain.Ask.isOra ((toCore C).run B) N) {e : ℝ}
    (he : max 0 (v.search 1 (18 * (N + 2)) (1 / 2 ^ 512)) ≤ e) : (Chain.core C .first true).chance ((toCore C).run B) ≤
      (1 + 1 / 2 ^ 180) * nma (forger C B) + recover (finder C B) + e := by
  have a := (unguard C _).trans (split_end C true hB)
  have b := split_rest C true ((toCore C).run B)
  have c := (fixed_le C Chain.profiles _ v N hv hN).trans he
  have d := named_le C B
  have f := found_le C B
  rw [if_pos rfl] at b
  linarith
theorem core_num (hb : C.blocks ≤ 2 ^ 67) (ho : C.opens ≤ 2 ^ 64) (B : Chain.Inner) (v : Gains) (hv : v.Bounds Chain.Ask.isOra B) {Y : ℝ}
    (hY : (Chain.core C .first true).chance B ≤ Y) (small : let E := v.freshE 1 (34 * C.opens + 6) C.opens eCell
      0 ≤ E ∧ E ≤ 1 / 2 ^ 4996 ∧ v.freshX 1 (34 * C.opens + 6) C.opens eCell ≤ √E) :
    (Chain.core C .real false).chance B ≤ 1.04 * (Y + 1 / 2 ^ 4900) ^ (511 / 512 : ℝ) + 1 / 2 ^ 134 := by
  have met := Chain.met
  have Y0 : 0 ≤ Y := (chance_nonneg _ _).trans hY
  have N : min C.blocks C.opens ≤ 2 ^ 64 := (min_le_right ..).trans ho
  have a := near_le (chance_nonneg _ _) (le_trans (sets tools C B v hv) (add_le_add le_rfl small.2.2))
    ((swaps tools C B).trans (mul_le_mul_of_nonneg_left hY (pow_nonneg swapped_nonneg _)))
  have y := root_le (mul_nonneg (pow_nonneg swapped_nonneg C.opens) Y0) small.1 small.2.1
  have y' : (1 + 1 / 2 ^ 20) * (swapped ^ C.opens * Y) + 2 ^ 21 * (1 / 2 ^ 4996) ≤ 1.00001 * (Y + 1 / 2 ^ 4900) := by
    have := mul_le_mul_of_nonneg_right (swapped_le ho) Y0
    have t : 2 ^ 21 * (1 / 2 ^ 4996) ≤ (1.00001 * (1 / 2 ^ 4900) : ℝ) := by norm_num
    generalize (1 / 2 ^ 4996 : ℝ) = u' at *; generalize (1 / 2 ^ 4900 : ℝ) = u'' at *
    nlinarith
  have z0 : 0 ≤ Y + 1 / 2 ^ 4900 := add_nonneg Y0 (by positivity)
  have z := (rpow_le_rpow (chance_nonneg _ _) (a.trans (y.trans y')) (by norm_num : (0 : ℝ) ≤ 511 / 512)).trans
    ((mul_rpow (by norm_num) z0).trans_le
      (mul_le_mul_of_nonneg_right (rpow_le_self_of_one_le (by norm_num) (by norm_num)) (rpow_nonneg z0 _)))
  have w : ((min C.blocks C.opens : ℕ) : ℝ) * law21.eps ≤ 1 / 2 ^ 135 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast N) (by unfold law21; positivity) : _ ≤ 2 ^ 64 * law21.eps).trans (by norm_num [law21])
  have b := (tilts tools Chain.gates C law21 B met.1 met.2).trans
    (add_le_add (mul_le_mul (tilted_le N ho) z (rpow_nonneg (chance_nonneg _ _) _) (by norm_num)) w)
  have s := (dithers tools C B).trans (mul_le_mul (dithered_le hb) b (chance_nonneg _ _) (by norm_num))
  have m : eMatrix ≤ 1 / 2 ^ 198 := by norm_num [eMatrix]
  refine (guards tools C B).trans ((add_le_add s m).trans ?_)
  have := rpow_nonneg z0 (511 / 512)
  generalize (Y + 1 / 2 ^ 4900) ^ (511 / 512 : ℝ) = Z at *
  norm_num; nlinarith
theorem box_num (hh : C.resharings ≤ 2 ^ 22) (hb : C.blocks ≤ 2 ^ 67) (ho : C.opens ≤ 2 ^ 64) {B : Box.Caller} (hB : ∀ i, Leaves Stock (B i))
    {v : Gains} {M : ℕ} (hv : v.Bounds Moulin.Proof.Box.Call.isOra B) (hs : Sends Moulin.Proof.Box.Call.isOra B M) {e Y : ℝ}
    (he : ∀ j ≤ 128 * (M + 8), max 0 (v.search 1 j (1 / 2 ^ 512)) ≤ e)
    (small : ∀ j ≤ 34 * (C.opens + M) + 74, let E := v.freshE 1 j C.opens eCell; 0 ≤ E ∧ E ≤ 1 / 2 ^ 4996 ∧ v.freshX 1 j C.opens eCell ≤ √E)
    (hY : ∀ κ < C.keys, (1 + 1 / 2 ^ 180) * nma (forger C ((toOne C κ).run B)) + recover (finder C ((toOne C κ).run B)) + e ≤ Y) :
    (signs C).chance B ≤ C.keys * (1 / 2 ^ 1000 + 1.02 * (1.04 * (Y + 1 / 2 ^ 4900) ^ (511 / 512 : ℝ) + 1 / 2 ^ 134) ^ (4095 / 4096 : ℝ)) := by
  refine (Chain.splits tools C B).trans ((sum_le_card_nsmul _ _ _ fun κ hκ => ?_).trans (by rw [card_range, nsmul_eq_mul]))
  obtain ⟨one', core', core0, core1, -⟩ := Chain.profiles C
  obtain ⟨⟨ans, r1⟩, w1, m1⟩ := one' κ
  obtain ⟨ans', r2⟩ := core'
  have p1 := tools.passes _ _ _ _ _ _ _ _ (toOne C κ) _ _ id (tools.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r1).1
  have p2 := tools.passes _ _ _ _ _ _ _ _ (toCore C) _ _ (max · 1) (tools.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r2).1
  have s1 := p1.2.1 _ _ ((tools.owns _ _ _ _ _ _ _ _ (toOne C κ) _ _ _ _ hs).1 _ _ m1)
  have v1 := p1.1 ⟨[]⟩ _ _ _ ((tools.owns _ _ _ _ _ _ _ _ (toOne C κ) _ _ _ _ hs).1 _ _ (steps_below w1)) hv
  have s2 := p2.2.1 _ _ ((tools.owns _ _ _ _ _ _ _ _ (toCore C) _ _ _ _ s1).1 _ _ core1)
  have v2 := p2.1 ⟨(0, 0, none)⟩ _ _ _ ((tools.owns _ _ _ _ _ _ _ _ (toCore C) _ _ _ _ s1).1 _ _ (steps_below core0)) v1
  have y := (ends' C (light_core C κ hB) _ _ v2 s2 (e := e) (he _ (by simp only [id, max_self]; omega))).trans (hY κ (mem_range.1 hκ))
  have c := (plants tools C _).trans (core_num C hb ho _ _ v2 y (small _ (by show 34 * C.opens + 6 + _ + _ ≤ _; simp only [id, max_self]; omega)))
  refine (tests tools C _).trans ((moves_step tools C _ 4096 (by norm_num) (by norm_num)).trans
    (add_le_add eTable_le (mul_le_mul (moves_le hh) ?_ (rpow_nonneg (chance_nonneg _ _) _) (by norm_num))))
  rw [show (1 - 1 / 4096 : ℝ) = 4095 / 4096 by norm_num]
  exact rpow_le_rpow (chance_nonneg _ _) c (by norm_num)

theorem comp_first {I Q α I' Q' α' I'' Q'' α'' : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type}
    (U : Layer I R α I' R' α') (L : Layer I' R' α' I'' R'' α'')
    (f : I'' → Prog (Q'' ⊕ L.Z) (Two R'' L.V) (I' × L.σ)) : U.comp { L with first := f } = { U.comp L with
      first := fun i => right (f i) >>= fun y => (fun r => (r.1.1, r.1.2, r.2)) <$> (U.first y.1).serve (L.inner U.V) y.2 } := by
  have e : Layer.inner ({ L with first := f } : Layer I' R' α' I'' R'' α'') U.V = L.inner U.V := by funext y; cases y <;> rfl
  exact congrArg (fun h => (⟨U.σ × L.σ, U.Z ⊕ L.Z, Two U.V L.V, laws U.ν L.ν,
    fun i => right (f i) >>= fun y => (fun r => (r.1.1, r.1.2, r.2)) <$> (U.first y.1).serve h y.2, Law.nest U.host h,
    fun a s => (U.last a s.1).serve h s.2 >>= fun r => right (L.last r.1 r.2)⟩ : Layer I R α I'' R'' α'')) e
theorem plantsAt {I Q α : Type} {R : Q → Type} (U : Layer I R α Unit Moulin.Proof.Box.Call.Reply Output) (ok ask read) (f : Wide.Forwards U ask read)
    (B) (ω A) : Quantum.Same ((toCoreAt C ω).run (U.run ((narrow I R α ok ask read).run B)) A) ((programmedAt C U ok ω).run B A) := fun σ H s => by
  rw [← tools.composes, ← tools.composes]
  refine Eq.trans ?_ (((Wide.refills C U A ω B tools f σ H s).trans
    (Wide.Patched.early (Wide.after_patch U _ _ A) _ _ (fun _ _ h => Wide.rest_eq C U A ω B h) σ H s)).trans
    (congrArg (fun p => lawWith H (aside (Wide.ν U) p) s)
      (LawfulMonad.bind_assoc ((Wide.patch U (rhoOf ω) A).via fun z => .ask (.inr z) .ret)
        (fun P => (fun y => (y.1, y.2, P)) <$> (Wide.begun C U A ω).via (Wide.streamed U (rhoOf ω))) _).symm))
  rw [toCoreAt, comp_first U (toCore C), comp_first _ (U.comp (toCore C))]
  rfl
theorem run_same {D D' : Chain.Inner} (h : ∀ i, Quantum.Same (D i) (D' i)) (l : Cl → St → P Bool) (A t) :
    odds' (run C l (D A) (.start A t)) = odds' (run C l (D' A) (.start A t)) := by
  have := Wide.Swap.chance_same tools (.on (fun _ : Bytes => unif Out) (pure (A, State.start A t)) (reply (simulate C)) l) h
  rwa [chance_on, chance_on, ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)] at this
theorem recover_same {D D' : Chain.Inner} (h : ∀ i, Quantum.Same (D i) (D' i)) : recover (finderOn C D) = recover (finderOn C D') := by
  have e (D : Chain.Inner) (A t) : (fun b : Prop => decide b) <$> (finderOn C D (A, t) >>= fun x => pure (Finds A t x)) =
      run C (fun o s' => pure (decide (Finds A t ((o.2.find? (Finds s'.A s'.T ·)).getD (fun _ => 5, 0))))) (D A) (.start A t) := by
    rw [finderOn, solver_run]
    simp only [run, LawfulMonad.bind_assoc, _root_.map_bind, pure_bind, map_pure]
  rw [recover, recover, Pr_eq, Pr_eq]
  refine congrArg _ ((bind_true _ _).trans (Eq.trans (congrArg _ (funext fun A => ?_)) (bind_true _ _).symm))
  refine (bind_true _ _).trans (Eq.trans (congrArg _ (funext fun s => ?_)) (bind_true _ _).symm)
  exact (congrArg odds' (e D A _)).trans ((run_same C h _ A _).trans (congrArg odds' (e D' A _)).symm)
theorem nma_same {D D' : Omega → Chain.Inner} (h : ∀ ω i, Quantum.Same (D ω i) (D' ω i)) : nma (forgerOn C D) = nma (forgerOn C D') := by
  have e (D : Chain.Inner) (rho A t) : (fun b : Prop => decide b) <$> ((solver C fun o _ => forgery o).run D (A, t) >>= fun f =>
      accepts call 55 ⟨rho, A, high t⟩ f.1 f.2) =
      run C (fun o _ => (fun b : Prop => decide b) <$> accepts call 55 ⟨rho, A, high t⟩ (forgery o).1 (forgery o).2) (D A) (.start A t) := by
    rw [solver_run]
    simp only [run, LawfulMonad.bind_assoc, _root_.map_bind, pure_bind]
  rw [nma, nma, Pr_eq, Pr_eq]
  refine congrArg _ ((bind_true _ _).trans (Eq.trans (congrArg _ (funext fun a => ?_)) (bind_true _ _).symm))
  refine (bind_true _ _).trans (Eq.trans (congrArg _ (funext fun s => ?_)) (bind_true _ _).symm)
  refine (bind_true _ _).trans (Eq.trans (congrArg _ (funext fun ω => ?_)) (bind_true _ _).symm)
  exact (congrArg odds' (e (D ω) a.1 a.2 _)).trans ((run_same C (h ω) _ a.2 _).trans (congrArg odds' (e (D' ω) a.1 a.2 _)).symm)

theorem Pr_zero {p : P Prop} (h : Leaves (¬ ·) p) : Pr p = 0 := by
  rw [Pr_eq, ENNReal.toReal_eq_zero_iff]
  refine .inl (le_antisymm ((lazy_le _ _ (pure false) (pure false) 0 0 fun g => ?_).trans (by simp [lazy_pure])) zero_le)
  refine le_trans (le_of_eq ((PMF.apply_eq_zero_iff ..).2 fun hm => ?_)) zero_le
  exact nomatch Core.support_fixed (E := (· = false)) g (leaves_bind (P' := (· = false)) h (f := fun b : Prop => pure (decide b)) fun _ e => decide_eq_false e) _ hm
theorem idle_zero (κ) {B : Box.Caller} (h : ∀ i, Leaves (· = (⟨none, []⟩ : Output)) (B i)) :
    nma (forger C ((toOne C κ).run B)) = 0 ∧ recover (finder C ((toOne C κ).run B)) = 0 := by
  have a := leaves_run (toOne C κ) (P' := (· = ⟨none, []⟩)) h fun _ _ e => by subst e; rfl
  refine ⟨Pr_zero (Core.leaves_any _ fun i => Core.leaves_any _ fun s => leaves_bind (P := (·.2.ct = []))
    (Core.leaves_any _ fun ω => leaves_run (solver C _) (leaves_run (toCoreAt C ω) (P' := (· = (none, []))) a fun _ _ e => by subst e; rfl)
      (fun _ _ e => by subst e; rfl) _) fun f e => ?_),
    Pr_zero (Core.leaves_any _ fun A => Core.leaves_any _ fun s => leaves_bind (P := (· = (fun _ => 5, 0)))
      (leaves_run (solver C _) (leaves_run (toCore C) (P' := (· = (none, []))) a fun _ _ e => by subst e; rfl)
        (fun _ _ e => by subst e; rfl) _) fun x e c => ?_)⟩
  · intro _ _ _ o c
    have := congrArg List.length (e.symm.trans c.1.2)
    rw [length_take48] at this; cases this
  · subst e
    have := (Finset.le_sup (f := fun i : Fin (5 * 256) => (5 : ℤ).natAbs) (mem_univ 0)).trans c.1.1
    omega
end MoulinUnaided.KeyOnly

import Flurry.Proof.SettleBlind
import Common.Basic
import Common.MLDSA
import Common.Dist
import Common.Oracle
import Common.Tools.Mean
import Common.Prog
/-! # The kernels of the three codes, step by step -/
noncomputable section
open Common
namespace Flurry.Settle
open Classical Finset Function
open scoped ENNReal
variable {G : Setting} {τ : Type} {g : (z : Bytes ⊕ Own G) → Plain G z} {W : Kernel (Beyond G) τ} (A : Mat) (rho : Rho)

abbrev askK (W : Kernel (Beyond G) τ) (A : Mat) (rho : Rho) : Kernel (Call.Reply (G := G)) ((Mem G × Mid G) × τ) :=
  served W fun x => (step (guard (asking A)) rho A x).run
theorem ask_calm (h : Sides g W) (x : Call G) (hx : ¬ IsAnswer x) (s t) :
    askK W A rho x (s, t) = (atFixed g (guard (dealing A)) rho A x s).map fun r => (r.1, r.2, t) := by
  rw [askK, served, sim_step h rho A x hx, PMF.map_comp]; rfl
/-- The digest of bind, and the state with its entry in the log. -/
abbrev bound (g : (z : Bytes ⊕ Own G) → Plain G z) (k : Key G) (ct : Request G) (y : Bytes) : Dig := hAt g (.bind k.row.b ct y)
abbrev logged' (g : (z : Bytes ⊕ Own G) → Plain G z) (k : Key G) (ct : Request G) (y : Bytes) (K : Mid G) : Mid G :=
  noted K (.inl (.bind k.row.b ct y)) (bound g k ct y)
def ending (m : Mem G) (t κ : ℕ) (k : Key G) (ct : Request G) (e : Fin 256 → ℤ) (β : Dig) (o : Option Share) (K : Mid G) :
    Option (Option Share × Dig) × Mem G × Mid G :=
  (o.map (reply (G := G) e β), if o.isSome then replied m t κ k ct e else taken m t, K)
variable {m : Mem G} {t : ℕ} {a : Token G} {ct : Request G} {k : Key G} (sd : Party G → Seed) (K : Mid G)
  (ha : m.tokens t = some a) (hc : a.bound = some ct) (hk : m.keys a.key = some k)
include ha hc hk
theorem plain_found (c : MidCode G) (e : front (guard c) A k ct sd = front (dealing A) A k ct sd)
    (e' : ∀ x, c.callG x = (dealing A).callG x) (F : _ → ℝ≥0∞) :
    mean (atFixed g (guard c) rho A (.answer t sd) (m, K)) F = mean (Common.fixed g ((front (dealing A) A k ct sd).run K))
      fun r => r.1.elim (F (none, taken m t, r.2)) fun u => mean (Common.fixed g ((c.answer m t k a ct u.1
        (G.clip (sampleInBall u.2.2)) (bound g k ct u.2.1)).run (logged' g k ct u.2.1 r.2))) fun o =>
          F (ending m t a.key k ct (sampleInBall u.2.2) (bound g k ct u.2.1) o.1 o.2) := by
  rw [atFixed, answer_found _ _ _ _ _ ha hc hk, fx_map, mean_map, fx_act_bind, mean_bind, e]
  refine congrArg _ (funext ?_)
  rintro ⟨_ | u, K'⟩
  · exact mean_pure ..
  · show mean (Common.fixed g ((c.callG _ >>= _).run K')) _ = _
    rw [fx_act_bind, e', fx_H, PMF.pure_bind, Option.elim_some, fx_act_bind, mean_bind]
    refine congrArg _ (funext ?_)
    rintro ⟨_ | z, K''⟩
    · exact mean_pure ..
    · exact (mean_pure (some (reply (G := G) (sampleInBall u.2.2) (bound g k ct u.2.1) z, sampleInBall u.2.2), K'') _).trans
        (congrArg F (by simp only [close', ending, Option.map_some, Option.elim_some, Option.isSome_some, if_true]))
theorem ask_found (h : Sides g W) (s : τ) (F : _ → ℝ≥0∞) :
    mean (askK W A rho (.answer t sd) ((m, K), s)) F = mean (Common.fixed g ((front (dealing A) A k ct sd).run K))
      fun r => r.1.elim (F (none, (taken m t, r.2), s)) fun u =>
        let β := bound g k ct u.2.1; let K' := logged' g k ct u.2.1 r.2; let e := sampleInBall u.2.2
        if Fits K' ct β then mean (W (.inr ⟨(k.kid, β), ct.S, k.i, payAt g m t k a ct u.1 (G.clip e) β K'⟩) s)
          fun o => F ((ending m t a.key k ct e β o.1 K').1, (ending m t a.key k ct e β o.1 K').2, o.2)
        else F (none, (taken m t, { K' with dead := True }), s) := by
  rw [askK, served, answer_found _ _ _ _ _ ha hc hk, run_map, mean_map, mean_map, act_run_bind, run_bind, mean_bind]
  rw [show front (guard (asking A)) A k ct sd = front (asking A) A k ct sd from rfl, sim_front h, mean_map]
  refine congrArg _ (funext ?_)
  rintro ⟨_ | u, K'⟩
  · exact mean_pure ..
  · show mean (run W (((asking A).callG _ >>= _).run K') s) _ = _
    rw [act_run_bind, run_bind, (sim_hashes h A).1, fx_H, PMF.pure_map, PMF.pure_bind]
    show mean (run W (((asking A).answer m t k a ct _ _ _ >>= _).run _) s) _ = _
    rw [act_run_bind, run_bind, mean_bind, run_asking A m t k a ct _ _ _ _ h]
    show mean (ite (Fits (logged' g k ct u.2.1 K') ct _) _ _) _ = ite _ _ _
    split_ifs
    · rw [mean_map]
      refine congrArg _ (funext ?_)
      rintro ⟨_ | z, s'⟩
      · exact mean_pure ..
      · exact (mean_pure ((some (reply (G := G) (sampleInBall u.2.2) (bound g k ct u.2.1) z, sampleInBall u.2.2),
          logged' g k ct u.2.1 K'), s') _).trans
          (congrArg F (by simp only [close', ending, Option.map_some, Option.elim_some, Option.isSome_some, if_true]))
    · rw [mean_pure]; exact mean_pure ..
omit ha hc hk
theorem cases_answer (m : Mem G) (t : ℕ) : (∃ a ct k, m.tokens t = some a ∧ a.bound = some ct ∧ m.keys a.key = some k) ∨
    ∀ a ct k, m.tokens t = some a → a.bound = some ct → m.keys a.key ≠ some k := by
  by_contra h
  push Not at h
  obtain ⟨h1, a, ct, k, h2⟩ := h
  exact h1 a ct k h2.1 h2.2.1 h2.2.2
theorem support_of_mean {α : Type} {p : PMF α} {P : α → Prop} (h : mean p (fun a => ind ¬ P a) = 0) : ∀ a ∈ p.support, P a := by
  intro a ha
  by_contra n
  have := (ENNReal.tsum_eq_zero.1 h) a
  simp only [ind, n, not_false_eq_true, if_true, mul_one] at this
  exact ha this
theorem calm_top (x : Call G) (hx : ¬ IsAnswer x) (s : Mem G × Mid G) :
    ∀ r ∈ (atFixed g (guard (dealing A)) rho A x s).support, Still s.1 r.2.1 ∧ Ext s.2 r.2.2 :=
  fx_leaves g ((calm_step s.1 rho A x hx).2 s s ⟨⟨rfl, List.Subset.refl _⟩, Ext.refl _⟩)
/-- The log of dealing only grows. -/
theorem dealing_grows (x : Call G) (s : Mem G × Mid G) :
    ∀ r ∈ (atFixed g (guard (dealing A)) rho A x s).support, s.2.log ⊆ r.2.2.log := by
  by_cases hx : IsAnswer x
  · obtain ⟨m, K⟩ := s
    cases x with
    | answer t sd =>
      rcases cases_answer m t with ⟨a, ct, k, ha, hc, hk⟩ | h
      · refine support_of_mean ?_
        rw [plain_found A rho sd K ha hc hk (dealing A) rfl fun _ => rfl]
        refine mean_zero fun r hr => ?_
        have l := ((calm_front A k ct sd).ext K r hr).2.1
        obtain ⟨_ | u, K'⟩ := r
        · exact if_neg (not_not.2 l)
        · rw [Option.elim_some, fx_dealt, mean_pure]
          exact if_neg (not_not.2 (List.Subset.trans l (List.subset_cons_self ..)))
      · intro r hr
        rw [atFixed, answer_lost _ _ _ _ _ h] at hr
        obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
        exact List.Subset.refl _
    | _ => exact hx.elim
  · exact fun r hr => (calm_top A rho x hx s r hr).2.2.1
/-- A dead run of asking stays dead. -/
theorem asking_dead (h : Sides g W) (x : Call G) (s) (d : s.1.2.dead) : ∀ r ∈ (askK W A rho x s).support, r.2.1.2.dead := by
  obtain ⟨⟨m, K⟩, s⟩ := s
  by_cases hx : IsAnswer x
  · cases x with
    | answer t sd =>
      rcases cases_answer m t with ⟨a, ct, k, ha, hc, hk⟩ | h'
      · refine support_of_mean ?_
        rw [ask_found A rho sd K ha hc hk h]
        refine mean_zero fun r hr => ?_
        have l := ((calm_front A k ct sd).ext K r hr).1 d
        obtain ⟨_ | u, K'⟩ := r
        · exact if_neg (not_not.2 l)
        · simp only [Option.elim_some]
          split_ifs
          · exact mean_zero fun _ _ => if_neg (not_not.2 l)
          · exact if_neg (not_not.2 trivial)
      · intro r hr
        rw [askK, served, answer_lost _ _ _ _ _ h', run_pure, PMF.pure_map] at hr
        obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
        exact d
    | _ => exact hx.elim
  · intro r hr
    rw [ask_calm A rho h x hx, PMF.mem_support_map_iff] at hr
    obtain ⟨r, hr, rfl⟩ := hr
    exact (calm_top A rho x hx _ r hr).2.1 d
theorem ends_ask (h : Sides g W) (E : Event G) (f) (s : Mem G × Mid G) (t : τ) :
    endsBy W (guard (asking A)) A rho E f (s, t) = ends g (guard (dealing A)) A (wins E) rho f s := by
  have := (sim_hooks h A).toHashes.checks sim_laws f s.2 t
  rw [ends_eq, endsBy]
  exact (congrArg (mean · _) this).trans (mean_map ..)
end Flurry.Settle

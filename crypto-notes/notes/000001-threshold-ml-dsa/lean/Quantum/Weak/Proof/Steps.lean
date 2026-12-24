import Quantum.Weak.Statement.Steps
import Quantum.Weak.Proof.Ends
/-! # Splits, stops and moves of runs with weak tests -/
noncomputable section
namespace Quantum.Weak
open Classical Common Matrix Reset Puncture
open Textbook (M pr pr_nonneg)
open scoped ENNReal
variable {Q G α β σ ε : Type} {R : Q → Type} {RG : G → Type} {S : Regs}

theorem splits : Splits := by
  intro I Q α I' Q' α' R R' L E i A o c a k q d n F ι _ part cl hit stop w hp
  unfold Puncture.chance
  generalize E.law (aside L.ν ((reporter L A cl hit stop w).shadow i)) = p
  have e (P : Option (Set Q × L.σ) → Prop) : ENNReal.ofReal (pr p P) = ∑' b, p b * Textbook.ind P b := by
    rw [Textbook.pr_eq, ENNReal.ofReal_toReal (Textbook.avg_ne_top _ _)]; rfl
  rw [← ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun _ _ => pr_nonneg _ _), ENNReal.ofReal_sum_of_nonneg fun _ _ => pr_nonneg _ _]
  simp only [e]
  rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  simp only [← Finset.mul_sum]
  refine wsum_le fun r _ => ?_
  by_cases u : Shows hit r
  · obtain ⟨y, hy, x, hx, v⟩ := u
    obtain ⟨j, v⟩ := hp _ _ v
    exact (Textbook.ind_le _ _).trans ((if_pos ⟨y, hy, x, hx, v⟩).ge.trans
      (Finset.single_le_sum (f := fun j => Textbook.ind (Shows (part j)) r) (fun _ _ => zero_le) (Finset.mem_univ j)))
  · exact (if_neg u).le.trans zero_le
variable (E : (y : G) → ε → PMF (RG y × ε)) (val : ε → Prog G RG S.V → S.V) {h : (x : Q) → σ → Prog G RG (R x × σ)} {cl : Bool}
  {W hit stop halt : σ → Q → Prop} {dead : σ → Prop} {w : ℝ} (hd : ∀ s x, dead s → ¬ W s x)
  (keep : ∀ x s, dead s ∨ halt s x → Leaves (fun r => dead r.2) (h x s))
include hd keep
theorem report_dead (t : Tree S Q R α) (ψ s e) (u : dead s) :
    fm E val (wreport h cl hit stop w t s) (Textbook.ind (Shows W)) ψ e = 0 := by
  have none (s) (u : dead s) (X) : Textbook.ind (Shows W) (some (X, s)) = 0 := if_neg fun ⟨_, m, x, _, v⟩ => by
    cases m; exact hd s x u v
  have zero : Textbook.ind (Shows W) .none = 0 := if_neg fun ⟨_, v, _⟩ => by cases v
  induction t generalizing ψ s e with
  | ret a => simp [wreport, fm_ret, zero]
  | draw p k ih => simp [wreport, fm_draw, ih _ ψ s e u]
  | ask x k ih =>
    simp only [wreport]; split_ifs
    · simp [fm_ret, none s u]
    · simp [fm_ret, zero]
    · simp [fm_ret, zero]
    · exact after_zero E val _ (keep x s (.inl u)) _ _ _ (fun r e hr => ih r.1 ψ r.2 e hr) e
  | act m op k ih => simp [wreport, fm_act, ih _ _ s e u]
  | layer l f k ih => simp [wreport, fm_act, fm_layer, fm_ret, ih _ s e u, none s u]
theorem report_stops (t : Tree S Q R α) (ψ s e) : fm E val (wreport h cl hit stop w t s) (Textbook.ind (Shows W)) ψ e =
    fm E val (wreport h cl hit (fun s x => stop s x ∨ halt s x) w t s) (Textbook.ind (Shows W)) ψ e := by
  induction t generalizing ψ s e with
  | ret a => rfl
  | draw p k ih => simp only [wreport, fm_draw, ih]
  | ask x k ih =>
    simp only [wreport]
    by_cases a : hit s x
    · simp only [a, if_true]
    by_cases b : stop s x
    · simp only [a, b, if_false, true_or, if_true]
    by_cases c : halt s x
    · simp only [a, b, c, if_false, or_true, if_true]
      rw [after_zero E val _ (keep x s (.inr c)) _ _ _ (fun r e hr => report_dead E val hd keep _ ψ r.2 e hr) e, fm_ret,
        show Textbook.ind (Shows W) none = 0 from if_neg fun ⟨_, v, _⟩ => by cases v]
      exact (zero_mul _).symm
    · simp only [a, b, c, if_false, or_self, fm_after, ih]
  | act m op k ih => simp only [wreport, fm_act, ih]
  | layer l f k ih =>
    rw [wreport, wreport, fm_act, fm_act]
    refine Finset.sum_congr rfl fun o _ => ?_
    match o with
    | 0 => exact ih _ s e
    | 1 => rfl
omit hd keep
theorem stopsEarly : Stops := by
  intro I Q α I' Q' α' R R' L E i A o c a k q d n F cl W hit stop halt dead w h0 h1 hd keep
  have := F.same ⟨(reporter L A cl hit stop w).shadow i, Textbook.ind (Shows W)⟩
    ⟨(reporter L A cl hit (fun s x => stop s x ∨ halt s x) w).shadow i, Textbook.ind (Shows W)⟩ fun E F g e => by
      rw [at_report F cl _ _ h0 h1, at_report F cl _ _ h0 h1]
      exact tsum_congr fun r => by rw [report_stops _ _ hd keep]
  rw [val_pr, val_pr] at this
  exact (ENNReal.ofReal_eq_ofReal_iff (pr_nonneg _ _) (pr_nonneg _ _)).1 this
theorem moves : Moves := by
  intro Q G α β σ R RG S h fin hit stop w t s
  refine ⟨fun τ e h' u he hu => ?_, fun G' τ RG' g u => ⟨?_, fun cl => ?_⟩⟩
  · subst hu
    induction t generalizing u with
    | ret a => rfl
    | draw p k ih => exact congrArg (Tree.draw p) (funext fun b => ih b u)
    | ask x k ih => simp only [weak, he, after_map, ih]; rfl
    | act m op k ih => exact congrArg (Tree.act m op) (funext fun o => ih o u)
    | layer l f k ih => simp only [weak, serve_state he, Functor.map_map, ih]; rfl
  all_goals induction t generalizing s u with
    | ret a => first | rfl | (simp only [weak, serve_after, after_map]; rfl)
    | draw p k ih => exact congrArg (Tree.draw p) (funext fun b => ih b s u)
    | ask x k ih =>
      simp only [weak, wreport]; split_ifs
      all_goals first | rfl | simp only [serve_after, Law.nest, after_map, ih]
    | act m op k ih => exact congrArg (Tree.act m op) (funext fun o => ih o s u)
    | layer l f k ih =>
      refine congrArg (Tree.act 1 _) (funext fun o => ?_)
      match o with
      | 0 => simp only [Tree.serve, ih, Law.serve_serve, serve_map, Functor.map_map]
      | 1 => rfl
theorem map_report {τ : Type} (h : (x : Q) → σ → Prog G RG (R x × σ)) (e : τ → σ) (h' : (x : Q) → τ → Prog G RG (R x × τ)) (cl hit stop w)
    (he : ∀ x u, h x (e u) = Prod.map id e <$> h' x u) (t : Tree S Q R α) (u) (ψ) :
    (Option.map (Prod.map id e)) <$> (wreport h' cl (fun u => hit (e u)) (fun u => stop (e u)) w t u).shadow ψ =
      (wreport h cl hit stop w t (e u)).shadow ψ := by
  induction t generalizing u ψ with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext fun b => ih b u ψ)
  | ask x k ih =>
    simp only [wreport]; split_ifs
    · rfl
    · rfl
    · rfl
    · simp only [he, shadow_after, Law.map_eq, Law.bind_assoc] at ih ⊢
      exact congrArg _ (funext fun r => ih r.1 r.2 ψ)
  | act m op k ih => exact congrArg (Prog.draw _) (funext fun i => ih i u _)
  | layer l f k ih =>
    refine congrArg (Prog.draw _) (funext fun i => ?_)
    match i with
    | 0 =>
      simp only [Tree.shadow, serve_state he, Functor.map_map]
      exact (Law.bind_assoc _ _ _).trans (congrArg _ (funext fun v => ih u _))
    | 1 => rfl
theorem unseen_law (h h' : (x : Q) → σ → Prog G RG (R x × σ)) (cl) (hit stop : σ → Q → Prop) (w) {o c : Q → Bool} {t : Tree S Q R α}
    {q d n} (ht : t.Caps c (Law.Plain o · 1) q d n) (ag : ∀ x s, o x ∨ ¬ hit s x ∧ ¬ stop s x → h' x s = h x s) (s ψ e) :
    lawWith E ((wreport h' cl hit stop w t s).shadow ψ) e = lawWith E ((wreport h cl hit stop w t s).shadow ψ) e := by
  have bind {γ δ : Type} (p : PMF γ) {f g : γ → PMF δ} (u : ∀ b ∈ p.support, f b = g b) : p.bind f = p.bind g := by
    ext y; simp only [PMF.bind_apply]
    exact tsum_congr fun b => by by_cases hb : p b = 0; exacts [by simp [hb], by rw [u b hb]]
  induction t generalizing s ψ e q d n with
  | ret a => rfl
  | draw p k ih => exact bind p fun b hb => ih b (ht b hb) s ψ e
  | ask x k ih =>
    simp only [wreport]; split_ifs with a a' b
    · rfl
    · rfl
    · rfl
    · rw [ag x s (.inr ⟨a, b⟩), shadow_after, shadow_after, lawWith_bind, lawWith_bind]
      exact bind _ fun r _ => ih r.1.1 (ht.2 _) r.1.2 ψ r.2
  | act m op k ih => exact bind _ fun i _ => ih i (ht.2 i) s _ e
  | layer l f k ih =>
    have : (fun x => Prod.fst <$> (f x).serve h' s) = fun x => Prod.fst <$> (f x).serve h s := funext fun x => by
      have u := ht.1 x
      generalize f x = p at u
      cases p with
      | ret b => rfl
      | draw p k => exact u.elim
      | ask y g =>
        simp only [Prog.serve, ag y s (.inl u.1)]
        refine congrArg _ (congrArg _ (funext fun r => ?_))
        have v := u.2.2 r.1
        generalize g r.1 = p at v
        cases p with
        | ret b => rfl
        | draw p k => exact v.elim
        | ask z g => exact absurd v.2.1 (by simp)
    refine bind _ fun i _ => ?_
    match i with
    | 0 =>
      simp only [Tree.shadow, this]
      exact (lawWith_bind _ _ _).trans ((bind _ fun r _ => ih ht.2.2.2 s _ r.2).trans (lawWith_bind _ _ _).symm)
    | 1 => rfl
theorem unseen : Unseen := fun _ _ _ _ _ _ _ h cl hit stop w t ψ =>
  ⟨fun h' _ _ _ _ _ s ht ag E P => congrArg (pr · P) (congrArg (PMF.bind _) (funext fun e =>
    congrArg (PMF.map _) (unseen_law E.answer h h' cl hit stop w ht ag s ψ e))),
    fun _ e h' u he => map_report h e h' cl hit stop w he t u ψ⟩
theorem stepsClaim : StepsClaim := ⟨splits, stopsEarly, moves, unseen⟩
end Quantum.Weak

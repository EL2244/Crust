import Flurry.Proof.VeilPend
import Common.MLDSA
import Common.Tools.Mean
import Common.Prog
import Common.Basic
import Common.OracleGames.Statement.Hide
import Common.Oracle
import Common.Dist
/-! # The late world of the box lies under the game whose openings are drawn when they are shown -/
noncomputable section
open Common
namespace Flurry.Veiled
open Classical Finset Function
open scoped ENNReal
variable {G : Setting} {α : Type} (A : Mat) {g : (z : Joint G) → JointAns G z} {n : ℕ} {m : Mem G} {I : Mem G → Prop}

/-- The state j waits in the box with the digest and pad under which it sent its value. -/
def holds (K : Mid G) (B : Box G) : Wait G := fun j st v f =>
  ∃ sd, ∃ u : Dig × Cover, B.made j = some ⟨st, sd, u⟩ ∧ v = (u.1, f (K.x j) + u.2)
structure Then (m : Mem G) (t : Mid G × Box G) (K : Mid G) : Prop where
  same : t.1 = K
  cells : K.cells = t.2.cells
  next : t.2.next ≤ m.next
  pend : Pend A m (holds K t.2)
variable {A}
theorem then_calm {p : MidAct G α} (h : Calm p) :
    ALe g (under g) (Then A m) ((p.via toSide).serve (veilHost n true)) p fun _ => Then A m := by
  rintro ⟨K, B⟩ _ ⟨rfl, h1, h2, h3⟩ F F' - hF
  rw [run_side g n true h.side, mean_map]
  refine mean_mono _ fun r hr => hF _ _ _ ?_
  obtain ⟨e, ex⟩ := h.keeps _ K r hr
  exact ⟨rfl, (congrArg (·.cells) e).trans h1, h2, by unfold holds; rw [ex]; exact h3⟩
theorem then_shut (inv : m.Inv) (hn : m.next < n) {e st f} (add : Adds A m e st f) (x) :
    ALe g (under g) (Then A m) ((shutBox m st x (f x)).serve (veilHost n true)) (shutLate m x (f x))
      fun r => Then A (r.elim m e) := by
  rintro ⟨K, B⟩ _ ⟨rfl, h1, h2, h3⟩ F F' - hF
  rw [shutBox, Act.serve_bind, act_run_bind, fx_bind, run_closed g n true st K h2 hn, shutLate, act_run_bind, fx_bind,
    up_run, fx_map, fx_sample, mean_bind, mean_bind, mean_bind, mean_map]
  refine mean_le _ fun sd _ => ?_
  simp only [if_true, mean_map]
  refine mean_mono _ fun u _ => (mean_pure _ F).trans_le (le_trans (hF _ _ _ ?_) (mean_pure _ F').ge)
  refine ⟨rfl, h1, (add _).1.ge, (add _).2 _ (h3.old inv fun j st v _ hj w => ?_) ⟨sd, u, ?_, ?_⟩⟩
  · simpa only [holds, update_of_ne hj.ne] using w
  · simp only [update_self]
  · simp only [update_self]
theorem then_show {j st v f m'} (w : ∀ W, Pend A m W → W j st v f) (l : Less (· ≠ j) m m') (e : Mid G → Mid G)
    (he : ∀ K, (e K).cells = K.cells ∧ (e K).x = K.x) :
    ALe g (under g) (Then A m)
      (Act.serve (veilHost n true) (up (shown j) >>= fun sd =>
        modify (fun K => e (K.write False st sd (v.1, v.2 - f (K.x j)))) >>= fun _ => pure sd))
      (up (sample (unif Seed)) >>= fun sd => modify (fun K => e (K.write False st sd (v.1, v.2 - f (K.x j)))) >>=
        fun _ => pure sd) fun r => Then A (r.elim m fun _ => m') := by
  rintro ⟨K, B⟩ _ ⟨rfl, h1, h2, h3⟩ F F' - hF
  obtain ⟨sd0, u, hc, rfl⟩ := w _ h3
  rw [Act.serve_bind, act_run_bind, fx_bind, run_shown g n true K hc, act_run_bind, fx_bind, up_run, fx_map, fx_sample,
    mean_bind, mean_bind]
  simp only [if_true, mean_map]
  refine mean_mono _ fun sd _ => (mean_pure _ F).trans_le (le_trans (hF _ _ _ ?_) (mean_pure _ F').ge)
  refine ⟨rfl, (he _).1.trans ?_, h2.trans l.next, h3.less l fun i st v _ hi w => ?_⟩
  · show update K.cells _ _ = update B.cells _ _
    rw [h1, add_sub_cancel_left]
  · unfold holds; rw [(he _).2]; simpa only [holds, Mid.write, update_of_ne hi] using w
theorem then_hooks (inv : m.Inv) (rho) : Hooks g (under g) (guard (boxed A n true)) (guard (opened A False)) rho A
    (fun _ _ _ => True) (fun _ _ _ => True) I (Then A) (fun m _ => n < m.next) m := by
  refine hooks_guard inv (fun m' q s t h => { h with next := h.next.trans q.next, pend := h.pend.less q fun _ _ _ _ _ w => w })
    (fun x s t h => boxed_h A g n true x s.1 s.2 t.toKept h.cells) (fun _ _ _ _ => rfl) (fun y d s t h => ?_)
    (fun _ _ _ _ _ => then_calm (calm_keep ..)) (fun _ _ _ _ _ _ => then_calm (calm_enter ..))
    (fun _ _ _ _ _ _ _ => then_calm (calm_answer ..)) (fun _ _ _ => then_calm (calm_give ..))
    (fun _ _ _ _ => then_calm (calm_take ..)) (fun grp i => ?_) (fun κ k hk => ?_)
    (fun o a k ha e1 e2 e3 => ?_) fun κ j k a ct pk msg hk ha e1 e2 => ?_
  · exact ⟨by rw [← h.same]; rfl, h.cells, h.next, h.pend⟩
  · by_cases hn : m.next < n
    · simp only [boxed, Code.serve, veiling, Act.serve_bind, serve_sample, Act.serve_pure]
      exact (ALe.sample (Post := fun _ => Then A m) _ fun _ _ _ _ h => h).bind (fun x =>
        (then_shut inv hn (adds_offer grp i) x).bind (fun _ => ((((sure_points m _ _ _).via _).serve _).le
          (then_calm (calm_points ..))).bind (fun _ => .pure _ fun _ _ h => h.1) fun _ _ h => (h.2 rfl).elim)
          fun _ _ h => h) fun _ _ h => h
    · exact Sure.hook m (Sure.serve ((Sure.up _).bind fun _ => Sure.bind ((Sure.up _).bind fun _ =>
        (Sure.modify _).bind fun _ => .pure _) fun _ => ((sure_points m _ _ _).via _).bind fun _ => .pure _) _) _ hn fun _ => rfl
  · by_cases hn : m.next < n
    · simp only [boxed, Code.serve, veiling, Act.serve_bind, serve_sample]
      exact (ALe.sample (Post := fun _ => Then A m) _ fun _ _ _ _ h => h).bind (fun x => (then_shut inv hn (adds_commit hk) x).conseq
        (fun _ _ h => h) (fun _ _ _ h => .inl h) fun _ _ h => h.elim) fun _ _ h => h
    · exact Sure.hook m (Sure.serve ((Sure.up _).bind fun _ => (Sure.up _).bind fun _ =>
        (Sure.modify _).bind fun _ => .pure _) _) _ hn fun _ => rfl
  · exact (then_show (st := .piece k.grp k.i) (v := (k.ds k.i, k.body)) (f := fun x => ofPlain (image A x))
      (fun W h => by simpa only [e1, e2, e3] using h.1 o a ha) (less_open inv ha k)
      (fun K => K.piece o k (K.x o)) fun _ => ⟨rfl, rfl⟩).conseq (fun _ _ h => h) (fun _ _ _ h => .inl h) fun _ _ h => h.elim
  · exact (then_show (st := k.token k.i) (v := (a.cm, a.sw)) (f := tokenPad A k)
      (fun W h => h.2 j a k ha e2 (e1 ▸ hk)) (less_reveal inv hk ha pk msg ct)
      id fun _ => ⟨rfl, rfl⟩).conseq (fun _ _ h => h) (fun _ _ _ h => .inl h) fun _ _ h => h.elim
theorem late (keeping : Keeping) (hC : #G.C < G.T) (hP : 0 < G.P) (E : Event G) (𝒜 : Attacker G) {qS qD v} (hs : Sends 𝒜 qS qD v) :
    Box.chance (fun _ => unif _) qD true (player E 𝒜) ≤ (safe (opened · False) E 𝒜).toReal := by
  obtain ⟨I, hI⟩ := keeping G hC hP
  refine veil_le_chance qD true E 𝒜 _ fun g => ?_
  simp only [mean_game, mean_pure']
  exact mean_mono _ fun A _ => mean_mono _ fun rho _ => budget_le A (fun m hm => then_hooks (hI.inv m hm) rho)
    (hI.keep _ _ rho A) (fun f ok x m s t h w => h.same ▸ w.resolve_right fun e => nomatch e.1)
    _ qD _ _ (hs rho A).2.1 ⟨rfl, hI.start, rfl, rfl, le_rfl, fun _ _ h => (nomatch h), fun _ _ _ h => (nomatch h)⟩
    (Nat.zero_add _).le
end Flurry.Veiled

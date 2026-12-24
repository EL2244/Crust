import Flurry.Proof.VeilPend
import Common.MLDSA
import Common.Tools.Mean
import Common.Oracle
import Common.Prog
import Common.Basic
import Common.OracleGames.Statement.Hide
import Common.Dist
/-! # The masked game lies under the early world of the box -/
noncomputable section
open Common
namespace Flurry.Veiled
open Classical Finset Function
open scoped ENNReal
variable {G : Setting} {α : Type} (A : Mat) {g : (z : Joint G) → JointAns G z} {n : ℕ} {m : Mem G} {I : Mem G → Prop}

/-- The state j waits in the box with the opening that K holds, and K has logged its digest. -/
def waits (K : Mid G) (B : Box G) : Wait G := fun j st v _ =>
  (∃ u, B.made j = some ⟨st, K.seed j, u⟩) ∧ (.inl (.commit st (K.seed j)), v.1) ∈ K.log
structure Soon (m : Mem G) (K : Mid G) (t : Mid G × Box G) : Prop where
  same : K = dress t.1 K
  log : t.1.log ⊆ K.log
  alive : ¬ t.1.dead
  plain : K.cells = fun _ => none
  cells : t.2.cells = fun _ => none
  next : t.2.next ≤ m.next
  pend : Pend A m (waits K t.2)
variable {A}
theorem soon_calm {p : MidAct G α} (h : Calm p) :
    ALe (under g) g (Soon A m) p ((p.via toSide).serve (veilHost n false)) fun _ => Soon A m := by
  rintro K ⟨K', B⟩ hs F F' - hF
  rw [run_side g n false h.side, hs.same, h.blind, fx_map, mean_map, mean_map]
  refine mean_mono _ fun r hr => hF _ _ _ ?_
  have e := (h.keeps _ K' r hr).1
  exact ⟨rfl, (congrArg (·.log) e : r.2.log = K'.log) ▸ hs.log, fun d => hs.alive ((congrArg (·.dead) e).mp d), hs.plain,
    hs.cells, hs.next, hs.pend⟩
theorem soon_shut (inv : m.Inv) (hn : m.next < n) {e st f} (add : Adds A m e st f) (x v) :
    ALe (under g) g (Soon A m) (shut m st x v) ((shutBox m st x v).serve (veilHost n false)) fun r => Soon A (r.elim m e) := by
  rintro K ⟨K', B⟩ hs F F' - hF
  rw [shutBox, Act.serve_bind, act_run_bind, fx_bind, run_closed g n false st K' hs.next hn, shut, act_run_bind, fx_bind,
    up_run, fx_map, fx_sample, mean_bind, mean_bind, mean_map, mean_bind]
  refine mean_mono _ fun sd _ => ?_
  simp only [Bool.false_eq_true, if_false, mean_map, mean_pure]
  refine (mean_pure _ F).trans_le (le_trans (hF _ _ _ ?_) (mean_pure _ F').ge)
  refine ⟨by rw [hs.same]; rfl, fun _ h => List.mem_cons_of_mem _ (hs.log h), hs.alive, hs.plain, hs.cells, (add _).1.ge,
    (add _).2 _ (hs.pend.old inv fun j st v _ hj w => ?_) ⟨⟨g (.inl (st, sd)), ?_⟩, ?_⟩⟩
  · simpa only [waits, update_of_ne hj.ne] using And.intro w.1 (List.mem_cons_of_mem _ w.2)
  · simp only [update_self]
  · simp only [update_self]; exact List.mem_cons_self
/-- The opening is shown. e and e' are the changes of the two states. -/
theorem soon_show {j st v f m'} (w : ∀ W, Pend A m W → W j st v f) (l : Less (· ≠ j) m m') (e : Mid G → Mid G)
    (u : Mid G → Cover) (he : ∀ K E, e (dress K E) = dress (e K) E) :
    ALe (under g) g (Soon A m) (modify e >>= fun _ => get >>= fun K => pure (K.seed j))
      (Act.serve (veilHost n false) (up (shown j) >>= fun sd => modify (fun K => e (K.write False st sd (v.1, u K))) >>=
        fun _ => pure sd)) fun r => Soon A (r.elim m fun _ => m') := by
  rintro K ⟨K', B⟩ hs F F' - hF
  obtain ⟨⟨c, hc⟩, hl⟩ := w _ hs.pend
  have fix (K : Mid G) : e K = dress (e K) K := he K K
  rw [Act.serve_bind, act_run_bind (p := Act.serve _ _), fx_bind, run_shown g n false K' hc, mean_bind]
  simp only [Bool.false_eq_true, if_false, mean_map, mean_pure]
  refine (mean_pure (some ((e K).seed j), e K) F).trans_le (le_trans ?_ (mean_pure _ F').ge)
  rw [show (e K).seed = K.seed from congrArg (·.seed) (fix K)]
  refine hF _ _ _ ⟨?_, ?_, ?_, (congrArg (·.cells) (fix K)).trans hs.plain, hs.cells, hs.next.trans l.next,
    hs.pend.less l fun i st v _ hi w => ?_⟩
  · show e K = dress (e (dress K' (K'.write False st _ _))) (e K)
    rw [he, hs.same, he]; rfl
  · dsimp only; rw [fix K, fix (K'.write ..)]; exact List.cons_subset.2 ⟨hl, hs.log⟩
  · dsimp only; rw [fix (K'.write ..)]; exact fun d => hs.alive (d.resolve_right fun d => d.1)
  · rw [fix K]; simpa only [waits, dress, update_of_ne hi] using w
theorem soon_hooks (inv : m.Inv) (rho) : Hooks (under g) g (guard (masked A)) (guard (boxed A n false)) rho A
    (fun _ _ _ => True) (fun _ _ _ => True) I (Soon A) (fun m _ => n < m.next) m := by
  refine hooks_guard inv (fun m' q s t h => { h with next := h.next.trans q.next, pend := h.pend.less q fun _ _ _ _ _ w => w })
    (fun x s t h => ?_) (fun _ _ _ _ => rfl) (fun y d s t h => ?_) (fun _ _ _ _ _ => soon_calm (calm_keep ..))
    (fun _ _ _ _ _ _ => soon_calm (calm_enter ..)) (fun _ _ _ _ _ _ _ => soon_calm (calm_answer ..))
    (fun _ _ _ => soon_calm (calm_give ..)) (fun _ _ _ _ => soon_calm (calm_take ..)) (fun grp i => ?_) (fun κ k hk => ?_)
    (fun o a k ha e1 e2 e3 => ?_) fun κ j k a ct pk msg hk ha e1 e2 => ?_
  · rw [boxed_h A g n false x t.1 t.2 s.toKept (h.plain.trans h.cells.symm)]
    cases x with
    | commit st sd => show _ = Common.fixed _ ((s.cells (st, sd)).elim _ _); rw [h.plain]; rfl
    | _ => rfl
  · exact ⟨by rw [h.same]; rfl, List.cons_subset_cons _ h.log, h.alive, h.plain, h.cells, h.next,
      h.pend.old inv fun _ _ _ _ _ w => ⟨w.1, List.mem_cons_of_mem _ w.2⟩⟩
  · by_cases hn : m.next < n
    · simp only [boxed, Code.serve, veiling, Act.serve_bind, serve_sample, Act.serve_pure]
      exact (ALe.sample (Post := fun _ => Soon A m) _ fun _ _ _ _ h => h).bind (fun x =>
        (soon_shut inv hn (adds_offer grp i) x _).bind (fun _ => ((sure_points m _ _ _).le (soon_calm (calm_points ..))).bind
          (fun _ => .pure _ fun _ _ h => h.1) fun _ _ h => (h.2 rfl).elim) fun _ _ h => h) fun _ _ h => h
    · exact Sure.hook m ((Sure.up _).bind fun _ => Sure.bind ((Sure.up _).bind fun _ => (Sure.up _).bind fun _ =>
        (Sure.modify _).bind fun _ => .pure _) fun _ => (sure_points m _ _ _).bind fun _ => .pure _) _ hn fun _ => rfl
  · by_cases hn : m.next < n
    · simp only [boxed, Code.serve, veiling, Act.serve_bind, serve_sample]
      exact (ALe.sample (Post := fun _ => Soon A m) _ fun _ _ _ _ h => h).bind (fun x => (soon_shut inv hn (adds_commit hk) x _).conseq
        (fun _ _ h => h) (fun _ _ _ h => .inl h) fun _ _ h => h.elim) fun _ _ h => h
    · exact Sure.hook m ((Sure.up _).bind fun _ => (Sure.up _).bind fun _ => (Sure.up _).bind fun _ =>
        (Sure.modify _).bind fun _ => .pure _) _ hn fun _ => rfl
  · exact (soon_show (v := (k.ds k.i, k.body)) (fun W h => by simpa only [e1, e2, e3] using h.1 o a ha) (less_open inv ha k)
      (fun K => K.piece o k (K.x o)) _ fun _ _ => rfl).conseq (fun _ _ h => h) (fun _ _ _ h => .inl h) fun _ _ h => h.elim
  · exact (soon_show (v := (a.cm, a.sw)) (fun W h => h.2 j a k ha e2 (e1 ▸ hk)) (less_reveal inv hk ha pk msg ct)
      id _ fun _ _ => rfl).conseq (fun _ _ h => h) (fun _ _ _ h => .inl h) fun _ _ h => h.elim
theorem early (keeping : Keeping) (hC : #G.C < G.T) (hP : 0 < G.P) (E : Event G) (𝒜 : Attacker G) {qS qD v} (hs : Sends 𝒜 qS qD v) :
    (safe masked E 𝒜).toReal ≤ Box.chance (fun _ => unif _) qD false (player E 𝒜) := by
  obtain ⟨I, hI⟩ := keeping G hC hP
  refine chance_le_veil qD false E 𝒜 _ fun g => ?_
  simp only [mean_game, mean_pure']
  refine mean_mono _ fun A _ => mean_mono _ fun rho _ => budget_le A (fun m hm => soon_hooks (hI.inv m hm) rho)
    (hI.keep _ _ rho A) (fun f ok x m s t h w => .inl ⟨⟨fun a ha b hb => w.1.1 a (h.log ha) b (h.log hb), ?_, h.alive⟩, w.2⟩)
    _ qD _ _ (hs rho A).2.1 ⟨rfl, hI.start, rfl, List.Subset.refl _, id, rfl, rfl, le_rfl,
      fun _ _ h => (nomatch h), fun _ _ _ h => (nomatch h)⟩ (Nat.zero_add _).le
  exact (congrArg (·.fresh) h.same : s.fresh = t.1.fresh) ▸ w.1.2.1
end Flurry.Veiled

import MoulinMajority.Sealed.Identify.Proof.AuditWalk
import MoulinMajority.Sealed.Identify.Proof.AuditDraw
import MoulinMajority.Sealed.Identify.Proof.AuditJudge
import MoulinMajority.Sealed.Identify.Proof.LabelTop
/-! # The steps give the bound on far pairs -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Sure.Audit
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map eval_each eval_via)
open MoulinMajority.Sealed.Identify.Row (Top chosen)
open MoulinMajority.Find (rowDraw)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {dec : Reader G}
open Row (top)

theorem top_host {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (Φ : α → ℝ≥0∞) (p : Prog Q R α) :
    ∀ s, top (fun y => Φ y.1) (p.serve h s) ≤ top Φ p := by
  induction p with
  | ret a => exact fun _ => le_rfl
  | draw q κ ih => exact fun s => Hop.avg_le_avg fun b _ => ih b s
  | ask x κ ih =>
    intro s
    refine (Row.top_bind _ (h x s) _).trans_le (Row.top_le (fun r => ?_) _)
    exact (ih r.1 r.2).trans (le_iSup (fun r => top Φ (κ r)) r.1)
theorem top_fixed {Q : Type} {R : Q → Type} (g : (x : Q) → R x) (Φ : α → ℝ≥0∞) (p : Prog Q R α) : avg (fixed g p) Φ ≤ top Φ p := by
  induction p with
  | ret a => exact (avg_pure ..).le
  | draw q κ ih => exact (avg_bind ..).trans_le (Hop.avg_le_avg fun b _ => ih b)
  | ask x κ ih => exact (ih (g x)).trans (le_iSup (fun r => top Φ (κ r)) (g x))
/-- If at each table and after each set-up a win shows a clash, the goal E or an event of mean δ at most, it costs these three. -/
theorem split_mean (hG : G.Ok) {A : Threshold.Adversary (layered D) (α × List (Read G))} {M} {v : Gains} (gr : Grows v)
    (hv : v.Bounds Threshold.Move.isOracle A) (hM : Common.Sends Threshold.Move.isOracle A M)
    (tally : ∀ z, Tally (!·.isOracle) G.n (A z) 0 fun y k => y.2.length ≤ k) (W E : Goal (layered D) (α × List (Read G))) (still : ∀ y g, NoDraw (W y g)) (still' : ∀ y g, NoDraw (E y g))
    {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ o : Table G, ∀ z ∈ (fixed o (start' D)).support, ∃ P : α × List (Read G) → Prop,
      avg (fixed o ((A z.1).serve (model D).answer z.2)) (fun y => Row.ind (P y.1)) ≤ .ofReal δ ∧ ∀ y ∈ (fixed o ((A z.1).serve (model D).answer z.2)).support, eval o (W y.1 y.2) →
        (∃ x ∈ y.1.2, x.Clash o fun i => (y.2.state i).1.2.1) ∨ eval o (E y.1 y.2) ∨ P y.1) :
    advOf W A ≤ δ + (advOf E A + (v.collide 1 (Sealed.own G M) (1 / 2 ^ 384) + v.collide 1 (Sealed.own G M) (1 / 2 ^ 512))) := by
  have := countable_oracle (G := G)
  have cl (b) := clash_le hG b gr hv hM le_rfl tally
  refine le_trans ?_ (add_le_add le_rfl (add_le_add le_rfl (add_le_add (cl false) (cl true))))
  simp only [advOf, adv_eq', Hop.chance_on]
  have fin {a b : ℝ≥0∞} (u : a ≠ ⊤) (v : b ≠ ⊤) := ENNReal.add_ne_top.2 ⟨u, v⟩
  rw [← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), ← ENNReal.toReal_add (PMF.apply_ne_top _ _) (fin (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)),
    ← ENNReal.toReal_ofReal hδ, ← ENNReal.toReal_add ENNReal.ofReal_ne_top (fin (PMF.apply_ne_top _ _) (fin (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)))]
  refine ENNReal.toReal_mono (fin ENNReal.ofReal_ne_top (fin (PMF.apply_ne_top _ _) (fin (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)))) ?_
  rw [add_comm]
  refine le_of_le_of_eq (ByteBlame.Finding.lazy_le_sum (Oracle.law G) _ [_, _, _] (.ofReal δ) fun o => ?_) (by simp only [List.map, List.sum_cons, List.sum_nil, add_zero]; rfl)
  simp only [List.map, List.sum_cons, List.sum_nil, add_zero, Hop.play, Hop.fixed_bind, PMF.bind_apply, ← ENNReal.tsum_add, ← mul_add]
  rw [← one_mul (ENNReal.ofReal δ), ← (fixed o (start' D)).tsum_coe, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun z => ?_
  by_cases mz : z ∈ (fixed o (start' D)).support
  swap; · rw [(PMF.apply_eq_zero_iff _ _).2 mz, zero_mul]; exact zero_le
  rw [← mul_add]
  refine mul_le_mul_right ?_ _
  obtain ⟨P, mean, path⟩ := h o z mz
  refine le_trans ?_ (add_le_add le_rfl mean)
  refine le_of_le_of_eq (ENNReal.tsum_le_tsum fun y => ?_) ENNReal.tsum_add
  rw [← mul_add]
  by_cases m : y ∈ (fixed o ((A z.1).serve (model D).answer z.2)).support
  swap; · rw [(PMF.apply_eq_zero_iff _ _).2 m, zero_mul, zero_mul]
  refine mul_le_mul_right ?_ _
  rw [Hop.fixed_eval o (Hop.noDraw_map _ (still _ _)), Hop.fixed_eval o (Hop.noDraw_map _ (still' _ _)), eval_map, eval_map]
  by_cases w : eval o (W y.1 y.2)
  swap; · exact le_of_eq_of_le (by simp [w]) zero_le
  refine (PMF.coe_le_one _ _).trans ?_
  rcases path y m w with ⟨x, mx, u⟩ | u | u
  · obtain ⟨b, e⟩ := test_true o _ u
    obtain ⟨r, e', u⟩ := any_true o (test_sure o (fun i => (y.2.state i).1.2.1) b) y.1.2
    cases u x mx e
    cases b <;> rw [e', PMF.pure_apply_self]
    exacts [le_add_right (le_add_left le_self_add), le_add_right (le_add_left le_add_self)]
  · exact le_add_right (le_add_right (le_of_eq (by simp [u])))
  · exact le_add_left (le_of_eq (if_pos u).symm)
theorem dry_all {f : Dig → Prog (Oracle G) (Oracle.Ans G) β} (h : ∀ u, Row.Dry (f u)) : Row.Dry (atAll f) := by
  unfold atAll; exact .map _ (.each fun _ => h _)
theorem eval_all (o : Table G) (f : Dig → Prog (Oracle G) (Oracle.Ans G) β) : eval o (atAll f) = fun u => eval o (f u) := by
  unfold atAll
  rw [eval_map, eval_each]
  exact funext fun u => congrArg (fun x => eval o (f x)) (Equiv.symm_apply_apply ..)
theorem dry_table (h : Record G) : Row.Dry h.table := by
  unfold Record.table; exact .each fun _ => .each fun _ => dry_all fun _ => .bind (.point _) fun _ => .bind (.point _) fun _ => .pure _
theorem eval_table (w : World D) (h : Record G) : eval w.o h.table = tableOf w h := by
  unfold Record.table
  simp only [eval_each, eval_all]
  rfl
theorem slips_le (hG : G.Ok) (reads : Reads D dec) {B : Cheaters D} {n M} {v : Gains} (gr : Grows v) (hv : v.Bounds Threshold.Move.isOracle (B.audited dec n))
    (hM : Common.Sends Threshold.Move.isOracle (B.audited dec n) M) {P : ℕ → Prop} {p : ℝ} {s : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (mean : ∀ w : World D, Top (fun y _ => Row.ind (∃ x ∈ y.2.2, P x.h.no ∧ Bad w x.t x.h p s)) (whole (D := D) dec w.pub.1 n) {} ≤ .ofReal δ) :
    slips dec B n P p s ≤ δ + (advOf loose (B.audited dec n) + (v.collide 1 (Sealed.own G M) (1 / 2 ^ 384) + v.collide 1 (Sealed.own G M) (1 / 2 ^ 512))) := by
  refine split_mean hG gr hv hM (tally_audited B n) _ _ (fun _ _ => (Row.Dry.map _ (.mapM _ fun _ => .map _ (dry_table _))).1)
    (fun _ _ => (Row.Dry.map _ (.mapM _ fun _ => Row.dry_binds _)).1) hδ fun o z hz => ?_
  obtain ⟨⟨pub, st, sh⟩, hs, hz⟩ := mem_bind hz
  cases (PMF.mem_support_pure_iff ..).1 hz
  obtain ⟨w, r, rfl, e₁, e₂, kept, -, -⟩ := setup_ends hs
  dsimp only at e₁ e₂ ⊢
  subst e₁ e₂
  have b₀ : Base w (first' w) := ⟨rfl, fun i => by simp [first', Log.Corrupt], fun _ => rfl, kept⟩
  refine ⟨fun y => ∃ x ∈ y.1.2, P x.h.no ∧ Bad w x.t x.h p s, ?_, fun y hy win => ?_⟩
  · refine (top_fixed _ _ _).trans ((top_host _ (fun y : Audited G => Row.ind (∃ x ∈ y.1.2, P x.h.no ∧ Bad w x.t x.h p s)) _ _).trans ?_)
    rw [audited_eq]
    exact (Row.top_bind ..).trans_le ((top_host _ _ _ _).trans (mean w))
  rw [audited_eq, show ∀ {β γ : Type} (f : β → γ) (p : Prog _ _ β), f <$> p = p >>= fun a => pure (f a) from fun _ _ => rfl, serve_then, Hop.fixed_bind] at hy
  obtain ⟨u, hu, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
  cases (PMF.mem_support_pure_iff ..).1 hy
  obtain ⟨tr, b, q⟩ := Wp.sound B (walks G V D w dec n hG reads b₀) _ u hu
  rcases q with ⟨x, a, c⟩ | q
  · refine .inl ⟨x, a, ?_⟩
    rw [show (fun i => (u.2.state i).1.2.1) = w.keys from funext fun i => by rw [b.st i]; rfl]; exact c
  refine .inr ?_
  rw [eval_map, MoulinMajority.Sealed.eval_mapM] at win
  obtain ⟨R, mR, win⟩ := win
  obtain ⟨x, fx, eR⟩ := List.mem_map.1 mR
  rw [← eR] at win
  obtain ⟨mx, no⟩ := List.mem_filter.1 fx
  obtain ⟨e, k, procs⟩ := q x mx
  by_cases binds : eval w.o (⟨x.t, x.h, 0, 0⟩ : Shown G).binds
  swap
  · refine .inl ?_
    simp only [loose, eval_map, MoulinMajority.Sealed.eval_mapM]
    exact ⟨_, List.mem_map.2 ⟨x, List.mem_filter.2 ⟨mx, decide_eq_true k.batch.1⟩, rfl⟩, binds⟩
  simp only [Committed.spoiled, eval_map, eval_table] at win
  refine .inr ⟨x, mx, of_decide_eq_true no, judges G V D w x.t x.h e _ p s hG k (fun i hi c hc => Row.seed_one (d := ⟨x.t, x.h, 0, 0⟩) binds (Find.mem_old_of_rounder hi) hc)
    (fun j hj => ?_) win.1 win.2⟩
  obtain ⟨a, ha, b', hb, ow⟩ := procs j hj
  rw [early', show ((u.2.state j).2).procs (x.c j) = some a from ha, Option.bind_some, Option.mem_def.1 hb]
  exact ow
theorem auditBinds_of (lo : Loose) : AuditBinds := fun G V D dec B n M v p s hG reads gr hp hv hM hv' hM' => by
  have l := lo G V D dec B n M v hG hv' hM'
  have d : 0 ≤ p ^ s + 1 / 2 ^ 40 := by positivity
  refine ⟨fun k => (slips_le hG reads gr hv hM d fun w => (means draws G V D w dec _ n p s hp).1 k).trans (by gcongr),
    (slips_le hG reads gr hv hM (mul_nonneg (Nat.cast_nonneg n) d) fun w => ?_).trans (by gcongr)⟩
  simpa only [true_and, ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast] using (means draws G V D w dec _ n p s hp).2
end MoulinMajority.Sealed.Identify.Sure.Audit

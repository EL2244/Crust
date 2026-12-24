import MoulinMajority.Sealed.Identify.Accepts
import MoulinMajority.Sealed.Identify.Proof.LabelTop
import MoulinMajority.Sealed.Identify.Proof.BatchForms
import MoulinMajority.Sealed.Identify.Proof.BatchShape
/-! # The test value and the verdict of each attempt with a pick -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Sure
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map eval_each eval_via)
open MoulinMajority.Sessions (Shares answered)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α : Type} {D : Form G V} {w : World D} {z : St D} {t : Task G} {c : Party G → ℕ}

theorem endOf_test {u : Task G} {ts : List ℕ} {x : OutputShares} {pk : ℕ → Option Moulin.Proof.Pick} {a b d : Vals} {τ y} (mem : τ ∈ ts) (hp : pk τ = some y) :
    let n := (ts.filter (pk · ≠ none)).idxOf τ; let v := testShare u (masked x) y.c τ x
    (([a, b, d] ++ endOf u ts x pk).getD 3 0 n).1 = v ∧
      (([a, b, d] ++ endOf u ts x pk).getD 4 0 n).1 = ∑ j ∈ range 120 with Admitted u.row v j, (x (.noise τ) (1 + j)).1 := by
  have lv : ts.filter (pk · ≠ none) = ts.filter fun τ => (pk τ).map (·.c) ≠ none := List.filter_congr fun τ _ => decide_eq_decide.2 (by cases pk τ <;> simp)
  have live : τ ∈ ts.filter fun τ => (pk τ).map (·.c) ≠ none := List.mem_filter.2 ⟨mem, by simp [hp]⟩
  rw [lv]
  have at' {W : Type} [Zero W] (f : ℕ → ℕ → W) := byTry_at (m := 1) (k := 0) f (idxOf?_get live).2 Nat.one_pos
  simp only [one_mul, add_zero] at at'
  unfold endOf
  dsimp only
  rw [if_neg (List.ne_nil_of_mem live)]
  simp only [List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero, ofP, gvPoints, at', hp, Option.map_some, Option.getD_some, and_self]
theorem hot_sum (r : Row) (v g : Moulin.Fp) {f : ℕ → Moulin.Fp} (hot : ∀ j < 120, f j = hotOf g j) : ∑ j ∈ range 120 with Admitted r v j, f j = 1 ↔ Accepts r v g := by
  have lt : g.val / 2 ^ 37 < 120 := Nat.div_lt_of_lt_mul (lt_of_lt_of_le (ZMod.val_lt g) (by norm_num [Moulin.P]))
  rw [sum_filter, sum_eq_single (g.val / 2 ^ 37) (fun j hj ne => by rw [hot j (mem_range.1 hj), show hotOf g j = 0 from if_neg fun u => ne u.2.symm, ite_self])
    fun u => (u (mem_range.2 lt)).elim, hot _ lt, show hotOf g _ = 1 from if_pos ⟨lt, rfl⟩, Accepts]
  split_ifs with u
  exacts [iff_of_true rfl u, iff_of_false zero_ne_one u]
theorem test_value {x : OutputShares} {s u : Pair} {τ} (key : x .key = keyAndGram t.row s) (nonce : ∀ k < 2816, (x (.nonce τ) k).1 = flat (modP u) k)
    (cross : ∀ k < 256, (x (.cross τ) k).1 = ∑ p ∈ range 11, scaleOf t.row p * slot (fun g => (x (.nonce τ) g).1) p k * slot (fun g => (x .keyMask g).1) p (255 - k)) (y) :
    testShare t.afterCommit (masked x) y τ x = (logRatio t.row u s y : ℤ) + (x (.noise τ) 0).1 := by
  rw [← Task.after_row]
  refine gv_true t.afterCommit _ s (m := fun n => (x .keyMask n).1) (fun i hi => ?_) nonce (fun i hi => ?_) (fun i hi => ?_) y
  · simp only [masked, cut, hi, if_true, Pi.sub_apply, Prod.fst_sub, key, FirstBatch.plain_low _ _ hi, add_sub_cancel]
  · rw [cross i hi, Task.after_row]
    exact sum_congr rfl fun b hb => by rw [slot_congr nonce (mem_range.1 hb)]
  · rw [key, Task.after_row]
    simp [keyAndGram, cut, show 2816 + i < 2944 by omega]
theorem tests_of (hG : G.Ok) {g : Oracles} {st} {q : Party G → Desk G V} {p : ReadyBatch} {part ts m τ} {o : Party G → OutputShares} (ok : t.Ok) {S K} (ht : t = .batch S p.key K)
    (hx : whole q t c = secretOf t.afterCommit.parties t.afterCommit.f o) (wh : Whole st (g (.a p.key.rho)) p.key)
    (keyed : ∀ j ∈ t.signers \ G.corrupt, (j, p.key, o j .key) ∈ st j) {told} (shaped : Shaped t.row (whole q t c) told) (live : ∀ τ ∈ ts, told τ ≠ none) :
    eval g (Outcome.tests st q τ (.phase t c p part ts m (eval g (trueLists t.afterCommit p ts m (whole q t c))))) := by
  obtain ⟨⟨s, rng, pass, img, cv, c0, hc⟩, one⟩ := wh
  have home : t.committee = p.key.committee := by rw [ht]; rfl
  have key : whole q t c .key = keyAndGram t.row s := by
    rw [hx, Task.row, home, ← c0]
    refine (curve_total hG (ok.after hG) (.name .key) fun j hj => ?_).symm
    rw [Task.after_old] at hj
    rw [Task.after_f, Task.f, home]
    exact one j _ _ (keyed j hj) (hc j (mem_sdiff.2 ⟨home ▸ ok.1 (signers_sub (mem_sdiff.1 hj).1), (mem_sdiff.1 hj).2⟩))
  have ea (y : Ask) : eval g (answered y) = y.at g := by cases y <;> rfl
  rw [show trueLists t.afterCommit p ts m (whole q t c) = trueLists t.afterCommit { p with A := g (.a p.key.rho) } ts m (whole q t c) from rfl,
    eval_trueLists _ _ _ _ rfl, tildes_eq, Task.after_row, Outcome.tests, eval_bind, Hop.eval_call, eval_bind, ea]
  dsimp only
  rw [eval_bind, ea, show ∀ (a b d : Vals) l, ([a, b, d] ++ l).getD 1 0 = b from fun _ _ _ _ => rfl, eval_pure]
  generalize Ask.at g (.offsets ..) = pk
  intro mem y hy
  have e := fun a b d => endOf_test (u := t.afterCommit) (x := whole q t c) (a := a) (b := b) (d := d) mem hy
  obtain ⟨u, hu⟩ := shaped
  obtain ⟨-, nonce, cross, noise, hot⟩ := hu τ (live τ mem)
  refine ⟨s, ⟨rng, pass, img, cv, c0, hc⟩, _, _, _, _, Shape.both_flat nonce, noise, hot, by rw [(e ..).1, test_value key nonce cross, noise], ?_⟩
  rw [(e ..).2, (e ..).1, Task.after_row]
  exact hot_sum _ _ _ hot
theorem noDraw_tests (st) (q : Party G → Desk G V) (τ) (e : Outcome G) : NoDraw (e.tests st q τ) := by
  cases e with
  | load => trivial
  | phase => exact Hop.noDraw_bind (Hop.noDraw_call _) fun _ => Hop.noDraw_bind (noDraw_answered _) fun _ => Hop.noDraw_bind (noDraw_answered _) fun _ => trivial
/-- A win costs an event on the last state and a win outside this event. -/
theorem adv_cut (A : Threshold.Adversary (layered D) α) (W : Goal (layered D) α) (still : ∀ y g, NoDraw (W y g)) (E : Config (layered D) → Prop) :
    advOf W A ≤ advOf (fun _ g => pure (E g)) A + advOf (fun y g => (· ∧ ¬ E g) <$> W y g) A := by
  have := countable_oracle (G := G)
  simp only [advOf, adv_eq', Hop.chance_on, play_eq]
  rw [← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) ?_
  refine two _ _ _ _ fun o => ?_
  simp only [Hop.fixed_bind, PMF.bind_apply, ← ENNReal.tsum_add, ← mul_add]
  refine ENNReal.tsum_le_tsum fun y => mul_le_mul_right ?_ _
  rw [Hop.fixed_eval o (Hop.noDraw_map _ (still _ _)), Hop.fixed_eval o (Hop.noDraw_map _ (Hop.noDraw_map _ (still _ _))), eval_map, eval_map, eval_map]
  show _ ≤ PMF.pure (@decide _ (propDecidable _)) true + _
  by_cases a : eval o (W y.1 y.2) <;> by_cases b : E y.2 <;> simp [a, b]
set_option exponentiation.threshold 600 in
theorem terms_nonneg {v : Gains} (gr : Grows v) (e M : ℕ) : 0 ≤ rootTerm v G e M ∧ 0 ≤ addedTerm v G e M := by
  have μ0 : (0 : ℝ) ≤ secrets G M / 2 ^ 512 := by positivity
  have h₁ := gr.1 e e _ _ le_rfl μ0 le_rfl
  have h₂ := gr.1 e e (1 / 2 ^ 384) _ le_rfl (by positivity) le_rfl
  have h₃ := gr.2.1 e e M (1 / 2 ^ 384) le_rfl (by positivity)
  have h₄ : (0 : ℝ) ≤ 6 * secrets G M ^ 2 / 2 ^ 513 := by positivity
  have h₅ : (0 : ℝ) ≤ M * G.n / 2 ^ 256 := by positivity
  have h₆ := (gr.2.2 e e (1 / 2 ^ 512) le_rfl (by positivity)).2
  exact ⟨by unfold rootTerm; linarith [h₁.2.2.1, h₂.2.2.1, h₃.2.2.1], by unfold addedTerm; linarith [h₁.2.2.2, h₂.2.2.2, h₃.2.2.2]⟩
theorem endsAccept_of (batch : BatchTrue) : EndsAccept := fun G V D dec B n n₀ M₀ S₀ M v hG room reads rep gr hv hM => by
  intro e
  have still (y g) : NoDraw (mistested (D := D) y g) := Hop.noDraw_map _ (Hop.noDraw_map _ (Hop.noDraw_via
    (noDraw_mapM (fun _ => Hop.noDraw_map _ (Hop.noDraw_each fun _ => noDraw_tests ..)) _) fun _ _ => trivial))
  have l : Sealed.own G M ≤ e := Nat.le_add_left ..
  have c₁ := gr.2.2 _ _ (1 / 2 ^ 384) l (by positivity)
  have c₂ := gr.2.2 _ _ (1 / 2 ^ 512) l (by positivity)
  have d₁ := gr.2.2 e e (1 / 2 ^ 384) le_rfl (by positivity)
  have d₂ := gr.2.2 e e (1 / 2 ^ 512) le_rfl (by positivity)
  have z₁ : 0 ≤ checkError G := by unfold checkError; positivity
  have z₂ : 0 ≤ blameError G := by unfold blameError; positivity
  refine near_add (batch G V _ D (B.kept dec n) n₀ M₀ S₀ M v hG room gr hv hM) ((adv_cut _ _ still _).trans (add_le_add le_rfl
    ((clash_or_key hG rep gr hv hM (tally_kept B n) _ (fun _ _ => Hop.noDraw_map _ (still _ _)) fun o y m bad => ?_).trans (add_le_add le_rfl (add_le_add c₁.1 c₂.1)))))
    (add_nonneg z₂ (add_nonneg d₁.2 d₂.2)) (terms_nonneg gr ..).1 (add_nonneg z₁ (terms_nonneg gr ..).2)
  obtain ⟨w, tr, L, rfl, b, u⟩ := ends_kept hG reads B n o y m
  refine u.imp_right fun ⟨right, seat⟩ => by_contra fun no => ?_
  rw [eval_map, mistested, eval_map, faulty, eval_map, eval_via, Seen.eval_mapM] at bad
  obtain ⟨⟨⟨P, hP, n⟩, bud⟩, fol⟩ := bad
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hP
  refine n ?_
  rw [eval_map, eval_each]
  intro τ
  have st := seat.out hG x hx
  have pub : y.2.log.pub = w.pub := b.pub
  cases x with
  | load => trivial
  | phase t c p part ts msg got =>
    obtain ⟨o, own, ⟨rfl, S, K, ht⟩, ok, kept, keyed, -⟩ := right _ hx
    have es : (fun i => (y.2.state i).1.1) = fun i => (w.st i).1 := funext fun i => congrArg (·.1) (b.st i)
    rw [← own.whole]
    exact tests_of hG ok ht own.whole (by_contra fun k => no ⟨_, pub ▸ kept, k⟩) (fun j hj => by rw [congrFun es j]; exact keyed j hj)
      (by_contra fun k => fol ⟨⟨t, c, pub ▸ st.1, fun f => k f.1⟩, bud⟩) st.2.1
open MoulinMajority.Sealed.Identify.One in
theorem acceptAlone (h : EndsAccept) : EndsAcceptAlone := fun G V D dec n A n₀ M₀ S₀ m v ok room rd rep cap => by
  obtain ⟨u, s⟩ := One.passed (H := keptCode dec n) (n := n) direct_joined ⟨fun z => owed_kept z (small_code.1 z), fun z => owed_kept z (small_code.2 z)⟩ cap.1 cap.gains.2
  have e : (cheaters A).kept dec n = _ := funext (One.kept_eq _)
  have := h G V D dec (cheaters A) n n₀ M₀ S₀ _ _ ok room rd rep (cap.gains.1.under _) (e ▸ u) (e ▸ s)
  intro c
  rw [adv_kept]
  simpa only [c, rootTerm, addedTerm, Gains.under, id, one_mul] using this
end MoulinMajority.Sealed.Identify.Sure

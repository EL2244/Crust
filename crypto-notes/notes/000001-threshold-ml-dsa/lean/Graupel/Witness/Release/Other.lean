import Graupel.Witness.Release.Fresh
open Graupel.Proof Common.Hop
/-! # Graupel: runs with another record, and sums of chances -/
noncomputable section
namespace Graupel.Control
open Classical Finset Function Common Common.Threshold Graupel.Live Graupel.Luck.Tie MeasureTheory
open Graupel.Release (Entry entries Released)
open Graupel.Reuse (ToldAt fixed_mono)
open scoped ENNReal
variable {E : Evaluator} {F : Primitives E} {T N ρ : ℕ} {C : Finset Party} {g : (z : Oracle) → z.Ans} {t : Task} {D : Dealt}
  {α : Type} {w : Conf F T N} {l l' : List Entry} {rid view : Digest}

/-! ## Sums of chances -/
theorem random_two (p : Prog Oracle Oracle.Ans α) {f f' h h' : α → Prog Oracle Oracle.Ans Prop}
    (le : ∀ g, Sure g p fun a => fixed g (f a) True + fixed g (f' a) True ≤ fixed g (h a) True + fixed g (h' a) True) :
    (Env.random Oracle.dist).Pr (p >>= f) + (Env.random Oracle.dist).Pr (p >>= f') ≤
      (Env.random Oracle.dist).Pr (p >>= h) + (Env.random Oracle.dist).Pr (p >>= h') := by
  let _ : ∀ z : Oracle, MeasurableSpace z.Ans := fun _ => ⊤
  have _ : ∀ z : Oracle, DiscreteMeasurableSpace z.Ans := fun _ => ⟨fun _ => trivial⟩
  have point (q : PMF Prop) : q True = avg q ind := (mean_ind_true q).symm
  have sum (f f' : α → Prog Oracle Oracle.Ans Prop) : lazy Oracle.dist (p >>= f) (fun _ => none) True + lazy Oracle.dist (p >>= f') (fun _ => none) True =
      ∫⁻ g, avg (fixed g p) (fun a => fixed g (f a) True + fixed g (f' a) True) ∂whole Oracle.dist := by
    have e (g : (z : Oracle) → z.Ans) : cover (fun _ => none) g = g := rfl
    rw [point, point, lazy_eq_integral, lazy_eq_integral]
    simp only [e]
    rw [← lintegral_add_right _ (measurable_fixed _ _)]
    refine lintegral_congr fun g => ?_
    rw [← point, ← point, avg_add', Hop.fixed_bind, Hop.fixed_bind]
    exact congrArg₂ _ (PMF.bind_apply ..) (PMF.bind_apply ..)
  simp only [Env.Pr, Out.law_random]
  rw [← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), ← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) ?_
  rw [sum, sum]
  exact lintegral_mono fun g => avg_le_avg (sure_support (le g))
theorem real_low' {X x e : ℝ≥0∞} (small : e ≤ 3 * slip) (fin : x ≠ ⊤) (h : X ≤ x + e +
    1 / 2 ^ 370 + (.ofReal (2 ^ (-1480 : ℝ)) + .ofReal (2 ^ (-3100 : ℝ)))) : X.toReal - 1 / 2 ^ 20 ≤ x.toReal := by
  have tiny {e : ℝ} (h : e ≤ -30) : ENNReal.ofReal (2 ^ e) ≤ 1 / 2 ^ 30 := by
    refine (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le one_le_two h)).trans_eq ?_
    rw [Real.rpow_neg zero_le_two, ENNReal.ofReal_inv_of_pos (by positivity), one_div]
    norm_num
  have less {n : ℕ} (h : 30 ≤ n) : (1 : ℝ≥0∞) / 2 ^ n ≤ 1 / 2 ^ 30 := ENNReal.div_le_div_left (pow_le_pow_right₀ one_le_two h) _
  have := ENNReal.toReal_mono (by finiteness) (h.trans (add_le_add (add_le_add
    (add_le_add_right (small.trans (mul_le_mul_right (slip_le.trans (less (by norm_num))) 3)) _) (less (by norm_num)))
    (add_le_add (tiny (by norm_num)) (tiny (by norm_num)))))
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add fin (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness)] at this
  simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_one] at this
  linarith
theorem real_low {p : Prog Oracle Oracle.Ans Prop} {X e : ℝ≥0∞} (small : e ≤ 3 * slip) (h : X ≤ lazy Oracle.dist p (fun _ => none) True + e +
    1 / 2 ^ 370 + (.ofReal (2 ^ (-1480 : ℝ)) + .ofReal (2 ^ (-3100 : ℝ)))) : X.toReal - 1 / 2 ^ 20 ≤ (Env.random Oracle.dist).Pr p := by
  rw [Env.Pr, Out.law_random]
  exact real_low' small (PMF.apply_ne_top _ _) h

/-! ## Another record -/
/-- The game's answer to a move, with the entries ent. -/
def noting (ent : Conf F T N → (x : Move (scheme F T N)) → x.Reply → List Entry) (x : Move (scheme F T N)) (g : Conf F T N × List Entry) :
    Prog Oracle Oracle.Ans (x.Reply × Conf F T N × List Entry) := (fun r => (r.1, r.2, ent g.1 x r.1 ++ g.2)) <$> (model F T N).answer x g.1
variable {ent : Conf F T N → (x : Move (scheme F T N)) → x.Reply → List Entry} {p : Player F T N α}
theorem serve_early (none : ∀ w x r, Builds.Early F T N x → ent w x r = []) (early : Builds.Moves (Builds.Early F T N) p) (w l) :
    p.serve (noting ent) (w, l) = (fun r => (r.1, r.2, l)) <$> p.serve (model F T N).answer w := by
  induction p generalizing w with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext fun b => ih b (early b) w)
  | ask x k ih =>
    refine (bind_map_left (m := Prog _ _) ..).trans (Eq.trans ?_ (_root_.map_bind (m := Prog _ _) ..).symm)
    exact bind_congr fun r => by rw [none w x r.1 early.1]; exact ih r.1 (early.2 _) r.2
theorem entries_early (w : Conf F T N) (x r) (early : Builds.Early F T N x) : entries F T N w x r = [] :=
  List.eq_nil_iff_forall_not_mem.2 fun _ m => by obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl, -⟩ := mem_entries m; exact early
theorem Plays.noting {P} (h : Plays g p w P) : Sure g (p.serve (noting ent) (w, l)) fun r => P (r.1, r.2.1) ∧ l ⊆ r.2.2 := by
  induction p generalizing w l with
  | ret a => exact ⟨h, List.Subset.refl _⟩
  | draw q f ih => exact fun b m => ih b (h b m)
  | ask x f ih => exact sure_bind.2 (sure_map.2 ((sure_bind.1 h).mono fun r u => Sure.mono (ih r.1 u) fun _ v =>
      ⟨v.1, List.Subset.trans (List.subset_append_right ..) v.2⟩))
theorem round_gets {vs} {live : Party → ByAttempt (Kept E × Pick)} {z : Party → Entry} (L : List Party) (nd : L.Nodup) :
    ∀ {w : Conf F T N} {l}, Kept' D w → (∀ j ∈ L, ¬ w.log.Corrupt j) → w.log.events.length + L.length ≤ 2 ^ 40 →
    (∀ j ∈ L, State.run (w.state j) ρ = .told t rid view (live j) ∧ State.Alive (w.state j) rid ∧ On (fun a => (live j a).isSome) vs) →
    (∀ w' : Conf F T N, Kept' D w' → ∀ j ∈ L, State.run (w'.state j) ρ = .told t rid view (live j) → ∀ u n,
      z j ∈ ent w' (.step j ρ (.inr (.values vs))) (some (.responseShares u, n))) →
    Sure g ((round F T N ρ (.inr (.values vs)) L).serve (noting ent) (w, l)) fun r => l ⊆ r.2.2 ∧ ∀ j ∈ L, z j ∈ r.2.2 := by
  induction L with
  | nil => exact fun _ _ _ _ _ => ⟨List.Subset.refl _, nofun⟩
  | cons j L ih =>
    intro w l kept clean small told opens
    obtain ⟨out, nd⟩ := List.nodup_cons.1 nd
    obtain ⟨now, alive, full⟩ := told j (.head _)
    have other {i} (m : i ∈ L) : i ≠ j := fun e => out (e ▸ m)
    refine sure_bind.2 (sure_map.2 (((answer_step (x := .inr (.values vs)) ⟨clean j (.head _), allows_short (by simp at small; omega) ..,
      nofun⟩ rfl (step_told now alive full)).and (kept.move _)).mono ?_))
    rintro ⟨y, w'⟩ ⟨⟨_, ⟨u, rfl, -⟩, rfl, log, same⟩, kept'⟩
    dsimp only at log same kept'
    refine (sure_serve_bind (p := round F T N ρ (.inr (.values vs)) L)).2 (Sure.mono (ih nd kept'
      (fun i m => log ▸ corrupt_add.not.2 (clean i (.tail _ m))) (by simp [log, Log.add] at small ⊢; omega)
      (fun i m => same i (other m) ▸ told i (.tail _ m)) fun w' k' i m => opens w' k' i (.tail _ m))
      fun r ⟨sub, b⟩ => ⟨List.Subset.trans (List.subset_append_right ..) sub, fun i m => ?_⟩)
    rcases List.mem_cons.1 m with rfl | m
    exacts [sub (List.mem_append_left _ (opens w kept i (.head _) now ..)), b i m]

/-! ## The state after step W2 -/
variable {κ : Keys} {a₀ : Fin (T - 1) → RQ} {K : Party × Party → Key} {r : Record} {before after : Party → State E}
  {blocks : List E.Block} {u : Party → Seed} {I : Finset Attempt} {msg : Bytes}
variable (F T N g) in
/-- The live attempts of party j. -/
def liveAt (D : Dealt) (t : Task) (rid : Digest) (blocks : List E.Block) (u : Party → Seed) (I : Finset Attempt) (r : Record) (j : Party) :
    ByAttempt (Kept E × Pick) := fun a =>
  (if a ∈ I then (made F T N g D t rid blocks u j a).map (·.1) else none).bind fun k => (r.picks a).map (k, ·.2.2)
theorem told_run (h : ToldAt F T N g D ρ t rid blocks u I msg before r after view) {j} (m : j ∈ t.signers) :
    (after j).run ρ = .told t rid view (liveAt F T N g D t rid blocks u I r j) := (congrArg (State.run · ρ) (h.state j m)).trans (update_self ..)
theorem mem_live {j a k} : k ∈ liveAt F T N g D t rid blocks u I r j a ↔ a ∈ I ∧ ∃ b ∈ blocks[a.val / 7]?, ∃ y ∈ r.picks a,
    k = (keptOf F (D.state E T N j).secrets t.signers (u j) rid a b, y.2.2) := by
  unfold liveAt made
  by_cases m : a ∈ I <;> cases blocks[a.val / 7]? <;> cases r.picks a <;> simp [m, committed_kept, eq_comm]
theorem told_listed (h : ToldAt F T N g D ρ t rid blocks u I msg before r after view) (has : ∀ a ∈ I, (blocks[a.val / 7]?).isSome)
    (lie : Fin P4 → Fin P4) (j) : On (fun a => (liveAt F T N g D t rid blocks u I r j a).isSome) fun a => (r.values a).map lie := fun a => by
  dsimp only
  rw [h.values a]
  by_cases n : a ∈ I
  · obtain ⟨b, e⟩ := Option.isSome_iff_exists.1 (has a n)
    rw [liveAt, if_pos n, made, e]; cases r.picks a <;> simp
  · simp [h.out a n, liveAt]
/-- With at most four signers the coordinator's values are the true ones. -/
theorem toldAt_true (h : ToldAt F T N g (dealtBy F T N κ a₀ K) ρ t rid blocks u I msg before r after view)
    (secrets : ∀ j ∈ t.signers, (before j).secrets = dealt F T N κ a₀ K j) (few : #C < T) (many : T ≤ #t.signers)
    (good : ∀ j ∈ t.signers, j.val < N ∧ j ∉ C) (small : #t.signers ≤ 4) (most : N ≤ 128)
    (exact : Two.Up.Setup.Exact (setup E T N C) κ.below) (alike : E.Alike) (passes : ∀ b, E.passes b) {a : Attempt} {y α}
    (pick : r.picks a = some y) (eb : blocks[a.val / 7]? = some (E.eval κ.table α)) : GoodChallenge y.2.2.2 ∧
      r.values a = some (rejectionTest (generate (seedOf κ.sk) α) a.position y.2.2.2 κ.s κ.Γ).1 := by
  obtain ⟨formed, -, found, values⟩ := h.scene (C := C) (v' := 0) secrets many good pick eb fun _ _ => rfl
  exact ⟨(offsetOf_spec found).1, (values alike.value).trans (congrArg some
    (value_four formed ⟨few, most, exact, passes _, (offsetOf_spec found).1, alike⟩ small))⟩
end Graupel.Control

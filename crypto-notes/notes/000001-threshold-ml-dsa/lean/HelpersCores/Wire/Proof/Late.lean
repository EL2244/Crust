import HelpersCores.Wire.Proof.Rewrite
/-! # From sums of rows to the layer with no key -/
set_option linter.unusedSectionVars false
noncomputable section
namespace HelpersCores.Wire
open Classical Finset Function Common Common.Channels Shape
open scoped ENNReal
variable {Id U ρ Λ K : Type} [AddCommGroup U] [LinearOrder Id] [Fintype Id] [Fintype U] (S : Shape Id U ρ Λ)

abbrev midRows := family fun r => rowMid (U := U) (S.holders r)
theorem mid_turn (r : ρ) (x : Turn Id) (c) : lawWith (midRows S) (turn r x) c = (rowMid (S.holders r) x (c r)).map fun o => (o.1, update c r o.2) := lawWith_call ..
/-- A sum may be drawn before its first use. -/
theorem early (A : Cells Id U ρ Prop) (r : ρ) (c) (h : (c r).1 = none) :
    win (midRows S) A c = mean (unif U) fun v => win (midRows S) A (update c r (some v, (c r).2)) := by
  induction A generalizing c with
  | ret a => simp only [win_ret, mean_const]
  | draw l k ih => simp only [win_draw]; rw [mean_comm]; exact mean_congr _ fun b _ => ih b c h
  | ask y k ih =>
    obtain ⟨r', x⟩ := y
    simp only [win_ask, family, mean_map]
    by_cases e : r' = r
    · subst e
      simp only [update_self, update_idem]
      cases x with
      | touch => simp only [rowMid, mean_pure, update_eq_self]; exact ih _ c h
      | total => simp only [rowMid, h, sumOf, Option.elim, mean_map, mean_pure]
      | part j =>
        simp only [rowMid]; split_ifs
        · simp only [mean_pure, update_eq_self]; exact ih _ c h
        · simp only [h, sumOf, Option.elim, mean_map, mean_pure]
        · simp only [mean_map]; rw [mean_comm]
          exact mean_congr _ fun o _ => (ih o _ (by rw [update_self]; exact h)).trans (by simp only [update_self, update_idem])
    · simp only [update_of_ne e]; rw [mean_comm]
      exact mean_congr _ fun o _ => (ih o.1 _ (by rwa [update_of_ne (Ne.symm e)])).trans (by simp only [update_of_ne (Ne.symm e), update_comm e])
theorem mid_touches (l) (c) : lawWith (midRows S) (touches l) c = .pure ((), c) := by
  induction l with
  | nil => rfl
  | cons y l ih => simp only [touches, lawWith_seq, mid_turn, rowMid, PMF.pure_map, PMF.pure_bind, update_eq_self, ih]
theorem mid_totals {l l' : List (ρ × (U →+ U))} {c} {f : ρ → U} (h : ∀ y ∈ l, (c y.1).1 = some (f y.1)) (φ) :
    mean (lawWith (midRows S) (totals (l ++ l')) c) φ = mean (lawWith (midRows S) (totals l') c) fun o => φ ((l.map fun y => y.2 (f y.1)).sum + o.1, o.2) := by
  induction l generalizing φ with
  | nil => simp
  | cons y l ih =>
    have e := h y List.mem_cons_self
    simp only [List.cons_append, totals, mean_lawWith_seq, mid_turn, rowMid, e, sumOf, Option.elim_some, mean_map, mean_pure, mean_lawWith_pure]
    rw [show update c y.1 (some (f y.1), (c y.1).2) = c by rw [← e, update_eq_self], ih fun z hz => h z (List.mem_cons_of_mem _ hz)]
    simp only [List.map_cons, List.sum_cons, add_assoc]

variable (μ : PMF K) (ε : ℝ)
/-- The state on sums under the key `κ`. `D r` is the seed of a row that opened under a sum that is hard to guess. -/
def cellsOf (s : Shown Id U ρ Λ) (g : Inputs Id U ρ Λ K) (D : ρ → K → U) (κ : K) (r : ρ) : Option U × (Id → Option U) :=
  (if S.secret r then (s.seeds r).map (·.getD (D r κ)) else (s.rows r).map (g.rows r κ - ·), s.parts r)
def notesOf (s : Shown Id U ρ Λ) (g : Inputs Id U ρ Λ K) (κ : K) : Notes Id U ρ Λ := (s.rows, fun l j => (s.sent l j).map (g.sent l j κ, ·))
theorem notes_outs (s : Shown Id U ρ Λ) (g : Inputs Id U ρ Λ K) (κ : K) (l : Λ) : (notesOf s g κ).outs l = s.sent l :=
  funext fun j => by cases e : s.sent l j <;> simp [notesOf, Notes.outs, e]
structure Sane (s : Shown Id U ρ Λ) (D : ρ → K → U) : Prop where
  plain : ∀ r, s.rows r ≠ none → ¬ S.secret r
  hard : ∀ r, s.seeds r = some none → ∀ γ, μ.map (fun κ => S.test r (D r κ)) γ ≤ .ofReal ε
def lateWin (P : Prog (Op Id U ρ Λ K) Op.Reply Prop) (t : Shown Id U ρ Λ × Inputs Id U ρ Λ K) : ℝ≥0∞ :=
  mean (lawWith (S.late μ ε) P t) fun r => ind (r.1 ∨ r.2.2.unfit)
theorem lateWin_unfit (P : Prog (Op Id U ρ Λ K) Op.Reply Prop) {t : Shown Id U ρ Λ × Inputs Id U ρ Λ K} (h : t.2.unfit) : lateWin S μ ε P t = 1 :=
  (mean_congr _ fun r hr => ind_pos (.inr (lawWith_inv (Inv := fun t : _ × Inputs Id U ρ Λ K => t.2.unfit) (fun x t h r hr => by
    obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact .inl h) P h r hr))).trans (mean_const ..)
theorem mean_hit {α : Type} (ν : PMF α) (f : α → U) (γ : U) : mean ν (fun a => ind (f a = γ)) = ν.map f γ := by
  rw [← mean_ind_eq, mean_map]

theorem late_le (ok : S.Ok ε) (P : Prog (Op Id U ρ Λ K) Op.Reply Prop) {n : ℕ} (hP : P.Calls Op.isPeek n) {s g D} (sane : Sane S μ ε s D) :
    mean μ (fun κ => win (under (midRows S) (onSums S κ)) P (notesOf s g κ, cellsOf S s g D κ)) ≤ lateWin S μ ε P (s, g) + n * .ofReal ε := by
  induction P generalizing n s g D with
  | ret a => simp only [win_ret, mean_const, lateWin, lawWith, mean_pure]; exact (ind_mono .inl).trans le_self_add
  | draw l k ih =>
    simp only [win_draw, lateWin, lawWith, mean_bind]
    rw [mean_comm, ← mean_add_const]
    exact mean_mono _ fun b _ => ih b (hP b) sane
  | ask x k ih =>
    have e : lateWin S μ ε (.ask x k) (s, g) = mean (S.sim x s) fun r =>
        lateWin S μ ε (k r.1) (r.2, { note s g x with unfit := g.unfit ∨ ¬ S.Fits μ ε s g x }) := by
      simp only [lateWin, lawWith, mean_bind, late, mean_map]
    rw [e]
    by_cases fit : S.Fits μ ε s g x
    swap
    · simp only [lateWin_unfit S μ ε _ (t := (_, { note s g x with unfit := g.unfit ∨ ¬ S.Fits μ ε s g x })) (.inr fit), mean_const]
      exact (mean_le_one _ fun _ => win_le_one ..).trans le_self_add
    generalize hg : ({ note s g x with unfit := g.unfit ∨ ¬ S.Fits μ ε s g x } : Inputs Id U ρ Λ K) = g'
    have g₁ : g'.rows = (note s g x).rows := hg ▸ rfl
    have g₂ : g'.sent = (note s g x).sent := hg ▸ rfl
    clear hg e
    -- The answer and the new states are drawn from one law under each key.
    have drawn {β : Type} (ν : PMF β) (o : β → x.Reply) (s' : β → Shown Id U ρ Λ) (D' : β → ρ → K → U) (hs : S.sim x s = ν.map fun b => (o b, s' b))
        (sane' : ∀ b, Sane S μ ε (s' b) (D' b)) (free : x.isPeek = false) (real : ∀ κ φ, mean (under (midRows S) (onSums S κ) x (notesOf s g κ, cellsOf S s g D κ)) φ =
          mean ν fun b => φ (o b, notesOf (s' b) g' κ, cellsOf S (s' b) g' (D' b) κ)) :
        mean μ (fun κ => win (under (midRows S) (onSums S κ)) (.ask x k) (notesOf s g κ, cellsOf S s g D κ)) ≤
          mean (S.sim x s) (fun r => lateWin S μ ε (k r.1) (r.2, g')) + n * .ofReal ε := by
      simp only [win_ask, real, hs, mean_map]
      rw [mean_comm, ← mean_add_const]
      exact mean_mono _ fun b _ => ih _ (by simpa [free] using hP.2 (o b)) (sane' b)
    have same (h₁ : g'.rows = g.rows) (s' κ) : cellsOf S s' g' D κ = cellsOf S s' g D κ := by unfold cellsOf; rw [h₁]
    have same' (h₂ : g'.sent = g.sent) (s' κ) : notesOf s' g' κ = notesOf s' g κ := by unfold notesOf; rw [h₂]
    cases x with
    | row r y =>
      simp only [note] at g₁ g₂
      cases e : s.rows r with
      | some o =>
        simp only [e, reduceCtorEq, if_false] at g₁ g₂
        refine drawn (.pure ()) (fun _ => o) (fun _ => s) (fun _ => D) (by simp only [sim, e, Option.elim_some, PMF.pure_map]) (fun _ => sane) rfl fun κ φ => ?_
        simp only [under, onSums, show (notesOf s g κ).1 r = _ from e, Option.elim_some, mean_map, mean_lawWith_pure, mean_pure, same g₁, same' g₂]
      | none =>
        simp only [e, if_true] at g₁ g₂
        refine drawn (unif U) id (fun o => { s with rows := update s.rows r (some o) }) (fun _ => D) (by simp only [sim, e, Option.elim_none]; rfl)
          (fun o => ⟨fun r' h => ?_, sane.hard⟩) rfl fun κ φ => ?_
        · by_cases z : r' = r
          exacts [z ▸ fit, sane.plain r' (by simpa only [update_of_ne z] using h)]
        simp only [under, onSums, show (notesOf s g κ).1 r = _ from e, Option.elim_none, mean_map, mean_lawWith_map, mid_turn, rowMid, cellsOf,
          if_neg (show ¬ S.secret r from fit), e, Option.map_none, sumOf]
        rw [← mean_unif_equiv (Equiv.subLeft (y κ))]
        refine mean_congr _ fun o _ => congrArg φ (Prod.ext (sub_sub_cancel ..) (Prod.ext ?_ (funext fun r' => ?_)))
        · simp only [notesOf, g₂, Equiv.subLeft_apply, sub_sub_cancel]
        · by_cases z : r' = r <;> simp [z, cellsOf, g₁, show ¬ S.secret r from fit]
    | send j l x T =>
      have rows : g'.rows = g.rows := by rw [g₁, note]; split_ifs <;> rfl
      by_cases c : j ∉ S.members l ∨ s.sent l j ≠ none
      · refine drawn (.pure ()) (fun _ => (s.sent l j).getD 0) (fun _ => s) (fun _ => D) (by simp only [sim, if_pos c, PMF.pure_map]) (fun _ => sane) rfl fun κ φ => ?_
        simp only [under, onSums, mean_map, mean_lawWith_seq, mid_touches, mean_pure, notes_outs, if_pos c, mean_lawWith_pure, same rows]
        refine congrArg (fun N => φ (_, N, _)) (Prod.ext rfl (funext fun l' => funext fun i => ?_))
        simp only [notesOf, g₂, note]
        split_ifs with z
        · by_cases w : l' = l ∧ i = j
          · simp [w.1, w.2, z]
          · by_cases w' : l' = l
            · subst w'; simp only [update_self, update_of_ne fun e : i = j => w ⟨rfl, e⟩]
            · simp only [update_of_ne w']
        · rfl
      obtain ⟨hj, new⟩ : j ∈ S.members l ∧ s.sent l j = none := by simpa using c
      simp only [note, new, if_true] at g₂
      have put (o κ) (sd) : notesOf { s with sent := update s.sent l (update (s.sent l) j (some o)), seeds := sd } g' κ = (notesOf s g κ).put l j (x κ) o := by
        refine Prod.ext rfl (funext fun l' => funext fun i => ?_)
        by_cases w : l' = l
        · subst w; by_cases w : i = j <;> simp [notesOf, Notes.put, g₂, w]
        · simp [notesOf, Notes.put, g₂, w]
      by_cases last : Last (s.sent l) (S.members l) j
      swap
      · refine drawn (unif U) id (fun o => { s with sent := update s.sent l (update (s.sent l) j (some o)) }) (fun _ => D)
          (by simp only [sim, if_neg c, if_neg last]; rfl) (fun _ => ⟨sane.plain, sane.hard⟩) rfl fun κ φ => ?_
        simp only [under, onSums, mean_map, mean_lawWith_seq, mid_touches, mean_pure, notes_outs, if_neg c, if_neg last, mean_lawWith_map, mean_lawWith_sample,
          same rows, put]
        rfl
      obtain ⟨f₁, f₂, f₃⟩ := fit hj new last
      have tot (κ) : ∀ y ∈ S.reads l, (cellsOf S s g D κ y.1).1 = some (g.rows y.1 κ - (s.rows y.1).getD 0) := fun y hy => by
        obtain ⟨o, e⟩ := Option.ne_none_iff_exists'.1 (f₁ y hy)
        simp only [cellsOf, if_neg (sane.plain _ (f₁ y hy)), e, Option.map_some, Option.getD_some]
      have sum (κ) (v : U) : x κ + others ((notesOf s g κ).ins l) (S.members l) j +
          (((S.reads l).map fun y => y.2 (g.rows y.1 κ - (s.rows y.1).getD 0)).sum + v) - others (s.sent l) (S.members l) j =
          v + S.sum g l j x κ - S.known s l j := by
        have : others ((notesOf s g κ).ins l) (S.members l) j = ∑ i ∈ (S.members l).erase j, g.sent l i κ := sum_congr rfl fun i hi => by
          obtain ⟨o, e⟩ := Option.ne_none_iff_exists'.1 (last i hi)
          simp [notesOf, Notes.ins, e]
        simp only [this, sub_eq_add_neg, map_add, map_neg, List.sum_map_add, Shape.sum, known, neg_add]
        rw [show ((S.reads l).map fun y => -y.2 ((s.rows y.1).getD 0)).sum = -((S.reads l).map fun y => y.2 ((s.rows y.1).getD 0)).sum by
          rw [List.sum_neg, List.map_map]; rfl]
        abel
      cases e : S.lead l with
      | none =>
        obtain ⟨v, rfl, hv⟩ : ∃ v, T = some v ∧ ∀ κ, S.sum g l j x κ = v := by
          cases T with
          | none => simp [e] at f₃
          | some v => exact ⟨v, rfl, f₃⟩
        refine drawn (.pure ()) (fun _ => v - S.known s l j) (fun _ => { s with sent := update s.sent l (update (s.sent l) j (some (v - S.known s l j))) })
          (fun _ => D) (by simp only [sim, if_neg c, if_pos last, e, Option.elim_none, PMF.pure_map, Option.getD_some]) (fun _ => ⟨sane.plain, sane.hard⟩) rfl
          fun κ φ => ?_
        simp only [under, onSums, mean_map, mean_lawWith_seq, mid_touches, mean_pure, notes_outs, if_neg c, if_pos last, mean_lawWith_map, Shape.rows, e,
          mid_totals S (f := fun r => g.rows r κ - (s.rows r).getD 0) (tot κ), Option.toList_none, List.map_nil, totals, mean_lawWith_pure, sum, hv, zero_add, same rows, put]
        rfl
      | some r =>
        have sec := (ok.lead l r e).2
        have fresh := f₂ r e
        refine drawn (unif U) id (fun o => { s with
            sent := update s.sent l (update (s.sent l) j (some o)), seeds := update s.seeds r (some (T.map (o + S.known s l j - ·))) })
          (fun o => update D r fun κ => o + S.known s l j - S.sum g l j x κ) (by simp only [sim, if_neg c, if_pos last, e, Option.elim_some]; rfl)
          (fun o => ⟨sane.plain, fun r' h γ => ?_⟩) rfl fun κ φ => ?_
        · by_cases z : r' = r
          · subst z
            obtain rfl : T = none := by simpa using h
            obtain ⟨r₀, h₀, hard⟩ := f₃
            obtain rfl : r' = r₀ := Option.some.inj (e.symm.trans h₀)
            refine le_trans (le_of_eq ?_) (hard (S.test r' (o + S.known s l j) - γ))
            simp only [← mean_hit, update_self, map_sub]
            exact mean_congr _ fun κ _ => ind_congr (by rw [sub_eq_iff_eq_add', eq_sub_iff_add_eq, eq_comm])
          · rw [update_of_ne z]; exact sane.hard r' (by simpa only [update_of_ne z] using h) γ
        simp only [under, onSums, mean_map, mean_lawWith_seq, mid_touches, mean_pure, notes_outs, if_neg c, if_pos last, mean_lawWith_map, Shape.rows, e,
          mid_totals S (f := fun r => g.rows r κ - (s.rows r).getD 0) (tot κ), Option.toList_some, List.map_cons, List.map_nil, totals, mean_lawWith_pure, mid_turn, rowMid, AddMonoidHom.id_apply, add_zero, sum,
          show (cellsOf S s g D κ r).1 = none by simp only [cellsOf, if_pos sec, fresh, Option.map_none], sumOf, Option.elim_none, put]
        rw [← mean_unif_equiv (Equiv.addRight (S.known s l j - S.sum g l j x κ))]
        refine mean_congr _ fun o _ => ?_
        rw [Equiv.coe_addRight, show o + (S.known s l j - S.sum g l j x κ) + S.sum g l j x κ - S.known s l j = o by abel]
        refine congrArg (fun c => φ (o, _, c)) (funext fun r' => ?_)
        by_cases z : r' = r
        · subst z
          cases T with
          | none => simp [cellsOf, sec, add_sub_assoc]
          | some v => simp [cellsOf, sec, add_sub_assoc, f₃ κ]
        · simp [cellsOf, z, rows]
    | part r j T =>
      have rows : g'.rows = g.rows := g₁
      have sent : g'.sent = g.sent := g₂
      have law (κ φ) : mean (under (midRows S) (onSums S κ) (.part r j T) (notesOf s g κ, cellsOf S s g D κ)) φ =
          mean (rowMid (S.holders r) (.part j) (cellsOf S s g D κ r)) fun o => φ (o.1, notesOf s g κ, update (cellsOf S s g D κ) r o.2) := by
        simp only [under, onSums, mean_map, mean_lawWith_map, mid_turn]
      have put (o κ) (sd) (h : ∀ r', r' ≠ r → sd r' = s.seeds r') : cellsOf S { s with parts := update s.parts r (update (s.parts r) j (some o)), seeds := sd } g D κ =
          update (cellsOf S s g D κ) r (if S.secret r then (sd r).map (·.getD (D r κ)) else (s.rows r).map (g.rows r κ - ·), update (s.parts r) j (some o)) :=
        funext fun r' => by by_cases z : r' = r <;> simp [cellsOf, z, h r']
      by_cases c : j ∉ S.holders r ∨ s.parts r j ≠ none
      · refine drawn (.pure ()) (fun _ => (s.parts r j).getD 0) (fun _ => s) (fun _ => D) (by simp only [sim, if_pos c, PMF.pure_map]) (fun _ => sane) rfl fun κ φ => ?_
        rw [law, rowMid, if_pos (by exact c)]
        simp only [mean_pure, update_eq_self, same rows, same' sent]; rfl
      obtain ⟨hj, new⟩ : j ∈ S.holders r ∧ s.parts r j = none := by simpa using c
      by_cases last : Last (s.parts r) (S.holders r) j
      swap
      · refine drawn (unif U) id (fun o => { s with parts := update s.parts r (update (s.parts r) j (some o)) }) (fun _ => D)
          (by simp only [sim, if_neg c, if_neg last]; rfl) (fun _ => ⟨sane.plain, sane.hard⟩) rfl fun κ φ => ?_
        rw [law, rowMid, if_neg (by exact c), if_neg (by exact last)]
        simp only [mean_map, same rows, same' sent, put _ _ s.seeds fun _ _ => rfl]; rfl
      have f := fit hj new last
      have fixed (v : U) (h₁ : S.sim (.part r j T : Op Id U ρ Λ K) s = .pure (v - others (s.parts r) (S.holders r) j,
          { s with parts := update s.parts r (update (s.parts r) j (some (v - others (s.parts r) (S.holders r) j))) })) (h₂ : ∀ κ, (cellsOf S s g D κ r).1 = some v) :=
        drawn (.pure ()) (fun _ => v - others (s.parts r) (S.holders r) j)
          (fun _ => { s with parts := update s.parts r (update (s.parts r) j (some (v - others (s.parts r) (S.holders r) j))) }) (fun _ => D)
          (by rw [h₁, PMF.pure_map]) (fun _ => ⟨sane.plain, sane.hard⟩) rfl fun κ φ => by
          rw [law, rowMid, if_neg (by exact c), if_pos (by exact last), h₂]
          simp only [sumOf, Option.elim_some, mean_map, mean_pure, same rows, same' sent, put _ _ s.seeds fun _ _ => rfl]
          rw [← h₂ κ]; rfl
      by_cases sec : S.secret r
      · rw [if_pos sec] at f
        cases e : s.seeds r with
        | some v =>
          obtain ⟨v, rfl⟩ : ∃ u, v = some u := Option.ne_none_iff_exists'.1 fun z => f (z ▸ e)
          exact fixed v (by simp only [sim, if_neg c, if_pos last, if_pos sec, e, Option.elim_some, Option.getD_some]) fun κ => by simp [cellsOf, sec, e]
        | none =>
          refine drawn (unif U) id (fun o => { s with
              parts := update s.parts r (update (s.parts r) j (some o)), seeds := update s.seeds r (some (some (o + others (s.parts r) (S.holders r) j))) })
            (fun _ => D) (by simp only [sim, if_neg c, if_pos last, if_pos sec, e, Option.elim_none]; rfl) (fun o => ⟨sane.plain, fun r' h => ?_⟩) rfl fun κ φ => ?_
          · by_cases z : r' = r
            · simp [z] at h
            · exact sane.hard r' (by simpa only [update_of_ne z] using h)
          rw [law, rowMid, if_neg (by exact c), if_pos (by exact last), show (cellsOf S s g D κ r).1 = none by simp only [cellsOf, if_pos sec, e, Option.map_none]]
          simp only [sumOf, Option.elim_none, mean_map, same rows, same' sent, fun o κ v => put o κ (update s.seeds r v) fun _ z => update_of_ne z ..]
          rw [← mean_unif_equiv (Equiv.addRight (others (s.parts r) (S.holders r) j))]
          simp [cellsOf, sec, notesOf]
      · rw [if_neg sec] at f
        obtain ⟨o, e⟩ := Option.ne_none_iff_exists'.1 f.1
        exact fixed (T - o) (by simp only [sim, if_neg c, if_pos last, if_neg sec, e, Option.getD_some]) fun κ => by simp [cellsOf, sec, e, f.2 κ]
    | peek r γ =>
      have rows : g'.rows = g.rows := g₁
      have sent : g'.sent = g.sent := g₂
      have sec : S.secret r := fit
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := hP.1; simp [Op.isPeek] at this; omega⟩
      have next (b : Prop) := ih b (n := m) (by simpa [Op.isPeek] using hP.2 b) (g := g') sane
      simp only [same rows, same' sent] at next
      simp only [win_ask, sim, mean_pure, under, onSums, mean_map, mean_lawWith_map, mid_turn, rowMid]
      have miss {α : Type} (ν : PMF α) (p : α → Prop) (F : α → Prop → ℝ≥0∞) (h : ∀ a b, F a b ≤ 1) :
          mean ν (fun a => F a (p a)) ≤ mean ν (fun a => F a False) + mean ν fun a => ind (p a) := by
        rw [← mean_add]
        refine mean_mono _ fun a _ => ?_
        by_cases z : p a
        · rw [ind_pos z]; exact (h ..).trans le_add_self
        · rw [eq_false z]; exact le_self_add
      have fin (a : ℝ≥0∞) : a + m * .ofReal ε + .ofReal ε = a + (m + 1 : ℕ) * .ofReal ε := by push_cast; ring
      rcases e : s.seeds r with _ | _ | v
      · simp only [show ∀ κ, (cellsOf S s g D κ r).1 = none by simp [cellsOf, sec, e], sumOf, Option.elim_none, reduceCtorEq, false_and, exists_false]
        refine (mean_mono _ fun κ _ => (miss _ _ (fun v b => win (under (midRows S) (onSums S κ)) (k b)
          (notesOf s g κ, update (cellsOf S s g D κ) r (some v, (cellsOf S s g D κ r).2))) fun _ _ => win_le_one ..).trans
          (add_le_add (le_of_eq (b := win (under (midRows S) (onSums S κ)) (k False) (notesOf s g κ, cellsOf S s g D κ)) ?_)
            ((mean_hit ..).trans_le (ok.large r γ sec)))).trans
          (by rw [mean_add_const]; exact (add_le_add (next False) le_rfl).trans_eq (fin _))
        simp only [← win_serve]
        exact (early S _ r _ (by simp [cellsOf, sec, e])).symm
      · have h (κ) : (cellsOf S s g D κ r).1 = some (D r κ) := by simp [cellsOf, sec, e]
        simp only [h, sumOf, Option.elim_some, mean_pure, Option.some.injEq, reduceCtorEq, false_and, exists_false]
        simp only [← h, Prod.mk.eta, update_eq_self]
        exact (miss μ _ (fun κ b => win _ (k b) (notesOf s g κ, cellsOf S s g D κ)) fun _ _ => win_le_one ..).trans
          ((add_le_add (next False) (by rw [mean_hit]; exact sane.hard r e γ)).trans_eq (fin _))
      · have h (κ) : (cellsOf S s g D κ r).1 = some v := by simp [cellsOf, sec, e]
        simp only [h, sumOf, Option.elim_some, mean_pure, Option.some.injEq, exists_eq_left']
        refine le_trans (le_of_eq (mean_congr _ fun κ _ => ?_)) ((next _).trans (by gcongr; omega))
        rw [← h κ, update_eq_self]

theorem layerHolds : LayerHolds := fun Id U ρ Λ K _ _ _ _ S μ ε P Qg h0 ok hP => by
  have (κ : K) : mean (lawWith (S.ground Pads.real) (P.serve (S.code κ) fun _ => none) (fun _ => none, fun _ => (fun _ => none, fun _ => none))) (fun r => ind r.1.1) ≤
      win (under (midRows S) (onSums S κ)) P (notesOf {} {} κ, cellsOf S {} {} 0 κ) := by
    have a := pads_le S (Prod.fst <$> P.serve (S.code κ) fun _ => none)
    rw [win, mean_lawWith_map, win_serve, sums_eq S ok, ← win_serve] at a
    refine a.trans ((family_le (fun r => row_le (ok.held r)) _).trans_eq ?_)
    rw [win_serve]
    exact congrArg _ (Prod.ext rfl (funext fun r => by simp [cellsOf]))
  have := (mean_mono μ fun κ _ => this κ).trans (late_le S μ ε ok P hP (D := 0) ⟨fun _ h => absurd rfl h, nofun⟩)
  refine toReal_le_add_ofReal (mean_ne_top _ fun _ => ind_le_one _) (by positivity) (this.trans_eq ?_)
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]; rfl
end HelpersCores.Wire

import LateApproval.Proof.Hide.Bit
import LateApproval.Proof.Hide.Clash

/-! # The hidden verdict -/
noncomputable section
namespace LateApproval
open Common Common.KeyOnly Finset Function Classical MoulinTables MoulinTables.Chain
open MoulinCores (Chal bits)
open scoped ENNReal
namespace Hide
variable {F : Form} {p : Profile} {N : Counts} {ball : Seed → Out} {k : Public}

theorem most_lt (r : Row) : most r < 1 := by linarith [rest_pos r]
/-- The reply after a pass. -/
def passed (k : Public) (s : Seen F p) (a : Name) (c : Chal) : PMF (Option (Vec 5 Fq)) := do
  s.finish k a c (some (← smoothed F.row (s.commit a).1.offset (← F.row.table)))
theorem passed_ne {s : Seen F p} {a c} : ∀ z ∈ (passed k s a c).support, z ≠ none := by
  intro z hz
  simp only [passed, bind, PMF.mem_support_bind_iff, Seen.finish] at hz
  obtain ⟨_, -, _, -, hz⟩ := hz
  obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hz
  nofun
theorem mean_verdict (w : ℝ≥0∞) (s : Seen F p) (a c) (f : Option (Vec 5 Fq) → ℝ≥0∞) :
    mean (do s.finish k a c (← (do if ← biased w then do some <$> smoothed F.row (s.commit a).1.offset (← F.row.table) else pure none : PMF _))) f =
      mean (biased w) fun b => if b then mean (passed k s a c) f else f none := by
  simp only [mean_bind', passed]
  refine mean_congr _ fun b _ => ?_
  cases b <;> simp [Seen.finish]

/-- One call keeps the bits at their distribution. -/
theorem fits_step (x : Use F p) (u : Seen F p × Log) (μ) (h : Fits u μ) (hx : u.1.Allows N x) (g : x.Shown → Seen F p × Log → ℝ≥0∞)
    (G : x.Shown → Seen (flagged F) p × Log → ℝ≥0∞) (le : ∀ r u' μ', Fits u' μ' → g r u' ≤ mean μ' (G r)) :
    mean (left ball k (clipTest F) x u) (fun r => r.2.elim 0 (g r.1)) ≤
      mean μ fun t => mean (right ball k (coinTest (flagged F)) x t) fun r => r.2.elim 0 (G r.1) := by
  obtain ⟨s, L⟩ := u
  obtain ⟨h, ν, rfl, hν⟩ := h
  have next (r w o) (ho : ∀ l, x = .complete l → o.length = l.positions.length ∧ ∀ y ∈ w, y.1 = l.msg) {ν'} (y : Laws (s.note x r o) ν') :=
    le (r, w) (s.note x r o, L.note (fun _ => false) x (r, w)) _ ⟨h.note (fun _ => false) hx.1 r w o ho, ν', rfl, y⟩
  have plain (law : PMF x.Reply) (e : left ball k (clipTest F) x (s, L) = law.map fun r => ((r, []), some (s.note x r, L.note (fun _ => false) x (r, []))))
      (e' : ∀ fl, right ball k (coinTest (flagged F)) x (both (s, L) fl) =
        law.map fun r => ((r, []), some (both (s.note x r, L.note (fun _ => false) x (r, [])) fl)))
      (no : ∀ l, x ≠ .complete l) (same : ∀ r, (s.note x r).covers = s.covers) :
      mean (left ball k (clipTest F) x (s, L)) (fun r => r.2.elim 0 (g r.1)) ≤
        mean ν fun fl => mean (right ball k (coinTest (flagged F)) x (both (s, L) fl)) fun r => r.2.elim 0 (G r.1) := by
    simp only [e, e', Common.mean_map, Option.elim_some]
    rw [mean_comm]
    exact mean_mono _ fun r _ => (next r [] [] (fun l t => (no l t).elim) (hν.same (grows hx.1 r []) (same r))).trans_eq (Common.mean_map ..)
  rw [Common.mean_map]
  cases x with
  | key | kit | coin | commit | plus | mask => exact plain _ (PMF.map_comp ..) (fun _ => PMF.map_comp ..) nofun fun _ => rfl
  | complete l =>
    simp only [left, right, noted, up, id, lateAnswer, Common.mean_map, mean_bind']
    rw [mean_comm]
    refine mean_mono _ fun κ _ => ?_
    by_cases y : s.Guessed κ l
    · simp [y]
    have y' (fl) : ¬ (both (s, L) fl).1.Guessed κ l := y
    simp only [if_neg y, if_neg (y' _), Common.mean_map', Option.map_some, Option.elim_some]
    rw [mean_comm]
    exact mean_mono _ fun w hw => (next κ w.1 w.2 (fun _ t => by cases t; exact ⟨length_openAll ball _ _ _ w hw, fun y m => (open_short l _ w hw y m).1⟩)
      (hν.same (grows hx.1 κ w.2) rfl)).trans_eq (Common.mean_map ..)
  | nonce a v =>
    simp only [left, right, noted, up, id, lateAnswer, Common.mean_map, Common.mean_map', mean_bind', mean_pure', Option.map_some, Option.elim_some]
    rw [mean_comm]
    refine mean_mono _ fun r _ => (next r [] [] nofun (hν.next (grows hx.1 r []) a _ (fun b z => update_of_ne z ..) (fun _ => rfl)
      fun _ => (coin_false (most_pos _).le (most_lt _).le).ge)).trans_eq ((mean_redrawn ..).trans ?_)
    exact mean_congr _ fun fl _ => mean_congr _ fun b _ => congrArg _ (both_nonce hx.1 v r b fl).symm
  | verdict a κ c D =>
    obtain ⟨made, new⟩ := h.untested hx.1
    obtain ⟨β, low, split⟩ := split_coin (most_pos F.row) (most_lt F.row) (F.rate (s.cover a) (s.face κ) c D)
    let after (z : Option (Vec 5 Fq)) := (s.note (.verdict a κ c D) z, L.note (F := F) (p := p) (fun _ => false) (.verdict a κ c D) (z, []))
    have e (fl) : mean (right ball k (coinTest (flagged F)) (.verdict a κ c D) (both (s, L) fl)) (fun r => r.2.elim 0 (G r.1)) =
        mean (biased (.ofReal (if fl a then F.rate (s.cover a) (s.face κ) c D / most F.row else 0))) fun b =>
          if b then mean (passed k s a c) fun z => G (z, []) (both (after z) fl) else G (none, []) (both (after none) fl) := by
      rw [← mean_verdict]
      simp only [right, noted, up, lateAnswer, Common.mean_map, Common.mean_map', Option.map_some, Option.elim_some, coinTest]
      rw [show (both (s, L) fl).1.cover a = (s.cover a, fl a) from cover_lift made fl]
      refine mean_congr _ fun z _ => congrArg (G (z, [])) (Prod.ext rfl ?_)
      simp only [both, after, Log.note]
      split_ifs <;> rfl
    rw [mean_redraw (hν.fresh a made new)]
    simp only [e, update_self]
    refine le_trans ?_ (mean_mono _ fun fl _ => (split (fun b => mean (passed k s a c) fun z => G (z, []) (both (after z) (update fl a b)))
      fun b => G (none, []) (both (after none) (update fl a b))).le)
    simp only [left, noted, id, lateAnswer, Common.mean_map, Common.mean_map', Option.map_some, Option.elim_some, clipTest]
    rw [mean_verdict, mean_comm]
    refine mean_mono _ fun b _ => ?_
    have told (z) := tested_verdict (D := D) hx.1 z
    cases b
    · exact (next none [] [] nofun (hν.next (grows hx.1 _ []) a β (fun _ _ => rfl) (fun t => absurd (told _).1 t) fun _ => low)).trans_eq (mean_redrawn ..)
    · simp only [if_true]
      rw [mean_comm]
      refine mean_mono _ fun z hz => (next z [] [] nofun (hν.next (grows hx.1 _ []) a (.pure true) (fun _ _ => rfl) (fun t => absurd (told _).1 t)
        fun t => absurd ((told _).2 (passed_ne z hz)) t)).trans_eq ((mean_redrawn ..).trans ?_)
      simp only [mean_pure, after]

/-- At the end at most one attempt matters, and it has not passed. -/
theorem fits_last (a : Prop × Bytes × High) (u : Seen F p × Log) (μ) (h : Fits u μ) :
    .ofReal (1 - most F.row) * ind (Free a u.2 ∧ Apart u.2.points) ≤ mean μ fun t => ind (Clear a t.2) := by
  obtain ⟨h, ν, rfl, hν⟩ := h
  by_cases e : Free a u.2 ∧ Apart u.2.points
  swap
  · simp [ind_neg e]
  rw [ind_pos e, mul_one, Common.mean_map]
  obtain ⟨⟨win, free⟩, apart⟩ := e
  by_cases some : ∃ y ∈ u.2.points, y.2.1 = a.2.1 ∧ a.2.2 ∈ y.2.2
  · obtain ⟨y, m, e, w⟩ := some
    obtain ⟨made, lost⟩ := h.unwon m (e ▸ free)
    obtain ⟨β, low, same⟩ := hν.low y.1 made lost
    rw [mean_redraw same]
    refine le_mean _ fun fl _ => low.trans ((mean_ind_eq β false).ge.trans (mean_mono _ fun b _ => ind_mono fun z => ⟨win, fun y' m' _ w' => ?_⟩))
    obtain rfl : y = y' := by
      by_contra n
      haveI : Std.Symm fun y y' : Name × Bytes × List High => ∀ w ∈ y.2.2, w ∉ y'.2.2 := ⟨fun _ _ t w a b => t w b a⟩
      exact List.Pairwise.forall apart m m' n _ w w'
    simp [both, z]
  · refine (ENNReal.ofReal_le_one.2 (by linarith [most_pos F.row])).trans (le_mean _ fun fl _ => (ind_pos ⟨win, fun y m e w => ?_⟩).ge)
    exact absurd ⟨y, m, e, w⟩ some
end Hide
open Hide

theorem stepHide : StepHide := by
  intro F p N ball k D hA
  have r0 := rest_pos F.row
  have a := couple (ok := fun x (u : Seen F p × Log) => u.1.Allows N x) (ok' := fun x (u : Seen (flagged F) p × Log) => u.1.Allows N (up x)) Fits fits_last
    (fun x u μ ⟨_, ν, e, _⟩ hx t ht => by obtain ⟨fl, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 (e ▸ ht); exact allows_lift hx fl)
    (fits_step (N := N) (ball := ball) (k := k)) D ({}, {}) (.pure ({}, {}))
    ⟨Tidy.start, .pure fun _ => false, (PMF.pure_map (both ({}, {})) _).symm, fun _ y => absurd rfl y, fun _ y => absurd rfl y⟩
  rw [mean_pure] at a
  have b := worth_split (ok := fun x (u : Seen F p × Log) => u.1.Allows N x) (h := left ball k (clipTest F)) (φ := fun a u => ind (Free a u.2))
    (φ₁ := fun a u => .ofReal (1 - most F.row) * ind (Free a u.2 ∧ Apart u.2.points)) (φ₂ := fun _ u => ind (¬ Apart u.2.points)) (.ofReal (1 - most F.row))
    (fun a u => by
      rw [← mul_add]
      exact mul_le_mul_right ((ind_mono fun y => (Classical.em _).imp_left (And.intro y)).trans (ind_or_le ..)) _) D ({}, {})
  have c := b.trans (add_le_add a (mul_le_mul_right (clash_le N ball k hA _ D) _))
  have e : (0 : ℝ) ≤ 2 ^ 12 * N.calls ^ 2 * bits 500 := by have := MoulinCores.Join.bits_pos 500; positivity
  rw [← ENNReal.ofReal_mul r0.le] at c
  have d := toReal_le_add_ofReal (ne_top_of_le_ne_top ENNReal.one_ne_top (worth_le_one (fun _ _ => ind_le_one _) ..)) (mul_nonneg r0.le e) c
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal r0.le] at d
  rw [odds_left, odds_right, div_add' _ _ _ r0.ne', le_div_iff₀ r0]
  linarith

end LateApproval

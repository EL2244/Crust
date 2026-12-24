-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.BoxMaskFacts`.
import MoulinHelped.Adaptive.Static.Proof.Fast.BoxMaskAdj
open MoulinMajority MoulinHelped.MacField
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Brief
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup}

structure Ghost where (fix : ℕ → Fix) (x : ℕ → Vals → Vals) (two three : Finset (ℕ × ℕ))
def Opened (l : Trail G) (no τ k : ℕ) : Prop := ∃ x : Call G, (.inr x, true) ∈ l ∧ x.no = no ∧ Whole l x.dg ∧ τ ∈ x.ts ∧ stage x.step = k
structure Facts (l : Trail G) (b : Box G) (g : Ghost) : Prop where
  good : Good l
  marked : Marked l b
  form : ∀ no, (g.fix no = fun _ _ => (none, none)) ∧ ((∃ y, (.inl no, y) ∈ l) → g.x no = id) ∨
    ∃ x r, (.inr x, r) ∈ l ∧ x.no = no ∧ g.x no = adj (g.fix no) #x.dg.task.signers
  src : ∀ no τ e, ((g.fix no τ e).1 ≠ none → Opened l no τ (if e = 0 then 2 else 3)) ∧
    ((g.fix no τ e).2 ≠ none → Opened l no τ (if e = 0 then 1 else 2))
  veil : ∀ x : Call G, (.inr x, true) ∈ l → Whole l x.dg → ∀ τ ∈ x.live, let i := x.live.idxOf τ
    (stage x.step = 1 → (g.fix x.no τ 0).2 = some fun κ => dot κ.2 (b.delta x τ) - (MacField.element (b.notes x.dg) i).2) ∧
    (stage x.step = 2 → (g.fix x.no τ 0).1 = some fun κ =>
      κ.1 * x.gap (Step.gvs x.step) (b.err x 0 i).1 τ - (MacField.element (b.notes x.dg) i).1)
  done : (∀ p ∈ g.two, Opened l p.1 p.2 2) ∧ ∀ p ∈ g.three, Opened l p.1 p.2 3
variable {l : Trail G} {b : Box G} {g : Ghost} {c x : Call G} {τ : ℕ}

theorem Ok.shut (o : Ok l (.inr c)) : ¬ Whole l c.dg := fun w => o.fresh (w _ o.1.seat.1)
theorem Ok.unique (o : Ok l (.inr c)) (gd : Good l) (h : τ ∈ c.ts) : ¬ Opened l c.no τ (stage c.step) := fun ⟨x, hx, no, w, hτ, st⟩ => by
  have B := o.2.2.1 x _ hx
  obtain ⟨y, hy, e1, e2⟩ := w c.seat (by have := o.1.seat.1; rwa [honest, ← (B.batch no).1] at this)
  obtain ⟨n, s⟩ := gd.same hy hx e2
  exact (o.2.2.1 y _ hy).once (n.trans no) e1 (by rw [s, st]) (by rwa [Call.ts, s, e2]) h
theorem whole_cons {d r z} (w : Whole l d) : Whole ((z, r) :: l) d := fun j hj => (w j hj).cons _
theorem Opened.cons {no k e} (h : Opened l no τ k) : Opened (e :: l) no τ k :=
  let ⟨x, h1, h2, h3, h4⟩ := h; ⟨x, List.mem_cons_of_mem _ h1, h2, whole_cons h3, h4⟩
theorem whole_of_ne {d r} (w : Whole ((.inr c, r) :: l) d) (h : r = true → c.dg ≠ d) : Whole l d :=
  fun j hj => (sent_cons.1 (w j hj)).resolve_left fun e => h e.1 e.2.2
theorem last_of_whole {r} (m : Marked l b) (w : Whole ((.inr c, r) :: l) c.dg) : b.Last c := m.last.2 fun j hj =>
  (sent_cons.1 (w j (mem_of_mem_erase hj))).resolve_left fun e => (ne_of_mem_erase hj) e.2.1.symm
theorem whole_of_last (m : Marked l b) (h : b.Last c) : Whole ((.inr c, true) :: l) c.dg := fun j hj => by
  by_cases e : j = c.seat
  · exact sent_cons.2 (.inl ⟨rfl, e.symm, rfl⟩)
  · exact (m.last.1 h j (mem_erase.2 ⟨e, hj⟩)).cons _
theorem back_ne (F : c.Formed) : back c.dg 1 ≠ c.dg := fun e => by
  have := congrArg (·.past.length) e; have := F.stage.2; simp [back] at *; omega
theorem whole_prev (gd : Good l) (o : Ok l (.inr c)) (m : Marked l b) (h : b.Last c) (k : 0 < stage c.step) : Whole l (back c.dg 1) :=
  whole_of_ne (Good.whole_back (l := (.inr c, true) :: l) ⟨o, gd⟩ List.mem_cons_self k (whole_of_last m h)) fun _ => (back_ne o.1).symm
theorem element_sub (v w : Vals) (i : ℕ) : MacField.element (v - w) i = MacField.element v i - MacField.element w i := by
  rw [MacField.element, ← skipL_apply, map_sub, MacField.wide_sub]; rfl
theorem element_add (v w : Vals) (i : ℕ) : MacField.element (v + w) i = MacField.element v i + MacField.element w i := by
  rw [MacField.element, ← skipL_apply, map_add, MacField.wide_add]; rfl
theorem err_back (F : c.Follows x) (k : ℕ) : b.err x k = b.err c (k + 1) := by
  rw [Box.err, Box.err, F.2.2.1, back_back, add_comm 1]
  simp [back, List.getD_eq_getElem?_getD, add_comm]
theorem got_eq : c.got τ = MacField.element (b.err c 0) (c.live.idxOf τ) + MacField.element (b.notes (back c.dg 1)) (c.live.idxOf τ) := by
  rw [Box.err, element_sub, sub_add_cancel, Call.got]; cases c.dg.past <;> rfl

variable (T : Facts l b g) (o : Ok l (.inr c))
include T o
theorem Facts.lt : c.no < G.maxRuns := let ⟨_, h⟩ := o.2.1; let ⟨_, _, o'⟩ := T.good.ok h; o'.1
theorem Facts.map : g.x c.no = adj (g.fix c.no) #c.dg.task.signers := by
  rcases T.form c.no with ⟨e, h⟩ | ⟨x, r, hx, no, e⟩
  · rw [h o.2.1, e]; exact funext fun u => (adj_none _ u).symm
  · rw [e, ((o.2.2.1 x r hx).batch no).1]
variable (last : b.Last c) (hτ : τ ∈ c.live)
include last hτ
theorem Facts.mult2 (k : stage c.step = 2) : (g.fix c.no τ 0).2 ≠ none ∧ ∀ κ, (multK (g.fix c.no) c κ τ).2 =
    dot κ.2 (b.delta c τ) + (MacField.element (b.err c 0) (c.live.idxOf τ)).2 := by
  obtain ⟨x, hx, F⟩ := o.2.2.2 (by omega)
  have lv := F.2.2.2.2.1 k.ge
  have st : stage x.step = 1 := by have := F.2.2.2.1; omega
  have e := (T.veil x hx (F.2.2.1 ▸ whole_prev T.good o T.marked last (by omega)) τ (lv ▸ hτ)).1 st
  rw [F.2.1] at e
  refine ⟨by simp [e], fun κ => ?_⟩
  simp only [multK, k, e, Option.elim, got_eq (b := b), Prod.snd_add, lv, F.2.2.1, Box.delta, F.ts, st, err_back F]
  ring
theorem Facts.mult3 (k : stage c.step = 3) : (g.fix c.no τ 0).1 ≠ none ∧ ∀ κ, (multK (g.fix c.no) c κ τ).1 =
    κ.1 * c.gap (Step.gvs c.step) (b.err c 1 (c.live.idxOf τ)).1 τ + (MacField.element (b.err c 0) (c.live.idxOf τ)).1 := by
  obtain ⟨x, hx, F⟩ := o.2.2.2 (by omega)
  have lv := F.2.2.2.2.1 (by omega)
  have st : stage x.step = 2 := by have := F.2.2.2.1; omega
  have e := (T.veil x hx (F.2.2.1 ▸ whole_prev T.good o T.marked last (by omega)) τ (lv ▸ hτ)).2 st
  rw [F.2.1] at e
  refine ⟨by simp [e], fun κ => ?_⟩
  obtain ⟨gv, hs⟩ : ∃ gv, c.step = .release gv := by rcases hs : c.step <;> simp_all [stage]
  have B := (o.2.2.1 x _ hx).batch F.2.1
  have gp (y : Moulin.Fp) : x.gap gv y τ = c.gap gv y τ := by simp only [Call.gap, Call.acc, B.1, B.2]
  simp only [multK, k, e, Option.elim, got_eq (b := b), Prod.fst_add, lv, F.2.2.1, err_back F, F.2.2.2.2.2 gv hs, gp]
  simp only [hs, Step.gvs, gp]
  ring
omit hτ in
theorem Facts.ready : Ready (g.fix c.no) c b where
  formed := o.1
  free τ h j := by
    refine ⟨fun hj => by_contra fun n => o.unique T.good (live_ts h) ?_, fun hj => by_contra fun n => o.unique T.good (live_ts h) ?_⟩
    · convert (T.src c.no τ _).1 n
      unfold Call.size at hj; unfold Call.start; split at hj <;> simp_all
    · convert (T.src c.no τ _).2 n
      unfold Call.size at hj; unfold Call.start; split at hj <;> simp_all
  veil τ h := ⟨fun k => (T.mult2 o last h k).1, fun k => (T.mult3 o last h k).1⟩
  bare τ h κ := by
    refine ⟨fun s e => ?_, fun s e => ?_⟩
    · have k : stage c.step = 3 := by unfold Call.size at s; unfold Bare at e; split at s <;> simp_all
      simp only [Bare, k] at e
      rw [(T.mult3 o last h k).2, (gap_zero ..).2 ⟨e.2.1, e.2.2.2⟩, e.2.2.1]
      simp [plus, k]
    · have k : stage c.step = 2 := by unfold Call.size at s; unfold Bare at e; split at s <;> simp_all
      simp only [Bare, k] at e
      rw [(T.mult2 o last h k).2, e.2, dot_zero _ fun n hn => by simpa [Box.delta, skip] using e.1 n hn]
      simp [plus, k]
omit hτ in
theorem Facts.rare (w : stage c.step = 3 → ∀ τ ∈ c.live, b.True c τ) :
    avg (unif (Noise G)) (fun ν => if Fine (g.fix c.no) c b (keys (base ν c.no)) then 0 else 1) ≤ c.live.length *
      if stage c.step = 2 then (Fintype.card MacField.Kq : ℝ≥0∞)⁻¹ else if stage c.step = 3 then (Fintype.card K : ℝ≥0∞)⁻¹ else 0 := by
  let bad (κ : Keys) (τ : ℕ) := ∃ e, In1 c b τ e ∧ (multK (g.fix c.no) c κ τ).1 = 0 ∨ In2 c b τ e ∧ (multK (g.fix c.no) c κ τ).2 = 0
  refine (Up.mean_mono _ (g' := fun ν => ∑ τ ∈ c.live.toFinset, if bad (keys (base ν c.no)) τ then 1 else 0) fun ν _ => ?_).trans ?_
  · split_ifs with h
    · exact zero_le
    · simp only [Fine, not_forall, not_and_or, Classical.not_imp, not_not] at h
      obtain ⟨τ, e, h⟩ := h
      have hτ : τ ∈ c.live := h.elim (·.1.1) (·.1.1)
      refine le_trans ?_ (single_le_sum (f := fun τ => if bad (keys (base ν c.no)) τ then (1 : ℝ≥0∞) else 0) (fun _ _ => zero_le)
        (List.mem_toFinset.2 hτ))
      rw [if_pos ⟨e, h.imp (fun h => ⟨h.1, h.2⟩) fun h => ⟨h.1, h.2⟩⟩]
  rw [Up.mean_sum, ← List.toFinset_card_of_nodup (live_nodup o.1), ← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun τ h => ?_
  have h := List.mem_toFinset.1 h
  have never (n : ∀ κ, ¬ bad κ τ) {y} : avg (unif (Noise G)) (fun ν => if bad (keys (base ν c.no)) τ then 1 else 0) ≤ y :=
    Up.mean_le _ fun ν _ => by rw [if_neg (n _)]; exact zero_le
  split_ifs with k k'
  · have one (κ) (B : bad κ τ) : ¬ (Bare c b τ).2 ∧ (multK (g.fix c.no) c κ τ).2 = 0 := by
      obtain ⟨e, B | B⟩ := B
      · simp [multK, k] at B
      · exact ⟨B.1.2.2.2, B.2⟩
    by_cases tr : b.True c τ
    · refine never fun κ B => (one κ B).1 ?_
      have := (one κ B).2
      rw [(T.mult2 o last h k).2, dot_zero _ fun n hn => by simpa [Box.delta, skip] using tr n hn, zero_add] at this
      simp only [Bare, k]; exact ⟨tr, this⟩
    · refine le_trans (Up.mean_mono _ fun ν _ => ?_) (hit_chi (T.lt o) (Δ := b.delta c τ)
        (fun z => tr fun n hn => by simpa [Box.delta, skip] using z n hn) (MacField.element (b.err c 0) (c.live.idxOf τ)).2)
      split_ifs with B e
      exacts [le_rfl, absurd ((T.mult2 o last h k).2 _ ▸ (one _ B).2) e, zero_le, le_rfl]
  · have one (κ) (B : bad κ τ) : ¬ (Bare c b τ).1 ∧ (multK (g.fix c.no) c κ τ).1 = 0 := by
      obtain ⟨e, B | B⟩ := B
      · exact ⟨B.1.2.2.2, B.2⟩
      · exact absurd (by simp [Bare, k']) B.1.2.2.2
    by_cases z : c.gap (Step.gvs c.step) (b.err c 1 (c.live.idxOf τ)).1 τ = 0
    · refine never fun κ B => (one κ B).1 ?_
      have := (one κ B).2
      rw [(T.mult3 o last h k').2, z, mul_zero, zero_add] at this
      simp only [Bare, k']; exact ⟨w k' τ h, ((gap_zero ..).1 z).1, this, ((gap_zero ..).1 z).2⟩
    · refine le_trans (Up.mean_mono _ fun ν _ => ?_) (hit_alpha (T.lt o) z (MacField.element (b.err c 0) (c.live.idxOf τ)).1)
      split_ifs with B e
      exacts [le_rfl, absurd ((T.mult3 o last h k').2 _ ▸ (one _ B).2) e, zero_le, le_rfl]
  · refine never fun κ ⟨e, B⟩ => ?_
    have := o.1.stage.1
    have : stage c.step = 0 ∨ stage c.step = 1 := by omega
    rcases this with s | s <;> rcases B with ⟨B, m⟩ | ⟨B, m⟩ <;> simp_all [In1, In2, Call.size, Call.start, multK] <;> omega
end MoulinHelped.Adaptive.Brief

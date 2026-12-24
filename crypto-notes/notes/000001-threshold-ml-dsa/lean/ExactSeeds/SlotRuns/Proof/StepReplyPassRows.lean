import ExactSeeds.SlotRuns.Proof.StepReplyTruth
import ExactSeeds.SlotRuns.Proof.SpeaksPath
/-! The rows under a check that has passed are those that the ideal engine has shown. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof.Setup
open Classical Finset Function Common Engine Relation
open ExactSeeds.Proof (chalOf hintOf stepAt HasSent Has Reach Keeps)
open Protocol (MayPass Sent Shows)
variable {X : Setup} {μ : X.G.Streams} {m : X.Mem} {st st' st₁ st₁' : X.St} {L : BoxLog X.G} {T : X.Tb} {x : X.G.Log}
  {W : VaultLog X.G} {p : X.Pub} {pend : X.Pend} {u v : X.G.Sight} {e : X.G.Msg} {y : X.G.Dg × X.G.Coins} {i j : X.G.H} {n a g : ℕ}
  {k : Check} {c : Rg}

namespace Pass
variable {w : X.G.Sight}
theorem slots_congr {α : Type} [Zero α] {side} {f f' : Seat X.Γ.σ → α} (h : ∀ z, OnSide side z.1 → f z = f' z) :
    bySlot side f = bySlot side f' := by
  funext P j
  unfold bySlot
  split_ifs with b
  exacts [h _ b.1, rfl]
theorem active (h : X.After u v) (q : v.Active a) : u.Active a := by
  refine ⟨after_req h ▸ q.1, fun φ e => q.2 φ ?_⟩
  obtain ⟨l, k⟩ := after_view h
  rw [← k, List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1, e]
theorem name (h : X.Grown u) (q : u.Active a) : u.req.attempts.getD a default = (u.seen a).name := by
  rw [List.getD_eq_getElem?_getD, h.name q.1]; rfl
theorem on_zero (t : X.Takes u e y) {z} (n : ¬ u.Holds X.t a z) : e.on a z = 0 := by
  unfold Msg.on
  split_ifs with b
  · rw [← t.2.1]; exact if_neg n
  · rfl
/-- A reply under the check is the one in the log. -/
theorem logged (s : ∀ c, u.Tests X.t c → x.Sound X.t u c) (q : u.check X.t = some (k, a)) {z}
    (cov : Covers (X.Γ.short u.req) k c z) : x.record (u.seen a).name (.plain c z) = (u.seen a).got (.plain c z) :=
  (s c ⟨k, a, q, z, cov⟩ k a q).1 z cov

section
variable (o : Order p pend) (t : Tied μ p st L x W) (h : p.Whole u) (s : ∀ c, u.Tests X.t c → x.Sound X.t u c)
  (q : u.check X.t = some (k, a))
include o h in
theorem sender : ∃ j, j ∉ X.C ∧ HasSent X.Γ p.st j u.req u.view :=
  let ⟨j, hj⟩ := honest h.2.1; ⟨j, (mem_sdiff.1 hj).2, o.sent h j (mem_sdiff.1 hj).1 (mem_sdiff.1 hj).2⟩
include o h in
/-- The view at each of the first five replies. -/
theorem earlier {l : ℕ} (b : l < u.view.length) (b' : l < 5) : ∃ w, p.Whole w ∧ X.After w u ∧ w.view = u.view.take l ∧ w.Ends X.t ∧
    w.step X.t = stepAt X.Γ (hintOf X.Γ X.H X.pk) u.req (u.view.take l) := by
  obtain ⟨w, lw, pw, vw, ew⟩ := Leads.earlier o.tidy h.1 b b'
  have aw := path_after pw.to_reflTransGen
  exact ⟨w, o.whole_back h lw pw.to_reflTransGen, aw, vw, ew, by rw [lw.grown.step, vw, after_req aw]⟩
include o t s q in
/-- A reply under the check is the true one of the view that held its place. -/
theorem true_at (hw : p.Whole w) (aw : X.After w u) {z} (d : w.Holds X.t a (.plain c z)) (cov : Covers (X.Γ.short u.req) k c z) :
    (u.seen a).got (.plain c z) = (X.vals μ p.m p.st).truth (w.seen a) w.one (.plain c z) := by
  rw [← logged s q cov, (after_names aw a).1, t.record w a _ (hw.done o d)]
include o t h s q in
theorem top {w₁ rest} (e : u.view = .tops w₁ :: rest) (cov : ∀ b b', Covers (Γ := X.Γ) (X.Γ.short u.req) k .two (.top b b')) :
    w₁ a = X.topOf (u.seen a).name p.st.values := by
  obtain ⟨w, hw, aw, -, -, sw⟩ := earlier o h (l := 0) (by simp [e]) (by simp)
  have g := Leads.grown h.1
  have act := active aw (g.check_lt q).1
  obtain ⟨j, -, hj⟩ := sender o hw
  rw [g.tops (w := w₁) (by simp [e]) a, tops_iff]
  intro b b'
  rw [true_at o t s q hw aw (c := .two) (z := .top b b') ⟨sw, act⟩ (cov b b'),
    truth_top _ _ (o.parts t.filled hw.1 hj.hasRun act.1).1, (after_names aw a).1]
include s q in
/-- The errors at Fetch are zero. -/
theorem errors (hw : p.Leads w) (aw : X.After w u) {side} (sw : w.step X.t = .shift side) (ew : w.Ends X.t) (act : w.Active a)
    (cov : ∀ (z : Seat X.Γ.σ) l, OnSide side z.1 → Covers (X.Γ.short u.req) k .short (.fetch z l)) :
    x.errors (w.seen a) side = 0 := by
  funext P j l
  unfold Log.errors
  split_ifs with f
  · obtain ⟨w', lw, ⟨e, y, tk, -, rfl⟩, d⟩ := Leads.fetch hw sw f.1 ew
    have d := d a ⟨P, j, f.2.2.1⟩ ⟨l, f.2.2.2⟩ act f.2.1
    rw [← (after_names aw a).1, logged s q (cov _ _ f.2.1), got_held lw.grown tk aw d, got_held lw.grown tk .refl d, sub_self]
    rfl
  · rfl
include o t h s q in
/-- The rows of one side. -/
theorem side (side : Bool) {sh φ} (e : u.view[if side then 3 else 1]? = some (.shifts sh))
    (e' : u.view[if side then 4 else 2]? = some (.marks φ))
    (f : stepAt X.Γ (hintOf X.Γ X.H X.pk) u.req (u.view.take (if side then 3 else 1)) = .shift side)
    (f' : stepAt X.Γ (hintOf X.Γ X.H X.pk) u.req (u.view.take (if side then 4 else 2)) = .mark side)
    (cov : ∀ z : Seat X.Γ.σ, OnSide side z.1 → Covers (X.Γ.short u.req) k .short (.shift z) ∧
      Covers (X.Γ.short u.req) k .two (.mark z) ∧ ∀ l, Covers (X.Γ.short u.req) k .short (.fetch z l)) :
    p.st.errors (u.seen a).name side = some 0 ∧ (u.req, u.view.take (if side then 3 else 1), a, .shifts (sh a)) ∈ p.st.seen ∧
      (u.req, u.view.take (if side then 4 else 2), a, .marks (φ a)) ∈ p.st.seen := by
  have g := Leads.grown h.1
  have act := (g.check_lt q).1
  obtain ⟨w, hw, aw, vw, ew, sw⟩ := earlier o h (List.getElem?_eq_some_iff.1 e).1 (by split <;> simp)
  obtain ⟨w', hw', aw', vw', -, sw'⟩ := earlier o h (List.getElem?_eq_some_iff.1 e').1 (by split <;> simp)
  obtain ⟨r₁, r₂⟩ := t.shift w a side hw (sw.trans f) ew (active aw act)
  have r₃ := t.mark w' a side hw' (sw'.trans f') (active aw' act)
  rw [errors s q hw.1 aw (sw.trans f) ew (active aw act) fun z l k => (cov z k).2.2 l, ← (after_names aw a).1] at r₁
  rw [← after_req aw, vw, ← (after_names aw a).1] at r₂
  rw [← after_req aw', vw', ← (after_names aw' a).1] at r₃
  refine ⟨r₁, ?_, ?_⟩
  · rwa [g.shifts side e a, slots_congr fun z b => (logged s q (cov z b).1).symm]
  · rwa [g.marks side e' a, slots_congr fun z b => (logged s q (cov z b).2.1).symm]
include o h in
/-- The round before a Verdict on Low or Band. -/
theorem parent {l z} (e : u.view = l ++ [z]) (sv : u.step X.t = .verdict k a g) (n : z ≠ .tick ∧ z ≠ .pass) :
    ∃ w e y, p.Whole w ∧ X.Takes w e y ∧ u = X.next w e y ∧ w.view = l ∧ z = w.said X.t e := by
  have gu := Leads.grown h.1
  obtain r | ⟨w, lw, sw⟩ := Leads.back h.1
  · simp [(gu.first r).step.1] at e
  have hw := o.whole_back h lw (.single sw)
  have rq := sw.req
  obtain ⟨e', y, tk, -, rfl⟩ := sw
  refine ⟨w, e', y, hw, tk, rfl, ?_⟩
  have sk : ∀ b ∈ (w.took X.t e' (X.ch w e')).skips X.t, b = .tick ∨ b = .pass := by
    intro b hb
    unfold Sight.skips at hb
    split at hb
    · split at hb <;> simp_all
    · simp_all
    · simp at hb
  rw [next_view, Sight.replies] at e
  rcases hk : (w.took X.t e' (X.ch w e')).skips X.t with _ | ⟨b, more⟩
  · rw [hk, List.append_nil] at e
    split_ifs at e with d
    · obtain ⟨e₁, e₂⟩ := List.append_inj' e rfl
      exact ⟨e₁, (List.singleton_inj.1 e₂).symm⟩
    · refine absurd ?_ d
      have : w.step X.t = .verdict k a g := by rw [lw.grown.step, ← sv, gu.step, rq, next_view, Sight.replies, hk, if_neg d]; simp
      simp [Sight.Ends, this]
  · have : z ∈ (w.took X.t e' (X.ch w e')).skips X.t := by
      have e := congrArg List.getLast? e
      rw [← List.append_assoc, hk, List.getLast?_append, List.getLast?_concat] at e
      rw [hk]
      exact List.mem_of_getLast? (by simpa [List.getLast?_eq_some_getLast] using e)
    exact ((sk z this).elim n.1 n.2).elim
include o t h s in
/-- The reply to Low is the value that the ideal engine has shown. -/
theorem low_row (sv : u.step X.t = .verdict .second a g) : ∃ V, u.view.getLast? = some (.low V) ∧
    (u.req, u.view.take (u.view.length - 1), a, .residues V) ∈ p.st.seen := by
  have gu := Leads.grown h.1
  have q : u.check X.t = some (.second, a) := by simp [Sight.check, sv]
  obtain ⟨l, V, -, ev, el, -⟩ := ExactSeeds.Proof.step_second (gu.step.symm.trans sv)
  have el := ExactSeeds.Proof.stepAt_of (ev ▸ List.prefix_append _ _) el (by simp)
  obtain ⟨w, e, y, hw, tk, eu, rfl, ez⟩ := parent o h ev sv (by simp)
  have gw := Leads.grown hw.1
  have aw : X.After w u := .single ⟨e, y, tk, eu⟩
  have sw : w.step X.t = .low a g := by rw [gw.step, ← after_req aw, el]
  obtain ⟨j, -, hj⟩ := sender o hw
  refine ⟨V, by simp [ev], ?_⟩
  have : V = lowOf p.st.values w.req w.view a g := by
    simp only [Sight.said, sw, Reply.low.injEq] at ez
    funext b
    have d : w.Holds X.t a (.plain .long (.low b)) := ⟨g, sw⟩
    rw [ez, ← truth_lowOf (μ := μ) (m := p.m) o t.filled hw.1 hj.hasRun sw, ← true_at o t s q hw aw d trivial,
      got_held gw tk (eu ▸ .refl) d]
  rw [this, ev, after_req aw]
  simpa using t.low w.req w.view a g (gw.step.symm.trans sw) (o.sent hw) hw.2.1
include o t h s in
/-- The reply to Band is the value that the ideal engine has shown. -/
theorem band_row (sv : u.step X.t = .verdict .third a g) : ∃ V, u.view.getLast? = some (.band V) ∧
    (u.req, u.view.take (u.view.length - 1), a, .residues V) ∈ p.st.seen := by
  have gu := Leads.grown h.1
  have q : u.check X.t = some (.third, a) := by simp [Sight.check, sv]
  obtain ⟨l, V', V, w₁, ev, -, -, el, -⟩ := ExactSeeds.Proof.step_third (gu.step.symm.trans sv)
  have el := ExactSeeds.Proof.stepAt_of (ev ▸ List.prefix_append _ _) el (by simp)
  generalize doubt _ _ _ _ = D at el
  generalize l ++ [.low V'] ++ [.pass] = l' at ev el
  obtain ⟨w, e, y, hw, tk, eu, rfl, ez⟩ := parent o h ev sv (by simp)
  have gw := Leads.grown hw.1
  have aw : X.After w u := .single ⟨e, y, tk, eu⟩
  have sw : w.step X.t = .band a g D := by rw [gw.step, ← after_req aw, el]
  obtain ⟨j, hc, hj⟩ := sender o hw
  refine ⟨V, by simp [ev], ?_⟩
  have : V = fun b => if b ∈ D then ((p.st.values.gate (w.req.gates.getD g default) b : ℤ) : Fq) else 0 := by
    simp only [Sight.said, sw, Reply.band.injEq] at ez
    funext b
    by_cases m : b ∈ D
    · have d : w.Holds X.t a (.plain .long (.band b)) := ⟨g, D, sw, m⟩
      rw [ez, ← truth_bandOf (μ := μ) (m := p.m) gw sw, ← true_at o t s q hw aw d trivial, got_held gw tk (eu ▸ .refl) d]
    · rw [ez, if_neg m]
      refine on_zero tk fun ⟨_, _, d, m'⟩ => m ?_
      rw [sw] at d
      cases d
      exact m'
  rw [this, ev, after_req aw]
  simpa using t.band w.req w.view a g D j (gw.step.symm.trans sw) hc hj
end
end Pass
end ExactSeeds.SlotRuns.Proof.Setup

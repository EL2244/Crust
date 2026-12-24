import ExactSeeds.Robust.Proof.StepReplyPassPath
/-! The rows under a check that has passed are those that the ideal engine has shown. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Setup.Taking
open Classical Finset Function Common Engine Relation
variable {X : Setup} {μ : X.G.Streams} {m : X.Mem} {st st' st₁ st₁' : X.St} {s : X.Party} {L : X.BoxLog} {T T' : X.Tb} {x : X.G.Log}
  {W : VaultLog X.G} {p : X.Pub} {pend : X.Pend} {u v : X.G.Sight} {e : X.G.Msg} {y : X.G.Dg × X.G.Coins} {i j : X.G.H} {n a g : ℕ}
  {k : Check} {r : Request X.Γ} {au : Bool}
open Shares (Rg Seat Place)

namespace Pass
variable {w : X.G.Sight} {c : Rg}
/-- All honest online parties have sent the commit of the check `k` on the view `v`, and the last commit fixed the honest sum. -/
structure Fixed (p : X.Pub) (v : X.G.Sight) (r : Request X.Γ) (k : Check) (a : ℕ) : Prop where
  whole : p.Whole v
  key : v.key = .inl r
  check : v.check X.t = some (v.test k a)
  tight : p.tally.tight v.g
  act : v.Active a
  lt : a < r.attempts.length

variable (o : Order p pend) (t : Tied μ p s L x W) (h : Fixed p v r k a)
include t h in
/-- A reply under the check is true. -/
theorem true_row {z} (cov : Covers r.short k c z) :
    (X.vals μ p.m p.st).truth v a (.plain c z) = (v.seen a).got (.plain c z) := by
  have cov := (test_covers (a := a) h.key).2 cov
  have := (rows_iff (Leads.grown h.whole.1) (count_eq h.key ▸ h.lt)).1 (t.sound v _ c h.whole.1 h.check h.tight ⟨0, z, cov⟩).1 0 z cov
  rwa [test_seen' h.key] at this
include t h in
/-- A reply under the check is the one in the log. -/
theorem logged (hw : p.Whole w) (aw : X.After w v) {z} (d : w.Holds X.t a (.plain c z)) (cov : Covers r.short k c z) :
    x.record (v.seen a).name (.plain c z) = (v.seen a).got (.plain c z) := by
  rw [← true_row t h cov, truth_stays _ (Leads.grown hw.1) aw d, (after_names aw a).1, t.record w a _ (hw.done d)]
include o h in
theorem sender : ∃ j, j ∉ X.C ∧ Entered p.st j v ∧ HasSent p.st j r v.view := by
  obtain ⟨j, hj⟩ := honest h.whole.2.1
  have e := (o.of_said h.whole.1 (h.whole.2.2 j hj)).2.2.1
  refine ⟨j, (mem_sdiff.1 hj).2, e, ?_⟩
  unfold Entered at e
  rwa [h.key] at e
include o t h in
theorem parts : p.st.values.parts (v.seen a).name = ((v.seen a).kept, (v.seen a).fresh) :=
  let ⟨_, _, e, _⟩ := sender o h; (o.parts t.filled h.whole.1 e (count_eq h.key ▸ h.lt)).1
include o h in
/-- The round that gave a reply of the view, on which all honest online parties have sent. -/
theorem round_of {l : ℕ} {z} (q : v.view[l]? = some z) (nz : z ≠ .tick) : ∃ w e y, p.Whole w ∧ X.Takes w e y ∧
    X.After (X.next w e y) v ∧ X.After w v ∧ w.key = .inl r ∧ w.view = v.view.take l ∧ w.Ends X.t ∧ z = w.said X.t e ∧
    w.step X.t = stepAt (hintOf X.H X.pk) r (v.view.take l) := by
  obtain ⟨w, e, y, lw, tk, s₁, s₂, vw, d, sd⟩ := earlier h.whole.1 h.key q nz
  have aw := path_after (s₂.head s₁)
  have kw := key_back aw h.key
  exact ⟨w, e, y, o.whole_back h.whole lw (s₂.head s₁), tk, path_after s₂, aw, kw, vw, d, sd, by rw [(Leads.grown lw).step kw, vw]⟩
include o t h in
theorem row_top {w₁} (e : v.view[0]? = some (.tops w₁)) (cov : ∀ b b', Covers (σ := X.Γ.σ) r.short k .two (.top b b')) :
    Row p.st r v.view a (X.topOf (r.name a) p.st.values) 0 := by
  have g := Leads.grown h.whole.1
  simp only [Row, e]
  rw [g.tops (au_false h.key) e a, tops_iff, name g h.key h.lt]
  intro b b'
  rw [← true_row t h (cov b b')]
  exact truth_top _ _ (parts o t h) b b'
include o t h in
/-- The errors at Fetch are zero. -/
theorem errors (aw : X.After w v) {side} (sw : w.step X.t = .shift side) (ew : w.Ends X.t) (g : X.Grown w)
    (cov : ∀ z, Covers (σ := X.Γ.σ) r.short k .short z) : x.errors w (w.seen a) side = 0 := by
  funext P j l
  unfold Log.errors
  split_ifs with f
  swap
  · rfl
  obtain ⟨u₀, op, l₀, path⟩ := opening h.whole.1 h.key
  have kw := key_back aw h.key
  obtain ⟨u, b₁, b₂, d⟩ | ⟨i, b, -⟩ := covered op (path_after path) h.check
    ((test_covers h.key).2 (cov (.fetch ⟨P, j, f.2.2.1⟩ ⟨l, f.2.2.2⟩)))
  swap
  · cases b
  obtain ⟨u', p₁, p₂, d⟩ := on_path (fun _ _ => follows) (.inl op) path b₁ b₂ d
  have hu := o.whole_back h.whole (l₀.path p₁) p₂.to_reflTransGen
  rw [← (after_names aw a).1, logged t h hu (path_after p₂.to_reflTransGen) d (cov _), got_same aw, sub_self]
  · rfl
  rintro u b - ⟨-, sub, side', su, os⟩
  have fu : u.full = false := (after_key b).2.2.1 ▸ f.1
  obtain rfl : side' = side := by
    have := f.2.1
    unfold OnSide at os this
    cases side <;> cases side' <;> simp_all
  rcases longer b ew with rfl | lt
  · simp only [Sight.Ends, sw, fu] at ew
    simp only [fu] at sub
    simp_all
  · obtain ⟨u₁, f₁, a₁⟩ := g
    have gw : X.Grown w := ⟨u₁, f₁, a₁⟩
    have gu : X.Grown u := ⟨u₁, f₁, a₁.trans b⟩
    rw [gw.step kw] at sw
    rw [gu.step ((after_key b).1 ▸ kw)] at su
    cases side'
    · obtain ⟨_, e₁⟩ := step_shift_false.1 sw
      obtain ⟨_, e₂⟩ := step_shift_false.1 su
      simp [e₁, e₂] at lt
    · obtain ⟨_, _, _, e₁, -⟩ := step_shift_true.1 sw
      obtain ⟨_, _, _, e₂, -⟩ := step_shift_true.1 su
      simp [e₁, e₂] at lt
include o t h in
theorem row_shift (side : Bool) {sh w₁} (e : v.view[if side then 3 else 1]? = some (.shifts sh))
    (f : stepAt (hintOf X.H X.pk) r (v.view.take (if side then 3 else 1)) = .shift side)
    (cov : ∀ z, Covers (σ := X.Γ.σ) r.short k .short z) : Row p.st r v.view a w₁ (if side then 3 else 1) := by
  have g := Leads.grown h.whole.1
  obtain ⟨w, _, _, hw, -, -, aw, kw, vw, ew, -, sw⟩ := round_of o h e nofun
  have sw := sw.trans f
  have act := active aw h.act
  obtain ⟨r₁, r₂⟩ := t.shift w r a side hw kw sw ew act
  rw [errors o t h aw sw ew (Leads.grown hw.1) cov, ← (after_names aw a).1] at r₁
  rw [vw, ← (after_names aw a).1] at r₂
  simp only [Row, e]
  refine ⟨?_, ?_⟩
  · rw [name g h.key h.lt]
    cases side <;> exact r₁
  · rwa [g.shifts (au_false h.key) side e a, slots_congr fun z b => (logged t h hw aw (c := .short) (z := .shift z)
      ⟨act, by simpa only [Sight.Ends, sw] using ew, side, sw, b⟩ (cov _)).symm]
include o t h in
theorem row_mark (side : Bool) {φ w₁} (e : v.view[if side then 4 else 2]? = some (.marks φ))
    (f : stepAt (hintOf X.H X.pk) r (v.view.take (if side then 4 else 2)) = .mark side)
    (cov : ∀ z : Seat X.Γ.σ, OnSide side z.1 → Covers r.short k .two (.mark z)) : Row p.st r v.view a w₁ (if side then 4 else 2) := by
  have g := Leads.grown h.whole.1
  obtain ⟨w, _, _, hw, -, -, aw, kw, vw, -, -, sw⟩ := round_of o h e nofun
  have sw := sw.trans f
  have act := active aw h.act
  have r₃ := t.mark w r a side hw kw sw act
  rw [vw, ← (after_names aw a).1] at r₃
  simp only [Row, e]
  rwa [g.marks (au_false h.key) side e a, slots_congr fun z b => (logged t h hw aw (c := .two) (z := .mark z)
    ⟨act, side, sw, b⟩ (cov z b)).symm]
include o t in
/-- The reply to Low is the value that the ideal engine has shown. -/
theorem low_row (h : Fixed p v r .second a) {l V w₁} (ev : v.view = l ++ [.low V]) (sv : v.step X.t = .commit .second a g)
    (el : stepAt (hintOf X.H X.pk) r l = .low a g) (hd : l.head? = some (.tops w₁)) : (r, l, a, .residues V) ∈ p.st.seen := by
  have gv := Leads.grown h.whole.1
  obtain ⟨j, hc, -, hj⟩ := sender o h
  have : V = lowOf p.st.values r l a g := by
    have e := gv.second sv
    simp only [ev, List.getLast?_concat, Option.some.injEq, Reply.low.injEq] at e
    have h₀ : v.view.head? = l.head? := by
      cases l with
      | nil => cases hd
      | cons => rw [ev]; rfl
    have top : Protocol.topsIn l a = (v.seen a).tops := by
      rw [ExactSeeds.Proof.topsIn_of List.prefix_rfl hd, gv.tops (w := w₁) (au_false h.key) (by rw [← List.head?_eq_getElem?, h₀, hd]) a]
    have gate := gv.gate h.key (.inr (.inr (.inl sv)))
    funext b
    refine (congrFun e b).trans ((true_row t h (c := .long) (z := .low b) trivial).symm.trans
      ((truth_low _ _ (parts o t h) b).trans ?_))
    rw [lowOf, name gv h.key h.lt, top, ← h₀, ← gv.chal h.key a, List.getD_eq_getElem?_getD, gate]
    rfl
  rw [this]
  exact t.low r l a g j el hc (hj.take (ev ▸ List.prefix_append _ _))
include o t in
/-- The reply to Band is the value that the ideal engine has shown. -/
theorem band_row (h : Fixed p v r .third a) {l V D} (ev : v.view = l ++ [.band V])
    (el : stepAt (hintOf X.H X.pk) r l = .band a g D) : (r, l, a, .residues V) ∈ p.st.seen := by
  obtain ⟨j, hc, -, hj⟩ := sender o h
  obtain ⟨w, e, y, hw, tk, an, aw, kw, -, -, ez, sw⟩ := round_of o h (l := l.length) (z := .band V) (by simp [ev]) nofun
  rw [ev, List.take_left, el] at sw
  have gw := Leads.grown hw.1
  have : V = fun b => if b ∈ D then ((p.st.values.gate (r.gates.getD g default) b : ℤ) : Fq) else 0 := by
    simp only [Sight.said, sw, Reply.band.injEq] at ez
    funext b
    by_cases m : b ∈ D
    · have d : w.Holds X.t a (.plain .long (.band b)) := ⟨g, D, sw, m⟩
      refine (congrFun ez b).trans ((got_held gw tk an d).symm.trans ((true_row t h (c := .long) (z := .band b) trivial).symm.trans
        ((truth_stays _ gw aw d).trans ((truth_band _ _ b).trans ?_))))
      rw [gw.doubt sw, List.getD_eq_getElem?_getD, gw.gate kw (.inr (.inl ⟨D, sw⟩))]
      rfl
    · rw [ez, if_neg m]
      refine on_zero tk fun ⟨_, _, d, m'⟩ => m ?_
      rw [sw] at d
      cases d
      exact m'
  rw [this]
  exact t.band r l a g D j el hc (hj.take (ev ▸ List.prefix_append _ _))
end Pass
end ExactSeeds.Robust.Proof.Setup.Taking

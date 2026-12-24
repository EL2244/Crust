import ExactSeeds.Robust.Proof.SpeaksLookTrue
/-! The looks at the ideal engine are allowed and show the true replies. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Setup
open Classical Finset Function Common Engine Relation
open Shares (Rg Seat Place Product Wire)
variable {X : Setup} {μ : X.G.Streams} {p : X.Pub} {pend : X.Pend} {st : X.St} {y : X.Party} {L : X.BoxLog} {x : X.G.Log} {W : VaultLog X.G}
  {i j : X.G.H} {n a a' : ℕ} {u u' u₀ v : X.G.Sight} {z : X.G.Spot} {k : Check} {c : Rg} {q : X.G.Test} {r : Request X.Γ}
  {tr : X.G.H → List X.G.Said} {s : X.G.tallies.State} {τ : X.G.Msg} {d : X.G.Packet}
variable {last : Robust.Answer X.ρ} {side : Bool}

/-- What the ideal engine shows on the attempt at position `a`. -/
def shownAt (μ : X.G.Streams) (p : X.Pub) (x : X.G.Log) (i : X.G.H) (v : X.G.Sight) (last : Robust.Answer X.ρ) (a : ℕ) :
    Robust.Answer X.ρ :=
  match v.step X.t with
  | .top => if v.Active a then
      if p.st.settled (v.seen a).name ≠ none then .tops (X.topOf (v.seen a).name p.st.values) else .refused else .refused
  | .shift side => if v.Active a ∧ x.Last v i ∧ v.Ends X.t then
      .value (.shifts (bySlot side fun w => (X.vals μ p.m p.st).truth v a (.plain .short (.shift w)))) else .refused
  | .mark side => if v.Active a ∧ x.Last v i then
      .value (.marks (bySlot side fun w => (X.vals μ p.m p.st).truth v a (.plain .two (.mark w)))) else .refused
  | _ => last
theorem act_mayLook {w b} (h : MayLook X.C p.st r w b) (e : st = { p.st with errors := st.errors, seen := st.seen }) :
    MayLook X.C st r w b := by rw [e]; exact h
theorem shows_top (k : v.key = .inl r) (s : v.step X.t = .top) :
    x.shows X.t v i X.asks last a = if v.Active a then X.asks (.top (v.seen a).name) else pure .refused := by
  obtain ⟨l, e⟩ := act_task k
  simp only [Log.shows, e, s]
theorem shows_shift (k : v.key = .inl r) (s : v.step X.t = .shift side) : x.shows X.t v i X.asks last a =
    if v.Active a ∧ x.Last v i ∧ v.Ends X.t then X.asks (.look r v.view a (x.errors v (v.seen a) side)) else pure .refused := by
  obtain ⟨l, e⟩ := act_task k
  simp only [Log.shows, e, s]
theorem shows_mark (k : v.key = .inl r) (s : v.step X.t = .mark side) : x.shows X.t v i X.asks last a =
    if v.Active a ∧ x.Last v i then X.asks (.look r v.view a 0) else pure .refused := by
  obtain ⟨l, e⟩ := act_task k
  simp only [Log.shows, e, s]
theorem shows_late (t : v.step X.t ≠ .top) (s : ∀ side, v.step X.t ≠ .shift side ∧ v.step X.t ≠ .mark side) :
    x.shows X.t v i X.asks last a = pure last ∧ shownAt μ p x i v last a = last := by
  unfold Log.shows shownAt
  cases e : v.step X.t
  case top => exact (t e).elim
  case shift side => exact ((s side).1 e).elim
  case mark side => exact ((s side).2 e).elim
  all_goals exact ⟨by cases v.task <;> rfl, rfl⟩

section
variable (R : Ready μ p y L x W i n v)
include R
/-- The answers are the true replies at the open places that the message completes. -/
theorem Ready.shown_true (l : Last (X.vals μ p.m p.st) v last) (e) {a : Fin X.G.most} (h : x.Ends X.t v i a z) (m : ¬ X.Masked z) :
    truth (fun a => shownAt μ p x i v last a) e a z = (X.vals μ p.m p.st).truth v a z := by
  have hd := holds_of_ends h
  rcases z with ⟨c, z⟩ | _ | _
  rotate_left
  · exact (m trivial).elim
  · exact (m trivial).elim
  rcases c with _ | _ | _
  rcases z with ⟨k, b⟩ | z
  rotate_left 2
  rcases z with _ | z
  rotate_left 2
  rcases z with k | k | k
  rotate_left 3
  · have t : shownAt μ p x i v last a = .tops (X.topOf (v.seen a).name p.st.values) := by
      rw [shownAt, hd.1]
      simp only
      rw [if_pos hd.2, if_pos (R.settled h)]
    simp only [truth, t]
    exact (truth_top _ _ (R.parts hd.2).1 k b).symm
  · obtain ⟨q, side, s, o⟩ := id hd
    have t : shownAt μ p x i v last a =
        .value (.marks (bySlot side fun w => (X.vals μ p.m p.st).truth v a (.plain .two (.mark w)))) := by
      rw [shownAt, s]
      simp only
      rw [if_pos ⟨q, R.ends_last h fun _ _ e => by cases e; trivial⟩]
    simp only [truth, t]
    exact act_bySlot (α := ZMod 2) (fun w => (X.vals μ p.m p.st).truth v a (.plain .two (.mark w))) z o
  · exact (m trivial).elim
  · obtain ⟨q, f, side, s, o⟩ := id hd
    have t : shownAt μ p x i v last a =
        .value (.shifts (bySlot side fun w => (X.vals μ p.m p.st).truth v a (.plain .short (.shift w)))) := by
      rw [shownAt, s]
      simp only
      rw [if_pos ⟨q, R.ends_last h fun _ _ e => by cases e; trivial, by unfold Sight.Ends; rw [s]; exact f⟩]
    simp only [truth, t]
    exact act_bySlot (α := Fp) (fun w => (X.vals μ p.m p.st).truth v a (.plain .short (.shift w))) z o
  · obtain ⟨g, s⟩ := id hd
    have t : shownAt μ p x i v last a = _ := (shows_late (x := x) (by simp [s]) (by simp [s])).2.trans (l.1 a g s)
    simp only [truth, t]
  · obtain ⟨g, D, s, -⟩ := id hd
    have t : shownAt μ p x i v last a = _ := (shows_late (x := x) (by simp [s]) (by simp [s])).2.trans (l.2.1 a g D s)
    simp only [truth, t]
  · have s : v.step X.t = .release a := hd
    have t : shownAt μ p x i v last a = _ := (shows_late (x := x) (by simp [s]) (by simp [s])).2.trans (l.2.2 a s)
    simp only [truth, t]
/-- With no look, the state stays. -/
theorem Ready.still (s : ∀ side, v.step X.t ≠ .shift side ∧ v.step X.t ≠ .mark side) : Looked μ p x i v p.st :=
  ⟨rfl, R.order.reach, fun _ => id, fun _ _ _ => rfl, fun _ _ => .inl, fun _ _ side _ _ k => ((s side).1 k).elim,
    fun _ _ side _ _ k => ((s side).2 k).elim⟩
theorem Ready.active_most (q : v.Active a) : a < X.G.most := by
  obtain ⟨r, k, lt, -⟩ := act_run q
  obtain ⟨w, m, e, -⟩ : HasSent p.st i r v.view := by
    have := R.order.entered
    unfold Entered at this
    rwa [k] at this
  exact lt.trans_le (e ▸ (R.order.named i w m).1.1)
theorem Ready.look_shift (s : v.step X.t = .shift side) : ∃ st, Looked μ p x i v st ∧
    Gives μ (each X.G.most fun a => x.shows X.t v i X.asks last a) p.st (fun a => shownAt μ p x i v last a) st := by
  obtain ⟨r, kv⟩ := act_early (.inr ⟨side, .inl s⟩)
  let Go (b : ℕ) : Prop := v.Active b ∧ x.Last v i ∧ v.Ends X.t
  let I (l : ℕ) (st : X.St) : Prop := st = { p.st with errors := st.errors, seen := st.seen } ∧
    Reach X.C X.cap (hintOf X.H X.pk) X.topOf st ∧ (∀ z ∈ p.st.seen, z ∈ st.seen) ∧
    (∀ b < l, Go b → st.errors (v.seen b).name side = some (x.errors v (v.seen b) side) ∧ (r, v.view, b,
      .shifts (bySlot side fun w => (X.vals μ p.m p.st).truth v b (.plain .short (.shift w)))) ∈ st.seen) ∧
    ∀ name side', (side' = side → ∀ b < l, Go b → (v.seen b).name ≠ name) → st.errors name side' = p.st.errors name side'
  obtain ⟨st, g, e, t, sn, A, B⟩ := gives_each (μ := μ) (fun a : Fin X.G.most => x.shows X.t v i X.asks last a)
      (fun a => shownAt μ p x i v last a) I (s := p.st) (fun b st ⟨e, t, sn, A, B⟩ => by
    simp only [shows_shift kv s, shownAt, s]
    by_cases k : Go b
    swap
    · rw [if_neg k, if_neg k]
      exact ⟨st, gives_pure _ _, e, t, sn, fun b' l k' => A b' (lt_of_le_of_ne (Nat.le_of_lt_succ l) fun q => k (q ▸ k')) k',
        fun name side' h => B name side' fun q b' l => h q b' (Nat.lt_succ_of_lt l)⟩
    rw [if_pos k, if_pos k]
    have inj (b' : ℕ) (l : b' < b) (k' : Go b') : (v.seen b').name ≠ (v.seen b).name :=
      fun q => l.ne (R.order.grown.name_inj (act_count k'.1) (act_count k.1) q)
    have m := act_mayLook (R.mayLook k.2.1 kv ⟨side, .inl s⟩ k.1) e
    have sh := R.shiftAt k.2.1 kv s k.1 sn
    have fr : st.errors (r.name b) side = none := by
      rw [R.name kv k.1, B _ _ fun _ => inj, R.fresh k.2.1 s k.2.2 k.1]
    have g := act_look_shift (x.errors v (v.seen b) side) m sh fr
    rw [show st.values = p.st.values by rw [e], R.shift_value k.2.1 kv s k.2.2 k.1] at g
    refine ⟨_, gives_ask g, by rw [e]; rfl, reach_shift t _ _ m sh fr, fun z h => .tail _ (sn z h), fun b' l k' => ?_,
      fun name side' h => ?_⟩
    · simp only [afterShift, R.name kv k.1]
      rcases (Nat.le_of_lt_succ l).eq_or_lt with rfl | l
      · exact ⟨by simp, .head _⟩
      · rw [update_of_ne (inj b' l k')]
        exact ⟨(A b' l k').1, .tail _ (A b' l k').2⟩
    · rw [← B name side' fun q b' l => h q b' (Nat.lt_succ_of_lt l)]
      simp only [afterShift, R.name kv k.1]
      by_cases q : name = (v.seen b).name
      · subst q
        rw [update_self, update_of_ne fun q => h q b (Nat.lt_succ_self _) k rfl]
      · rw [update_of_ne q]) ⟨rfl, R.order.reach, fun _ => id, fun _ l => absurd l (Nat.not_lt_zero _), fun _ _ _ => rfl⟩
  refine ⟨st, ⟨e, t, sn, fun name side' h => B _ _ ?_, fun name side' h => ?_, fun r' b side' w kv' s' en q => ?_,
    fun _ _ _ _ _ s' => by simp [s] at s'⟩, g⟩
  · rintro rfl b - k rfl
    exact h (R.fresh k.2.1 s k.2.2 k.1)
  · by_contra k
    rw [not_or] at k
    refine k.1 (B name side' ?_ ▸ h)
    rintro rfl b - q rfl
    exact k.2 ⟨q.2.1, s, q.2.2, b, q.1, rfl⟩
  · obtain rfl : side = side' := by simpa [s] using s'
    obtain rfl : r = r' := by simpa [kv] using kv'
    exact A b (R.active_most q) ⟨q, w, en⟩
theorem Ready.look_mark (s : v.step X.t = .mark side) : ∃ st, Looked μ p x i v st ∧
    Gives μ (each X.G.most fun a => x.shows X.t v i X.asks last a) p.st (fun a => shownAt μ p x i v last a) st := by
  obtain ⟨r, kv⟩ := act_early (.inr ⟨side, .inr s⟩)
  let Go (b : ℕ) : Prop := v.Active b ∧ x.Last v i
  let I (l : ℕ) (st : X.St) : Prop := st = { p.st with seen := st.seen } ∧
    Reach X.C X.cap (hintOf X.H X.pk) X.topOf st ∧ (∀ z ∈ p.st.seen, z ∈ st.seen) ∧
    ∀ b < l, Go b → (r, v.view, b, .marks (bySlot side fun w => (X.vals μ p.m p.st).truth v b (.plain .two (.mark w)))) ∈ st.seen
  obtain ⟨st, g, e, t, sn, A⟩ := gives_each (μ := μ) (fun a : Fin X.G.most => x.shows X.t v i X.asks last a)
      (fun a => shownAt μ p x i v last a) I (s := p.st) (fun b st ⟨e, t, sn, A⟩ => by
    simp only [shows_mark kv s, shownAt, s]
    by_cases k : Go b
    swap
    · rw [if_neg k, if_neg k]
      exact ⟨st, gives_pure _ _, e, t, sn, fun b' l k' => A b' (lt_of_le_of_ne (Nat.le_of_lt_succ l) fun q => k (q ▸ k')) k'⟩
    rw [if_pos k, if_pos k]
    have m := act_mayLook (st := st) (R.mayLook k.2 kv ⟨side, .inr s⟩ k.1) (by rw [e])
    obtain ⟨mk, er, z, hz⟩ := R.markAt k.2 kv s k.1
    have er : st.errors (r.name b) side ≠ none := by rw [e, R.name kv k.1]; exact er
    have g := act_look_mark 0 m mk er hz
    have mv := R.mark_value kv k.1 hz
    rw [← show st.values = p.st.values by rw [e]] at mv
    rw [mv] at g
    refine ⟨_, gives_ask g, by rw [e], reach_mark t _ m mk er, fun z h => .tail _ (sn z h), fun b' l k' => ?_⟩
    rcases (Nat.le_of_lt_succ l).eq_or_lt with rfl | l
    exacts [.head _, .tail _ (A b' l k')]) ⟨rfl, R.order.reach, fun _ => id, fun _ l => absurd l (Nat.not_lt_zero _)⟩
  have er : st.errors = p.st.errors := by rw [e]
  exact ⟨st, ⟨by rw [e], t, sn, fun _ _ _ => by rw [er], fun _ _ h => .inl (er ▸ h), fun _ _ _ _ _ s' => by simp [s] at s',
    fun r' b side' w kv' s' q => by
      obtain rfl : side = side' := by simpa [s] using s'
      obtain rfl : r = r' := by simpa [kv] using kv'
      exact A b (R.active_most q) ⟨q, w⟩⟩, g⟩
omit R in
theorem act_look_none (s : ∀ side, v.step X.t ≠ .shift side ∧ v.step X.t ≠ .mark side) :
    Gives μ (each X.G.most fun a => x.shows X.t v i X.asks last a) p.st (fun a => shownAt μ p x i v last a) p.st := by
  obtain ⟨st, g, rfl⟩ := gives_each (μ := μ) (fun a : Fin X.G.most => x.shows X.t v i X.asks last a)
      (fun a => shownAt μ p x i v last a) (fun _ st => st = p.st) (s := p.st) (fun b st e => by
    subst e
    refine ⟨_, ?_, rfl⟩
    by_cases t : v.step X.t = .top
    · obtain ⟨r, k⟩ := act_early (.inl t)
      simp only [shows_top k t, shownAt, t]
      by_cases q : v.Active b
      · rw [if_pos q, if_pos q]; exact gives_ask (act_look_top _ _)
      · rw [if_neg q, if_neg q]; exact gives_pure _ _
    · rw [(shows_late (μ := μ) (p := p) t s).1, (shows_late t s).2]
      exact gives_pure _ _) rfl
  exact g
end

theorem Ready.looks (R : Ready μ p y L x W i n v) {last : Robust.Answer X.ρ} (l : Last (X.vals μ p.m p.st) v last) :
    ∃ (shown : Fin X.G.most → Robust.Answer X.ρ) (st : X.St), Looked μ p x i v st ∧
      (∀ (a : Fin X.G.most) z e, x.Ends X.t v i a z → ¬ X.Masked z → truth shown e a z = (X.vals μ p.m p.st).truth v a z) ∧
      ∀ (W : VaultLog X.G) (T : X.Tb), lawWith (X.rightHost μ)
        (each X.G.most fun a => x.shows X.t v i X.asks last a) ((p.st, W), T) = .pure (shown, (st, W), T) := by
  suffices h : ∃ st, Looked μ p x i v st ∧
      Gives μ (each X.G.most fun a => x.shows X.t v i X.asks last a) p.st (fun a => shownAt μ p x i v last a) st from
    let ⟨st, k, g⟩ := h; ⟨_, st, k, fun _ _ e => R.shown_true l e, g⟩
  by_cases s : ∀ side, v.step X.t ≠ .shift side ∧ v.step X.t ≠ .mark side
  · exact ⟨_, R.still s, act_look_none s⟩
  simp only [not_forall, not_and_or, ne_eq, not_not] at s
  obtain ⟨side, s | s⟩ := s
  exacts [R.look_shift s, R.look_mark s]
end ExactSeeds.Robust.Proof.Setup

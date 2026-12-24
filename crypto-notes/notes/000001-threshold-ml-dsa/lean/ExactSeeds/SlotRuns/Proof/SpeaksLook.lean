import ExactSeeds.SlotRuns.Proof.SpeaksLookTrue
/-! The looks at the ideal engine are allowed and show the true replies. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof.Setup
open Classical Finset Function Common Engine Relation
open ExactSeeds.Proof (chalOf hintOf stepAt Reach Going Passed HasSent Has)
variable {X : Setup} {μ : X.G.Streams} {p : X.Pub} {pend : X.Pend} {st st₀ : X.St} {L : BoxLog X.G} {x : X.G.Log} {W : VaultLog X.G}
  {i j : X.G.H} {n a a' : ℕ} {u u' u₀ v : X.G.Sight} {y : X.G.Spot} {k : Check} {c : Rg}
open ExactSeeds.Proof (MayLook ShiftAt MarkAt)
variable {last : Protocol.Answer X.ρ} {side : Bool}

/-- What the ideal engine shows on the attempt at position `a`. -/
def shownAt (μ : X.G.Streams) (p : X.Pub) (x : X.G.Log) (i : X.G.H) (v : X.G.Sight) (last : Protocol.Answer X.ρ) (a : ℕ) :
    Protocol.Answer X.ρ :=
  match v.step X.t with
  | .top => if v.Active a then
      if p.st.settled (v.seen a).name ≠ none then .tops (X.topOf (v.seen a).name p.st.values) else .refused else last
  | .shift side => if (v.Active a ∧ Others X.C v.req.O i (x.sent v.g)) ∧ (X.Γ.fast ∨ v.sub = 1) then
      .value (.shifts (bySlot side fun s => (X.vals μ p.m p.st).truth (v.seen a) v.one (.plain .short (.shift s)))) else last
  | .mark side => if v.Active a ∧ Others X.C v.req.O i (x.sent v.g) then
      .value (.marks (bySlot side fun s => (X.vals μ p.m p.st).truth (v.seen a) v.one (.plain .two (.mark s)))) else last
  | _ => last
theorem _root_.ExactSeeds.Proof.MayLook.unmoved {r w b} (h : MayLook X.Γ X.C p.st r w b)
    (e : st = { p.st with errors := st.errors, seen := st.seen }) : MayLook X.Γ X.C st r w b := by rw [e]; exact h

section
variable (R : Ready μ p st₀ L x W i n v)
include R
/-- The answers are the true replies at the open places that the message completes. -/
theorem Ready.shown_true (l : Last p.st (X.vals μ p.m p.st) v last) (d) (h : x.Ends X.C X.t v i a y) (m : ¬ X.Masked y) :
    truth (shownAt μ p x i v last a) d y = (X.vals μ p.m p.st).truth (v.seen a) v.one y := by
  have hd := holds_of_mem h.1
  rcases y with ⟨c, y⟩ | _ | _
  rotate_left
  · exact (m trivial).elim
  · exact (m trivial).elim
  rcases c with _ | _ | _
  rcases y with ⟨k, b⟩ | z
  rotate_left 2
  rcases y with _ | z
  rotate_left 2
  rcases y with k | k | k
  rotate_left 3
  · rw [shownAt, hd.1]
    simp only
    rw [if_pos hd.2, if_pos (R.settled h), truth_top _ _ (R.parts hd.2.1).1]
    rfl
  · obtain ⟨q, side, s, o⟩ := id hd
    rw [shownAt, s]
    simp only
    rw [if_pos ⟨q, senders_all hd (.inr ⟨z, .inr rfl⟩) ▸ ends_all h fun w => (X.fits.engine.packs _ _ w).2⟩]
    exact bySlot_apply (α := ZMod 2) (fun s => (X.vals μ p.m p.st).truth (v.seen a) v.one (.plain .two (.mark s))) z o
  · exact (m trivial).elim
  · obtain ⟨q, f, side, s, o⟩ := id hd
    rw [shownAt, s]
    simp only
    rw [if_pos ⟨⟨q, senders_all hd (.inr ⟨z, .inl rfl⟩) ▸ ends_all h fun w => (X.fits.engine.packs _ _ w).2⟩, f⟩]
    exact bySlot_apply (α := Fp) (fun s => (X.vals μ p.m p.st).truth (v.seen a) v.one (.plain .short (.shift s))) z o
  · obtain ⟨g, s⟩ := id hd
    obtain ⟨z, rfl, k⟩ := l.1 a g s
    rw [shownAt, s]
    exact k _ (R.showsLow h)
  · obtain ⟨g, D, s, -⟩ := id hd
    rw [shownAt, s, l.2.1 a g D s]
    rfl
  · rw [shownAt, show v.step X.t = .release a from hd, l.2.2 a hd]
    rfl
/-- With no look, the state stays. -/
theorem Ready.still (s : ∀ side, v.step X.t ≠ .shift side ∧ v.step X.t ≠ .mark side) : Looked μ p x i v p.st :=
  ⟨rfl, R.order.reach, fun _ => id, fun _ _ _ => rfl, fun _ _ => .inl, fun _ side _ k => ((s side).1 k).elim,
    fun _ side _ k => ((s side).2 k).elim⟩
theorem Ready.look_shift (s : v.step X.t = .shift side) : ∃ st, Looked μ p x i v st ∧
    Gives μ (each X.G.most fun a => shows X.C X.t x v X.asks i last a) p.st (fun a => shownAt μ p x i v last a) st := by
  let Go (b : ℕ) : Prop := (v.Active b ∧ Others X.C v.req.O i (x.sent v.g)) ∧ (X.Γ.fast ∨ v.sub = 1)
  let I (l : ℕ) (st : X.St) : Prop := st = { p.st with errors := st.errors, seen := st.seen } ∧
    Reach X.Γ X.C X.cap (hintOf X.Γ X.H X.pk) X.topOf st ∧ (∀ z ∈ p.st.seen, z ∈ st.seen) ∧
    (∀ b < l, Go b → st.errors (v.seen b).name side = some (x.errors (v.seen b) side) ∧ (v.req, v.view, b,
      .shifts (bySlot side fun s => (X.vals μ p.m p.st).truth (v.seen b) v.one (.plain .short (.shift s)))) ∈ st.seen) ∧
    ∀ name side', (side' = side → ∀ b < l, Go b → (v.seen b).name ≠ name) → st.errors name side' = p.st.errors name side'
  obtain ⟨st, g, e, r, sn, A, B⟩ := gives_each (μ := μ) (fun a : Fin X.G.most => shows X.C X.t x v X.asks i last a)
      (fun a => shownAt μ p x i v last a) I (s := p.st) (fun b st ⟨e, r, sn, A, B⟩ => by
    simp only [shows, shownAt, s]
    by_cases k : Go b
    swap
    · rw [if_neg k, if_neg k]
      exact ⟨st, gives_pure _ _, e, r, sn, fun b' l k' => A b' (lt_of_le_of_ne (Nat.le_of_lt_succ l) fun q => k (q ▸ k')) k',
        fun name side' h => B name side' fun q b' l => h q b' (Nat.lt_succ_of_lt l)⟩
    rw [if_pos k, if_pos k]
    have en := (ends_of_shift s).2 k.2
    have inj (b' : ℕ) (l : b' < b) (k' : Go b') : (v.seen b').name ≠ (v.seen b).name :=
      fun q => l.ne (Leads.name_inj R.order.leads k'.1.1.1 k.1.1.1 q)
    have m := (R.mayLook k.1.2 ⟨side, .inl s⟩ k.1.1).unmoved e
    have sh := R.shiftAt k.1.2 s k.1.1 sn
    have fr : st.errors (v.req.attempts.getD b default) side = none := by
      rw [R.getD k.1.1, B _ _ fun _ => inj, R.fresh k.1.2 s en k.1.1]
    have g := engine_shift (x.errors (v.seen b) side) m sh fr
    rw [show st.values = p.st.values by rw [e], R.shift_value k.1.2 s en k.1.1] at g
    refine ⟨_, gives_ask g, by rw [e]; rfl, Reach.afterShift r _ _ m sh fr, fun z h => .tail _ (sn z h), fun b' l k' => ?_,
      fun name side' h => ?_⟩
    · simp only [afterShift, R.getD k.1.1]
      rcases (Nat.le_of_lt_succ l).eq_or_lt with rfl | l
      · exact ⟨by simp, .head _⟩
      · rw [update_of_ne (inj b' l k')]
        exact ⟨(A b' l k').1, .tail _ (A b' l k').2⟩
    · rw [← B name side' fun q b' l => h q b' (Nat.lt_succ_of_lt l)]
      simp only [afterShift, R.getD k.1.1]
      by_cases q : name = (v.seen b).name
      · subst q
        rw [update_self, update_of_ne fun q => h q b (Nat.lt_succ_self _) k rfl]
      · rw [update_of_ne q]) ⟨rfl, R.order.reach, fun _ => id, fun _ l => absurd l (Nat.not_lt_zero _), fun _ _ _ => rfl⟩
  refine ⟨st, ⟨e, r, sn, fun name side' h => B _ _ ?_, fun name side' h => ?_, fun b side' w s' en q => ?_,
    fun _ _ _ s' => by simp [s] at s'⟩, g⟩
  · rintro rfl b - k rfl
    exact h (R.fresh k.1.2 s ((ends_of_shift s).2 k.2) k.1.1)
  · by_contra k
    rw [not_or] at k
    refine k.1 (B name side' ?_ ▸ h)
    rintro rfl b - q rfl
    exact k.2 ⟨q.1.2, s, (ends_of_shift s).2 q.2, b, q.1.1, rfl⟩
  · obtain rfl : side = side' := by simpa [s] using s'
    exact A b (q.1.trans_le (Leads.most R.order.leads).1) ⟨⟨q, w⟩, (ends_of_shift s).1 en⟩
theorem Ready.look_mark (s : v.step X.t = .mark side) : ∃ st, Looked μ p x i v st ∧
    Gives μ (each X.G.most fun a => shows X.C X.t x v X.asks i last a) p.st (fun a => shownAt μ p x i v last a) st := by
  let Go (b : ℕ) : Prop := v.Active b ∧ Others X.C v.req.O i (x.sent v.g)
  let I (l : ℕ) (st : X.St) : Prop := st = { p.st with seen := st.seen } ∧
    Reach X.Γ X.C X.cap (hintOf X.Γ X.H X.pk) X.topOf st ∧ (∀ z ∈ p.st.seen, z ∈ st.seen) ∧
    ∀ b < l, Go b → (v.req, v.view, b,
      .marks (bySlot side fun s => (X.vals μ p.m p.st).truth (v.seen b) v.one (.plain .two (.mark s)))) ∈ st.seen
  obtain ⟨st, g, e, r, sn, A⟩ := gives_each (μ := μ) (fun a : Fin X.G.most => shows X.C X.t x v X.asks i last a)
      (fun a => shownAt μ p x i v last a) I (s := p.st) (fun b st ⟨e, r, sn, A⟩ => by
    simp only [shows, shownAt, s]
    by_cases k : Go b
    swap
    · rw [if_neg k, if_neg k]
      exact ⟨st, gives_pure _ _, e, r, sn, fun b' l k' => A b' (lt_of_le_of_ne (Nat.le_of_lt_succ l) fun q => k (q ▸ k')) k'⟩
    rw [if_pos k, if_pos k]
    have m := (R.mayLook k.2 ⟨side, .inr s⟩ k.1).unmoved (st := st) (by rw [e])
    obtain ⟨mk, er, z, hz⟩ := R.markAt k.2 s k.1
    have er : st.errors (v.req.attempts.getD b default) side ≠ none := by rw [e, R.getD k.1]; exact er
    have g := engine_mark 0 m mk er hz
    have mv := R.mark_value k.1 hz
    rw [← show st.values = p.st.values by rw [e]] at mv
    rw [mv] at g
    refine ⟨_, gives_ask g, by rw [e], Reach.afterMark r _ m mk er, fun z h => .tail _ (sn z h), fun b' l k' => ?_⟩
    rcases (Nat.le_of_lt_succ l).eq_or_lt with rfl | l
    exacts [.head _, .tail _ (A b' l k')]) ⟨rfl, R.order.reach, fun _ => id, fun _ l => absurd l (Nat.not_lt_zero _)⟩
  have er : st.errors = p.st.errors := by rw [e]
  exact ⟨st, ⟨by rw [e], r, sn, fun _ _ _ => by rw [er], fun _ _ h => .inl (er ▸ h), fun _ _ _ s' => by simp [s] at s',
    fun b side' w s' q => by
      obtain rfl : side = side' := by simpa [s] using s'
      exact A b (q.1.trans_le (Leads.most R.order.leads).1) ⟨q, w⟩⟩, g⟩
omit R in
theorem look_none (s : ∀ side, v.step X.t ≠ .shift side ∧ v.step X.t ≠ .mark side) :
    Gives μ (each X.G.most fun a => shows X.C X.t x v X.asks i last a) p.st (fun a => shownAt μ p x i v last a) p.st := by
  obtain ⟨st, g, rfl⟩ := gives_each (μ := μ) (fun a : Fin X.G.most => shows X.C X.t x v X.asks i last a)
      (fun a => shownAt μ p x i v last a) (fun _ st => st = p.st) (s := p.st) (fun b st e => by
    subst e
    refine ⟨_, ?_, rfl⟩
    unfold shows shownAt
    cases e : v.step X.t
    case top =>
      dsimp only
      by_cases q : v.Active b
      · rw [if_pos q, if_pos q]; exact gives_ask (engine_top _ _)
      · rw [if_neg q, if_neg q]; exact gives_pure _ _
    case shift side => exact ((s side).1 e).elim
    case mark side => exact ((s side).2 e).elim
    all_goals exact gives_pure _ _) rfl
  exact g
end

theorem Ready.looks (R : Ready μ p st₀ L x W i n v) {last : Protocol.Answer X.ρ} (l : Last p.st (X.vals μ p.m p.st) v last) :
    ∃ (shown : Fin X.G.most → Protocol.Answer X.ρ) (st : X.St), Looked μ p x i v st ∧
      (∀ (a : Fin X.G.most) y d, x.Ends X.C X.t v i a y → ¬ X.Masked y →
        truth (shown a) d y = (X.vals μ p.m p.st).truth (v.seen a) v.one y) ∧
      ∀ (W : VaultLog X.G) (T : X.Tb), lawWith (beside (X.inner (vaultReal μ)) (ro X.G.uniform))
        (each X.G.most fun a => shows X.C X.t x v X.asks i last a) ((p.st, W), T) = .pure (shown, (st, W), T) := by
  suffices h : ∃ st, Looked μ p x i v st ∧
      Gives μ (each X.G.most fun a => shows X.C X.t x v X.asks i last a) p.st (fun a => shownAt μ p x i v last a) st from
    let ⟨st, k, g⟩ := h; ⟨_, st, k, fun _ _ d => R.shown_true l d, g⟩
  by_cases s : ∀ side, v.step X.t ≠ .shift side ∧ v.step X.t ≠ .mark side
  · exact ⟨_, R.still s, look_none s⟩
  simp only [not_forall, not_and_or, ne_eq, not_not] at s
  obtain ⟨side, s | s⟩ := s
  exacts [R.look_shift s, R.look_mark s]
end ExactSeeds.SlotRuns.Proof.Setup

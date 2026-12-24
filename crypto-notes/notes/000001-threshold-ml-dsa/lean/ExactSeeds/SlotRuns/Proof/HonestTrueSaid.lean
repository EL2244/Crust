import ExactSeeds.SlotRuns.Proof.HonestTrueBase
/-! The reply that the schedule reads from true replies is the reply of the ideal engine. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof.Setup
open Classical Finset Function Common Engine Relation
open ExactSeeds.Proof.Runs (Scene liveOf)
open ExactSeeds.Proof (spot step_top step_tail step_tail_release step_shift_false step_shift_true step_mark_false step_mark_true)
open scoped ENNReal
variable {X : Setup} {u₀ u : X.G.Sight} {μ : X.G.Streams} {m : X.Mem} {st : X.St} {a g : ℕ} {side : Bool}

theorem Basis.parts_at (b : Basis st.values u₀) (p : X.After u₀ u) (l : a < u.req.attempts.length) :
    st.values.parts (u.seen a).name = ((u.seen a).kept, (u.seen a).fresh) := by
  obtain ⟨e1, e2, e3, -⟩ := after_names p a
  rw [e1, e2, e3]
  exact b.parts a (after_req p ▸ l)
theorem Grown.topsIn (h : X.Grown u) {w l} (e : u.view = .tops w :: l) : Protocol.topsIn u.view a = (u.seen a).tops := by
  rw [← h.tops (w := w) (by rw [e]; rfl) a, e]; rfl

theorem slots_eq {α : Type} [Zero α] {σ : Slots} (g : Seat σ → α) (f : PerSlot α) (Act : Prop)
    (held : ∀ x : Seat σ, Act → OnSide side x.1 → g x = f x.1 x.2) (off : ∀ x : Seat σ, ¬ (Act ∧ OnSide side x.1) → g x = 0) :
    (fun P j => if h : j < σ.count P then g ⟨P, j, h⟩ else 0) = if Act then onSlots σ side f else 0 := by
  funext P j
  rw [ite_apply, ite_apply, onSlots]
  by_cases c : j < σ.count P
  · rw [dif_pos c]
    split_ifs with c1 c2
    exacts [held ⟨P, j, c⟩ c1 c2.1, off _ fun d => c2 ⟨d.2, c⟩, off _ fun d => c1 d.1]
  · rw [dif_neg c, if_neg fun d : OnSide side P ∧ _ => c d.2]
    exact (ite_self _).symm

section Exact
variable (b : Basis st.values u₀) (p : (X.vals μ m st).Exact u₀ u)
include b p
theorem said_top (s : u.step X.t = .top) (a : ℕ) :
    Seen.tops { u.seen a with got := ((X.vals μ m st).reply u).on a } = X.scene.top0 u.req st.values a := by
  have h : X.Grown u := ⟨u₀, b.first, exact_after p⟩
  unfold Scene.top0
  split_ifs with l
  · refine (tops_iff _ _).2 fun i j => ?_
    have q : u.Holds X.t a (.plain .two (.top i j)) := ⟨s, l, fun φ c => by rw [step_top.1 s] at c; simp at c⟩
    rw [h.name_scene l]
    exact (reply_on h q).trans (truth_top _ _ (b.parts_at (exact_after p) l) i j)
  · funext k
    refine sum_eq_zero fun i _ => ?_
    have : ((X.vals μ m st).reply u).on a (.plain .two (.top k i)) = 0 := reply_off fun q => l q.2.1
    simp only [this, ZMod.val_zero, Nat.cast_zero, mul_zero]
theorem said_shift (s : u.step X.t = .shift side) (n : u.Ends X.t) {l} (e : u.view = .tops (X.scene.top0 u.req st.values) :: l)
    (a : ℕ) : (fun P j => if h : j < X.Γ.σ.count P then
      (((X.vals μ m st).reply u).on a (.plain .short (.shift ⟨P, j, h⟩)) : Fp) else 0) =
      if u.Active a then X.scene.shiftV u.req st.values side a else 0 := by
  have h : X.Grown u := ⟨u₀, b.first, exact_after p⟩
  have n' : X.Γ.fast ∨ u.sub = 1 := by unfold Sight.Ends at n; rw [s] at n; exact n
  refine slots_eq (fun x => (((X.vals μ m st).reply u).on a (.plain .short (.shift x)) : Fp)) _ _ (fun x c1 c2 => ?_)
    fun x c => reply_off fun ⟨q1, _, side', q2, q3⟩ => c ⟨q1, Step.shift.inj (s.symm.trans q2) ▸ q3⟩
  refine (reply_on (z := .plain .short (.shift x)) h ⟨c1, n', side, s, c2⟩).trans
    ((truth_shift _ _ (b.parts_at (exact_after p) c1.1) x 0 fun k => ?_).trans ?_)
  · split_ifs with f
    · rfl
    · obtain ⟨u', l, l', -, es, s'⟩ := Sched.reach b.first (exact_after p) (s := 0) (w := u.view) List.prefix_rfl (Sched.skips h)
        (Nat.zero_le _) (.inr (by rw [n'.resolve_left f]; exact one_pos))
      replace s' : u'.step X.t = .shift side := s'.trans s
      have q : u'.Holds X.t a (.plain .short (.fetch x k)) :=
        ⟨Sched.active_back l'.to_reflTransGen c1, by rw [s']; exact (if_neg f).mpr ⟨es, c2⟩⟩
      exact (sub_eq_zero.2 (got_true b.first p l l' q)).symm
  · have := congrArg Prod.snd (h.chal_scene a)
    rw [e] at this
    rw [h.name_scene c1.1]
    exact congrArg (fun c => Slot.shift _ x.1 (shiftsOf X.s c x.1) 0) this
theorem said_mark (s : u.step X.t = .mark side) {y} (e : u.view[if side then 3 else 1]? = some (.shifts y))
    (a : ℕ) : (fun P j => if h : j < X.Γ.σ.count P then
      (((X.vals μ m st).reply u).on a (.plain .two (.mark ⟨P, j, h⟩)) : ZMod 2) else 0) =
      if u.Active a then X.scene.markV u.req st.values side a (y a) else 0 := by
  have h : X.Grown u := ⟨u₀, b.first, exact_after p⟩
  refine slots_eq (fun x => (((X.vals μ m st).reply u).on a (.plain .two (.mark x)) : ZMod 2)) _ _ (fun x c1 c2 => ?_)
    fun x c => reply_off fun ⟨q1, side', q2, q3⟩ => c ⟨q1, Step.mark.inj (s.symm.trans q2) ▸ q3⟩
  have mem : (u.seen a).name ∈ u₀.req.attempts := after_req (exact_after p) ▸ List.mem_of_getElem? (h.name c1.1)
  refine (reply_on (z := .plain .two (.mark x)) h ⟨c1, side, s, c2⟩).trans
    ((truth_mark _ _ (b.parts_at (exact_after p) c1.1) x (b.hot _ mem _ _)).trans ?_)
  rw [h.name_scene c1.1, h.shifts side e a]
  exact congrArg (Slot.mark _) (dif_pos (t := fun h => (u.seen a).got (.plain .short (.shift ⟨x.1, x.2, h.2⟩))) ⟨c2, x.2.2⟩).symm
theorem said_low (s : u.step X.t = .low a g) (k) :
    ((X.vals μ m st).reply u).on a (.plain .long (.low k)) = X.scene.lowAt u.req st.values u.view a g k := by
  have h : X.Grown u := ⟨u₀, b.first, exact_after p⟩
  have q : u.Holds X.t a (.plain .long (.low k)) := ⟨g, s⟩
  have l := (h.holds_lt q).1
  obtain ⟨w, _, _, _, _, _, e, -⟩ := step_tail (r := u.req) (v := u.view) (a := a) (g := g) (congrArg spot s)
  rw [reply_on h q, truth_low _ _ (b.parts_at (exact_after p) l), Scene.lowAt, h.name_scene l, h.topsIn e, ← h.chal_scene,
    List.getD_eq_getElem?_getD, h.gate (.inl s)]
  rfl
theorem said_band {D} (s : u.step X.t = .band a g D) (k) :
    ((X.vals μ m st).reply u).on a (.plain .long (.band k)) = X.scene.bandAt u.req st.values g D k := by
  have h : X.Grown u := ⟨u₀, b.first, exact_after p⟩
  unfold Scene.bandAt
  split_ifs with c
  · rw [reply_on (z := .plain .long (.band k)) h ⟨g, D, s, c⟩, truth_band, h.doubt s, if_pos c,
      List.getD_eq_getElem?_getD, h.gate (.inr (.inl ⟨D, s⟩))]
    rfl
  · exact reply_off fun ⟨_, _, q, d⟩ => c ((Step.band.inj (s.symm.trans q)).2.2 ▸ d)
theorem said_release (s : u.step X.t = .release a) :
    assemble X.A X.t (u.seen a).tops (u.seen a).ct (u.seen a).c
      (fun i => ((X.vals μ m st).reply u).on a (.plain .long (.release i))) = X.scene.sigAt u.req st.values u.view a := by
  have h : X.Grown u := ⟨u₀, b.first, exact_after p⟩
  have q (i) : u.Holds X.t a (.plain .long (.release i)) := s
  have l := (h.holds_lt (q 0)).1
  obtain ⟨_, w, _, _, _, _, _, e, -⟩ := step_tail_release (r := u.req) (v := u.view) (a := a) s
  rw [Scene.sigAt, Scene.zAt, h.name_scene l, h.topsIn e, ← h.chal_scene]
  exact congrArg (assemble X.A X.t _ _ _)
    (funext fun i => (reply_on h (q i)).trans (truth_release _ _ (b.parts_at (exact_after p) l) i))

/-- The reply to a round that ends its step. -/
theorem said_eq (t : Trail X.scene u.req st.values [] u.view) (n : u.Ends X.t) :
    u.said X.t ((X.vals μ m st).reply u) = trueReply X.scene u.req st.values u.view := by
  have h : X.Grown u := ⟨u₀, b.first, exact_after p⟩
  unfold Sight.said trueReply
  rw [← h.step_scene]
  rcases s : u.step X.t with _ | side | side | _ | _ | _ | _ | _ | _
  · exact congrArg Reply.tops (funext (said_top b p s))
  · cases side
    · obtain ⟨w, e⟩ := step_shift_false.1 s
      rw [e] at t
      rw [t.one] at e
      refine congrArg Reply.shifts (funext fun a => (said_shift b p s n e a).trans ?_)
      rw [Scene.s0]
      exact if_congr (and_iff_left fun φ c => by rw [e] at c; simp at c) rfl rfl
    · obtain ⟨w, x, φ, e, -⟩ := step_shift_true.1 s
      rw [e] at t
      rw [t.one, t.three] at e
      refine congrArg Reply.shifts (funext fun a => (said_shift b p s n e a).trans ?_)
      have : u.Active a ↔ a < u.req.attempts.length ∧ X.scene.φ0 u.req st.values a = 0 := and_congr_right fun _ => by simp [e]
      rw [Scene.s1]
      split_ifs <;> first | rfl | tauto
  · cases side
    · obtain ⟨w, x, e⟩ := step_mark_false.1 s
      rw [e] at t
      rw [t.two] at e
      refine congrArg Reply.marks (funext fun a => (said_mark b p s (by rw [e]; rfl) a).trans ?_)
      rw [Scene.φ0]
      exact if_congr (and_iff_left fun φ c => by rw [e] at c; simp at c) rfl rfl
    · obtain ⟨w, x, φ, x', e, -⟩ := step_mark_true.1 s
      rw [e] at t
      rw [t.three, t.four] at e
      refine congrArg Reply.marks (funext fun a => (said_mark b p s (by rw [e]; rfl) a).trans ?_)
      have : u.Active a ↔ a < u.req.attempts.length ∧ X.scene.φ0 u.req st.values a = 0 := and_congr_right fun _ => by simp [e]
      rw [Scene.φ1]
      split_ifs <;> first | rfl | tauto
  · rfl
  · rfl
  · exact congrArg Reply.low (funext (said_low b p s))
  · exact congrArg Reply.band (funext (said_band b p s))
  · rfl
  · rfl
end Exact
end ExactSeeds.SlotRuns.Proof.Setup

import ExactSeeds.SlotRuns.Proof.SpeaksPath
import ExactSeeds.SlotRuns.Proof.SpeaksOrder
import ExactSeeds.SlotRuns.Proof.SpeaksLookEngine
/-! The tests of the looks pass, and the values that they show are the true replies. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof.Setup
open Classical Finset Function Common Engine Relation
open ExactSeeds.Proof (chalOf hintOf stepAt Reach Going Passed HasSent Has)
variable {X : Setup} {μ : X.G.Streams} {p : X.Pub} {pend : X.Pend} {st st₀ : X.St} {L : BoxLog X.G} {x : X.G.Log} {W : VaultLog X.G}
  {i j : X.G.H} {n a a' : ℕ} {u u' u₀ v : X.G.Sight} {y : X.G.Spot} {k : Check} {c : Rg}
open ExactSeeds.Proof (MayLook ShiftAt MarkAt step_shift_false step_shift_true step_mark_false step_mark_true step_top)
variable {side : Bool}

theorem longer (q : TransGen X.Follows u v) (e : u.Ends X.t) : u.view.length < v.view.length := by
  obtain ⟨z, d, -, q⟩ := Sched.opens q
  have := (after_view q).length_le
  rw [next_view, Sight.replies, if_pos e] at this
  simp only [List.length_append, List.length_singleton] at this
  omega
theorem shift_length (s : u.step X.t = .shift side) : u.view.length = if side then 3 else 1 := by
  cases side
  · obtain ⟨_, e⟩ := step_shift_false.1 s; simp [e]
  · obtain ⟨_, _, _, e, -⟩ := step_shift_true.1 s; simp [e]
theorem bySlot_apply {α : Type} [Zero α] (g : Seat X.Γ.σ → α) (z : Seat X.Γ.σ) (h : OnSide side z.1) : bySlot side g z.1 z.2 = g z :=
  dif_pos ⟨h, z.2.2⟩
theorem onSlots_eq {α : Type} [Zero α] {g : PerSlot α} {g' : Seat X.Γ.σ → α} (h : ∀ z : Seat X.Γ.σ, OnSide side z.1 → g z.1 z.2 = g' z) :
    onSlots X.Γ.σ side g = bySlot side g' := by
  funext P l
  unfold onSlots bySlot
  by_cases k : OnSide side P ∧ l < X.Γ.σ.count P
  · rw [if_pos k, dif_pos k]; exact h ⟨P, l, k.2⟩ k.1
  · rw [if_neg k, dif_neg k]
theorem ends_of_shift (s : u.step X.t = .shift side) : u.Ends X.t ↔ X.Γ.fast ∨ u.sub = 1 := by simp [Sight.Ends, s]
theorem nodes_count {O C E : Finset X.G.H} (h : E ⊆ O \ C) : #(O ∩ C ∪ E) = #(O ∩ C) + #E :=
  card_union_of_disjoint (disjoint_left.2 fun _ a b => (mem_sdiff.1 (h b)).2 (mem_inter.1 a).2)

section
variable (R : Ready μ p st₀ L x W i n v)
include R
theorem Ready.grown : X.Grown v := Leads.grown R.order.leads
theorem Ready.getD (q : v.Active a) : v.req.attempts.getD a default = (v.seen a).name := by
  simp [List.getD, R.grown.name q.1]
theorem Ready.parts (l : a < v.req.attempts.length) : p.st.values.parts (v.seen a).name = ((v.seen a).kept, (v.seen a).fresh) ∧
    ∀ z ∈ (v.seen a).name :: (v.seen a).kept :: (v.seen a).fresh :: v.req.gates, p.m.passed z.1 :=
  let ⟨z, h, e, _⟩ := R.order.pending
  R.order.parts R.tied.filled R.order.leads ⟨z, h, e⟩ l
variable (w : Others X.C v.req.O i (x.sent v.g))
include w
/-- All honest online parties have sent on each earlier view. -/
theorem Ready.before (l : p.Leads u) (q : TransGen (X.Steps p.T) u v) : p.Whole u := by
  refine R.order.whole_old (R.order.after'.whole_back (R.whole.1 w) l q.to_reflTransGen) ?_
  rintro rfl
  rcases Sched.rises (trans_follows q) with h | h
  exacts [lt_irrefl _ h, lt_irrefl _ h.2]
theorem Ready.mayLook (s : ∃ side, v.step X.t = .shift side ∨ v.step X.t = .mark side) (q : v.Active a) :
    MayLook X.Γ X.C p.st v.req v.view a :=
  ⟨R.order.fits.1.1, R.order.after'.sent (R.whole.1 w), q.1, R.order.owner rfl s q⟩
/-- No errors are named yet. -/
theorem Ready.fresh (s : v.step X.t = .shift side) (e : v.Ends X.t) (q : v.Active a) : p.st.errors (v.seen a).name side = none := by
  by_contra h
  obtain ⟨u, b, wu, su, eu, qu, nm⟩ := R.tied.errors _ _ h
  have l : u.view.length = v.view.length := (shift_length su).trans (shift_length s).symm
  have ne : u ≠ v := fun k => R.order.not_whole (k ▸ wu)
  rcases (R.order.after'.chain wu.after (R.whole.1 w) qu.1 q.1 nm).2 with k | k
  · exact (longer (trans_follows ((reflTransGen_iff_eq_or_transGen.1 k).resolve_left ne.symm)) eu).ne l
  · exact (longer (trans_follows ((reflTransGen_iff_eq_or_transGen.1 k).resolve_left ne)) e).ne l.symm
theorem Ready.shiftAt (s : v.step X.t = .shift side) (q : v.Active a) (h : ∀ z ∈ p.st.seen, z ∈ st.seen) :
    ShiftAt X.Γ st v.req v.view a side := by
  cases side
  · exact step_shift_false.1 s
  obtain ⟨t, z, φ, e, -⟩ := step_shift_true.1 s
  obtain ⟨u, l, k, e', -⟩ := Leads.earlier R.order.tidy R.order.leads (l := 2) (by simp [e]) (by omega)
  have af := (trans_follows k).to_reflTransGen
  have e₂ : u.view = [.tops t, .shifts z] := by simp [e', e]
  have := R.tied.mark u a false (R.before w l k) (step_mark_false.2 ⟨t, z, e₂⟩) (Sched.active_back af q)
  rw [← after_req af, e₂] at this
  exact ⟨t, z, φ, e, q.2 φ (by simp [e]), _, h _ this⟩
theorem Ready.shift_value (s : v.step X.t = .shift side) (e : v.Ends X.t) (q : v.Active a) :
    (onSlots X.Γ.σ side fun P l => (p.st.values.slots (v.req.attempts.getD a default) P l).shift P
      (shiftsOf X.s (chalOf X.Γ X.H X.pk v.req v.view.head? a).2 P) (x.errors (v.seen a) side P l)) =
    bySlot side fun z => (X.vals μ p.m p.st).truth (v.seen a) v.one (.plain .short (.shift z)) := by
  refine onSlots_eq fun z h => ?_
  rw [R.getD q, ← R.grown.chal a]
  refine (truth_shift (v.seen a) v.one (R.parts q.1).1 z _ fun b => ?_).symm
  unfold Log.errors
  rcases Bool.eq_false_or_eq_true X.Γ.fast with f | f
  swap
  · obtain ⟨u, lu, k, hd⟩ := Leads.fetch R.order.leads s f e
    have hd := hd a z b q h
    have af : X.After u v := .single k.follows
    have := R.tied.record u a _ ((R.before w lu (.single k)).done R.order hd)
    rw [← (after_names af a).1, ← truth_stays _ (Leads.grown lu) af hd] at this
    rw [dif_pos ⟨f, h, z.2.2, b.2⟩, if_neg (by simp [f]), ← this]
  · rw [dif_neg (by simp [f]), if_pos f]
theorem Ready.markAt (s : v.step X.t = .mark side) (q : v.Active a) : MarkAt v.view a side ∧
    p.st.errors (v.seen a).name side ≠ none ∧ ∃ z, v.view[if side then 3 else 1]? = some (.shifts z) := by
  have key (l : ℕ) (b : l < v.view.length) (b' : l < 5) (k : ∀ u : X.G.Sight, u.req = v.req → u.view = v.view.take l → u.step X.t = .shift side) :
      p.st.errors (v.seen a).name side ≠ none := by
    obtain ⟨u, lu, tr, e', en⟩ := Leads.earlier R.order.tidy R.order.leads b b'
    have af := (trans_follows tr).to_reflTransGen
    rw [(after_names af a).1,
      (R.tied.shift u a side (R.before w lu tr) (k u (after_req af).symm e') en (Sched.active_back af q)).1]
    simp
  cases side
  · obtain ⟨t, z, e⟩ := step_mark_false.1 s
    exact ⟨⟨t, z, e⟩, key 1 (by simp [e]) (by omega) fun u _ k => step_shift_false.2 ⟨t, by simp [k, e]⟩, z, by simp [e]⟩
  · obtain ⟨t, z, φ, z', e, h⟩ := step_mark_true.1 s
    exact ⟨⟨t, z, φ, z', e, q.2 φ (by simp [e])⟩, key 3 (by simp [e]) (by omega)
      fun u r k => step_shift_true.2 ⟨t, z, φ, by simp [k, e], r ▸ h⟩, z', by simp [e]⟩
omit w in
theorem Ready.mark_value (q : v.Active a) {z : ℕ → PerSlot Fp} (e : v.view[if side then 3 else 1]? = some (.shifts z)) :
    (onSlots X.Γ.σ side fun P l => (p.st.values.slots (v.req.attempts.getD a default) P l).mark (z a P l)) =
    bySlot side fun z => (X.vals μ p.m p.st).truth (v.seen a) v.one (.plain .two (.mark z)) := by
  refine onSlots_eq fun s h => ?_
  have : z a s.1 s.2 = (v.seen a).got (.plain .short (.shift s)) := by rw [R.grown.shifts side e a]; exact bySlot_apply _ s h
  rw [this, R.getD q]
  refine (truth_mark (v.seen a) v.one (R.parts q.1).1 s ?_).symm
  have go (z : Name) (k : z ∈ (v.seen a).name :: (v.seen a).kept :: (v.seen a).fresh :: v.req.gates) : Going p.st z.1 :=
    R.order.reach.batches.passed ((R.order.passed _).1 ((R.parts q.1).2 z k))
  obtain ⟨P, l⟩ := s
  cases P <;> simp only [Held.slots, (R.parts q.1).1] <;> exact R.tied.filled.hot _ _ _ (go _ (by simp))
omit w
/-- An attempt has settled when a place of Top completes. -/
theorem Ready.settled {k b} (h : x.Ends X.C X.t v i a (.plain .two (.top k b))) : p.st.settled (v.seen a).name ≠ none := by
  have hd := holds_of_mem h.1
  obtain ⟨z, hz, e, s, -⟩ := R.order.pending
  refine (R.order.reach.settles X.fits.profile).fired R.order.honest hz ?_ _
    (e ▸ List.mem_of_getElem? (R.grown.name hd.2.1))
  by_cases ap : X.Γ.approval = true
  · rwa [if_pos ap]
  rw [if_neg ap, e]
  intro j hj hc
  obtain ⟨⟨f₁, f₂, f₃⟩, -⟩ := R.order.fits
  have sub := (X.fits.engine.tops v.req.O v.req.S k f₂ f₁ f₃).2 (by simpa using ap)
  have np : ¬ (Spot.plain .two (.top k b) : X.G.Spot).Packed := fun w => ap (X.fits.engine.packs _ _ w).2
  have mem : j ∈ v.senders X.t a (.plain .two (.top k b)) := by
    unfold Sight.senders
    rw [if_pos hd, if_neg np]
    exact sub hj
  obtain ⟨y, hy, e', -⟩ := (R.order.after'.hasSent R.order.leads
    ((R.done (st := p.st) h).all np j (mem_sdiff.2 ⟨mem, hc⟩))).2
  exact ⟨y, hy, e'⟩
/-- A place of Low shows when it completes. -/
theorem Ready.showsLow {k} (h : x.Ends X.C X.t v i a (.plain .long (.low k))) : Protocol.Shows X.Γ X.C p.st v.req v.view k := by
  intro lt
  have hd := holds_of_mem h.1
  have V := X.fits.engine.lows v.req.O k R.order.fits.1.1
  have D := R.done (st := p.st) h
  have sent {j} (s : (p.after i n v p.st).said v.g j) := (R.order.after'.hasSent R.order.leads s).2
  refine V.2 lt _ (filter_subset _ _) ?_
  split_ifs with w
  · have big := D.many w
    have sp := (X.fits.engine.packs _ _ w).1
    have sub : (p.after i n v p.st).heard v ⊆ v.req.O \ X.C := filter_subset _ _
    have all := nodes_count sub
    have := card_sdiff_add_card_inter v.req.O X.C
    have := R.order.fits.1.1
    have := sp.all
    refine lt_of_lt_of_le (by omega : X.Γ.M < #(v.req.O ∩ X.C ∪ (p.after i n v p.st).heard v) + X.G.kappa)
      (Nat.add_le_add_right (card_le_card fun j hj => mem_filter.2 ?_) _)
    rcases mem_union.1 hj with c | c
    exacts [⟨(mem_inter.1 c).1, .inl (mem_inter.1 c).2⟩, ⟨(mem_sdiff.1 (sub c)).1, .inr (sent (mem_filter.1 c).2)⟩]
  · refine fun j hj => mem_filter.2 ⟨V.1.1 hj, ?_⟩
    by_cases hc : j ∈ X.C
    · exact .inl hc
    have mem : j ∈ v.senders X.t a (.plain .long (.low k)) := by
      unfold Sight.senders
      rwa [if_pos hd, if_neg (show ¬ (Spot.plain .long (.low k) : X.G.Spot).Packed from w)]
    exact .inr (sent (D.all w j (mem_sdiff.2 ⟨mem, hc⟩)))
end
end ExactSeeds.SlotRuns.Proof.Setup

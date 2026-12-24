import ExactSeeds.Robust.Proof.SpeaksPath
import ExactSeeds.Robust.Proof.SpeaksOrder
import ExactSeeds.Robust.Proof.SpeaksDone
import ExactSeeds.Robust.Proof.SpeaksLookEngine
/-! The tests of the looks pass, and the values that they show are the true replies. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Setup
open Classical Finset Function Common Engine Relation
open Shares (Rg Seat Place Product Wire)
variable {X : Setup} {μ : X.G.Streams} {p : X.Pub} {pend : X.Pend} {st : X.St} {y : X.Party} {L : X.BoxLog} {x : X.G.Log} {W : VaultLog X.G}
  {i j : X.G.H} {n a a' : ℕ} {u u' u₀ v : X.G.Sight} {z : X.G.Spot} {k : Check} {c : Rg} {q : X.G.Test} {r : Request X.Γ}
  {tr : X.G.H → List X.G.Said} {s : X.G.tallies.State} {τ : X.G.Msg} {d : X.G.Packet}
variable {side : Bool}

theorem act_task (h : u.key = .inl r) : ∃ l, u.task = .run r l := by
  unfold Sight.key at h
  rcases e : u.task with ⟨r', l⟩ | l
  · rw [e] at h; cases h; exact ⟨l, rfl⟩
  · rw [e] at h; cases h
theorem act_online (h : u.key = .inl r) : u.O = r.O := by
  obtain ⟨l, e⟩ := act_task h
  simp only [Sight.O, e]
theorem act_lt (h : u.key = .inl r) (q : u.Active a) : a < r.attempts.length := by
  obtain ⟨r', k, l, -⟩ := act_run q
  obtain rfl : r' = r := by simpa [h] using k.symm
  exact l
theorem act_count (q : u.Active a) : a < u.count := let ⟨_, _, _, l⟩ := act_run q; l
theorem act_plain (q : u.Active a) : u.au = false := let ⟨_, k, _⟩ := act_run q; act_au k
theorem act_unmarked (q : u.Active a) {φ} (h : u.view[2]? = some (.marks φ)) : φ a = 0 := let ⟨_, _, _, _, k⟩ := q; k φ h
theorem act_shift_length (s : u.step X.t = .shift side) : u.view.length = if side then 3 else 1 := by
  obtain ⟨r, k⟩ := act_early (.inr ⟨side, .inl s⟩)
  rw [act_step k] at s
  cases side
  · obtain ⟨_, e⟩ := step_shift_false.1 s; simp [e]
  · obtain ⟨_, _, _, e, -⟩ := step_shift_true.1 s; simp [e]
theorem act_bySlot {α : Type} [Zero α] (g : Seat X.Γ.σ → α) (z : Seat X.Γ.σ) (h : OnSide side z.1) : bySlot side g z.1 z.2 = g z :=
  dif_pos ⟨h, z.2.2⟩
theorem act_onSlots {α : Type} [Zero α] {g : PerSlot α} {g' : Seat X.Γ.σ → α} (h : ∀ z : Seat X.Γ.σ, OnSide side z.1 → g z.1 z.2 = g' z) :
    onSlots X.Γ.σ side g = bySlot side g' := by
  funext P l
  unfold onSlots bySlot
  by_cases k : OnSide side P ∧ l < X.Γ.σ.count P
  · rw [if_pos k, dif_pos k]; exact h ⟨P, l, k.2⟩ k.1
  · rw [if_neg k, dif_neg k]

section
variable (R : Ready μ p y L x W i n v)
include R
theorem Ready.name (k : v.key = .inl r) (q : v.Active a) : r.name a = (v.seen a).name := by
  simp [Request.name, List.getD, R.order.grown.name k (act_lt k q)]
theorem Ready.parts (q : v.Active a) : p.st.values.parts (v.seen a).name = ((v.seen a).kept, (v.seen a).fresh) ∧
    ∀ w ∈ [(v.seen a).name, (v.seen a).kept, (v.seen a).fresh], Going p.st w.1 := by
  have h := R.order.parts R.tied.filled R.order.leads R.order.entered (act_count q)
  refine ⟨h.1, fun w m => R.order.reach.batches.passed ((R.order.passed _).1 (h.2 w ?_))⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m ⊢
  tauto
/-- An attempt has settled when a place of Top completes. -/
theorem Ready.settled {a : Fin X.G.most} {l b} (h : x.Ends X.t v i a (.plain .two (.top l b))) : p.st.settled (v.seen a).name ≠ none := by
  have hd := holds_of_ends h
  obtain ⟨r, k, lt, -⟩ := act_run hd.2
  have D := R.done h
  have has {j} (e : Entered p.st j v) : ∃ w ∈ (p.st.party j).runs, w.req = r := by
    unfold Entered at e
    rw [k] at e
    exact let ⟨w, m, e, _⟩ := e; ⟨w, m, e⟩
  have big := (need_bounds R.order.fits R.order.grown hd).2.2 fun _ e => nomatch e
  refine R.order.reach.settles.fired (has R.order.entered) ?_ _ (List.mem_of_getElem? (R.order.grown.name k lt))
  have sub : (p.sent i n v).heard v ⊆ v.O \ X.C := filter_subset _ _
  have all : #((p.sent i n v).heard v ∪ X.C ∩ v.O) = #((p.sent i n v).heard v) + #(X.C ∩ v.O) :=
    card_union_of_disjoint (disjoint_left.2 fun _ a b => (mem_sdiff.1 (sub a)).2 (mem_inter.1 b).1)
  refine (big.trans (Nat.add_le_add_right D.2.2.2 _)).trans (all ▸ card_le_card fun j hj => mem_filter.2 ?_)
  rw [← act_online k]
  rcases mem_union.1 hj with c | c
  · exact ⟨(mem_sdiff.1 (sub c)).1, .inr (has (R.order.after'.of_said R.order.leads (mem_filter.1 c).2).2.2.1)⟩
  · exact ⟨(mem_inter.1 c).2, .inl (mem_inter.1 c).1⟩
theorem Ready.mark_value (k : v.key = .inl r) (q : v.Active a) {w : ℕ → PerSlot Fp} (e : v.view[if side then 3 else 1]? = some (.shifts w)) :
    (onSlots X.Γ.σ side fun P l => (p.st.values.slots (r.name a) P l).mark (w a P l)) =
    bySlot side fun w => (X.vals μ p.m p.st).truth v a (.plain .two (.mark w)) := by
  refine act_onSlots fun s h => ?_
  have : w a s.1 s.2 = (v.seen a).got (.plain .short (.shift s)) := by
    rw [R.order.grown.shifts (act_au k) side e a]; exact act_bySlot _ s h
  rw [this, R.name k q]
  refine (truth_mark (v.seen a) v.full (R.parts q).1 s ?_).symm
  obtain ⟨P, l⟩ := s
  cases P <;> simp only [Held.slots, (R.parts q).1] <;> exact R.tied.filled.hot _ _ _ ((R.parts q).2 _ (by simp))
variable (w : x.Last v i)
include w
/-- All honest online parties have sent on each earlier view. -/
theorem Ready.before (l : p.Leads u) (q : TransGen (X.Steps p.T) u v) : p.Whole u :=
  R.order.whole_old (R.order.after'.whole_back (R.whole.1 w) l q.to_reflTransGen) fun e => (act_round (act_trans q)).ne (congrArg _ e)
theorem Ready.mayLook (k : v.key = .inl r) (s : ∃ side, v.step X.t = .shift side ∨ v.step X.t = .mark side) (q : v.Active a) :
    MayLook X.C p.st r v.view a :=
  ⟨act_online k ▸ R.order.fits, R.order.after'.sent (R.whole.1 w) k, act_lt k q, R.order.owner rfl k s q⟩
/-- No errors are named yet. -/
theorem Ready.fresh (s : v.step X.t = .shift side) (e : v.Ends X.t) (q : v.Active a) : p.st.errors (v.seen a).name side = none := by
  by_contra h
  obtain ⟨u, b, wu, su, eu, qu, nm⟩ := R.tied.errors _ _ h
  have l : u.view.length = v.view.length := (act_shift_length su).trans (act_shift_length s).symm
  have ne : u ≠ v := fun k => R.order.not_whole (k ▸ wu)
  rcases (R.order.after'.onePath wu.after (R.whole.1 w) ((act_plain qu).trans (act_plain q).symm) (act_count qu) (act_count q) nm).2 with k | k
  · exact (act_longer (act_trans ((reflTransGen_iff_eq_or_transGen.1 k).resolve_left ne.symm)) eu).ne l
  · exact (act_longer (act_trans ((reflTransGen_iff_eq_or_transGen.1 k).resolve_left ne)) e).ne l.symm
theorem Ready.shiftAt (k : v.key = .inl r) (s : v.step X.t = .shift side) (q : v.Active a) (h : ∀ z ∈ p.st.seen, z ∈ st.seen) :
    ShiftAt st r v.view a side := by
  rw [act_step k] at s
  cases side
  · exact step_shift_false.1 s
  obtain ⟨t, b, φ, e, -⟩ := step_shift_true.1 s
  obtain ⟨u, l, f, e', -⟩ := Leads.earlier R.order.leads (w := [.tops t, .shifts b]) (b := .marks φ) (by simp [e]) nofun
  have af := (act_trans f).to_reflTransGen
  have ku : u.key = .inl r := (after_key af).1.symm.trans k
  have := R.tied.mark u r a false (R.before w l f) ku ((act_step ku).trans (step_mark_false.2 ⟨t, b, e'⟩)) (act_back af q)
  rw [e'] at this
  exact ⟨t, b, φ, e, act_unmarked q (by simp [e]), _, h _ this⟩
theorem Ready.shift_value (k : v.key = .inl r) (s : v.step X.t = .shift side) (e : v.Ends X.t) (q : v.Active a) :
    (onSlots X.Γ.σ side fun P l => (p.st.values.slots (r.name a) P l).shift P
      (shiftsOf X.s (chalOf X.H X.pk r v.view.head? a).2 P) (x.errors v (v.seen a) side P l)) =
    bySlot side fun w => (X.vals μ p.m p.st).truth v a (.plain .short (.shift w)) := by
  refine act_onSlots fun z h => ?_
  rw [R.name k q, ← R.order.grown.chal k a]
  refine (truth_shift (v.seen a) v.full (R.parts q).1 z _ fun b => ?_).symm
  unfold Log.errors
  rcases Bool.eq_false_or_eq_true v.full with f | f
  · rw [dif_neg (by simp [f]), if_pos f]
  · obtain ⟨u, lu, g, hd⟩ := Leads.fetch R.order.leads s f e
    have hd := hd a z b q h
    have af : X.After u v := .single (act_follows g)
    have := R.tied.record u a _ ((R.before w lu (.single g)).done hd)
    rw [← (after_names af a).1, ← truth_stays _ (Leads.grown lu) af hd] at this
    rw [dif_pos ⟨f, h, z.2.2, b.2⟩, if_neg (by simp [f])]
    exact congrArg _ this
theorem Ready.markAt (k : v.key = .inl r) (s : v.step X.t = .mark side) (q : v.Active a) : MarkAt v.view a side ∧
    p.st.errors (v.seen a).name side ≠ none ∧ ∃ b, v.view[if side then 3 else 1]? = some (.shifts b) := by
  have key (l : List Reply) (b) (pre : l ++ [.shifts b] <+: v.view) (f : ∀ e, r.step e l = .shift side) :
      p.st.errors (v.seen a).name side ≠ none := by
    obtain ⟨u, lu, tr, e', en⟩ := Leads.earlier R.order.leads pre nofun
    have af := (act_trans tr).to_reflTransGen
    have ku : u.key = .inl r := (after_key af).1.symm.trans k
    rw [(after_names af a).1, (R.tied.shift u r a side (R.before w lu tr) ku ((act_step ku).trans (e' ▸ f _)) en (act_back af q)).1]
    simp
  rw [act_step k] at s
  cases side
  · obtain ⟨t, b, e⟩ := step_mark_false.1 s
    exact ⟨⟨t, b, e⟩, key [.tops t] b (by simp [e]) fun _ => step_shift_false.2 ⟨t, rfl⟩, b, by simp [e]⟩
  · obtain ⟨t, b, φ, b', e, h⟩ := step_mark_true.1 s
    exact ⟨⟨t, b, φ, b', e, act_unmarked q (by simp [e])⟩,
      key [.tops t, .shifts b, .marks φ] b' (by simp [e]) fun _ => step_shift_true.2 ⟨t, b, φ, rfl, h⟩, b', by simp [e]⟩
end
end ExactSeeds.Robust.Proof.Setup

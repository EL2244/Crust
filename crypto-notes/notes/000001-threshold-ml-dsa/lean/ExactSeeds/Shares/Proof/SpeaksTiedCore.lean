import ExactSeeds.Shares.Proof.SpeaksDefs
/-! The record of true replies after the act of sending. -/
noncomputable section
namespace ExactSeeds.Shares.Proof.Setup
open Classical Finset Function Common Engine Relation
open ExactSeeds.Proof (chalOf hintOf stepAt Reach Going Passed HasSent Has)
variable {X : Setup} {μ : X.G.Streams} {p : X.Pub} {pend : X.Pend} {st st₀ : X.St} {L : BoxLog X.G} {x : X.G.Log} {W : VaultLog X.G}
  {i j : X.G.H} {n a a' : ℕ} {u u' u₀ v : X.G.Sight} {y : X.G.Spot} {k : Check} {c : Rg}
variable {τ d : X.G.Msg} {d' : X.G.H → X.G.Ver}

theorem forms_sent : (forms X.C X.A X.t p.m x v i τ d d').2.sent =
    update x.sent v.g (update (x.sent v.g) i (some (forms X.C X.A X.t p.m x v i τ d d').1)) := rfl
theorem forms_record (name : Name) (y : X.G.Spot) : (forms X.C X.A X.t p.m x v i τ d d').2.record name y =
    if h : ∃ a : Fin X.G.most, (v.seen a).name = name ∧ x.Ends X.C X.t v i a y then τ h.choose y else x.record name y := rfl
theorem bySlot_congr {α : Type} [Zero α] {side : Bool} {g g' : Seat X.Γ.σ → α} (h : ∀ s, OnSide side s.1 → g s = g' s) :
    bySlot side g = bySlot side g' := by
  funext P l
  unfold bySlot
  split_ifs with k
  exacts [h _ k.1, rfl]
theorem holds_shift {side : Bool} (s : u.step X.t = .shift side) (e : u.Ends X.t) (q : u.Active a) {z : Seat X.Γ.σ}
    (o : OnSide side z.1) : u.Holds X.t a (.plain .short (.shift z)) := by
  refine ⟨q, ?_, side, s, o⟩
  unfold Sight.Ends at e
  rw [s] at e
  exact e
theorem holds_mark {side : Bool} (s : u.step X.t = .mark side) (q : u.Active a) {z : Seat X.Γ.σ} (o : OnSide side z.1) :
    u.Holds X.t a (.plain .two (.mark z)) := ⟨q, side, s, o⟩

section Ready
variable (R : Ready μ p st₀ L x W i n v) (o : Order (p.after i n v p.st) none)
include R o
/-- The parts that a view names are those of the values, at a place that has completed. -/
theorem Ready.parts_done (D : (p.after i n v p.st).Done u a y) :
    p.st.values.parts (u.seen a).name = ((u.seen a).kept, (u.seen a).fresh) := by
  obtain ⟨j, s⟩ := D.2.2.1
  obtain ⟨z, hz, e, -⟩ := (o.hasSent D.1 s).2
  exact (R.order.parts R.tied.filled D.1 ⟨z, hz, e⟩ ((Leads.grown D.1).holds_lt D.2.1).1).1
/-- A view one round before a view on which all have sent was complete before the act. -/
theorem Ready.whole_before (w : (p.after i n v p.st).Whole u) (l : p.Leads u') (s : X.Steps p.T u' u) : p.Whole u' := by
  by_cases e : u = v
  · refine R.order.whole_old (o.whole_back w l (.single s)) fun k => ?_
    have := follows_round s.follows
    rw [e, k] at this
    omega
  · exact R.order.whole_back (R.order.whole_old w e) l (.single s)
variable (h : TrueAt μ p x i v τ)
include h
theorem Ready.record_after (D : (p.after i n v p.st).Done u a y) : (forms X.C X.A X.t p.m x v i τ d d').2.record (u.seen a).name y =
    (X.vals μ p.m p.st).truth (u.seen a) u.one y := by
  rw [forms_record]
  split_ifs with k
  · obtain ⟨e, E⟩ := k.choose_spec
    rw [h _ _ E]
    have D' := R.done (st := p.st) E
    by_cases top : ∃ l b, y = .plain .two (.top l b)
    · obtain ⟨l, b, rfl⟩ := top
      rw [truth_top _ _ (R.parts_done o D'), truth_top _ _ (R.parts_done o D), e]
    · obtain ⟨rfl, e'⟩ := o.done_once D' D e fun l b k => top ⟨l, b, k⟩
      rw [e']
  · refine R.tied.record u a y ?_
    by_cases e : u = v
    · subst e
      have lt : a < X.G.most := ((Leads.grown D.1).holds_lt D.2.1).1.trans_le (Leads.most D.1).1
      have out : i ∉ u.senders X.t a y := fun m => k ⟨⟨a, lt⟩, rfl, m, R.others.2 D.2.2.2⟩
      have all : ∀ j ∈ u.senders X.t a y \ X.C, p.said u.g j := fun j m =>
        (D.2.2.2 j m).resolve_right fun e => out (e.2 ▸ (mem_sdiff.1 m).1)
      obtain ⟨j, hj, hc⟩ := exists_honest (senders_panel (Leads.grown D.1) R.order.fits.1 D.2.1).2
      exact ⟨D.1, D.2.1, ⟨j, all j (mem_sdiff.2 ⟨hj, hc⟩)⟩, all⟩
    · exact R.order.done_old D e
/-- The record stays at places that had completed. -/
theorem Ready.record_stays (D : p.Done u a y) :
    (forms X.C X.A X.t p.m x v i τ d d').2.record (u.seen a).name y = x.record (u.seen a).name y :=
  (R.record_after o h D.after).trans (R.tied.record u a y D).symm
/-- The errors at Fetch stay, where the round before Shift holds Fetch. -/
theorem Ready.errors_stay {side : Bool} (w : (p.after i n v p.st).Whole u) (q : u.Active a)
    (fetch : X.Γ.fast = false → ∃ u', p.Leads u' ∧ X.Steps p.T u' u ∧
      ∀ a (z : Seat X.Γ.σ) l, u.Active a → OnSide side z.1 → u'.Holds X.t a (.plain .short (.fetch z l))) :
    (forms X.C X.A X.t p.m x v i τ d d').2.errors (u.seen a) side = x.errors (u.seen a) side := by
  funext P l r
  unfold Log.errors
  split_ifs with k
  · obtain ⟨u', l', s, H⟩ := fetch k.1
    have D := (R.whole_before o w l' s).done R.order (H a ⟨P, l, k.2.2.1⟩ ⟨r, k.2.2.2⟩ q k.2.1)
    rw [(after_names (.single s.follows) a).1, R.record_stays o h D]
  · rfl
end Ready
end ExactSeeds.Shares.Proof.Setup

import ExactSeeds.Robust.Proof.SpeaksPath
import ExactSeeds.Robust.Proof.SpeaksOrder
import ExactSeeds.Robust.Proof.SpeaksDone
/-! The record of true replies after the act of sending. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Setup
open Classical Finset Function Common Engine Relation
open Shares (Rg Seat Place Product Wire)
variable {X : Setup} {μ : X.G.Streams} {p : X.Pub} {pend : X.Pend} {st : X.St} {y : X.Party} {L : X.BoxLog} {x : X.G.Log} {W : VaultLog X.G}
  {i j : X.G.H} {n a a' : ℕ} {u u' u₀ v : X.G.Sight} {z : X.G.Spot} {k : Check} {c : Rg} {q : X.G.Test} {r : Request X.Γ}
  {tr : X.G.H → List X.G.Said} {s : X.G.tallies.State} {τ : X.G.Msg} {d : X.G.Packet}

theorem act_forms_sent : (x.forms X.A X.t p.m v i τ d).2.sent =
    update x.sent v.g (update (x.sent v.g) i (some (x.forms X.A X.t p.m v i τ d).1)) := rfl
theorem act_forms_record (name : Name) (z : X.G.Spot) : (x.forms X.A X.t p.m v i τ d).2.record name z =
    if h : ∃ a : Fin X.G.most, (v.seen a).name = name ∧ x.Ends X.t v i a z then τ h.choose z else x.record name z := rfl
theorem act_bySlot_congr {α : Type} [Zero α] {side : Bool} {g g' : Seat X.Γ.σ → α} (h : ∀ w, OnSide side w.1 → g w = g' w) :
    bySlot side g = bySlot side g' := by
  funext P l
  unfold bySlot
  split_ifs with k
  exacts [h _ k.1, rfl]
theorem act_holds_shift {side : Bool} (h : u.step X.t = .shift side) (e : u.Ends X.t) (q : u.Active a) {w : Seat X.Γ.σ}
    (o : OnSide side w.1) : u.Holds X.t a (.plain .short (.shift w)) := by
  refine ⟨q, ?_, side, h, o⟩
  unfold Sight.Ends at e
  rw [h] at e
  exact e
theorem act_holds_mark {side : Bool} (h : u.step X.t = .mark side) (q : u.Active a) {w : Seat X.Γ.σ} (o : OnSide side w.1) :
    u.Holds X.t a (.plain .two (.mark w)) := ⟨q, side, h, o⟩

section Ready
variable (R : Ready μ p y L x W i n v) (h : TrueAt μ p x i v τ)
include R
/-- A view one round before a view on which all have sent was complete before the act. -/
theorem Ready.whole_before (w : (p.sent i n v).Whole u) (l : p.Leads u') (e : X.Steps p.T u' u) : p.Whole u' := by
  by_cases k : u = v
  · refine R.order.whole_old (R.order.after'.whole_back w l (.single e)) fun k' => ?_
    have := follows_round (act_follows e)
    rw [k, k'] at this
    omega
  · exact R.order.whole_back (R.order.whole_old w k) l (.single e)
include h
theorem Ready.record_after (D : (p.sent i n v).Done u a z) :
    (x.forms X.A X.t p.m v i τ d).2.record (u.seen a).name z = (X.vals μ p.m p.st).truth u a z := by
  rw [act_forms_record]
  split_ifs with k
  · obtain ⟨e, E⟩ := k.choose_spec
    rw [h _ _ E]
    obtain ⟨rfl, e'⟩ := R.order.after'.done_once (R.done E) D e
    rw [e']
  · refine R.tied.record u a z ?_
    by_cases e : u = v
    · subst e
      have lt : a < X.G.most := ((Leads.grown D.1).holds_lt D.2.1).2.1
      exact R.done_before (a := ⟨a, lt⟩) D fun m => k ⟨⟨a, lt⟩, rfl, m⟩
    · exact R.order.done_old D e
omit h in
theorem Ready.blank_after {name : Name} (D : ∀ u a, (p.sent i n v).Done u a z → (u.seen a).name ≠ name) :
    (x.forms X.A X.t p.m v i τ d).2.record name z = 0 := by
  rw [act_forms_record, dif_neg fun ⟨a, e, E⟩ => D v a (R.done E) e]
  exact R.tied.blank name z fun u a k => D u a k.after
/-- The record stays at places that had completed. -/
theorem Ready.record_stays (D : p.Done u a z) : (x.forms X.A X.t p.m v i τ d).2.record (u.seen a).name z = x.record (u.seen a).name z :=
  (R.record_after h D.after).trans (R.tied.record u a z D).symm
/-- The errors at Fetch stay. -/
theorem Ready.errors_stay {side : Bool} (w : (p.sent i n v).Whole u) (q : u.Active a) (b : u.step X.t = .shift side) (e : u.Ends X.t) :
    (x.forms X.A X.t p.m v i τ d).2.errors u (u.seen a) side = x.errors u (u.seen a) side := by
  funext P l m
  unfold Log.errors
  split_ifs with k
  · obtain ⟨u', l', st, H⟩ := Leads.fetch w.1 b k.1 e
    have D := (R.whole_before w l' st).done (H a ⟨P, l, k.2.2.1⟩ ⟨m, k.2.2.2⟩ q k.2.1)
    rw [(after_names (.single (act_follows st)) a).1, R.record_stays h D]
  · rfl
end Ready
end ExactSeeds.Robust.Proof.Setup

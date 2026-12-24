import ExactSeeds.SlotRuns.Proof.Check
import ExactSeeds.SlotRuns.Proof.Facts
import ExactSeeds.SlotRuns.Proof.Vault
/-! The states before and after the act of sending. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof.Setup
open Classical Finset Function Common Engine Relation
open ExactSeeds.Proof (chalOf hintOf stepAt Reach Going Passed HasSent Has)
variable {X : Setup} {μ : X.G.Streams} {p : X.Pub} {pend : X.Pend} {st st₀ : X.St} {L : BoxLog X.G} {x : X.G.Log} {W : VaultLog X.G}
  {i j : X.G.H} {n a a' : ℕ} {u u' u₀ v : X.G.Sight} {y : X.G.Spot} {k : Check} {c : Rg}

/-- The public state after party `i` has sent on the view `v`, with the state `st` of the ideal engine. -/
def Pub.after (p : X.Pub) (i : X.G.H) (n : ℕ) (v : X.G.Sight) (st : X.St) : X.Pub :=
  ⟨p.m.put i n (if v.Goes X.t then some (true, v) else none), p.T, st, fun g j => p.said g j ∨ (g = v.g ∧ j = i), p.maced⟩
/-- The two games as party `i` is about to send on the view `v` in its run `n`. -/
structure Ready (μ : X.G.Streams) (p : X.Pub) (st₀ : X.St) (L : BoxLog X.G) (x : X.G.Log) (W : VaultLog X.G) (i : X.G.H) (n : ℕ)
    (v : X.G.Sight) : Prop where
  order : Order p (some (i, n, v))
  tied : Tied μ p st₀ L x W
  said : ∀ g j, p.said g j ↔ x.sent g j ≠ none
/-- The masked places that the message completes. -/
def opens (x : X.G.Log) (v : X.G.Sight) (i : X.G.H) (a : Fin X.G.most) (y : X.G.Spot) : Prop := x.Ends X.C X.t v i a y ∧ X.Masked y
/-- The log of the host of pads after the message `s`. -/
def boxAfter (μ : X.G.Streams) (p : X.Pub) (L : BoxLog X.G) (i : X.G.H) (v : X.G.Sight) (s : X.G.Sent) : BoxLog X.G :=
  { L with
    sent := update L.sent v.g (update (L.sent v.g) i (some (X.frame v, X.own μ p.m p.st v i, s)))
    foul := L.foul ∨ L.Fouls X.C (.send v.g i (X.frame v) (X.own μ p.m p.st v i)) }
/-- The values `τ` are the true replies at the places that the message completes. -/
def TrueAt (μ : X.G.Streams) (p : X.Pub) (x : X.G.Log) (i : X.G.H) (v : X.G.Sight) (τ : X.G.Msg) : Prop :=
  ∀ (a : Fin X.G.most) y, x.Ends X.C X.t v i a y → τ a y = (X.vals μ p.m p.st).truth (v.seen a) v.one y
/-- What the looks at the ideal engine change in its state. -/
structure Looked (μ : X.G.Streams) (p : X.Pub) (x : X.G.Log) (i : X.G.H) (v : X.G.Sight) (st : X.St) : Prop where
  same : st = { p.st with errors := st.errors, seen := st.seen }
  reach : Reach X.Γ X.C X.cap (hintOf X.Γ X.H X.pk) X.topOf st
  seen : ∀ z ∈ p.st.seen, z ∈ st.seen
  old : ∀ name side, p.st.errors name side ≠ none → st.errors name side = p.st.errors name side
  new : ∀ name side, st.errors name side ≠ none → p.st.errors name side ≠ none ∨
    (Others X.C v.req.O i (x.sent v.g) ∧ v.step X.t = .shift side ∧ v.Ends X.t ∧ ∃ a, v.Active a ∧ (v.seen a).name = name)
  shift : ∀ a side, Others X.C v.req.O i (x.sent v.g) → v.step X.t = .shift side → v.Ends X.t → v.Active a →
    st.errors (v.seen a).name side = some (x.errors (v.seen a) side) ∧ (v.req, v.view, a,
      .shifts (bySlot side fun s => (X.vals μ p.m p.st).truth (v.seen a) v.one (.plain .short (.shift s)))) ∈ st.seen
  mark : ∀ a side, Others X.C v.req.O i (x.sent v.g) → v.step X.t = .mark side → v.Active a → (v.req, v.view, a,
      .marks (bySlot side fun s => (X.vals μ p.m p.st).truth (v.seen a) v.one (.plain .two (.mark s)))) ∈ st.seen

theorem few (X : Setup) : #X.C ≤ X.Γ.f := (card_le_card X.fits.corrupt).trans X.G.plus.2.le
theorem exists_honest {S : Finset X.G.H} (h : X.Γ.f < #S) : ∃ j ∈ S, j ∉ X.C := ExactSeeds.Proof.exists_honest X.few h
theorem holds_of_mem (h : j ∈ u.senders X.t a y) : u.Holds X.t a y := by
  by_contra k
  simp [Sight.senders, k] at h
theorem Leads.most {m T} (h : X.Leads m T u) : u.req.attempts.length ≤ X.G.most ∧ u.req.attempts.Nodup := by
  obtain ⟨u₀, f, q⟩ := h.grown
  rw [after_req q]
  exact ⟨f.1, f.2.1⟩
/-- Two positions of a run with one name are one position. -/
theorem Leads.name_inj {m T} (h : X.Leads m T u) (l : a < u.req.attempts.length) (l' : a' < u.req.attempts.length)
    (e : (u.seen a).name = (u.seen a').name) : a = a' :=
  (List.getElem?_inj l h.most.2).1 (by rw [h.grown.name l, h.grown.name l', e])
theorem after_leads : (p.after i n v st).Leads u ↔ p.Leads u := Iff.rfl
theorem Pub.Whole.after (h : p.Whole u) : (p.after i n v st).Whole u := ⟨h.1, h.2.1, fun j k => .inl (h.2.2 j k)⟩
theorem Pub.Done.after (h : p.Done u a y) : (p.after i n v st).Done u a y := h.mono h.1 fun _ => .inl
theorem Pub.Whole.done (h : p.Whole u) (o : Order p pend) (q : u.Holds X.t a y) : p.Done u a y := by
  obtain ⟨j, hj, hc⟩ := ExactSeeds.Proof.honest_online X.fits.profile X.few h.2.1
  have s := h.2.2 j (mem_sdiff.2 ⟨hj, hc⟩)
  refine ⟨h.1, q, ⟨j, s⟩, ?_⟩
  split_ifs
  · rw [Pub.heard, filter_true_of_mem h.2.2]
    exact Nat.lt_add_of_pos_right (Fintype.card_pos_iff.2 ⟨X.G.base⟩)
  · have w := senders_panel (Leads.grown h.1) (o.fit h.1 s).1 q
    exact fun l k => h.2.2 l (mem_sdiff.2 ⟨w.1 (mem_sdiff.1 k).1, (mem_sdiff.1 k).2⟩)
theorem Pub.Done.whole (h : p.Done u a y) (o : Order p pend) (n : ¬ y.Packed) (e : u.senders X.t a y = u.req.O) :
    p.Whole u :=
  let ⟨_, s⟩ := h.2.2.1; ⟨h.1, (o.fit h.1 s).1.1, e ▸ h.all n⟩
theorem ends_all (h : x.Ends X.C X.t v i a y) (n : ¬ y.Packed) : Others X.C (v.senders X.t a y) i (x.sent v.g) := (if_neg n).mp h.2
theorem ends_many (h : x.Ends X.C X.t v i a y) (n : y.Packed) : #(x.earlier X.C v) + X.G.kappa = #(v.req.O \ X.C) := (if_pos n).mp h.2
/-- A party that has sent on a view of the table has a run with this view. -/
theorem Order.hasSent (o : Order p pend) (l : p.Leads u) (s : p.said u.g j) : j ∉ X.C ∧ HasSent X.Γ p.st j u.req u.view := by
  obtain ⟨w, lw, e, c, h, -⟩ := o.said _ _ s
  obtain rfl := Leads.unique o.tidy lw l e
  exact ⟨c, h⟩
theorem Order.came (o : Order p pend) (l : p.Leads u) (s : p.said u.g j) : u.step X.t ≠ .stop ∧ p.Came j u := by
  obtain ⟨w, lw, e, -, -, h⟩ := o.said _ _ s
  obtain rfl := Leads.unique o.tidy lw l e
  exact h

section Pending
variable (o : Order p (some (i, n, v)))
include o
theorem Order.leads : p.Leads v := (o.pend i n v rfl).2.2.1
theorem Order.honest : i ∉ X.C := (o.pend i n v rfl).1
theorem Order.silent : ¬ p.said v.g i := (o.pend i n v rfl).2.2.2.2.1
theorem Order.pending : HasSent X.Γ p.st i v.req v.view :=
  let ⟨_, h, _⟩ := (o.pend i n v rfl).2.2.2.2.2.2.2; ⟨_, List.mem_of_getElem? h, rfl, rfl, List.prefix_rfl⟩
theorem Order.fits : Fit v.req ∧ i ∈ v.req.O \ X.C :=
  let ⟨z, h, e, _⟩ := o.pending
  let S := (o.reach.runs i).has ⟨z, h, e⟩
  ⟨⟨S.card, S.sub, S.approvers⟩, mem_sdiff.2 ⟨S.mem, o.honest⟩⟩
theorem Order.said_old (l : p.Leads u) (e : u ≠ v) (s : (p.after i n v st).said u.g j) : p.said u.g j :=
  s.resolve_right fun k => e (Leads.unique o.tidy l o.leads k.1)
theorem Order.whole_old (h : (p.after i n v st).Whole u) (e : u ≠ v) : p.Whole u :=
  ⟨h.1, h.2.1, fun j k => o.said_old h.1 e (h.2.2 j k)⟩
theorem Order.done_old (h : (p.after i n v st).Done u a y) (e : u ≠ v) : p.Done u a y := h.mono h.1 fun _ => o.said_old h.1 e
/-- The act adds one party to those that have sent on the view. -/
theorem Order.heard : #((p.after i n v st).heard v) = #(p.heard v) + 1 := by
  rw [← card_insert_of_notMem fun k : i ∈ p.heard v => o.silent (mem_filter.1 k).2]
  congr 1
  ext l
  simp only [Pub.heard, Pub.after, mem_filter, mem_insert, true_and]
  exact ⟨fun k => k.2.elim (fun s => .inr ⟨k.1, s⟩) .inl, fun k => k.elim (fun e => ⟨e ▸ o.fits.2, .inr e⟩) fun k => ⟨k.1, .inl k.2⟩⟩
theorem Order.not_whole : ¬ p.Whole v := fun h => o.silent (h.2.2 i o.fits.2)
end Pending

section Ready
variable (R : Ready μ p st₀ L x W i n v)
include R
theorem Ready.others {S : Finset X.G.H} :
    Others X.C S i (x.sent v.g) ↔ ∀ j ∈ S \ X.C, (p.after i n v st).said v.g j := by
  refine ⟨fun h j k => ?_, fun h j k => (R.said _ _).1 ((h j (mem_of_mem_erase k)).resolve_right fun e => ne_of_mem_erase k e.2)⟩
  by_cases e : j = i
  exacts [.inr ⟨rfl, e⟩, .inl ((R.said _ _).2 (h j (mem_erase.2 ⟨e, k⟩)))]
theorem Ready.whole : Others X.C v.req.O i (x.sent v.g) ↔ (p.after i n v st).Whole v :=
  ⟨fun h => ⟨R.order.leads, R.order.fits.1.1, R.others.1 h⟩, fun h => R.others.2 h.2.2⟩
theorem Ready.earlier : x.earlier X.C u = p.heard u := by
  ext l
  simp only [Log.earlier, Pub.heard, mem_filter, R.said]
/-- A packed place is complete after the message if at most `κ` honest online parties had not sent before it. -/
theorem Ready.done_packed (q : v.Holds X.t a y) (w : y.Packed) (h : ¬ #(x.earlier X.C v) + X.G.kappa < #(v.req.O \ X.C)) :
    (p.after i n v st).Done v a y := by
  refine ⟨R.order.leads, q, ⟨i, .inr ⟨rfl, rfl⟩⟩, (if_pos w).mpr ?_⟩
  rw [R.order.heard, ← R.earlier]
  omega
theorem Ready.done (h : x.Ends X.C X.t v i a y) : (p.after i n v st).Done v a y := by
  by_cases w : y.Packed
  · exact R.done_packed (holds_of_mem h.1) w (ends_many h w).not_lt
  · exact ⟨R.order.leads, holds_of_mem h.1, ⟨i, .inr ⟨rfl, rfl⟩⟩, (if_neg w).mpr (R.others.1 (ends_all h w))⟩
/-- A place that the message completes was not complete before. -/
theorem Ready.not_done (h : x.Ends X.C X.t v i a y) : ¬ p.Done v a y := fun k => by
  by_cases w : y.Packed
  · exact (k.many w).ne (by rw [← R.earlier, ends_many h w])
  · exact R.order.silent (k.all w i (mem_sdiff.2 ⟨h.1, R.order.honest⟩))
/-- A place that is complete after the message was complete before, unless the message completes it. -/
theorem Ready.done_before (D : (p.after i n v st).Done v a y) (h : ¬ x.Ends X.C X.t v i a y) : p.Done v a y := by
  have ft := R.order.fits
  by_cases w : y.Packed
  · have big := D.many w
    have ne : #(x.earlier X.C v) + X.G.kappa ≠ #(v.req.O \ X.C) := fun e =>
      h ⟨senders_packed D.2.1 w ▸ (mem_sdiff.1 ft.2).1, (if_pos w).mpr e⟩
    rw [R.order.heard] at big
    rw [R.earlier] at ne
    have sp := spare_of w
    have : 0 < #(p.heard v) := by
      have := le_card_sdiff X.C v.req.O
      have := X.few
      have := ft.1.1
      have := sp.all
      have := sp.room
      omega
    obtain ⟨j, hj⟩ := card_pos.1 this
    exact ⟨D.1, D.2.1, ⟨j, (mem_filter.1 hj).2⟩, (if_pos w).mpr (by omega)⟩
  · have out : i ∉ v.senders X.t a y := fun m => h ⟨m, (if_neg w).mpr (R.others.2 (D.all w))⟩
    have all : ∀ j ∈ v.senders X.t a y \ X.C, p.said v.g j := fun j m =>
      (D.all w j m).resolve_right fun e => out (e.2 ▸ (mem_sdiff.1 m).1)
    obtain ⟨j, hj, hc⟩ := exists_honest (senders_panel (Leads.grown D.1) ft.1 D.2.1).2
    exact ⟨D.1, D.2.1, ⟨j, all j (mem_sdiff.2 ⟨hj, hc⟩)⟩, (if_neg w).mpr all⟩
/-- The two logs have the same senders. -/
theorem Ready.others_box {S : Finset X.G.H} : Others X.C S i (L.sent v.g) ↔ Others X.C S i (x.sent v.g) :=
  forall₂_congr fun l _ => by rw [← R.tied.sent]; simp
theorem Ready.earlier_box : L.earlier X.C u.g u.req.O = x.earlier X.C u := by
  ext l
  simp only [BoxLog.earlier, Log.earlier, mem_filter, ← R.tied.sent, ne_eq, Option.map_eq_none_iff]
end Ready
end ExactSeeds.SlotRuns.Proof.Setup

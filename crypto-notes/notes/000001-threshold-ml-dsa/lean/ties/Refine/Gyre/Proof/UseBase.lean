import Refine.Gyre.Proof.Tags
/-! # A locked member apart from its stage, and the replies that show, echo and end -/
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common gyre Rust
open _root_.Gyre _root_.Gyre.Engine
variable [X : gyre.Ext] {O : Party.Oracles} {keyed : Bool} {x : member.Member} {y y' : Party.Member} {r : Party.Run}

/-- All that the invariant says of a locked member that still runs, but for its stage. -/
structure Live (O : Party.Oracles) (keyed : Bool) (x : member.Member) (y : Party.Member) (r : Party.Run) : Prop where
  (base : Base O keyed x y) (joined : Joined x y) (many : y.task.who.T ≤ r.members.length) (vote : r.vote = .none)
  (locked : r.locked = true) (links : LinksIs O x.links y r false) (view : bytes x.view.val = r.view)
theorem Used.congr (h : Used keyed x y r) (e1 : y'.task = y.task) (e2 : y'.s1 = y.s1) : Used keyed x y' r := by
  unfold Used Left Next InSet Left at *
  simp only [e1, e2]
  exact h
theorem Live.inv (h : Live O keyed x y r) (hp : y.phase = .running r) (hu : Used keyed x y r) : Inv O keyed x y := by
  refine ⟨h.base, ?_⟩
  unfold Phase
  rw [hp]
  refine ⟨h.joined, h.many, ?_⟩
  rw [h.vote]
  exact (if_pos h.locked).mpr ⟨h.links, hu, fun _ => h.view⟩
theorem ended_inv (hb : Base O keyed x y) (hj : Joined x y) (hm : y.task.who.T ≤ r.members.length) (hv : r.vote = .none)
    (hl : r.locked = true) (hk : LinksIs O x.links y r false) (hp : y.phase = .running r) (hs : x.stage = .Finished)
    (he : r.plan = .stop) : Inv O keyed x y := by
  refine ⟨hb, ?_⟩
  unfold Phase
  rw [hp]
  refine ⟨hj, hm, ?_⟩
  rw [hv]
  exact (if_pos hl).mpr ⟨hk, by unfold Used; rw [hs]; exact he, fun h => absurd hs h⟩
theorem Inv.used (h : Inv O keyed x y) (hp : y.phase = .running r) (hv : r.vote = .none) (hl : r.locked = true) :
    Used keyed x y r ∧ (x.stage ≠ .Finished → Live O keyed x y r) := by
  obtain ⟨hb, h⟩ := h
  unfold Phase at h
  rw [hp] at h
  obtain ⟨h1, h2, h⟩ := h
  rw [hv] at h
  obtain ⟨h3, h4, h5⟩ := (if_pos hl).mp h
  exact ⟨h4, fun e => ⟨hb, h1, h2, hv, hl, h3, h5 e⟩⟩
theorem Live.talks (h : Live O keyed x y r) : Talks O x y r false := by
  have hw := h.base.task.who
  obtain ⟨⟨-, h2, h3, h4, -⟩, -⟩ := h.base.valid
  have hl (i) (hi : i ∈ r.members) : 1 ≤ i ∧ i ≤ 128 ∧ i ≤ x.task.committee.keys.val.length := by
    have := h.joined.within i (h.links.listed i hi)
    have e : y.task.who.keys.length = x.task.committee.keys.val.length := by rw [hw]; simp [committee, strings]
    simp only [Party.Committee.all, Party.upTo, List.mem_range'_1] at this
    omega
  refine ⟨h.links, h.joined.shape.sid, h.view, hw.symm, h.joined.shape.f, ?_, by have := h.joined.f; omega, ?_, hl⟩
  · have : y.task.who.f = x.task.committee.f.val := by rw [hw]; rfl
    omega
  · have := (List.Nodup.subperm (h.links.rising.imp ne_of_lt) fun i hi =>
      (List.mem_range'_1.2 ⟨(hl i hi).1, by have := (hl i hi).2.1; omega⟩ : i ∈ List.range' 1 128)).length_le
    simpa using this
variable {me : Option Party.Identity} {req : Party.Request}
theorem says_show (hW : Words64) (hA : Answers O) (h : Live O keyed x y r) {kind : U8} {shares : field.Shares} {v : List Fq} {note k}
    {next : member.Stage} (hv : Holds shares.val v) (hl : v.length < 2 ^ 24) {n : ℕ} (hn : n = if note = [] then r.shown + 1 else 1)
    (hk : kind.val = 3 + n) (hu : ∀ a b, Used keyed { x with stated := a, earlier := b, stage := next, «local» := shares } y
      { r with plan := .show v note k, shown := n }) :
    member.Member.show x kind shares next ⦃ o x' => Says O keyed x (y.enter O E Ends me req r (.show v note k)) o x' ⦄ := by
  refine spec_mono (show_spec hW hA h.talks kind shares v hv hl next) ?_
  rintro ⟨o, _⟩ ⟨st, h1, h2, rfl⟩
  have e : Party.Member.showKind { r with plan := .show v note k, shown := n } = kind.val := by
    rw [Party.Member.showKind, if_pos h.locked, hk]
  simp only [Party.Member.enter, h.locked, not_true, if_false, if_true, ← hn]
  rw [show ({ r with plan := .show v note k, shown := n, locked := true } : Party.Run) = { r with plan := .show v note k, shown := n } by
    rw [← h.locked], e]
  exact ⟨rfl, rfl, h2, Live.inv (r := { r with plan := .show v note k, shown := n })
    ⟨{ h.base with stated := congrArg some h1, earlier := h.base.stated }, { h.joined with }, h.many, h.vote, h.locked,
      { h.links with }, h.view⟩ rfl ((hu _ _).congr rfl rfl)⟩
theorem says_echo (hA : Answers O) (h : Live O keyed x y r) {k}
    (hu : ∀ a b, Used keyed { x with stated := a, earlier := b } y { r with plan := .echo k }) :
    member.Member.echo x message.ON_USE ⦃ o x' => Says O keyed x (y.enter O E Ends me req r (.echo k)) o x' ⦄ := by
  refine spec_mono (echo_spec hA h.talks message.ON_USE) ?_
  rintro ⟨o, _⟩ ⟨st, h1, h2, rfl⟩
  have e : message.ON_USE.val = 3 := by unfold message.ON_USE; rfl
  rw [e] at h1 h2
  simp only [Party.Member.enter, Party.Member.echoKind, h.locked, if_true]
  rw [show ({ r with plan := .echo k, locked := true } : Party.Run) = { r with plan := .echo k } by rw [← h.locked]]
  exact ⟨rfl, rfl, h2, Live.inv (r := { r with plan := .echo k })
    ⟨{ h.base with stated := congrArg some h1, earlier := h.base.stated }, { h.joined with }, h.many, h.vote, h.locked,
      { h.links with }, h.view⟩ rfl ((hu _ _).congr rfl rfl)⟩
end Refine.Gyre

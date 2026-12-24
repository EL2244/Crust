import RobustTables.Witness.Rows.SilentOffice

/-! # A silent cheater becomes late

A cheater that prepares the first batch and answers no round is late from this batch on. So events occur in the runs that the claims on progress speak of. -/
noncomputable section
namespace RobustTables.Witness
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
variable {p : Profile} {X : Firm p}

/-- The cheater `j` answers no round, and the cheaters end no batch and no run for `u` of their own accord. -/
structure Quiet (Z : X.Cheats) (j : p.Party) : Prop where
  round : ∀ S r seen s, Leaves (fun y => y.1 j = none) (Z.act (.round S r seen) s)
  settle : ∀ b K s, Leaves (fun y => y.1 = none) (Z.act (.settle b K) s)
/-- Cheaters that name zeros and answer nothing. -/
def mute (X : Firm p) : X.Cheats where
  σ := Unit
  start := ()
  act w s := pure (match w with
    | .name _ => ({}, 0) | .cover _ => 0 | .pool _ => 0 | .hear .. => () | .notice .. => () | .settle .. => none
    | .round .. => fun _ => none | .account .. => fun _ => none | .pair .. => (), s)
/-- **Cheaters that answer nothing are quiet.** -/
theorem mute_quiet (j : p.Party) : Quiet (mute X) j := ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩

namespace Silent
variable {j : p.Party} {ε : ℝ}
variable (j) in
/-- The party is late and not named, and an event has occurred. -/
def Late (B : Books p) : Prop := j ∈ B.late ∧ j ∉ B.named ∧ 1 ≤ B.events
/-- A late party is not active. -/
theorem Late.idle {B : Books p} (h : Late j B) : j ∉ B.active := fun m => (mem_sdiff.1 m).2 (mem_union_right _ h.1)
/-- An event that does not name the party leaves it late. -/
theorem Late.suffer {B : Books p} (h : Late j B) {e : Event p} (he : j ∉ e.named) : Late j (B.suffer e) :=
  have n : j ∉ B.named ∪ e.named := fun m => (mem_union.1 m).elim h.2.1 he
  ⟨mem_sdiff.2 ⟨mem_union_left _ h.1, n⟩, n, Nat.le_add_left ..⟩
/-- So does a list that does not name it. -/
theorem Late.afterList {B : Books p} (h : Late j B) (l) {r : Ending p} (hr : Unnamed j r) : Late j (B.afterList l r) := by
  cases r
  case event e _ => exact Late.suffer (B := { B with attempts := _, kits := _, coins := _, lists := _ }) h hr
  all_goals exact h

attribute [local irreducible] Holds in
/-- A late party stays late. -/
theorem session_late (hX : X.Ok ε) (k Q next) (n : ℕ) {B : Books p} (h : Late j B) : Holds (Mute X j) (Late j) (session k Q next n B) := by
  induction n generalizing B with
  | zero => exact Holds.pure h
  | succ n ih =>
    unfold session
    dsimp only
    split
    · next a =>
      split
      · next b size e =>
        rw [e] at a
        refine (Holds.map (P' := Late j) ((prepare_spare hX (fun m => h.idle (a.2.1 m)) _ _).holds.mono fun r hr => ?_)).bind fun _ => ih
        cases r; exacts [h.suffer (hr.2 _ rfl), h]
      · next l plan e =>
        rw [e] at a
        exact (Holds.map (P' := Late j) ((serve_spare _ _ (fun m => h.idle (a.1 m)) _).mono fun r hr => h.afterList l hr)).bind fun _ => ih
      · exact (Holds.pure h).bind fun _ => ih
    · exact (Holds.pure h).bind fun _ => ih

/-- The batch ends at the roots, with an event that names nobody. -/
theorem prepare_ends {b : Name} (h : j ∈ X.crew b) (A size) :
    Holds (Mute X j) (fun r => ∃ e, r = .error e ∧ j ∈ e.late ∧ e.named = ∅) (prepare A b size).run := by
  have first {α β : Type} {P : α → Prop} {T : Except (Event p) β → Prop} {x : X.Office α} {f : α → X.Work β} (hx : Holds (Mute X j) P x)
      (hf : ∀ a, P a → Holds (Mute X j) T (f a).run) : Holds (Mute X j) T (does x >>= f).run := Holds.bind (Holds.map (P' := fun r => ∃ a, r = .ok a ∧ P a)
    (hx.mono fun a ha => ⟨a, rfl, ha⟩)) (by rintro _ ⟨a, rfl, ha⟩; exact hf a ha)
  unfold prepare settle Firm.round
  refine first (Holds.any (P := all) _ fun _ => trivial) fun slot _ => ?_
  rw [bind_assoc]
  refine first (Holds.call (ok := Mute X j) (.inr (.settle b none))) fun r hr => ?_
  obtain rfl : r = none := hr
  rw [Option.elim, pure_bind, bind_assoc]
  refine first (Holds.call (ok := Mute X j) (.inr (.round _ (.lock b)))) fun a ha => ?_
  have m : j ∈ ({i ∈ X.crew b | a i = none} : Finset p.Party) := mem_filter.2 ⟨h, ha⟩
  rw [raise, if_pos ⟨j, mem_union_right _ m⟩]
  exact ⟨_, rfl, m, rfl⟩

attribute [local irreducible] Holds in
/-- The first batch makes the silent preparer late. -/
theorem session_first (hX : X.Ok ε) (k) {Q next n b size} (hn : 1 ≤ n) (e : next {} = .batch b size) (a : Books.Admits {} X Q (.batch b size))
    (h : j ∈ X.crew b) : Holds (Mute X j) (Late j) (session k Q next n {}) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  unfold session
  dsimp only
  rw [e, if_pos a]
  refine (Holds.map (P' := Late j) ((prepare_ends h _ _).mono ?_)).bind fun _ => session_late hX _ _ _ _
  rintro _ ⟨e, rfl, m, z⟩
  have n : j ∉ ∅ ∪ e.named := by simp [z]
  exact ⟨mem_sdiff.2 ⟨mem_union_right _ m, n⟩, n, le_rfl⟩

variable {C : Finset p.Party} {Z : X.Cheats}
/-- What the cheaters reply is what the network hears. -/
theorem tell_leaves {w : X.Word} {P : w.Reply → Prop} (h : ∀ s, Leaves (fun y => P y.1) (Z.act w s)) (N) : Holds free (fun y => P y.1) (tell Z w N) :=
  Holds.map (Holds.served (P := fun y : w.Reply × Z.σ => P y.1) _ (.of_leaves (h _)) _)
/-- The network passes the silence on. -/
theorem network_mute (hj : j ∈ C) (hZ : Quiet Z j) (x N) : Holds free (fun r => Mute X j x r.1) (network C Z x N) := by
  rcases x with x | x
  · exact Holds.any _ fun _ => trivial
  cases x
  case round S r =>
    exact Holds.seq _ fun h => (tell_leaves (w := .round S r h) (P := fun y => y j = none) (hZ.round S r h) N).bind fun y hy => (if_pos hj).trans hy
  case settle b K =>
    refine (tell_leaves (w := .settle b K) (P := fun y => y = none) (hZ.settle b K) N).bind fun y hy => ?_
    obtain ⟨_, N⟩ := y
    obtain rfl := hy
    dsimp only
    rw [if_neg (by simp)]; exact Holds.pure rfl
  all_goals exact Holds.any _ fun _ => trivial

/-- The first call shows a key that passes its test. -/
theorem key_shown (C' Q) {key : Key} (hk : KeyTest key.2) (named) :
    Holds free (fun r => r.1.1 = some key.pub) (Firm.move (X := X) C C' Q key (.late (.call .key named)) ({}, {}, {})) := by
  have via {A B α : Type} {U : A → Type} {V : B → Type} {P : α → Prop} {c : Prog A U α} (h : Holds free P c) : Holds free P (lift (V := V) c) := by
    induction c with
    | ret a => exact h
    | draw l k ih => exact fun b hb => ih b (h b hb)
    | ask x k ih => exact fun r _ => ih r (h r trivial)
  refine Holds.map (via ?_)
  rw [Firm.step, if_pos ⟨trivial, trivial⟩]
  refine Holds.bind (P := fun r => r.1.1 = some key.pub) (via ?_) fun ⟨⟨_, _⟩, _⟩ hr => Holds.pure hr
  rw [booked, Book.step, if_neg not_false, serve_map, vault, serve_call]
  refine Holds.map ((Holds.sample _).mono fun r hr => ?_)
  rw [(PMF.mem_support_pure_iff ..).1 hr]
  exact if_pos hk
end Silent
open Silent

/-- **A silent cheater becomes late.** Let the first step be a batch that the empty books admit, let `j` be a corrupt preparer of it that answers no round, and let
the cheaters end no batch. Under a key that passes its test, after one step or more, `j` is late and not named at each end, and an event has occurred. -/
theorem silent_late (X : Firm p) (C C' : Finset p.Party) (Z : X.Cheats) (Q : ℕ) (ε : ℝ) (H : Bytes → Out) (ν : Shares → PMF Pair) (key : Key)
    (next : Books p → Turn p) (n : ℕ) (b size : ℕ) (j : p.Party) (hX : X.Ok ε) (hk : KeyTest key.2) (hn : 1 ≤ n) (e : next {} = .batch b size)
    (a : Books.Admits {} X Q (.batch b size)) (hj : j ∈ X.crew b ∩ C) (hZ : Quiet Z j) :
    ∀ r ∈ (ends C Z C' Q H ν key next n).support, j ∈ r.1.1.late ∧ j ∉ r.1.1.named ∧ 1 ≤ r.1.1.events := by
  unfold ends closed
  refine Holds.fixed _ (Holds.aside _ (Holds.aside _ (Holds.aside _ (Holds.bind (P := fun r : (Books p × X.Net Z.σ) × X.State => Silent.Late j r.1.1) ?_
    fun ⟨_, _⟩ hr => Holds.seq _ fun _ => Holds.pure hr))))
  rw [played, together, coordinator, serve_seq, order, serve_call, network, aloud, signers, play, bind_assoc, bind_assoc, serve_seq, serve_call]
  refine (key_shown C' Q hk _).bind fun r hr => Holds.served (P := fun r : Books p × X.Net Z.σ => Silent.Late j r.1) _ ?_ _
  simp only [bind_assoc, pure_bind, hr]
  exact Holds.seq _ fun _ => Holds.seq _ fun _ =>
    Holds.serve (network_mute (mem_inter.1 hj).2 hZ) (session_first hX _ hn e a (mem_inter.1 hj).1) _

end RobustTables.Witness

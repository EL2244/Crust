import RobustTables.Witness.Run.Replies
import RobustTables.Proof.RunPasses

/-! # The run for `u`: served views are true, and their entries sum to zero -/
noncomputable section
namespace RobustTables.Witness.Run
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Course
open RobustTools (Wording Tallying Committing holding)
open RobustTools (word only entry)
open Passes (Doubles Lays)
variable {p : Profile} {X : Firm p} {Y : X.Course} [Fintype X.R.Slot] [Fintype X.R.R₁] {C C' : Finset p.Party} {U : Sets p.Party p.f} {G : Y.Ground} {b : Name}
  {u v : Y.Sight} {ε : ℝ} {w : (Y.words C).Table}

/-! ## What the steps read of a view -/
/-- Two views agree on all that terms and tested wires read. They may differ in digests and in the set `K`. -/
structure Same (v u : Y.Sight) : Prop where
  (length : v.said.length = u.said.length) (first : v.first.1 = u.first.1) (weight : v.weight = u.weight) (kept : v.kept = u.kept) (coin : v.coin = u.coin)
  opened : ∀ b, v.opened b = u.opened b
theorem Same.of_said (h : v.said = u.said) : Same v u := by
  obtain ⟨_, _, _⟩ := u; obtain ⟨_, _, _⟩ := v; cases h
  exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
namespace Same
variable (h : Same v u)
include h
theorem start (j) : v.start C' G b j = u.start C' G b j := by unfold Sight.start Sight.joined; rw [h.first, h.weight]
theorem folded (j l n) : v.folded C' G b j l n = u.folded C' G b j l n := by
  induction n with
  | zero => exact h.start j
  | succ n ih => simp only [Sight.folded, ih, h.kept, h.coin]
theorem frame : v.frame b = u.frame b := by unfold Sight.frame; rw [h.length]
theorem terms (j) : v.terms C' G b j = u.terms C' G b j := by unfold Sight.terms; simp only [h.length, h.folded]
theorem tested (j) : v.tested C' G b j = u.tested C' G b j := by unfold Sight.tested; simp only [h.folded, h.start, h.opened]
theorem message (e : v.last = u.last) : message C U G b w v = message C U G b w u := by
  funext j; simp only [Run.message, Sight.sending, Sight.label, h.length, e, h.frame, h.terms]
theorem entered (e : v.last = u.last) (e' : v.name = u.name) (t) : entered C U G b t v = entered C U G b t u := by
  funext j; unfold Run.entered Sight.entering; rw [e, e', h.tested]
theorem trueAt (y) : v.TrueAt C' G b y ↔ u.TrueAt C' G b y := by cases y <;> simp only [Sight.TrueAt, h.frame, h.terms]
end Same

/-! ## Words drop out of the replies -/
theorem message_first (h : u.said.length = 0) {g : Fin Y.most} (hg : g.val < Y.width b) (c) :
    ∃ r : Sets p.Party p.f → RobustTools.Coeffs p.Party X.R.R₁, ∀ j ∈ X.crew b,
    message C U G b w u j (.inl (g, c)) = u.terms U.1 G b j (.inl (g, c)) + word Y.slots₁ (X.crew b) (Y.zone b) r j := by
  refine ⟨only (holding p.f C)ᶜ (G.known.words u.label (.inl (g, c))) + only (holding p.f C) (w u.label (.inl (g, c))), fun j hj => ?_⟩
  rw [(RobustTools.Proof.wordForm _ _ _ _ _ _ _ _ _ _).1]
  simp only [message, Wording.real, Sight.sending, Sight.frame, h, hg, and_self, if_true, hj, Sum.elim_inl, one_mul, RobustTools.Shape.σ, id, Pi.add_apply, add_assoc]
theorem sum_message (x) (h : u.frame b (.inr x) = ⟨X.crew b, .inr default⟩) :
    ∑ j ∈ X.crew b, message C U G b w u j (.inr x) = ∑ j ∈ X.crew b, u.terms U.1 G b j (.inr x) := by
  have z (r : Sets p.Party p.f → RobustTools.Coeffs p.Party Y.Λ) :
      ∑ j ∈ X.crew b, Y.pts.weight (Y.slotsΛ.a default) (X.crew b) j * word Y.slotsΛ (X.crew b) {default} r j = 0 :=
    (RobustTools.Proof.wordForm _ _ _ _ Y.slotsΛ _ _ {default} r r).2.1.1 default (mem_singleton_self _)
  rw [← add_zero (∑ j ∈ X.crew b, u.terms U.1 G b j (.inr x)), ← z (only (holding p.f C)ᶜ (G.known.words u.label (.inr x))),
    ← add_zero (_ + _), ← z (only (holding p.f C) (w u.label (.inr x))), ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  simp only [message, Wording.real, Sight.sending, h, hj, if_true, Sum.elim_inr, RobustTools.Shape.σ]
/-- **The coordinator decodes the true `e_u`** from the messages of round 1. -/
theorem decodes_first (hR : X.R.Ok ε) (tw : Doubles Y) (lay : Lays Y b) (h : u.said.length = 0) (j₀ : p.Party) {a} (ha : a ∈ X.attempts b) (c) :
    X.R.pr₁ (Y.slots₁.decode (X.crew b) (fun j => message C U G b w u j (.inl (Y.group a, c))) (Y.slotOf a)) = trueReply G.under a c := by
  obtain ⟨r, e⟩ := message_first (C := C) (U := U) (G := G) (w := w) h (lay.2 a ha).2.1 c
  have := Passes.decode_first (u := u) (G := G) hR tw lay U.2 j₀ ha c r
  rw [Slots.decode, ← sum_congr rfl fun j hj => by rw [← e j hj]] at this
  rw [Slots.decode, this, ← mul_one (X.R.up₁ _), hR.linear.1, hR.linear.2.1, mul_one]; rfl
theorem last_round {n} (more : n < Sight.rounds Y b) (h₁ : n ≠ 0) (h₂ : ¬ n ≤ ((Y.blocks b).getD []).length) : n = ((Y.blocks b).getD []).length + 1 := by
  unfold Sight.rounds at more
  cases e : Y.blocks b <;> simp only [e, Option.elim, Option.getD, List.length_nil] at more h₂ ⊢ <;> omega
theorem takes_collect {K} (more : u.said.length < Sight.rounds Y b) (hK : K ⊆ (X.attempts b).toFinset) (m) : u.Takes b (collect Y b u.said.length K m) := by
  unfold collect
  split_ifs with h₁ h₂
  exacts [⟨h₁, hK⟩, ⟨by omega, h₂⟩, ⟨last_round more h₁ h₂, more⟩]
theorem trueAt_collect (hX : X.Ok ε) (ok : Y.Ok) {K} (more : u.said.length < Sight.rounds Y b) :
    u.TrueAt U.1 G b (collect Y b u.said.length K (message C U G b w u)) := by
  obtain ⟨j₀, -⟩ := card_pos.1 (show 0 < #(X.crew b) by have := Passes.wide hX U.2 (b := b); omega)
  unfold collect
  split_ifs with h₁ h₂
  · exact fun a ha c => by
      beta_reduce; rw [decodes_first hX.rings ok.twice (ok.layout b) h₁ j₀ ha, Passes.true_first hX.rings ok.twice (ok.layout b) U.2 j₀ ha]; rfl
  · refine fun m hm => sum_message _ ?_
    simp only [Sight.frame, ne_eq, ite_eq_right_iff, not_forall] at hm ⊢
    rw [if_pos hm.1]
  · refine fun s hs => sum_message _ ?_
    simp only [Sight.frame, last_round more h₁ h₂, hs, and_self, if_true]
/-- Each reply of a served view has the form that is due, and is true. -/
theorem Served.allTrue (hX : X.Ok ε) (ok : Y.Ok) (h : Served C U G b w u) : u.AllTrue U.1 G b := by
  induction h with
  | start g g' => exact fun n hn => absurd hn (Nat.not_lt_zero n)
  | @reply u K g z _ more hK ih =>
    intro n hn
    by_cases e : n < u.said.length
    · simp only [List.take_append_of_le_length e.le, List.getElem_append_left e]
      exact ⟨(ih n e).1, ((Same.of_said (u := ⟨u.name, u.last, _⟩) (v := ⟨u.name, g, _⟩) rfl).trueAt _).2 (ih n e).2⟩
    · obtain rfl : n = u.said.length := by simp at hn; omega
      simp only [List.take_left', List.getElem_concat_length]
      exact ⟨takes_collect more hK _, ((Same.of_said (u := u) (v := ⟨u.name, g, u.said⟩) rfl).trueAt _).2 (trueAt_collect hX ok more)⟩
/-- A true entry is an entry on some pieces of blinds and some streams, the same for all holders. -/
theorem entered_eq (t : (Y.tallying C).Table) (u : Y.Sight) : ∃ (β : Option X.R.Slot → Sets p.Party p.f → Y.Λ) (r : Sets p.Party p.f → RobustTools.Coeffs p.Party Y.Λ),
    ∀ j, entered C U G b t u j () = entry Y.slotsΛ default (X.crew b) β (u.tested U.1 G b j) r j := by
  refine ⟨fun i => update (G.offer.blinds i) U (t.2 u.name () i), fun V => if V ∈ holding p.f C then t.1 u.last () V else G.known.tally u.last V, fun j => ?_⟩
  rw [(RobustTools.Proof.entryForm_of RobustTools.Proof.wordForm _ _ _ _ _ Y.slotsΛ p.f 0 default C (X.crew b) U (holding p.f C) _ (u.tested U.1 G b) 0 _).1]
  have e₂ : only (holding p.f C) (fun V => if V ∈ holding p.f C then t.1 u.last () V else G.known.tally u.last V) = only (holding p.f C) (t.1 u.last ()) :=
    funext fun V => by by_cases h : V ∈ holding p.f C <;> simp [only, h]
  simp only [entered, Tallying.real, Sight.entering, mem_univ, if_true, update_self, e₂]
  congr 3
  · funext i V; by_cases h : V = U <;> simp [h]
  · funext V; by_cases h : V ∈ holding p.f C <;> simp [only, h]
theorem Served.first (hX : X.Ok ε) (ok : Y.Ok) (h : Served C U G b w u) (pos : 0 < u.said.length) : ∀ a ∈ X.attempts b, u.first.1 a = trueReply G.under a := by
  induction h with
  | start g g' => exact absurd pos (Nat.lt_irrefl 0)
  | @reply u K g z _ more hK ih =>
    obtain ⟨j₀, -⟩ := card_pos.1 (show 0 < #(X.crew b) by have := Passes.wide hX U.2 (b := b); omega)
    obtain ⟨n, l, _ | ⟨y, said⟩⟩ := u
    · exact fun a ha => funext fun c => decodes_first hX.rings ok.twice (ok.layout b) rfl j₀ ha c
    · exact ih (Nat.succ_pos _)
end RobustTables.Witness.Run

namespace RobustTables.Witness
open Run SeedEngine MoulinTables Finset Firm Firm.Course
/-- **The replies that a coordinator forms from the true messages pass.** Take a view with all its replies, each formed from the messages of all preparers under any words. For
all digests and coins, with folds and with none, it holds the true `e_u` of each attempt, all tested values are zero, and the entries that the code of the preparers gives
sum to zero. The values are what this code computes when no holder is named. -/
theorem served_passes {p : Profile} {X : Firm p} {Y : X.Course} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party} {U : Sets p.Party p.f} {ε : ℝ}
    (fine : X.Fine C U.1 ε) (ok : Y.Ok) {G : Y.Ground} {b : Name} {w : (Y.words C).Table} {u : Y.Sight} (h : Served C U G b w u)
    (len : u.said.length = Sight.rounds Y b) : (∀ a ∈ X.attempts b, u.first.1 a = trueReply G.under a) ∧ (∀ j i, ∑ s, u.tested ∅ G b j i s = 0) ∧
      ∀ t : (Y.tallying C).Table, ∑ j ∈ X.crew b, entered C U G b t u j () = 0 := by
  refine ⟨h.first fine.ok ok (by rw [len, Sight.rounds]; cases Y.blocks b <;> simp),
    fun j => Passes.tested_zero j fine.ok fine.card ok len (h.allTrue fine.ok ok), fun t => ?_⟩
  obtain ⟨β, r, e⟩ := entered_eq (U := U) (G := G) (b := b) t u
  simp only [e]
  exact (runPasses p X Y C U ε G b u fine ok).2 len (h.allTrue fine.ok ok) β r
end RobustTables.Witness

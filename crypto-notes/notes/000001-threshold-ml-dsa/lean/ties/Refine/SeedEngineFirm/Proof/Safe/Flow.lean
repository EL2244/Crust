import Refine.SeedEngineFirm.Statement.Safe
import Refine.SeedEngine.Proof.Run.SafeReply
/-! # Firm plans: the order of wires and places, in batches and in runs -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Safe
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngine.Batch.Proof.Safe
open seed_engine.program hiding Ring Unit
open Common (Bytes)
variable {P : Plan} {p w : ℕ}

theorem online_of (h : FirmOk P) (r : P.run = true) : OnlineOk P := by simpa [r] using h.mode
theorem batch_of (h : FirmOk P) (r : P.run = false) : BatchOk P := by simpa [r] using h.mode
theorem in_batch (h : FirmOk P) {l : Link} (hl : l ∈ P.link) : P.run = false := by
  cases r : P.run
  · rfl
  · rw [(online_of h r).unlinked.1] at hl; cases hl
theorem link_ok (h : FirmOk P) {l : Link} (hl : l ∈ P.link) : LinkOk P := by
  have := (batch_of h (in_batch h hl)).link
  rw [if_pos (by rw [show P.link = some l from hl]; rfl)] at this; exact this.1

/-! ## Places -/
theorem round_in (h : StepOk P p) : 1 ≤ (step P p).round.val ∧ (step P p).round.val ≤ rounds P := ⟨h.2.2.2.1, h.2.2.2.2.1⟩
theorem public_in (h : StepOk P p) : ∀ u ∈ (step P p).public,
    IsShown P u.val (step P p).ring (step P p).count.val ∧ (shown P u.val).ready = (step P p).round :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
/-- Each place of a firm plan has a public reply. -/
theorem has_public (h : FirmOk P) (hp : p < P.steps.val.length) : (step P p).public.isSome := by
  have n := (h.places _ (step_mem hp)).2.2.1
  have S := (h.steps p hp).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  revert S n
  cases (step P p).kind <;> intro n S
  · obtain ⟨-, -, -, a, o, u, -, -, h, -⟩ := S; simp [h]
  · exact S.2.2.2.2.2.2
  · obtain ⟨⟨a, o, u, -, -, h, -⟩, -⟩ := S; simp [h]
  · exact S.1.2.2
  · exact absurd rfl (n _)
  · exact S.2.2.2.2
  · exact S.2.2.1.2.2
theorem masked_of (h : StepOk P p) (k : (step P p).kind = .Kept ∨ ∃ j, (step P p).kind = .Input j) :
    ∃ a o, (step P p).mask = some a ∧ (step P p).out = some o := by
  have S := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  rcases k with k | ⟨j, k⟩ <;> rw [k] at S
  · obtain ⟨⟨a, o, u, h1, h2, -⟩, -⟩ := S; exact ⟨a, o, h1, h2⟩
  · obtain ⟨-, -, -, a, o, u, h1, h2, -⟩ := S; exact ⟨a, o, h1, h2⟩

/-- The masks that the reply to a place moves, each with the wire that it gives. -/
def moves (s : Step) : List (Wire × Wire) := (s.mask.bind fun a => s.out.map fun o => (a, o) :: s.also.val).getD []
theorem mem_moves {s : Step} {a : Wire × Wire} :
    a ∈ moves s ↔ s.mask = some a.1 ∧ s.out = some a.2 ∨ s.mask.isSome ∧ s.out.isSome ∧ a ∈ s.also.val := by
  obtain ⟨x, y⟩ := a
  unfold moves
  cases s.mask <;> cases s.out <;> simp [eq_comm]
theorem moves_spent {s : Step} {a : Wire × Wire} (h : a ∈ moves s) : a.1 ∈ spent s :=
  (mem_moves.1 h).elim (fun t => mask_spent t.1) fun t => also_spent t.2.2
/-- No reply up to round d moves wire w. -/
def Left (P : Plan) (d w : ℕ) : Prop := ∀ p < P.steps.val.length, ∀ a ∈ moves (step P p), a.1.val = w → d < (step P p).round.val
theorem Left.mono {d d' : ℕ} (h : Left P d w) (le : d' ≤ d) : Left P d' w := fun p hp a ha e => le.trans_lt (h p hp a ha e)
/-- The wire is drawn when the party starts or takes the plan. -/
def Early (P : Plan) (w : ℕ) : Prop := if P.run then DrawnFrom P w .RunMask else DrawnFrom P w .Source ∨ DrawnFrom P w .Mask
theorem drawn_of {u} (h : DrawnFrom P w u) : IsDrawn P w := let ⟨G, a, e, _⟩ := h; ⟨G, a, e⟩
theorem Early.drawn (h : Early P w) : IsDrawn P w := by
  unfold Early at h
  split at h
  exacts [drawn_of h, h.elim drawn_of drawn_of]
theorem early_mask (h : DrawnFrom P w (if P.run then .RunMask else .Mask)) : Early P w := by
  unfold Early
  split <;> rename_i r <;> simp only [r, if_true] at h
  exacts [h, .inr h]
theorem early_batch (r : P.run = false) (h : DrawnFrom P w .Source ∨ DrawnFrom P w .Mask) : Early P w := by simpa [Early, r] using h
/-- A wire that stays: no blind, and no mask that a reply moves. -/
def Free (P : Plan) (w : ℕ) : Prop := w < P.nodes.val.length ∧ (∀ d, Left P d w) ∧ (IsDrawn P w → Early P w)

/-- The rules on masks and shown wires that batches and runs share. -/
structure Flows (P : Plan) : Prop where
  wires : ∀ p < P.steps.val.length, ∀ a ∈ moves (step P p), IsWire P a.1.val (step P p).ring (step P p).count.val ∧
    IsWire P a.2.val (step P p).ring (step P p).count.val ∧ (node P a.2.val).op = .Shown ∧ (node P a.2.val).ready = (step P p).round ∧
    (Early P a.1.val ∨ Local (node P a.1.val).op ∧ (node P a.1.val).ready.val < (step P p).round.val)
  nodup : ∀ p < P.steps.val.length, ((moves (step P p)).map (·.1)).Nodup
  once : ∀ p < P.steps.val.length, ∀ q < P.steps.val.length, ∀ a ∈ moves (step P p), ∀ b ∈ moves (step P q), a.1.val = b.1.val → p = q
  shown : ∀ w < P.nodes.val.length, (node P w).op = .Shown → ∃ p < P.steps.val.length, ∃ a ∈ moves (step P p), a.2.val = w ∧
    (P.run = false → ∀ j < P.terms.n.val, Knows P w j → ∃ i, (step P p).kind = .Input i ∧ i.val = j)
theorem out_moves (h : StepOk P p) {o : Wire} (ho : (step P p).out = some o) : ∃ a ∈ moves (step P p), a.2 = o := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (out_facts h ho).1
  exact ⟨(a, o), mem_moves.2 (.inl ⟨ha, ho⟩), rfl⟩
theorem flows (h : FirmOk P) : Flows P := by
  have wires (p) (hp : p < P.steps.val.length) (a) (ha : a ∈ moves (step P p)) : IsWire P a.1.val (step P p).ring (step P p).count.val ∧
      IsWire P a.2.val (step P p).ring (step P p).count.val ∧ (node P a.2.val).op = .Shown ∧ (node P a.2.val).ready = (step P p).round := by
    have S := h.steps p hp
    have ⟨_, _, _, _, _, _, _, _, _, _, _, al, ma, ou, _⟩ := S
    rcases mem_moves.1 ha with t | t
    · exact ⟨(ma _ t.1).1, ou _ t.2, (out_facts S t.2).2.2⟩
    · obtain ⟨-, -, a1, a2, -, a3⟩ := al.2 a t.2.2; exact ⟨a1, a2, a3⟩
  cases r : P.run
  · have F := (batch_of h r).flow
    refine ⟨fun p hp a ha => let ⟨a1, a2, a3, a4⟩ := wires p hp a ha; ⟨a1, a2, a3, a4, ?_⟩, fun p hp => ?_, fun p hp q hq a ha b hb e => ?_,
      fun w hw o => ?_⟩
    · rcases mem_moves.1 ha with t | t
      · exact (F.masks p hp _ t.1).1.imp (fun d => early_batch r (.inr d)) fun ⟨⟨b, e⟩, l⟩ => ⟨by rw [e]; trivial, l⟩
      · exact .inl (early_batch r (.inr (F.also.2 _ (step_mem hp) a t.2.2)))
    · have := spent_nodup F hp
      revert this
      unfold moves spent
      cases (step P p).mask <;> cases (step P p).out <;> simp
    · by_contra ne
      exact spent_apart F hp hq ne (moves_spent ha) (moves_spent hb) e
    · obtain ⟨s, hs, ho, kn⟩ := F.shown w hw o
      obtain ⟨p, hp, rfl⟩ := exists_step hs
      rcases ho with ho | ⟨a, ha, e⟩
      · obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 ho
        obtain ⟨a, ha, rfl⟩ := out_moves (h.steps p hp) hu
        exact ⟨p, hp, a, ha, rfl, fun _ => kn⟩
      · obtain ⟨x, y, e1, e2⟩ := masked_of (h.steps p hp) (.inl ((h.steps p hp).2.2.2.2.2.2.2.2.2.2.2.1.2 a ha).1)
        exact ⟨p, hp, a, mem_moves.2 (.inr ⟨by simp [e1], by simp [e2], ha⟩), e, fun _ => kn⟩
  · have O := online_of h r
    have one {p} (hp : p < P.steps.val.length) {a} (ha : a ∈ moves (step P p)) : (step P p).mask = some a.1 :=
      ((mem_moves.1 ha).resolve_right fun t => by simpa [(O.places p hp).1.2.1] using t.2.2).1
    refine ⟨fun p hp a ha => let ⟨a1, a2, a3, a4⟩ := wires p hp a ha; ⟨a1, a2, a3, a4, .inl ?_⟩, fun p hp => ?_, fun p hp q hq a ha b hb e => ?_,
      fun w hw o => ?_⟩
    · obtain ⟨-, G, i, e, t⟩ := (O.masks p hp _ (one hp ha)).1
      exact early_mask (by rw [r]; exact ⟨G, i, .inl e, t⟩)
    · unfold moves
      rw [(O.places p hp).1.2.1]
      cases (step P p).mask <;> cases (step P p).out <;> simp
    · exact ((O.masks p hp _ (one hp ha)).2 q hq (UScalar.eq_of_val_eq e ▸ one hq hb)).symm
    · obtain ⟨s, hs, ho⟩ := O.shown w hw o
      obtain ⟨p, hp, rfl⟩ := exists_step hs
      obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 ho
      obtain ⟨a, ha, rfl⟩ := out_moves (h.steps p hp) hu
      exact ⟨p, hp, a, ha, rfl, fun t => by rw [r] at t; cases t⟩
theorem Flows.mask_op (F : Flows P) (hp : p < P.steps.val.length) {a} (ha : a ∈ moves (step P p)) :
    (node P a.1.val).op ≠ .Shown ∧ (node P a.1.val).op ≠ .Given := by
  rcases (F.wires p hp a ha).2.2.2.2 with e | e
  · obtain ⟨G, i, e | e⟩ := e.drawn <;> simp [e]
  · constructor <;> intro t <;> rw [t] at e <;> exact e.1
theorem Flows.left_shown (F : Flows P) (h : (node P w).op = .Shown) (d : ℕ) : Left P d w :=
  fun _ hp _ ha e => absurd (e ▸ h) (F.mask_op hp ha).1
/-- A mask waits for the reply to its place. -/
theorem Flows.left_mask (F : Flows P) (hp : p < P.steps.val.length) {a} (ha : a ∈ moves (step P p)) {d : ℕ}
    (hd : d < (step P p).round.val) : Left P d a.1.val := fun q hq b hb e => F.once q hq p hp b hb a ha e ▸ hd
theorem free_stands (r : P.run = false) {c} (h : StandsBy P w c) : Free P w :=
  ⟨h.1, fun _ _ hp a ha e => ((mem_moves.1 ha).elim (fun t => (h.2.2.1 _ (step_mem hp)).1 (by simp [t.2]) (by simp [t.1, e]))
    fun t => (h.2.2.1 _ (step_mem hp)).2 a t.2.2 e).elim, fun ⟨G, a, e⟩ => early_batch r (h.2.2.2 G a e)⟩
theorem stays_not_drawn (h : Stays P w) : ¬ IsDrawn P w := by
  rintro ⟨G, a, e | e⟩ <;> have := h.2.1 <;> simp [e, Local] at this
theorem free_stays (h : FirmOk P) (r : P.run = true) (s : Stays P w) : Free P w :=
  ⟨s.1, fun _ p hp a ha e => by
    have O := online_of h r
    have := ((mem_moves.1 ha).resolve_right fun t => by simpa [(O.places p hp).1.2.1] using t.2.2).1
    obtain ⟨-, G, i, t, -⟩ := (O.masks p hp _ this).1
    exact absurd ⟨G, i, .inl (e ▸ t)⟩ (stays_not_drawn s), fun d => absurd d (stays_not_drawn s)⟩
/-- The wires of a line stay. -/
theorem free_line (h : FirmOk P) {L : Line} (hL : L ∈ P.lines.val) (hw : w ∈ rowWires L) : Free P w := by
  cases r : P.run
  · exact free_stands r (((batch_of h r).flow.lines L hL).1 w hw)
  · exact free_stays h r (((online_of h r).lines L hL).2.2 w hw)
/-- The wires that a place reads stay and stand before its round. A star reads no drawn wire. -/
theorem free_form (h : FirmOk P) (hp : p < P.steps.val.length) {f} (hf : f ∈ (step P p).form)
    (hw : w ∈ reads f ++ dotWires (step P p) ++ nats (step P p).parts.val) :
    Free P w ∧ (node P w).ready.val < (step P p).round.val ∧ (f.star.isSome → ¬ IsDrawn P w) := by
  have ⟨_, _, _, _, _, _, _, _, _, _, ⟨_, pa⟩, _, _, _, _, S, _⟩ := h.steps p hp
  have ro : (node P w).ready.val < (step P p).round.val := (List.mem_append.1 hw).elim ((S _ hf).2.2 w) fun t => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 t
    exact (pa a ha).2.2.2.2.2
  cases r : P.run
  · have B := batch_of h r
    obtain ⟨-, L, hL, rfl, e1, e2, e3⟩ := B.flow.forms _ (step_mem hp) f hf
    refine ⟨free_line h hL ?_, ro, fun t => by simp [B.search.plain.2.1 L hL] at t⟩
    simp only [rowWires, dotWires, e3, ← e1, ← e2, nats, List.mem_append, List.mem_flatMap, List.mem_map, Option.elim] at hw ⊢
    rcases hw with (hw | ⟨d, hd, hw⟩) | ⟨a, ha, rfl⟩
    · exact .inl hw
    · rcases List.mem_cons.1 hw with rfl | hw
      · exact .inr ⟨_, .inr ⟨d, hd, by simp⟩, rfl⟩
      · exact .inr ⟨d.right.wire, .inr ⟨d, hd, by simp⟩, (List.mem_singleton.1 hw).symm⟩
    · exact .inr ⟨a, .inl (.inr ha), rfl⟩
  · have s := (online_of h r).forms _ (step_mem hp) f hf w hw
    exact ⟨free_stays h r s, ro, fun _ => stays_not_drawn s⟩
/-- No wire takes second forms. -/
theorem no_second (h : FirmOk P) (hw : w < P.nodes.val.length) (G a) : (node P w).op ≠ .Second G a := fun e => by
  have N := (h.nodes w hw).2.2.2.2
  rw [e] at N
  have := h.draw.2 _ (region_eq N.1 ▸ List.getElem_mem N.1)
  have := N.2.2.2.2.2
  unfold SecondUnit at this
  aesop

end Refine.SeedEngineFirm.Proof.Safe

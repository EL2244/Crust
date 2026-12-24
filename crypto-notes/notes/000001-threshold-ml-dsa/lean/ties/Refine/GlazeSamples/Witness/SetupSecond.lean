import Refine.GlazeSamples.Statement.SetupHeld
import Refine.MoulinUnaided.Proof.Honest
/-! # A set-up reaches round 1 -/
noncomputable section
namespace Refine.GlazeSamples.Setup.Again
open Rust Classical
open GlazeLasting (Member ZQ need)
open GlazeLasting.Setup (Ask Ask.indices Ask.fields Ask.summed partner proves)
open Refine.MoulinUnaided.Wire
theorem heard O (ch : Chan) (N : ℕ) (h : ch.parties = ⟨false, List.range' 1 N, 0⟩) (p : ch.place < N) (n : Common.Bytes) (ln : n.length = 64) :
    ∃ l, ch.receive O ⟨nonces .signers, [n]⟩ ((List.range N).flatMap fun _ => n) = .ok (l, ch.absorb O l) := by
  have old (j) (hj : j < N) : ¬ Parties.IsNew ⟨false, List.range' 1 N, 0⟩ j := by simp [Parties.IsNew, hj]
  have ent (j) : (plain .listed [.bytes 64] .signers .all).entryOf ⟨false, List.range' 1 N, 0⟩ j = [.bytes 64] := by simp [Field.entryOf, plain]
  have com : (plain .listed [.bytes 64] .signers .all).common ⟨false, List.range' 1 N, 0⟩ = (List.range N).flatMap fun _ => [.bytes 64] := by
    simp only [Field.common, plain, Parties.places, List.length_range']; exact List.flatMap_congr fun j _ => ent j
  have own : (plain .listed [.bytes 64] .signers .all).own ⟨false, List.range' 1 N, 0⟩ ch.place = [] := by simp only [Field.own, plain]; exact ite_self _
  have f : Fits ((List.range N).flatMap fun _ => [.bytes 64]) ((List.range N).flatMap fun _ => n) := fits_flatMap fun _ _ => fits_bytes ln
  have f0 : Fits [] [] := ⟨rfl, .nil⟩
  have e : land (nonces .signers) ⟨false, List.range' 1 N, 0⟩ ch.place ((List.range N).flatMap fun _ => n) =
      some ⟨nonces .signers, ⟨false, List.range' 1 N, 0⟩, [(List.range N).flatMap fun _ => n], [[]], none⟩ := by
    simp only [land, nonces, Field.ReadBy, old _ p, not_false_eq_true, true_or, if_true, if_false, List.flatMap_cons, List.flatMap_nil, List.append_nil, com, own, ← f.1,
      List.take_length, List.drop_length, le_refl, f, f0, and_self, List.map_cons, List.map_nil, cut]
    simp
  refine ⟨⟨nonces .signers, ⟨false, List.range' 1 N, 0⟩, [(List.range N).flatMap fun _ => n], [[]], none⟩, ?_⟩
  simp only [Chan.receive, h, e, check]
  rw [if_pos, if_pos]
  · rfl
  · intro i f title hf e; rcases i with _ | i <;> simp [nonces] at hf; subst hf; cases e
  · intro i f hf _ _ _; rcases i with _ | i <;> simp [nonces] at hf
    simp only [Landed.entry, nonces, List.getElem?_cons_zero, ent, List.getD_cons_zero]
    have : (plain .listed [.bytes 64] .signers .all).src = .signers := rfl
    simp only [this, Parties.places, List.length_range']
    rw [cut_map' _ _ _ fun _ _ => by simp [ln, len, Form.len, Form.bytes]]
    have lt := List.idxOf_lt_length_of_mem (List.mem_range.2 p)
    rw [List.getD_eq_getElem _ _ (by simpa using lt), List.getElem_map]
theorem no_spans (a : Ask) (round own : ℕ) (y : Common.Bytes) (c : ℕ) (hc : c ≤ y.length) (h : round = 0 ∨ round = 23) :
    spans a round own y c = some (.replicate (a.N - 1) (c, c), c) := by
  have p (g : Prop) : ¬ round = proves g := by unfold proves; split <;> omega
  have t (g : Prop) : Shape.turn round g = 0 := by unfold Shape.turn; rw [if_neg (by omega)]
  unfold spans
  induction a.N - 1 with
  | zero => rfl
  | succ k ih => rw [List.range_succ, List.foldlM_append, ih]; simp [Shape.span, Shape.linked, p, t, hc, List.replicate_succ']
/-- After a start, the reply that lists the own nonce at all places passes, and the text sends the message of round 1. -/
theorem passes [moulin_core.Ext] {ε ω : Type} O (E : Engine ε ω) plan G X (ready : Prop) (r : Run ε ω) n st (h0 : r.round = 0) (h1 : r.ch.parties = ⟨false, List.range' 1 r.ask.N, 0⟩)
    (h2 : r.ch.place < r.ask.N) (h3 : r.waiting = ⟨nonces .signers, [n]⟩) (ln : n.length = 64) (h4 : r.coins.st = some st) (h5 : ready) :
    ∃ y m' s, (r.take O E plan G X ready y).run = some (.ok (.send m', some s)) ∧ s.round = 1 := by
  obtain ⟨l, e⟩ := heard O r.ch r.ask.N h1 h2 n ln
  have c : len ((Shape.fields r.ask E 0).flatMap (·.common r.ch.parties)) + len ((Shape.fields r.ask E 0).flatMap (·.own r.ch.parties r.π.place)) = ((List.range r.ask.N).flatMap fun _ => n).length := by
    simp [h1, Shape.fields, Ask.fields, nonces, plain, Field.common, Field.own, Field.entryOf, Parties.places, len, Form.len, Form.bytes, List.length_flatMap, ln, List.map_flatMap, List.flatMap_def]
    rw [List.map_congr_left (g := fun _ => 64) fun j _ => by simp [Field.entryOf, Form.len]]
    simp
  refine ⟨(List.range r.ask.N).flatMap fun _ => n, ?_⟩
  unfold Run.take
  have s0 : r.ask.summed 0 r.π.place = 0 := by simp [Ask.summed]
  simp only [h0, c, s0, Nat.add_zero, no_spans _ 0 _ _ _ le_rfl (.inl rfl), List.take_length, h3, e]
  rw [need, if_pos trivial]
  unfold Run.engine
  simp only [need, if_pos h5, Coins.derive, h4, h0]
  exact ⟨_, _, rfl, rfl⟩
theorem reached [moulin_core.Ext] {ε ω : Type} O (E : Engine ε ω) plan G X (ready : Prop) (μ : Member) a task count fresh m r (hp : μ.party < a.N)
    (h : Run.start O E ready μ a task count fresh = .ok (m, r)) :
    ∃ y m' s, (r.take O E plan G X ready y).run = some (.ok (.send m', some s)) ∧ s.round = 1 := by
  unfold Run.start at h
  simp only [need] at h
  split_ifs at h with c1 c2 c3 c4 <;> try cases h
  exact passes O E plan G X ready _ _ _ rfl rfl hp rfl (by simp [Stream.first]) rfl c3
theorem second : Second := fun _ _ O E plan G K ready μ a task count fresh m r => reached O E plan G K ready μ a task count fresh m r
end Refine.GlazeSamples.Setup.Again

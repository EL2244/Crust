import Refine.GyreHelpedBatch.Proof.Circuit.Defs
import GyreHelped.Engine.Proof.Circuit.Basic
/-! # Circuits, masks and answers side by side -/
noncomputable section
namespace Refine.GyreHelpedBatch.Attempt
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open _root_.GyreHelped.Engine.Circuit hiding Natural Tables Prepares Counts Reads Degrees Live Draws
open _root_.GyreHelped.Ahead (BitPlace TritPlace)
open List (ofFn)

variable {κ : ℕ} {α : Type} {τ τ' : ℕ → Fq}
theorem pair_ret {β : Type} (c : Circ κ Fq α) (b : β) : c.pair (.ret b) = c.map id fun a => (a, b) := by cases c <;> rfl
theorem shows_id (v : List (Show Fq)) : v.map (Show.map id) = v := by
  rw [show Show.map (id : Fq → Fq) = id from funext Show.map_id, List.map_id]
theorem all_ret : ∀ (B : ℕ) (a : Fin B → α), Circ.all B (fun b => (.ret (a b) : Circ κ Fq α)) = .ret a
  | 0, a => congrArg Circ.ret (funext fun b => b.elim0)
  | B + 1, a => by
    rw [Circ.all, all_ret B fun b => a b.succ]
    exact congrArg Circ.ret (Fin.cons_self_tail a)
theorem all_ask {m : ℕ} : ∀ (B : ℕ) (w : Fin (B + 1) → List (Show Fq)) (k : Fin (B + 1) → List (Fin κ → Fq) → Circ κ Fq α),
    (∀ b, (w b).length = m) → ∃ K, Circ.all (B + 1) (fun b => .ask (w b) (k b)) = .ask (ofFn w).flatten K ∧
      ∀ o, o.length = (B + 1) * m → K o = Circ.all (B + 1) fun b => k b ((o.drop (b * m)).take m)
  | 0, w, k, _ => by
    refine ⟨_, by rw [Circ.all, Circ.all, pair_ret, Circ.map, Circ.map, shows_id, shows_id]; simp; rfl, fun o ho => ?_⟩
    rw [Circ.all, Circ.all, pair_ret]
    simp only [Fin.val_zero, Nat.zero_mul, List.drop_zero]
    rw [List.take_of_length_le (by omega)]
  | B + 1, w, k, hw => by
    obtain ⟨K, e, hK⟩ := all_ask B (fun b => w b.succ) (fun b => k b.succ) fun b => hw _
    refine ⟨_, by rw [Circ.all, e, Circ.pair, Circ.map, shows_id, List.ofFn_succ (f := w), List.flatten_cons], fun o ho => ?_⟩
    rw [hw, hK _ (by rw [List.length_drop, ho, Nat.succ_mul (B + 1)]; omega)]
    conv_rhs => rw [Circ.all]
    simp only [Fin.val_zero, Nat.zero_mul, List.drop_zero, Fin.val_succ, List.drop_drop, Nat.succ_mul, Nat.add_comm m]

theorem masks_length : ∀ (v : List shows.Show) (i : ℕ), (masks τ i v).length = v.length
  | [], _ => rfl
  | s :: v, i => by rw [masks]; split_ifs <;> simp [masks_length v]
theorem keptIn_cons (s : shows.Show) (v) : keptIn (s :: v) = keptIn v + if s.kind = .Keep then 1 else 0 := by
  simp [keptIn, List.countP_cons]
theorem masks_append (b : List shows.Show) : ∀ (a : List shows.Show) (i : ℕ),
    masks τ i (a ++ b) = masks τ i a ++ masks τ (i + keptIn a) b
  | [], _ => rfl
  | s :: a, i => by
    rw [List.cons_append, masks, masks, keptIn_cons]
    split_ifs
    · rw [masks_append b a, List.cons_append, Nat.add_assoc, Nat.add_comm 1]
    · rw [masks_append b a, List.cons_append, Nat.add_zero]
theorem masks_congr : ∀ (v : List shows.Show) (i i' : ℕ), (∀ u < keptIn v, τ (i + u) = τ' (i' + u)) → masks τ i v = masks τ' i' v
  | [], _, _, _ => rfl
  | s :: v, i, i', h => by
    rw [keptIn_cons] at h
    rw [masks, masks]
    split_ifs at h ⊢
    · rw [masks_congr v (i + 1) (i' + 1) fun u hu => by
        rw [Nat.add_assoc, Nat.add_assoc]; exact h _ (by omega), show τ i = τ' i' from h 0 (by omega)]
    · rw [masks_congr v i i' h]
theorem asks_flat {n : ℕ} : ∀ (vs : List (List shows.Show)) (ws : List (List (Show Fq))) (a : ℕ), vs.length = ws.length →
    (∀ b < vs.length, keptIn vs[b]! = n ∧ Asks τ (a + b * n) vs[b]! ws[b]!) →
    keptIn vs.flatten = vs.length * n ∧ Asks τ a vs.flatten ws.flatten
  | [], [], _, _, _ => ⟨by simp [keptIn], .nil⟩
  | v :: vs, w :: ws, a, hl, h => by
    obtain ⟨k0, a0⟩ := h 0 (by simp)
    simp only [List.getElem!_cons_zero, Nat.zero_mul, Nat.add_zero] at k0 a0
    obtain ⟨k1, a1⟩ := asks_flat vs ws (a + n) (by simpa using hl) fun b hb => by
      have := h (b + 1) (by simpa using hb)
      simp only [List.getElem!_cons_succ] at this
      rwa [Nat.succ_mul, Nat.add_comm (b * n), ← Nat.add_assoc] at this
    refine ⟨?_, ?_⟩
    · rw [List.flatten_cons, keptIn, List.countP_append, List.length_cons, Nat.succ_mul, ← k1, ← k0, Nat.add_comm]; rfl
    · rw [List.flatten_cons, List.flatten_cons, Asks, masks_append, List.zip_append (masks_length ..).symm, k0]
      exact List.rel_append a0 a1
variable {pub : (Fin κ → Fq) →ₗ[Fq] Fq}
theorem answers_chunk {n m : ℕ} : ∀ (vs : List (List shows.Show)) (a : ℕ) (o outs), (∀ b < vs.length, keptIn vs[b]! = n ∧ vs[b]!.length = m) →
    Answers pub τ a vs.flatten o outs → ∀ b < vs.length,
      Answers pub τ (a + b * n) vs[b]! ((o.drop (b * m)).take m) ((outs.drop (b * m)).take m)
  | v :: vs, a, o, outs, h, ha, b, hb => by
    obtain ⟨k0, l0⟩ := h 0 (by simp)
    simp only [List.getElem!_cons_zero] at k0 l0
    have lz : (v.zip (masks τ a v)).length = m := by simp [masks_length, l0]
    rw [List.flatten_cons, Answers, masks_append, List.zip_append (masks_length ..).symm, k0] at ha
    cases b with
    | zero =>
      have := List.forall₂_take m ha
      rw [List.zip, List.take_zipWith, List.take_left' lz] at this
      simpa [Answers, List.zip] using this
    | succ b =>
      have := List.forall₂_drop m ha
      rw [List.zip, List.drop_zipWith, List.drop_left' lz] at this
      have := answers_chunk vs (a + n) (o.drop m) (outs.drop m) (fun b hb => by simpa using h (b + 1) (by simpa using hb)) this b
        (by simpa using hb)
      rw [List.drop_drop, List.drop_drop] at this
      simpa only [List.getElem!_cons_succ, Nat.succ_mul, Nat.add_comm (b * n), Nat.add_comm (b * m), ← Nat.add_assoc] using this
end Refine.GyreHelpedBatch.Attempt

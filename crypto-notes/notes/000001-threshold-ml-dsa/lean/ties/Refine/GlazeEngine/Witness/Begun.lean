import Refine.GlazeEngine.Proof.Whole
/-! # Two members start a pool of the code -/
noncomputable section
namespace Refine.GlazeEngine.Witness
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_mpc glaze_engine
open Refine.MoulinUnaided
open Refine.MoulinUnaided.Wire hiding Request
open Refine.MoulinUnaided.Wire.Run (ok_bind' pure_ok)
open Refine.Glaze (cshake keyOf)

/-- One attempt on a chain of three bits, for the parties 0 and 1. -/
def request : pool.Request :=
  ⟨.from [0#usize, 1#usize] (by scalar_tac), 1#usize, 3#usize, 0#u64, .repeat _ 0#u8, 2#usize, 2#usize, 0#u8, none⟩
/-- A key of party i with the entries a and b. -/
def keyAt (i : Usize) (a b : U8) : glaze.session.Key :=
  ⟨i, .new _, 1#i64, ⟨⟨.new _, 1#i64⟩, .repeat _ 0#i64, .repeat _ 0#i128, .repeat _ 0#i128, .repeat _ (0#i64, 0#i64), (0#i64, 0#i64), 0#u8,
    (0#i64, 0#i64), 0#usize⟩, .from [.repeat _ a, .repeat _ b] (by scalar_tac), request.set, request.group, none⟩
def two : List (glaze.session.Key × Std.Array U8 64#usize) :=
  [(keyAt 0#usize 2#u8 1#u8, .repeat _ 0#u8), (keyAt 1#usize 1#u8 3#u8, .repeat _ 0#u8)]
theorem request_set : (askOf request).set = [0, 1] := by simp [askOf, request, nats]
theorem request_placed : (askOf request).Placed := by
  refine ⟨by simp [request_set], by rw [request_set]; rfl, by simp [request_set], by rw [request_set]; simp [askOf, request], by decide,
    by decide, by decide, ?_, ?_⟩
  · rw [cts, Glaze.Game.OnEngine.Request.span_all]; decide
  · rw [Glaze.Game.OnEngine.Request.length_pairs]; decide
theorem pairs_at (i a b) : (keyOf (keyAt i a b)).pairs = [.replicate 32 (byte a), .replicate 32 (byte b)] := by
  simp [keyOf, keyAt, Glaze.strs, bytes, Std.Array.repeat_val]
theorem own_at : ∀ y ∈ two, Glaze.OwnApart (keyOf y.1).pairs (keyOf y.1).id := fun y hy => by
  rcases List.mem_pair.1 hy with rfl | rfl <;> rw [pairs_at] <;> refine ⟨by decide, by decide, fun j hj ne => ?_⟩ <;>
    (obtain rfl | rfl : j = 0 ∨ j = 1 := by simp at hj; omega) <;> first | exact absurd rfl ne | decide
theorem returned {α β} {x : Result (core.result.Result α Abort)} {R : α → β → Prop} {y : Except Abort β} (h : x ⦃ r => Ends R r y ⦄) {z}
    (e : y = .ok z) : ∃ a, x = ok (.Ok a) ∧ R a z := by
  obtain ⟨a | _, ea, h⟩ := spec_imp_exists h <;> rw [e] at h
  exacts [⟨a, ea, h⟩, h.elim]

theorem begun [glaze_engine.Ext] : Begun := fun w => by
  let a := askOf request
  have asked := ((requests w).2 request).2
  rw [if_pos request_placed] at asked
  obtain ⟨p, ep, -⟩ := asked
  obtain ⟨c₀, -, h₀⟩ := spec_imp_exists (Engine.strings calls rfl).1
  have h₁ : Engine.Expanded calls { c₀ with keys := .new _ } := (spec_ok _).1 ((Engine.strings calls rfl).2 c₀ h₀).2.1
  obtain ⟨⟨_, c⟩, -, -, string, fit, -⟩ := spec_imp_exists (expands w request p _ ep h₁ (by simp))
  have ind : a.indices = [1, 2] := by rw [Ask.indices, request_set]; rfl
  obtain ⟨G, D, j₀, sits⟩ := seats a.model ⟨a.indices, 0, some (a.seed cshake)⟩ (by simp [ind]) (by simp [ind]) (by simp [ind])
  have len : (Engine.signers D).length = 2 := by simpa [ind] using (congrArg List.length sits.signers.1).symm
  have ready : Ready c request two D fun j => (Engine.signers D).getD j j₀ := by
    refine ⟨by decide, by rw [request_set]; rfl, by simp [two, pairs_at, show ∀ i a b, (keyAt i a b).id = i from fun _ _ _ => rfl], string,
      fun j hj => ⟨sits.layout, sits.signers, ?_⟩⟩
    have hj : j < (Engine.signers D).length := len ▸ hj
    show _[j]? = _
    rw [List.getD_eq_getElem _ _ hj, List.getElem?_eq_getElem hj]
  have seat j (hj : j < two.length) := let B := boxed w request p ep ready.far G D _ _ (ready.seats j hj)
    pools w _ _ _ lattice _ _ request p B.choose _ ep B.choose_spec.2 rfl rfl
  obtain ⟨_, -, -, lead⟩ := seat 0 (by decide)
  obtain ⟨x, ex, -, task⟩ := returned (lead rfl) (by rw [Pooling.coordinator, check, if_pos request_placed]; rfl)
  refine ⟨c, request, two, G, D, _, ready, rfl, x, ex, fun y hy => ?_⟩
  obtain ⟨lt, apart, same⟩ : (keyOf y.1).id < 2 ∧ (keyOf y.1).apart = true ∧ (keyOf y.1).pairs.length = 2 ∧ (keyOf y.1).group = a.group ∧
      (keyOf y.1).set = a.set ∧ (keyOf y.1).row = a.row := by
    rcases List.mem_pair.1 hy with rfl | rfl <;> refine ⟨by decide, ?_, congrArg List.length (pairs_at ..), rfl, rfl, rfl⟩ <;>
      simp [keyOf, keyAt, request, Glaze.others, Glaze.strs, bytes, nats, Std.Array.repeat_val] <;> decide
  generalize id : (keyOf y.1).id = j at lt
  obtain ⟨_, -, start, -⟩ := seat j lt
  have place : a.set.idxOf j = j := by rw [request_set]; interval_cases j <;> rfl
  have text : ∃ z : Party (Pooling (Engine.Held G) (Stream → Moulin.Engine.Form × Fp)) × Bytes, Pooling.party cshake calls
      (Stocks c p.layout (some (a.seed cshake)) a.indices) (keyOf y.1) a (bytes x.2.deref.val) (bytes y.2.val) = .ok z := by
    rw [Pooling.party, check, if_pos ⟨request_placed, by rw [deref_val]; exact task, by rw [id, request_set]; interval_cases j <;> simp,
      by rw [same.1, request_set]; simp, same.2.1, same.2.2.1, same.2.2.2, apart, own_at y hy, fit⟩]
    simp only [Coins.nonce, due, Wire.begin, check, ok_bind', pure_ok]
    rw [if_pos]
    · exact ⟨_, rfl⟩
    · rw [id, place]
      simpa [Ask.channel, ind, senders, nonces, plain, Parties.places] using lt
  obtain ⟨z, ez⟩ := text
  obtain ⟨r, er, -⟩ := returned (start c y.1 x.2.deref y.2 fun _ => by rw [show y.1.id.val = j from id]; exact place.symm) ez
  exact ⟨r, er⟩
end Refine.GlazeEngine.Witness

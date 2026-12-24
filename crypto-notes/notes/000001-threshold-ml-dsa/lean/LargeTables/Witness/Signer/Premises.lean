import LargeTables.Witness.Frame.Built
import LargeTables.Statement.Wire.Honest
import MoulinTables.Witness.Rows

/-! # The premises of the claims on the signer can be met at each row of the specification -/
noncomputable section
namespace LargeTables.Witness
open Common Common.KeyOnly Finset Function Classical LargeTables.Wire LargeTables.Wire.Clerk
open MoulinTables (Name Row Item product digitError)
open MoulinTables.Witness (someKey key_passes)
variable {p : Profile}

/-- Shares with their sums exist on each profile in bounds. -/
theorem sums_met (h : p.Ok) (C : Finset p.Party) (hC : #C ≤ p.f) (a : Name) : ∃ s : Split p, s.Sums C a ∧ ∃ i j, j ∈ p.wide a i \ C := by
  have w (i) : (p.wide a i \ C).Nonempty := sdiff_nonempty.2 fun s => by
    have := card_le_card s; have := (h.panels a).1 i; have := h.sizes.2.1; omega
  have n (i) : (p.narrow a i \ C).Nonempty := sdiff_nonempty.2 fun s => by
    have := card_le_card s; have := (h.panels a).2 i; have := h.sizes.2.2; omega
  refine ⟨⟨fun X j i => if j = (w i).choose then Row.three.k₁ * (X a).1 i else 0, fun X j i => if j = (n i).choose then 2 * Row.three.k₂ * (X a).2 i else 0,
    0, 0, 0, 0⟩, fun X => ⟨fun i => ?_, fun i => ?_⟩, 0, _, (w 0).choose_spec⟩
  · simp only [sum_ite_eq', if_pos (w i).choose_spec, Pi.zero_apply, add_zero]
  · simp only [sum_ite_eq', if_pos (n i).choose_spec, Pi.zero_apply, add_zero]
/-- Right wires with zero points at C⁺ exist on all rings with a lane. -/
theorem wired (R : Rings p) (ok : R.Ok) (b : R.short.Lane) {C C' : Finset p.Party} (h : C ⊆ C') (h' : #C' = p.f) (key : KeyOnly.Key) (hk : size key.2.1 ≤ 4) :
    ∃ named, Wired (R := R) C C' named key := by
  have o (k : Ring p.Party R.σ) (n : ℤ) (b) : k.out n b = n := by
    have one : k.out 1 = 1 := by have := k.out_mul 1 1; rwa [k.inn_one, mul_one, mul_one] at this
    rw [show (n : k.P) = n • (1 : k.P) by simp, map_zsmul, one]; simp
  refine ⟨fun
    | .attempt a => .attempt a ⟨fun _ => (R.base, b), fun _ => (R.base, b), fun _ => b⟩ (fun X i _ => ((X a).1 i : ℤ)) (fun X i _ => (2 * (X a).2 i : ℤ))
        (fun s X k => (product (X a) s k : ℤ)) fun _ => {}
    | .kit κ => .kit κ R.first (fun K => (((K κ).mask.val : ℕ) : ℤ)) fun _ => {}
    | .coin n => .coin n 0, ok, h, h', fun y => ?_, hk⟩
  cases y with
  | attempt a => exact ⟨rfl, fun s X => ⟨fun i => o _ _ _, fun i => (o _ _ _).trans (by push_cast; rfl), fun k => o _ _ _⟩, rfl⟩
  | kit κ => exact ⟨rfl, fun K => (o _ _ _).trans (Int.cast_natCast _), rfl⟩
  | coin n => exact ⟨rfl, trivial, rfl⟩

attribute [local irreducible] Ball in
/-- **The premises of the claims on the signer and its messages are met at each row of the specification,** in both forms, on rings with four lanes and a field of 2^256
elements. For each corrupt set inside a set of f, each two sets of T signers, each stock within the longest list, each matrix and all messages, the premises of
honest runs hold too, with the digits of the row, a key with entries up to 4 and a constant hash. -/
theorem signer_premises (z : Size) (hz : z ∈ rows) (chain : Bool) : ∃ (p : Profile) (R : Rings p), p.chain = chain ∧ p.N = z.N ∧ p.f = z.f ∧ p.T = z.T ∧ p.T₁ = z.T₁ ∧
    p.T₂ = z.T₂ ∧ Fintype.card R.σ = z.κ ∧ R.κz = z.κz ∧ Fintype.card R.K = 2 ^ 256 ∧ Fintype.card R.short.Lane = 4 ∧ p.Ok ∧ R.Ok ∧
    ∀ (C C' S S' : Finset p.Party) (k : ℕ) (A : Rho × Mat) (msg msg' : Bytes), C ⊆ C' → #C' = p.f → #S = p.T → #S' = p.T → 1 ≤ k → k ≤ p.most →
      ∃ (v : Choices p) (s : Pair) (H : Bytes → Out) (named : Item → Named R), v.stock = k ∧ v.digits = z.r ∧ v.signers = S ∧ v.signers' = S' ∧
        Runs C k v (A, s) ∧ Easy v H (A, s) msg msg' ∧ Wired C C' named (A, s) := by
  have ok := rows_ok z hz
  refine ⟨large ok chain, (frame ok chain 0).rings, rfl, rfl, rfl, rfl, rfl, rfl, Fintype.card_fin _, rfl, cardK, Fintype.card_fin 4, large_ok ok chain,
    (frame_ok ok chain 0).messages, fun C C' S S' k A msg msg' hC hf hS hS' k1 k2 => ?_⟩
  have c := (card_le_card hC).trans hf.le
  choose split hs using sums_met (large_ok ok chain) C c
  obtain ⟨named, hn⟩ := wired _ (frame_ok ok chain 0).messages (0 : Fin 4) hC hf (A, someKey) key_passes.1.le
  obtain ⟨o, b⟩ : ∃ o, MoulinTables.Admitted (sampleInBall o) := ⟨_, MoulinTables.Witness.answer_admitted.2⟩
  exact ⟨⟨k, z.r, S, S', [k], [], split, 0, fun _ => List.replicate (z.T₂ - 1) 0⟩, someKey, fun _ => o, named, rfl, rfl, rfl, rfl,
    ⟨large_ok ok chain, c, hS, hS', k1, k2, le_rfl, by simp, fun a => ⟨(hs a).1, by have := ok.panels; have := ok.slots; simp only [List.length_replicate]; omega⟩, key_passes.2.2⟩,
    ⟨rfl, ok.digits, key_passes.1.le, key_passes.2.1.le, fun _ _ => b⟩, hn⟩

end LargeTables.Witness

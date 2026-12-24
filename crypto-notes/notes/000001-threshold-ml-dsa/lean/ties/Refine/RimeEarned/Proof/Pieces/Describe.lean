import Refine.RimeEarned.Proof.Pieces.Describe.Read
/-! # Enrolments and descriptions: describe.rs -/
noncomputable section
namespace Refine.RimeEarned.Pieces
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped rime_earned.pieces RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
open RimeCappedAny (Parties subsets bitset holding whole Size)
open Basics
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
variable {dx : describe.Description} {d : Description}

namespace Rec
omit [rime_earned.Ext] in
theorem describe_eq (φ : Fns) (b : Bytes) : describe φ b = (do
    need (68 ≤ b.length) .malformed
    let ρ ← rowOf φ b
    need (b.length = 68 + 4160 * ρ.N) .malformed
    let e (j : ℕ) := part b (68 + 4160 * (j - 1)) 4160
    blame ρ.N fun j => φ.valid ((e j).drop 2592)
    need ((((List.range' 1 ρ.N).map e).map (·.take 2592)).Nodup ∧ (((List.range' 1 ρ.N).map e).map (·.drop 2592)).Nodup) .nobody
    pure ⟨b, ρ, e⟩) := by
  simp only [describe, rowOf, bind_assoc, pure_bind]
theorem _root_.Refine.RimeEarned.Pieces.IsDescription.laid (h : IsDescription φ dx d) : Laid dx d.ρ.N d.enrolment :=
  ⟨⟨h.row.n, h.row.counted.N.2⟩, by rw [h.place.1, ← h.bytes, bytes_length], by rw [h.bytes]; exact h.place.2⟩
omit [rime_earned.Ext] in
theorem blame_find {T : ℕ} {p : ℕ → Prop} {q : ℕ → Bool} (h : ∀ j, q j = true ↔ ¬ p j) :
    blame T p = ((List.range' 1 T).find? q).elim (.ok ()) fun j => .error (.party j) := by
  unfold blame
  obtain rfl : q = fun x => decide (¬ p x) := funext fun j => Bool.eq_iff_iff.2 (by simp [h])
  cases (List.range' 1 T).find? fun x => decide (¬ p x) <;> rfl
omit [rime_earned.Ext] in
theorem of_bind {α β : Type} {s : Except Why α} {f : α → Except Why β} {z} (h : (s >>= f) = .ok z) : ∃ a, s = .ok a ∧ f a = .ok z := by
  cases s with
  | error w => cases h
  | ok a => exact ⟨a, rfl, h⟩
omit [rime_earned.Ext] in
theorem of_need {p : Prop} {w u} (h : need p w = .ok u) : p := by
  by_contra n; rw [need_neg n] at h; cases h
omit [rime_earned.Ext] in
/-- The identity keys of a description differ. -/
theorem keys_differ {b d} (h : describe φ b = .ok d) : (((List.range' 1 d.ρ.N).map d.enrolment).map (·.take 2592)).Nodup := by
  rw [describe_eq] at h
  obtain ⟨_, -, h⟩ := of_bind h
  obtain ⟨ρ, -, h⟩ := of_bind h
  obtain ⟨_, -, h⟩ := of_bind h
  obtain ⟨_, -, h⟩ := of_bind h
  obtain ⟨_, n, h⟩ := of_bind h
  cases h
  exact (of_need n).1
omit [rime_earned.Ext] in
/-- A description holds the digest of its row. -/
theorem digest_in {b d} (h : describe φ b = .ok d) : 68 ≤ b.length ∧ part b 4 64 = d.ρ.digest φ := by
  obtain ⟨_, l, h⟩ := of_bind h
  obtain ⟨ρ, -, h⟩ := of_bind h
  obtain ⟨_, -, h⟩ := of_bind h
  obtain ⟨_, n, h⟩ := of_bind h
  obtain ⟨_, -, h⟩ := of_bind h
  obtain ⟨_, -, h⟩ := of_bind h
  obtain ⟨_, -, h⟩ := of_bind h
  cases h
  exact ⟨of_need l, of_need n⟩
end Rec
open Rec
theorem enrol_spec (C : Computes φ) (s) : describe.enrol s ⦃ (Gives Same · (enrol φ (bytes s.val))) ⦄ := Rec.enrol_spec C s
theorem written_spec (C : Computes φ) (h : RimeEarned.IsRow x ρ) (e : Slice (alloc.vec.Vec U8)) (he : (owned e.val).flatten.length < 2 ^ 31) :
    describe.describe x e ⦃ (Same · (if ∀ k ∈ owned e.val, k.length = 4160 then written φ ρ (owned e.val) else [])) ⦄
    := Rec.written_spec C h e he
theorem read_description_spec (C : Computes φ) (b : Slice U8) :
    describe.Description.read b ⦃ (Gives (IsDescription φ) · (describe φ (bytes b.val))) ⦄ := by
  have big := usize_big
  suffices s : describe.Description.read b ⦃ (Gives (fun x d => d.bytes = bytes b.val ∧ (describe φ d.bytes = .ok d → IsDescription φ x d)) ·
      (describe φ (bytes b.val))) ⦄ by
    refine spec_mono s fun r h => ?_
    cases e : describe φ (bytes b.val) <;> rw [e] at h <;> cases r <;> try exact h
    exact h.2 (h.1 ▸ e)
  rw [describe_eq]
  unfold describe.Description.read
  step as ⟨i1, h1⟩
  split
  · next c =>
    have c : b.val.length < 68 := by scalar_tac
    rw [need_neg (by rw [bytes_length]; omega)]; exact (spec_ok _).2 rfl
  next c =>
  have c : 68 ≤ b.val.length := by scalar_tac
  rw [need_pos (by rw [bytes_length]; omega), ok_bind]
  refine spec_bind (read_row_spec C b c) fun r hr => try_gives hr (fun _ => leave _) fun x ρ hx _ => ?_
  have hN := hx.counted.N.2; have en := hx.n
  dsimp only
  step as ⟨i7, h7⟩
  step as ⟨i8, h8⟩
  have h8 : i8.val = 4160 * ρ.N := by rw [h8, h7, en]
  step as ⟨a, ha⟩
  step as ⟨i9, h9⟩
  split
  · next c =>
    have c : b.val.length ≠ i9.val := by scalar_tac
    rw [need_neg (by rw [bytes_length]; omega)]; exact (spec_ok _).2 rfl
  next c1 =>
  have c1 : b.val.length = i9.val := by scalar_tac
  rw [need_pos (by rw [bytes_length]; omega), ok_bind]
  step as ⟨v, hv⟩
  refine spec_bind (C.description b) fun did hd => ?_
  have L : Laid ⟨v, x, did⟩ ρ.N fun j => part (bytes b.val) (68 + 4160 * (j - 1)) 4160 :=
    ⟨⟨en, hN⟩, by show 68 + _ = v.val.length; rw [hv]; omega, fun j => by show _ = part (bytes v.val) (68 + _) _; rw [hv]⟩
  refine spec_bind (invalid_spec C L) fun f hf => ?_
  rw [blame_find (q := fun j => ¬ φ.valid ((part (bytes b.val) (68 + 4160 * (j - 1)) 4160).drop 2592))
    fun _ => decide_eq_true_iff]
  cases q : (List.range' 1 ρ.N).find? fun j => ¬ φ.valid ((part (bytes b.val) (68 + 4160 * (j - 1)) 4160).drop 2592) with
  | some j =>
    have j1 : 1 ≤ j := (List.mem_range'_1.1 (List.mem_of_find?_eq_some q)).1
    rw [q] at hf
    have hf : f.val = j := hf
    rw [if_pos (by simp [UScalar.eq_equiv]; omega)]
    exact (spec_ok _).2 (congrArg Why.party hf)
  | none =>
    rw [q] at hf
    have hf : f.val = 0 := hf
    rw [if_neg (by simp [UScalar.eq_equiv]; omega)]
    rw [Option.elim_none, ok_bind]
    refine spec_bind (distinct_spec L) fun b1 hb => ?_
    cases b1
    · rw [need_neg (by simpa using hb)]; exact (spec_ok _).2 rfl
    · rw [need_pos (hb.1 rfl)]
      refine (spec_ok _).2 ⟨rfl, fun hr => ⟨hr, by rw [Same, hv], hx, hd, ⟨?_, fun _ => rfl⟩, fun j j1 j2 => ?_⟩⟩
      · show 68 + 4160 * ρ.N = (bytes b.val).length
        rw [bytes_length]; omega
      · simpa using List.find?_eq_none.1 q j (List.mem_range'_1.2 ⟨j1, Nat.lt_one_add_iff.2 j2⟩)
theorem parties_spec (h : IsDescription φ dx d) : describe.Description.n dx ⦃ n => n.val = d.ρ.N ⦄ := n_spec h.laid
theorem kem_spec (h : IsDescription φ dx d) (j : U16) (hj : 1 ≤ j.val ∧ j.val ≤ d.ρ.N) :
    describe.Description.kem dx j ⦃ s => bytes s.val = (d.enrolment j.val).drop 2592 ∧ s.length = 1568 ⦄ := Rec.kem_spec h.laid j hj
theorem party_of_spec (C : Computes φ) (h : IsDescription φ dx d) (s) : describe.Description.party_of dx s
    ⦃ (Gives (fun i j => i.val = j ∧ 1 ≤ j ∧ j ≤ d.ρ.N) · (d.partyOf φ (bytes s.val))) ⦄ := by
  unfold describe.Description.party_of Description.partyOf
  simp only [wipe.Wiped.new, bind_tc_ok]
  refine spec_bind (enrol_spec C s) fun r hr => ?_
  rcases fault_cases hr with ⟨v, z, rfl, e, hz⟩ | ⟨_, rfl, e⟩ <;> rw [e]; swap
  · exact (spec_ok _).2 rfl
  rw [ok_bind]
  refine spec_bind (place_of_spec h.laid _) fun i ⟨p0, p1⟩ => ?_
  rw [deref_val, hz] at p0 p1
  split
  · next c =>
    have c : i.val = 0 := by rw [c]; rfl
    rw [List.find?_eq_none.2 fun j hj => by
      have := List.mem_range'_1.1 hj
      simpa using p0 c j this.1 (by omega)]
    exact (spec_ok _).2 rfl
  · next c =>
    have c : i.val ≠ 0 := fun q => c (UScalar.eq_of_val_eq q)
    obtain ⟨p2, p3⟩ := p1 c
    have n := keys_differ h.read
    rw [List.map_map, nodup_iff] at n
    have : d.parties.find? (d.enrolment · = z) = some i.val := by
      rw [Description.parties, List.find?_range'_eq_some]
      refine ⟨by simpa using p3, List.mem_range'_1.2 ⟨by omega, by omega⟩, fun j j1 j2 => ?_⟩
      simpa using fun q => n _ (by omega) p2 j j1 j2 (by simp [q, p3])
    rw [this]
    exact (spec_ok _).2 ⟨rfl, by omega, p2⟩
theorem context_val : bytes describe.CONTEXT.val = ascii "rime-wider/keygen" ∧ describe.CONTEXT.length = 17 := Rec.context_val
theorem signed_spec (C : Computes φ) (h : IsDescription φ dx d) (under) (r : U8) (j : U16) (hj : 1 ≤ j.val ∧ j.val ≤ d.ρ.N) (body sig : Slice U8) :
    describe.Description.signed dx under r j body sig
      ⦃ b => b = true ↔ d.Verifies φ (bytes under.val) r.val j.val (bytes body.val) (bytes sig.val) ⦄ := by
  unfold describe.Description.signed
  refine spec_bind (identity_spec h.laid j hj) fun s hs => spec_bind (C.entry _ _ _ _ _) fun a ha => ?_
  simp only [lift, bind_tc_ok]
  refine spec_mono (C.verify _ _ _ _) fun b hb => ?_
  rw [hb, hs, context_val.1, to_slice_val, ha, h.did]; rfl
end Refine.RimeEarned.Pieces

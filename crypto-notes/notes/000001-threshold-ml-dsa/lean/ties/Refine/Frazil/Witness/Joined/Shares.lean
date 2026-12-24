import Refine.Frazil.Proof.Joined.Eleven
import Refine.Frazil.Witness.Keys
/-! # Shares, keys and bodies under the options -/
noncomputable section
namespace Refine.Frazil.Joined.Witness
open Aeneas Aeneas.Std Rust frazil Refine.SeedEngine Refine.Frazil Classical
open seed_engine (keys.Keys)
open frazil.profile (Profile)
variable {p : Profile}

/-- A share of the bare form moves under the options, on keys that are sealed if the profile is. -/
theorem shares_on [X : Ext] (W : Words64) (h : Eleven p) : ∃ sh k, ShareOn Eleven sh ∧ Either k ∧ MadeOn sh k ∧ sh.group.profile = p := by
  have L : Listed { p with guards := .None, levers := 0#u8 } := ⟨⟨⟨h.row, h.kind, h.seeds, h.signers, h.approval,
    fun e => absurd (h.loosely.symm.trans e) (by simp), fun c => absurd rfl c, fun c => absurd rfl c⟩, h.loose⟩, h.all, h.flat, h.loosely, rfl, rfl⟩
  obtain ⟨sh, k, fit, hk, on, e, -⟩ := Frazil.Witness.shares_met W _ L 0#usize (by have := h.sizes; simp; omega)
  let s : seed_engine.sealed.Hedge := ⟨.repeat 32#usize 0#u8, .from (List.replicate k.pairs.val.length (.repeat 64#usize 0#u8)) (by simp),
    .repeat 64#usize 0#u8, 0#u64⟩
  let k' : keys.Keys := { k with «seal» := if Guarded p then some s else none }
  let sh₁ : key.Share := { sh with group := { sh.group with profile := p }, own := .repeat 32#usize 0#u8 }
  have zero (n : Usize) : bytes (Array.repeat n 0#u8).val = List.replicate n.val 0 := by rw [Array.repeat_val, bytes, List.map_replicate]; rfl
  have v := fit.vectors
  have hb : 2 ^ heldBits { p with guards := .None, levers := 0#u8 } ≤ 2 ^ heldBits p := Nat.pow_le_pow_right (by norm_num) (by
    unfold heldBits ringBits; rw [L.bare.half]
    show (if Folds p then 22 else (rowOf p).n - 0 + 0) ≤ _
    split <;> omega)
  rw [e] at v
  refine ⟨{ sh₁ with keys := arr 64#usize (fix 64 (keysDigest sh₁ k')) }, k', ⟨⟨h, fit.group.t, fit.group.pk, fit.group.tr, fit.group.matrix, fit.group.spare⟩,
    (e ▸ fit.me :), v.lane, ⟨v.ring.1, fun x hx => ⟨(v.ring.2 x hx).1, fun y hy => ((v.ring.2 x hx).2 y hy).trans_le hb⟩⟩, v.gamma⟩, ⟨{ hk with plain := rfl }, fun x hx => ?_, fun c => ?_⟩,
    ⟨(e ▸ on.1 :), on.2.1, on.2.2.1, on.2.2.2.1, (bytes_arr ..).trans (ofFn_fix _ _ (by simp [keysDigest, digest, Refine.Mldsa.read])), ?_, fun _ => zero _⟩, rfl⟩
  · simp only [k'] at hx
    split at hx <;> cases hx
    simp [s, k', alloc.vec.Vec.from_val]
  · have := hk.me; have := hk.pairs
    by_cases g : Guarded p
    · simp only [markOf, k', if_pos g, Option.elim_some, s, alloc.vec.Vec.from_val, List.map_replicate]
      rw [getElem!_pos _ _ (by simp; omega), List.getElem_replicate]; exact zero _
    · simp [k', g] at c
  · show Guarded p ↔ _
    by_cases g : Guarded p <;> simp [k', g]

/-- The profile and the body of a batch. If batches name their signers, these are the first T holders. -/
structure Asks (p : Profile) (o : items.Order) (S : U32) (p' : Profile) (body : Common.Bytes) : Prop where
  row : p' = if Naming p then { p with guards := .Signers S } else p
  quorum : Quorum p S.val
  eleven : Eleven p' ∧ (Naming p' → namedSet p' ≠ 0)
  same : (∀ t, Serves t p → Serves t p') ∧ (Admits p o → Admits p' o) ∧ (Guarded p' ↔ Guarded p) ∧ p'.n = p.n
  body : asked p body = .ok (p', orderBytes o) ∧ bodyOf p' (orderBytes o) = .ok body ∧ body.length ≤ 12
theorem asks (h : Eleven p) (o) : ∃ S p' body, Asks p o S p' body := by
  have z := h.sizes
  have lt := Proof.arc_lt (p := p) 0 p.t.val
  have lt' : arc p 0 p.t.val < 2 ^ 32 := lt.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  let S : U32 := ⟨.ofNat _ (arc p 0 p.t.val)⟩
  have v : S.val = arc p 0 p.t.val := Nat.mod_eq_of_lt lt'
  have q : Quorum p S.val := v ▸ ⟨lt, Proof.card_arc (by omega) (by omega) 0⟩
  have len : (orderBytes o).length = 8 := by simp [orderBytes]
  by_cases c : Naming p
  · have ne : S.val ≠ 0 := fun e => by have := q.2; rw [e] at this; simp [members] at this; omega
    have d : number ((orderBytes o ++ le 4 S.val).drop 8) = arc p 0 p.t.val := by
      rw [List.drop_left' len, number_le, v]; exact Nat.mod_eq_of_lt lt'
    refine ⟨S, _, orderBytes o ++ le 4 S.val, (if_pos c).symm, q, ⟨h.named c (.inr q), fun _ => ne⟩,
      ⟨fun _ => id, id, ⟨fun _ => c.guarded, fun _ => by simp [Guarded]⟩, rfl⟩, ?_, ?_, by simp [len]⟩
    · simp only [asked, d]
      rw [if_neg (not_not.2 c), if_neg (by simp [len]), if_pos (v ▸ q), List.take_left' len]
    · exact (if_neg (not_not.2 ⟨S, rfl⟩)).trans (if_neg ne)
  · exact ⟨S, p, orderBytes o, (if_neg c).symm, q, ⟨h, (absurd · c)⟩, ⟨fun _ => id, id, Iff.rfl, rfl⟩, (Proof.asked_plain c _).1, (Proof.asked_plain c _).2,
      by omega⟩

end Refine.Frazil.Joined.Witness

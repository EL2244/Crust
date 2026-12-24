import Refine.Frazil.Proof.Party.Sign
import Refine.SeedEngine.Proof.Sealed.Process
/-! # The salt -/
noncomputable section
namespace Refine.Frazil.Holder
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust frazil Refine.SeedEngine Classical Shelf
open frazil.profile (Profile)
open frazil.party (Party)
open frazil.stock (Held Mark)
open seed_engine (Abort)
open Joining (ok_then err_then matches_cases tryBranch tryBack)

/-- The count of sealed keys enters nothing that a signer keeps. -/
theorem counted {s : list.Signer} (h : ServedSigner s) {x} (e : s.keys.«seal» = some x) (z : U64) :
    ServedSigner { s with keys := { s.keys with «seal» := some { x with drawn := z } } } := by
  obtain ⟨k, m1, m2, m3, m4, m5, m6⟩ := h.keys
  refine ⟨h.share, ⟨⟨k.valid, k.me, k.seeds, k.sets, k.signed⟩, m1, m2, m3, m4, m5.trans ?_, by simpa [e] using m6⟩, h.layer.trans ?_, h.table, h.turns,
    h.second, h.own.trans ?_⟩
  · simp only [keysDigest, keysInput, keptOf, Seal.delta, e, Option.isSome_some, if_true, Option.elim]; rfl
  · simp only [layerKeys, tape, markOf, e, Option.elim]; rfl
  · simp only [ownOf, e, Option.map_some]; rfl

theorem vec_eq (a b : alloc.vec.Vec U8) : alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 a b = ok (decide (a.val = b.val)) := by
  rw [show alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 a b = core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a.deref b.deref by
    simp [alloc.vec.partial_eq.PartialEqVec.eq, core.slice.cmp.PartialEqSlice.eq, UScalar.eq_equiv], slice_eq]
  simp

variable [X : Ext]
theorem next_salt_eq {P : Party} (h : FitParty P) {fresh s keys} (e : nextSalt P.signer fresh = .ok (s, keys)) :
    Party.next_salt P fresh = ok (s, { P with signer := { P.signer with keys } }) ∧ ServedSigner { P.signer with keys } ∧
      ∀ x, s = .Err x → keys = P.signer.keys := by
  have own := h.signer.own
  unfold nextSalt at e
  unfold Party.next_salt
  cases es : P.signer.sealed with
  | none =>
    have plain : P.signer.keys.«seal» = none := by simpa [es, ownOf] using own
    obtain ⟨y, ey, -⟩ := spec_imp_exists (SeedEngine.Proof.salts_holds.1 P.signer.keys P.signer.share.group.kid fresh)
    simp only [es, ey] at e
    obtain ⟨rfl, rfl⟩ : core.result.Result.Ok y = s ∧ P.signer.keys = keys := by simpa [Functor.map] using e
    exact ⟨by simp [seed_engine.sealed.Keys.sealed, plain, ey], h.signer, nofun⟩
  | some o =>
    simp only [es] at e
    have H := SeedEngine.Proof.Sealed.salts_holds P.signer.keys P.signer.share.group.kid o.digest fresh
    rw [e, spec_ok] at H
    refine ⟨by simp only [e, bind_tc_ok, uncurry_apply_pair, ← es], ?_⟩
    simp only [uncurry'_pair] at H
    split at H
    · rw [H.2]; exact ⟨h.signer, fun _ _ => rfl⟩
    · obtain ⟨_, z, rfl, rfl, -⟩ := H
      exact ⟨counted h.signer (Option.filter_eq_some_iff.1 ‹_›).1 z, nofun⟩

theorem joins_holds : Joins := by
  intro W P hP
  refine ⟨fun fresh b s keys es => ?_, fun b hj => join_half W P hP b hj⟩
  intro x
  unfold Party.impl.salt
  by_cases w : P.work.isSome
  · simp [w]
  simp only [core.option.Option.is_some, w, Bool.false_eq_true, if_false]
  refine spec_bind (settle_spec P b) ?_
  rintro ⟨r, Q⟩ ⟨h1, h2⟩
  have hQ := h2.fit hP (settle_fit hP.memory ..)
  rcases matches_cases h1 with ⟨e', rfl, he⟩ | ⟨i, rest, rfl, he, hi, hrest, hk⟩ <;> change x.1 = _ at he <;>
    simp only [uncurry_apply_pair, tryBranch, bind_tc_ok, he]
  · simp only [tryBack, bind_tc_ok]; simpa using hQ
  split
  · have : rest ≠ [] := by rw [hrest]; simp; scalar_tac
    simpa [this] using hQ
  · have : rest = [] := by rw [hrest]; simp; scalar_tac
    obtain ⟨e, f, same⟩ := next_salt_eq hQ.2.2 (h2.signer ▸ es)
    cases s with
    | Ok s =>
      have kept : Q.drawn = P.drawn := by rw [hQ.1]
      simp only [e, bind_tc_ok, seed_engine.name.Salt.impl.bytes, lift, to_vec_eq, vec_eq, vec_clone, vec_mk_val, to_slice_val, kept, this, if_true,
        uncurry_apply_pair, decide_eq_true_eq]
      split <;> simp only [spec_ok, uncurry'_pair, *, if_true, if_false]
      · exact ⟨trivial, by rw [hQ.1], hQ.2.1, f, hQ.2.2.memory, hQ.2.2.room, hQ.2.2.named⟩
      · exact ⟨_, rfl, by simp, by rw [hQ.1], hQ.2.1, f, hQ.2.2.memory, hQ.2.2.room, hQ.2.2.named⟩
    | Err _ =>
      simp only [e, same _ rfl, bind_tc_ok, tryBack, this, if_true, uncurry_apply_pair]
      simpa using hQ

end Refine.Frazil.Holder

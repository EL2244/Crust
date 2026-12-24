import Refine.OutsideTables.Proof.Values.Streams
import Refine.OutsideTables.Statement.Forms
/-! # The digests of a list -/
noncomputable section
namespace Refine.OutsideTables.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust outside_tables Refine.SeedEngine Refine.SeedEngine.Proof Classical
open outside_tables.profile (Profile)
open outside_tables.forms (Both)
open Common (Bytes)
open Refine.Mldsa (Gives read)
open Refine.SeedEngine.Large
open Refine.Frazil (signed residues IsPick deg slotK)

theorem attempt_at (x) (w : Slice U8) : view.attempt x w ⦃ r => bytes r.val = attemptDigest (item x) (bytes w.val) ⦄ := by
  simp only [view.attempt, lift, bind_tc_ok]
  refine spec_bind (title_spec x) fun t ht => spec_mono (digest_spec _ _ (by constructor <;> decide +kernel)) fun r hr => ?_
  rw [hr, attemptDigest]; simp [joined, Rust.parts, ht]
theorem list_at (W : Words64) (g) (S : U64) (μ : Digest) (coin) (b : Slice U8) (l : Slice (Digest × view.Name)) (hl : l.val.length < 2 ^ 32) :
    view.list g (S, μ) (coin, b) l ⦃ r => bytes r.val = listDigest (bytes g.«name».val) S.val (bytes μ.val) (item coin) (bytes b.val)
      (l.val.map fun x => (bytes x.1.val, item x.2)) ⦄ := by
  have M := umax W
  unfold view.list view.list_loop
  step as ⟨i, ei⟩
  step as ⟨j, ej⟩
  step as ⟨c, ec⟩
  refine spec_bind (alloc.vec.Vec.push_spec _ c (by simp; omega)) fun v ev => ?_
  refine spec_bind (index_loop _ (fun k (o : alloc.vec.Vec U8) => o.val.length = 1 + 131 * k ∧
      bytes o.val = le 1 l.val.length ++ (l.val.take k).flatMap fun x => bytes x.1.val ++ (item x.2).title)
    (fun o : alloc.vec.Vec U8 => bytes o.val = le 1 l.val.length ++ l.val.flatMap fun x => bytes x.1.val ++ (item x.2).title) _ _ _ (by simp)
    ⟨by simp [ev], by simpa [ev, ec] using low_byte l.len⟩ ?_ ?_) fun o ho => ?_
  · intro k it it' o hk e ⟨lo, h⟩
    have hk : k.val < l.val.length := by simpa using hk
    simp only [view.list_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨a, n, ea⟩
    step as ⟨s, es⟩
    have ls : s.val.length = 64 := by simp [es]
    step as ⟨o1, e1⟩
    step as ⟨a', n', ea'⟩
    refine spec_bind (title_spec n') fun t ht => ?_
    step as ⟨s', es'⟩
    have ls' : s'.val.length = 67 := by simp [es']
    have l1 : o1.val.length = 1 + 131 * k.val + 64 := by simp [e1, lo, ls]
    step as ⟨o2, e2⟩
    refine ⟨_, rfl, by simp [e2, l1, ls']; omega, ?_⟩
    rw [List.take_add_one, List.getElem?_eq_getElem hk, e2, e1, bytes_append, bytes_append, h, es, es', ← ea]
    rw [← ea, Prod.mk.injEq] at ea'
    simp [ht, ea'.2]
  · intro it it' o e h
    simp only [view.list_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h.2⟩
  simp only [lift, bind_tc_ok]
  refine spec_bind (title_spec coin) fun t ht => spec_mono (digest_spec _ _ (by constructor <;> decide +kernel)) fun r hr => ?_
  rw [hr, listDigest]; simp [joined, Rust.parts, ht, ho, u64_to_le, List.flatMap_map]
theorem coin_at (W : Words64) (g x) (b : Slice U8) (hb : b.val.length < 2 ^ 32) :
    view.coin g x b ⦃ r => bytes r.val = bytes g.kid.val ++ (item x).title ++ bytes b.val ⦄ := by
  have M := umax W
  unfold view.coin
  step as ⟨i, ei⟩
  step as ⟨s, es⟩
  refine spec_bind (extend_spec _ s (by simp [es]; omega)) fun o eo => ?_
  refine spec_bind (title_spec x) fun t ht => ?_
  step as ⟨s', es'⟩
  have lo : o.val.length = 64 := by simp [eo, es]
  have ls : s'.val.length = 67 := by simp [es']
  step as ⟨o', eo'⟩
  have lo' : o'.val.length = 131 := by simp [eo', lo, ls]
  step as ⟨r, er⟩
  simp [er, eo', eo, es, es', ht]
theorem masked_at (d : Digest) (i : Usize) {r x} (hr : IsPick r x) : view.masked d i r ⦃ y => bytes y.val = maskDigest (bytes d.val) i.val x ⦄ := by
  simp only [view.masked, lift, bind_tc_ok]
  refine spec_mono (digest_spec _ _ (by constructor <;> decide +kernel)) fun y hy => ?_
  rw [hy, maskDigest, Frazil.challengeBytes, ← hr.1, ← hr.2.2.1, ← low_byte, ← le_mod 4]
  simp [joined, Rust.parts, u32_to_le, UScalar.cast_val_eq]
theorem told_at (kind : U8) (d : Digest) (b : Slice U8) : view.told kind d b ⦃ y => bytes y.val = toldDigest kind.val (bytes d.val) (bytes b.val) ⦄ := by
  simp only [view.told, lift, bind_tc_ok]
  refine spec_mono (digest_spec _ _ (by constructor <;> decide +kernel)) fun y hy => ?_
  rw [hy, toldDigest, le_one]; simp [joined, Rust.parts]
theorem digests_all : Digests := fun W => ⟨attempt_at, list_at W, coin_at W, fun d => ⟨fun i _ _ => masked_at d i, fun k => told_at k d⟩⟩

end Refine.OutsideTables.Proof

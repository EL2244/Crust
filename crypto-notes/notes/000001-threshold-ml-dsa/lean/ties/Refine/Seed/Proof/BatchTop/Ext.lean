import Refine.Seed.Statement.BatchTop
import Refine.Seed.Proof.SessionTop.Ext

/-! # BatchTop: outside calls with the hashes of any set of functions -/

noncomputable section
namespace Refine.Seed.BatchTop.Proof

open Aeneas Aeneas.Std Aeneas.Std.WP varve Refine.Seed Refine.Seed.Batch Refine.Seed.BatchTop Refine.Seed.Proof
open _root_.Refine.Seed.SessionTop.Proof

/-- The calls X, with the hashes of H but for the root of a table and the hashes of keys. -/
abbrev withHashes (X : varve_keys.Ext) (H : Calls) : varve_keys.Ext := { X with
  toExt := { Outside.withHashes X.toExt H.S with hash_root := X.hash_root }
  hash_batch := fun t n x => .ok (digArr (H.batch (dig t) n.val (Rust.nats x.val)))
  hash_go := fun c b => .ok (digArr (H.go (dig c) (Rust.nats b.val)))
  hash_read := fun b => .ok (digArr (H.read (Rust.nats b.val))) }

theorem ext_exists : ExtExists := by
  intro X base hb
  refine ⟨withHashes X, fun H hl => ⟨?_, fun _ => rfl⟩⟩
  obtain ⟨⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, hn⟩, f1, -, f3, f4, f5, f6⟩ := hl
  obtain ⟨⟨⟨-, -, sg, vf⟩, ⟨-, -, rt, -⟩, -, -, -, -, -, -, -, -, -, -, -, k1, k2, k3, k4, k5, k6, k7⟩,
    -, -, -, l1, l2, l3, l4⟩ := hb
  rw [← e1] at sg; rw [← e2] at vf; rw [← e3] at k1; rw [← e4] at k2; rw [← e5] at k3; rw [← e5, ← e6] at k4
  rw [← e4, ← e7] at k5; rw [← e8] at k6; rw [← e9] at k7
  rw [← f1] at rt; rw [← f3] at l1; rw [← f4] at l2; rw [← f5] at l3; rw [← f6] at l4
  exact ⟨⟨⟨fun _ => (spec_ok _).2 (Games.dig_digArr _), fun _ _ _ => (spec_ok _).2 (Games.dig_digArr _), sg, vf⟩,
    ⟨fun _ _ => (spec_ok _).2 (Games.dig_digArr _), fun _ _ _ => (spec_ok _).2 (Games.dig_digArr _), rt,
      fun _ => (spec_ok _).2 (Games.dig_digArr _)⟩,
    fun _ _ => (spec_ok _).2 (Games.dig_digArr _), fun _ _ => (spec_ok _).2 (Games.dig_digArr _),
    fun _ _ => (spec_ok _).2 (Games.dig_digArr _), fun _ _ _ _ => (spec_ok _).2 (Games.key_keyArr _),
    fun _ _ _ _ _ => (spec_ok _).2 (Games.key_keyArr _), fun _ _ _ _ _ => (spec_ok _).2 (Outside.wide_wideArr _),
    fun _ _ _ _ _ n _ => Outside.gives _ n ((hn n.val).1 ..), fun _ _ _ _ _ => (spec_ok _).2 (Games.key_keyArr _),
    fun _ _ _ _ _ n _ => Outside.gives _ n ((hn n.val).2.1 ..), fun _ _ _ _ _ n _ => Outside.gives _ n ((hn n.val).2.2.1 ..),
    fun _ _ _ _ n _ => Outside.gives _ n ((hn n.val).2.2.2 ..), k1, k2, k3, k4, k5, k6, k7⟩,
    fun _ _ _ => (spec_ok _).2 (Games.dig_digArr _), fun _ _ => (spec_ok _).2 (Games.dig_digArr _),
    fun _ => (spec_ok _).2 (Games.dig_digArr _), l1, l2, l3, l4⟩

end Refine.Seed.BatchTop.Proof

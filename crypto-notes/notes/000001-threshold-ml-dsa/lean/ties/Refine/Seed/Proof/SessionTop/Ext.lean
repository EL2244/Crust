import Refine.Seed.Statement.SessionTop
import Refine.Seed.Proof.Top

/-! # SessionTop: outside calls with the hashes of any set of functions -/

noncomputable section
namespace Refine.Seed.SessionTop.Proof

open Aeneas Aeneas.Std Aeneas.Std.WP varve Refine.Seed.Session Refine.Seed.Proof

namespace Outside

def wideArr (w : Wide) : Array U8 64#usize :=
  Rust.arr 64#usize fun i => w ⟨i.val, by have := i.isLt; simp at this; omega⟩

theorem wide_wideArr (w : Wide) : wide (wideArr w) = w :=
  funext fun i => Games.byte_arr 64#usize _ ⟨i.val, by have := i.isLt; simp⟩

theorem gives (l : List F) (n : Usize) (h : l.length = n.val) : Gives (.ok (vec (l.map word))) n l := by
  have hm : (l.map word).length ≤ Usize.max := by rw [List.length_map, h]; scalar_tac
  have ev : (vec (l.map word)).val = l.map word := by rw [vec, dif_pos hm]; exact alloc.vec.Vec.from_val _ hm
  rw [Gives, spec_ok]
  refine ⟨by show (vec (l.map word)).val.length = _; rw [ev, List.length_map, h], ?_⟩
  rw [ev, Rust.nats, residues, List.map_map]
  exact List.map_congr_left fun x _ => Games.word_val x

/-- The calls X, with the hashes of H. -/
abbrev withHashes (X : varve.Ext) (H : Calls) : varve.Ext := { X with
  hash_part := fun b => .ok (digArr (H.part (Rust.nats b.val)))
  hash_post := fun r j b => .ok (digArr (H.post (dig r) j.val (Rust.nats b.val)))
  hash_node := fun l r => .ok (digArr (H.node (dig l) (dig r)))
  hash_leaf := fun r u b => .ok (digArr (H.leaf (dig r) u.val (Rust.nats b.val)))
  hash_root := fun b t => .ok (digArr (H.root (Rust.nats b.val) (dig t)))
  hash_capsules := fun b => .ok (digArr (H.capsules (Rust.nats b.val)))
  hash_run := fun c b => .ok (digArr (H.run (dig c) (Rust.nats b.val)))
  hash_counted := fun c b => .ok (digArr (H.counted (dig c) (Rust.nats b.val)))
  hash_listed := fun c b => .ok (digArr (H.listed (dig c) (Rust.nats b.val)))
  hash_process := fun j x y c => .ok (keyArr (H.process j.val (wide x) (key y) (dig c)))
  hash_draw_key := fun s j c a i => .ok (keyArr (H.drawKey (key s) j.val (dig c) a.val i.val))
  hash_draw_wide := fun s j c a i => .ok (wideArr (H.drawWide (key s) j.val (dig c) a.val i.val))
  hash_draw_values := fun s j c a i n => .ok (vec ((H.drawValues (key s) j.val (dig c) a.val i.val n.val).map word))
  hash_key := fun r u j h s => .ok (keyArr (H.key (dig r) u.val j.val h.val (key s)))
  hash_pad := fun r u j h s n => .ok (vec ((H.pad (dig r) u.val j.val h.val (key s) n.val).map word))
  hash_stream := fun r a i j s n => .ok (vec ((H.stream (dig r) a.val i.val j.val (key s) n.val).map word))
  hash_weigh := fun r a i d n => .ok (vec ((H.weigh (dig r) a.val i.val (d.val.map dig) n.val).map word)) }

end Outside

theorem ext_exists : ExtExists := by
  intro X base hb
  refine ⟨Outside.withHashes X, fun H hl => ?_⟩
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, hn⟩ := hl
  obtain ⟨⟨-, -, sg, vf⟩, -, -, -, -, -, -, -, -, -, -, -, -, k1, k2, k3, k4, k5, k6, k7⟩ := hb
  rw [← e1] at sg; rw [← e2] at vf; rw [← e3] at k1; rw [← e4] at k2; rw [← e5] at k3; rw [← e5, ← e6] at k4
  rw [← e4, ← e7] at k5; rw [← e8] at k6; rw [← e9] at k7
  exact ⟨⟨fun _ => (spec_ok _).2 (Games.dig_digArr _), fun _ _ _ => (spec_ok _).2 (Games.dig_digArr _), sg, vf⟩,
    ⟨fun _ _ => (spec_ok _).2 (Games.dig_digArr _), fun _ _ _ => (spec_ok _).2 (Games.dig_digArr _),
      fun _ _ => (spec_ok _).2 (Games.dig_digArr _), fun _ => (spec_ok _).2 (Games.dig_digArr _)⟩,
    fun _ _ => (spec_ok _).2 (Games.dig_digArr _), fun _ _ => (spec_ok _).2 (Games.dig_digArr _),
    fun _ _ => (spec_ok _).2 (Games.dig_digArr _), fun _ _ _ _ => (spec_ok _).2 (Games.key_keyArr _),
    fun _ _ _ _ _ => (spec_ok _).2 (Games.key_keyArr _), fun _ _ _ _ _ => (spec_ok _).2 (Outside.wide_wideArr _),
    fun _ _ _ _ _ n _ => Outside.gives _ n ((hn n.val).1 ..), fun _ _ _ _ _ => (spec_ok _).2 (Games.key_keyArr _),
    fun _ _ _ _ _ n _ => Outside.gives _ n ((hn n.val).2.1 ..), fun _ _ _ _ _ n _ => Outside.gives _ n ((hn n.val).2.2.1 ..),
    fun _ _ _ _ n _ => Outside.gives _ n ((hn n.val).2.2.2 ..), k1, k2, k3, k4, k5, k6, k7⟩

end Refine.Seed.SessionTop.Proof

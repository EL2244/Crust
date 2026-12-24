import Refine.GlazeSamples.Statement.Honest
import Refine.GlazeSamples.Proof.Tags.Clears
import Refine.GlazeSamples.Proof.Bytes
/-! # An honest column -/
namespace Refine.GlazeSamples.Tags

theorem honest : Honest := fun k hk n os er lt dt lk w d hd v hv hl he => by
  intro c t
  have : NeZero k.p := ⟨fun e => by have := (cells hk).1; rw [e, q2_val] at this; norm_num at this⟩
  have h1 := clears k hk n (fun v => lt v + dt v) (fun v => (c v).2) (fun u _ => by
    obtain ⟨-, -, a, b⟩ := Packed.claim.2.2 k hk (os u) (w u) (er u)
    exact abs_le.2 ⟨a, b.le⟩) v hv
  rw [rounds k hk (os v) ((w v).val : ℤ) (er v) (c v).1 (c v).2 (lt v) (dt v) d (lk v) t
    (by simp only [c, Packed.committed, centre]; rw [add_sub_cancel]; exact Int.mod_modEq _ _) hl hd he h1]
  simp

end Refine.GlazeSamples.Tags

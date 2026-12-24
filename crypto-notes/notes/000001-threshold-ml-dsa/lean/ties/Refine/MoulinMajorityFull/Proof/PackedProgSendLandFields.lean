import Refine.MoulinMajorityFull.Proof.PackedProgSendLandCtx
open Common
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical MoulinMajority
variable {G : Setup} {t : MoulinMajority.Task G} {seat keeps : Bool} {V V' : Dealt} {vq : ℕ → Fq} {cov : ℕ → Moulin.Fp}
  {γ : ℕ → Broadcast G} {n : ℕ} {mw ms : Prog} {c c' : packed.program.Packed}
  {to_s to_w clear : Slice field.Fp} {reads : Slice (alloc.vec.Vec field.Fp)}
  {c0 : packed.program.Packed} {ms0 : Prog} {r : packed.program.Packed} {p : program.Program}
  {vals : List field.Fp} {latV : alloc.vec.Vec (packed.program.Ends × Usize × Usize × Usize)}
  {clV rdV : alloc.vec.Vec (Usize × alloc.vec.Vec field.Fp)}
  {x : alloc.vec.Vec (Usize × packed.reveal.Reveal × packed.program.Ends)} {i2 : Usize}
  {v5 : alloc.vec.Vec (secret.Secret (alloc.vec.Vec field.Fp))}

theorem LandCtx.fields (H : LandCtx t seat keeps V V' vq cov γ n mw ms c c' to_s to_w clear reads c0 ms0 r p vals latV clV rdV x i2 v5) :
    c'.layout = c0.layout ∧ c'.covers = c0.covers ∧ c'.kept_q = c0.kept_q ∧ c'.kept = c0.kept ∧ c'.zeros = c.zeros ∧
      c'.ties = c0.ties ∧ c'.served = c0.served ∧ c'.named = c0.named ∧ c'.next = c.next ∧ c'.in_transit = x ∧
      c'.places = i2 ∧ c'.clear = clV ∧ c'.reads = rdV ∧ c'.closed = c0.closed ∧ c'.wide = r.wide ∧
      c'.summed = r.summed ∧ c'.delta = r.delta ∧ c'.outs = r.outs ∧ c'.outputs = r.outputs ∧
      c.wide = c0.wide ∧ c.reveals = c0.reveals ∧ c.places = c0.places ∧ c.given = c0.given ∧ c.given_kept = c0.given_kept ∧
      c.clear = c0.clear ∧ c.reads = c0.reads ∧ c.outputs = c0.outputs ∧ c.outs = c0.outs ∧ c.named = c0.named ∧
      c.delta = c0.delta ∧ r.reveals = c.reveals ∧ r.given = c.given ∧ r.given_kept = c.given_kept := by
  have ho := H.out
  have hr := H.later.rest
  have hc := H.hcs
  clear H
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22⟩ := c'
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22⟩ := r
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22⟩ := c
  simp only [packed.program.Packed.mk.injEq] at ho hr hc
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, -, -, -, rfl, rfl, rfl, rfl, rfl, rfl⟩ := ho
  obtain ⟨-, -, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, -, rfl, -, rfl, -, rfl⟩ := hr
  obtain ⟨rfl, -, rfl, rfl, rfl, rfl, -, rfl, rfl, rfl, -, -, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hc
  simp
end Refine.MoulinMajorityFull.Packed

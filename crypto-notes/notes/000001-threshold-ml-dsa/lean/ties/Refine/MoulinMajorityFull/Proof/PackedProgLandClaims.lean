import Refine.MoulinMajorityFull.Proof.PackedProgLandClaimsBase
import Refine.MoulinMajorityFull.Proof.PackedProgSendLandCtx
open Common MoulinMajority.Packed
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Classical MoulinMajority
variable {G : Setup} {t : MoulinMajority.Task G}

theorem LandCtx.landedClaimsPost {seat keeps : Bool} {V V' : Dealt} {vq : ℕ → Fq} {cov : ℕ → Moulin.Fp}
    {γ : ℕ → Broadcast G} {n : ℕ} {mw ms : Prog} {c c' : packed.program.Packed} {to_s to_w clear : Slice field.Fp}
    {reads : Slice (alloc.vec.Vec field.Fp)} {c0 : packed.program.Packed} {ms0 : Prog}
    {r : packed.program.Packed} {p : program.Program} {vals : List field.Fp}
    {latV : alloc.vec.Vec (packed.program.Ends × Usize × Usize × Usize)}
    {clV rdV : alloc.vec.Vec (Usize × alloc.vec.Vec field.Fp)}
    {x : alloc.vec.Vec (Usize × packed.reveal.Reveal × packed.program.Ends)} {i2 : Usize}
    {v5 : alloc.vec.Vec (secret.Secret (alloc.vec.Vec field.Fp))}
    (ctx : LandCtx t seat keeps V V' vq cov γ n mw ms c c' to_s to_w clear reads c0 ms0 r p vals latV clV rdV x i2 v5)
    (hev : ∀ e, 3 ≤ e → e ≤ n → (showsAt t (γ 3) e).map (evalP V') = (showsAt t (γ 3) e).map (evalP V)) :
    ∀ ys, ((landW t seat V' (γ 3) n mw).board ((landW t seat V' (γ 3) n mw).path ys)).take (landW t seat V' (γ 3) n mw).landed =
      (List.range' 3 (n + 1 - 3)).flatMap fun e => (showsAt t (γ 3) e).map (evalP V') := by
  intro ys
  have h3 : 3 ≤ n := ctx.hI0.round.1
  have hfc := ctx.hI0.wide.2.1.claims
  set vals' := (List.range (openedIn t n)).map (landedAt t V' (γ 3) n) with hvd
  set ys' : ℕ → Moulin.Fp := fun i => if i < vals'.length then vals'.getD i 0 else ys (i - vals'.length) with hys'
  have hm1b : ∀ P, (mw.land vals').board P = mw.board P := fun P => rfl
  have hm1p : (mw.land vals').path ys = mw.path ys' := path_land mw vals' ys
  have hfc1 : ∀ cw ∈ (mw.land vals').claims, (∀ q ∈ cw.pairs, q.1 < (mw.land vals').wires ∧ q.2 < (mw.land vals').wires) ∧
      ∀ w ∈ cw.add, w < (mw.land vals').wires := fun cw hcw => by
    have := hfc cw hcw
    exact ⟨fun q hq => this.1 q hq, fun w hw => this.2 w hw⟩
  have hkey : ((landW t seat V' (γ 3) n mw).board ((landW t seat V' (γ 3) n mw).path ys)).take
      (landW t seat V' (γ 3) n mw).landed = (mw.board (mw.path ys')).take mw.count := by
    have e1 : ∀ k f, ((mw.land vals').node k f false).2.path ys = (mw.land vals').path ys := fun _ _ => rfl
    have e2 : ∀ k f, ((mw.land vals').node k f false).2.landed = (mw.land vals').landed := fun _ _ => rfl
    have e3 : ((mw.land vals').board ((mw.land vals').path ys)).take (mw.land vals').landed =
        (mw.board (mw.path ys')).take mw.count := by rw [hm1b, hm1p]; rfl
    have hlw : landW t seat V' (γ 3) n mw = if n = 3 then ((mw.land vals').given (roots t)
        (if seat then (List.range (roots t)).map (fun j => V' false (place t false 3 + roots t + j)) else [])).2
        else mw.land vals' := rfl
    rw [hlw]
    split_ifs <;> first | exact e3 | (simp only [Prog.given]; rw [board_node hfc1]; exact e3)
  rw [hkey, ctx.hB0.count, List.take_add, ctx.hI0.landedClaims ys']
  have hd := ctx.hB0.claims ys'
  have hlen : (List.drop mw.landed (mw.board (mw.path ys'))).length = openedIn t n := by
    simp only [List.length_drop, Prog.board, List.length_map]
    have := ctx.hB0.count; simp only [Prog.count] at this; omega
  rw [List.take_of_length_le (by omega), hd]
  rw [show n + 1 - 3 = (n - 3) + 1 by omega, List.range'_concat, List.flatMap_append, List.flatMap_singleton,
    show 3 + 1 * (n - 3) = n by omega, hev n h3 le_rfl]
  congr 1
  refine List.flatMap_congr fun e he => ?_
  rw [List.mem_range'] at he
  exact (hev e (by omega) (by omega)).symm
end Refine.MoulinMajorityFull.Packed

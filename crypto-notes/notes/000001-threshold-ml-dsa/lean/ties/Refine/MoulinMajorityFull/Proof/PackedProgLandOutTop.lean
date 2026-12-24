import Refine.MoulinMajorityFull.Proof.PackedProgLandOutWKC
import Refine.MoulinMajorityFull.Proof.PackedProgLandOutWMix
import Refine.MoulinMajorityFull.Proof.PackedProgLandOutWords
import Refine.MoulinMajorityFull.Proof.PackedProgSendLandIsB
open Common
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical MoulinMajority
variable {G : Setup} {t : MoulinMajority.Task G} {seat keeps : Bool} {V V' : Dealt} {vq : ℕ → Fq} {cov : ℕ → Moulin.Fp}
  {γ : ℕ → Broadcast G} {n : ℕ} {mw ms : Prog} {c c' : packed.program.Packed} {to_s to_w clear : Slice field.Fp}
  {reads : Slice (alloc.vec.Vec field.Fp)} {c0 : packed.program.Packed} {ms0 : Prog}
  {r : packed.program.Packed} {p : program.Program} {vals : List field.Fp}
  {latV : alloc.vec.Vec (packed.program.Ends × Usize × Usize × Usize)}
  {clV rdV : alloc.vec.Vec (Usize × alloc.vec.Vec field.Fp)}
  {x : alloc.vec.Vec (Usize × packed.reveal.Reveal × packed.program.Ends)} {i2 : Usize}
  {v5 : alloc.vec.Vec (secret.Secret (alloc.vec.Vec field.Fp))}

theorem LandCtx.newWords
    (ctx : LandCtx t seat keeps V V' vq cov γ n mw ms c c' to_s to_w clear reads c0 ms0 r p vals latV clV rdV x i2 v5)
    {j : ℕ} (hj : j < c.in_transit.val.length) :
    wordsP (r.outputs.val.getD (c0.reveals.val.length + j) default) =
      if seat = false ∨ (keeps = false ∧ ((c.in_transit.val[j]).2.1.kind = .Nx ∨ (c.in_transit.val[j]).2.1.kind = .Tie)) then []
      else outsOf t V' γ (c.in_transit.val[j]).2.1.kind n (flat ((c.in_transit.val.map (·.2.1)).take j)).length
        (c.in_transit.val[j]).2.1.covers.val.length := by
  rcases hE : (c.in_transit.val[j]).2.2 with _ | _ | m | _ | q | q
  · exact ctx.wordsRoots hj hE
  · exact ctx.wordsLands hj hE
  · exact ctx.wordsMixed hj hE
  · exact ctx.wordsBits hj hE
  · exact ctx.wordsKept hj hE
  · exact ctx.wordsClear hj hE

theorem LandCtx.outputsPost
    (ctx : LandCtx t seat keeps V V' vq cov γ n mw ms c c' to_s to_w clear reads c0 ms0 r p vals latV clV rdV x i2 v5) :
    c'.outputs.val.length = c'.reveals.val.length ∧ ∀ i < c'.reveals.val.length,
      wordsP (c'.outputs.val.getD i default) = match (placed 0 c'.reveals.val)[i]? with
        | none => []
        | some (p, s) => if seat = false ∨ (keeps = false ∧ (s.kind = .Nx ∨ s.kind = .Tie)) then []
            else outsOf t V' γ s.kind (roundAt t p).1 (roundAt t p).2 s.covers.val.length := by
  have I := ctx.hI0
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hop, -, cS, -, -, -, -, -, hco, -, -, -, rS, -⟩ := ctx.fields
  have hsh : c'.reveals.val = c0.reveals.val ++ c.in_transit.val.map (·.2.1) := by rw [ctx.shows, rS, cS]
  have hflat0 : (flat c0.reveals.val).length = placesTo t n := by
    rw [I.shows, roundsTo_eq, List.length_map, ← placesTo_eq]
  have hlenR : r.outputs.val.length = c0.reveals.val.length + c.in_transit.val.length := by
    rw [ctx.later.outputs.1]; simp [ctx.v5_eq, hco, I.outputs.1]
  refine ⟨by rw [hop, hlenR, hsh]; simp, fun i hi => ?_⟩
  rw [hop, hsh, placed_append, hflat0, Nat.zero_add]
  rw [hsh] at hi
  simp only [List.length_append, List.length_map] at hi
  rcases Nat.lt_or_ge i c0.reveals.val.length with h1 | h1
  · rw [List.getElem?_append_left (by rw [placed_len 0 c0.reveals.val]; exact h1)]
    exact ctx.oldWords h1
  · obtain ⟨j, rfl⟩ : ∃ j, i = c0.reveals.val.length + j := ⟨i - c0.reveals.val.length, by omega⟩
    have hj : j < c.in_transit.val.length := by omega
    rw [List.getElem?_append_right (by rw [placed_len 0 c0.reveals.val]; omega), placed_len 0 c0.reveals.val, Nat.add_sub_cancel_left]
    have hjl : j < (c.in_transit.val.map (·.2.1)).length := by simpa using hj
    rw [List.getElem?_eq_getElem (by rw [placed_len]; exact hjl)]
    have hpa := placed_at (placesTo t n) _ hjl
    have hsn : ((placed (placesTo t n) (c.in_transit.val.map (·.2.1)))[j]'(by rw [placed_len]; exact hjl)).2 = c.in_transit.val[j].2.1 := by
      have := List.getElem_of_eq (placed_snd_w (placesTo t n) (c.in_transit.val.map (·.2.1))) (i := j) (by rw [List.length_map, placed_len]; exact hjl)
      simpa using this
    have hwithin : (flat ((c.in_transit.val.map (·.2.1)).take j)).length < Packed.openedIn t n := by
      have := flat_take_le (c.in_transit.val.map (·.2.1)) (j + 1)
      rw [flat_take_succ _ hjl, ctx.hflat, (sides_round I.okT (γ 3) I.round.1 ctx.hn).2] at this
      have hpos := ctx.hpos _ (List.getElem_mem hj)
      simp at this; omega
    simp only [hsn, hpa]
    rw [roundAt_eq I.round.1 ctx.hn hwithin]
    exact ctx.newWords hj
end Refine.MoulinMajorityFull.Packed

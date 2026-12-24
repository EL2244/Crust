import Refine.MoulinMajorityFull.Proof.PackedProgSendLandIsC
open Common MoulinMajority.Packed
open moulin_majority_full moulin_majority_full.packed.reveal
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical MoulinMajority
variable {G : Setup} {t : MoulinMajority.Task G} {seat keeps : Bool} {V V' : Dealt} {vq : ℕ → Fq} {cov : ℕ → Moulin.Fp}
  {γ : ℕ → Broadcast G} {n : ℕ} {mw ms : Prog} {c c' : packed.program.Packed}
  {to_s to_w clear : Slice field.Fp} {reads : Slice (alloc.vec.Vec field.Fp)}
  {c0 : packed.program.Packed} {ms0 : Prog} {r : packed.program.Packed} {p : program.Program}
  {vals : List field.Fp} {latV : alloc.vec.Vec (packed.program.Ends × Usize × Usize × Usize)}
  {clV rdV : alloc.vec.Vec (Usize × alloc.vec.Vec field.Fp)}
  {x : alloc.vec.Vec (Usize × Reveal × packed.program.Ends)} {i2 : Usize}
  {v5 : alloc.vec.Vec (secret.Secret (alloc.vec.Vec field.Fp))}

theorem LandCtx.isInWide (H : LandCtx t seat keeps V V' vq cov γ n mw ms c c' to_s to_w clear reads c0 ms0 r p vals latV clV rdV x i2 v5) :
    ∀ e ∈ c'.named.val, 0 < e.2.1.covers.val.length ∧ e.1.val + e.2.1.covers.val.length ≤ (landW t seat V' (γ 3) n mw).count := by
  obtain ⟨-, -, -, -, -, -, -, fN, -⟩ := H.fields
  rw [fN, (landW_places (t := t) V' (γ 3) seat n mw).2.2.1]
  exact H.hI0.inWide

theorem LandCtx.isWithin (H : LandCtx t seat keeps V V' vq cov γ n mw ms c c' to_s to_w clear reads c0 ms0 r p vals latV clV rdV x i2 v5) :
    ∀ q ∈ placed 0 c'.reveals.val, (roundAt t q.1).2 + q.2.covers.val.length ≤ openedIn t (roundAt t q.1).1 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, cS, -, -, -, -, -, -, -, -, -, rS, -, -⟩ := H.fields
  have I := H.hI0
  have hsh : (flat c0.reveals.val).length = placesTo t n := by rw [I.shows, roundsTo_length]
  rw [H.shows, rS, cS, placed_append, Nat.zero_add, hsh]
  intro q hq
  rcases List.mem_append.1 hq with hq | hq
  · exact I.within q hq
  · generalize hLd : c.in_transit.val.map (fun e : Usize × Reveal × packed.program.Ends => e.2.1) = L at hq
    have hflat : flat L = opensIn t (γ 3) n := by rw [← hLd]; exact H.hflat
    have hposL : ∀ s ∈ L, 0 < s.covers.val.length := by
      rw [← hLd]; intro s hs; obtain ⟨e, he, rfl⟩ := List.mem_map.1 hs; exact H.hpos e he
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
    have hl : i < L.length := by rw [← placed_len (placesTo t n)]; exact hi
    rw [placed_at _ _ hl]
    have hlt : (flat (L.take i)).length + (L[i]).covers.val.length ≤ openedIn t n := by
      have := flat_take_le L (i + 1)
      rw [flat_take_succ _ hl, hflat, (sides_round I.okT (γ 3) I.round.1 H.hn).2] at this
      simpa using this
    have hpos := hposL _ (List.getElem_mem hl)
    have hsnd : ((placed (placesTo t n) L)[i]).2 = L[i] := by
      have := List.getElem_of_eq (placed_snd_w (placesTo t n) L) (by simpa using hi)
      simpa using this
    rw [hsnd, roundAt_eq I.round.1 H.hn (by omega)]
    exact hlt

theorem LandCtx.isOk (H : LandCtx t seat keeps V V' vq cov γ n mw ms c c' to_s to_w clear reads c0 ms0 r p vals latV clV rdV x i2 v5) :
    (OkP c'.given ∧ OkP c'.given_kept ∧ ∀ o ∈ c'.outputs.val, OkP o) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, fOp, -, -, -, cG, cGk, -, -, cOp, -, -, -, -, rG, rGk⟩ := H.fields
  have I := H.hI0
  refine ⟨?_, ?_, ?_⟩
  · intro y hy; rw [H.given, rG, cG] at hy
    rcases List.mem_append.1 hy with hy | hy
    · exact I.ok.1 y hy
    · exact H.ho.1 y hy
  · intro y hy; rw [H.givenKept, rGk, cGk] at hy
    rcases List.mem_append.1 hy with hy | hy
    · exact I.ok.2.1 y hy
    · exact H.ho.2.1 y hy
  · rw [fOp]
    refine H.later.ok fun o ho => ?_
    change o ∈ v5.val at ho
    rw [H.v5_eq] at ho
    rcases List.mem_append.1 ho with ho | ho
    · rw [cOp] at ho; exact I.ok.2.2 o ho
    · rw [List.eq_of_mem_replicate ho]; intro y hy; simp [alloc.vec.Vec.new] at hy
end Refine.MoulinMajorityFull.Packed

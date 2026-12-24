import Refine.MoulinMajorityFull.Proof.PackedProgSendLandIsB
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

theorem given_run {V V' : Dealt} (b : Bool) {n : ℕ} (h3 : 3 ≤ n) (hV : Agrees t n V V') :
    (List.range (place t b n - place t b 3)).map (fun g => V b (place t b 3 + g)) ++
      (List.range (gives t b n)).map (fun g => V' b (place t b n + g)) =
      (List.range (place t b (n + 1) - place t b 3)).map (fun g => V' b (place t b 3 + g)) := by
  have hm : place t b 3 ≤ place t b n := Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 h3)
  rw [place_succ b n, show place t b n + gives t b n - place t b 3 =
    (place t b n - place t b 3) + gives t b n by omega, List.range_add, List.map_append, List.map_map]
  congr 1
  · refine List.map_congr_left fun g hg => (hV b _ ?_).symm
    have := List.mem_range.1 hg; omega
  · refine List.map_congr_left fun g _ => ?_
    simp only [Function.comp_apply]; congr 1; omega

theorem LandCtx.isGiven (H : LandCtx t seat keeps V V' vq cov γ n mw ms c c' to_s to_w clear reads c0 ms0 r p vals latV clV rdV x i2 v5) :
    wordsP c'.given = (if seat then (List.range (place t false (n + 1) - place t false 3)).map
      (fun g => V' false (place t false 3 + g)) else []) ∧
    wordsP c'.given_kept = (if keeps then (List.range (place t true (n + 1) - place t true 3)).map
      (fun g => V' true (place t true 3 + g)) else []) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, cG, cGk, -, -, -, -, -, -, -, rG, rGk⟩ := H.fields
  have I := H.hI0
  unfold wordsP
  rw [H.given, H.givenKept, rG, rGk, cG, cGk, List.map_append, List.map_append, H.hs, H.hk]
  have g1 := I.given.1; have g2 := I.given.2
  unfold wordsP at g1 g2
  rw [g1, g2]
  constructor
  · cases seat
    · simp
    · simp only [if_true]; exact given_run false I.round.1 H.hV
  · cases keeps
    · simp
    · simp only [if_true]; exact given_run true I.round.1 H.hV

theorem roundsTo_length (r : Broadcast G) (n : ℕ) : (roundsTo t r n).length = placesTo t n := by
  rw [placesTo_eq]; simp [roundsTo, valuesTo, opensIn, List.length_flatMap]

theorem lfold_rd_nil (k : ℕ) (toS clr : List field.Fp) (cl rd : List (ℕ × List field.Fp))
    (F : List (ℕ × ℕ × packed.program.Ends)) : ∀ j, (lfold k toS clr [] (cl, rd, 0, 0, 0, 0, [], []) F j).2.1 = rd := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [lfold]
    generalize lfold k toS clr [] (cl, rd, 0, 0, 0, 0, [], []) F j = st at ih
    obtain ⟨a, b, s, w, c, tot, vals, lat⟩ := st
    obtain ⟨pl, n, e⟩ := F.getD j (0, 0, .Receives)
    simp only at ih
    cases e <;> simp [lstep, ih]

theorem LandCtx.isReads (H : LandCtx t seat keeps V V' vq cov γ n mw ms c c' to_s to_w clear reads c0 ms0 r p vals latV clV rdV x i2 v5) :
    (seat = true → c'.reads.val = []) ∧ c'.reads.val.length ≤ c'.reveals.val.length := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, fR, -, -, -, -, -, -, -, cS, -, -, -, -, cR, -, -, -, -, rS, -, -⟩ := H.fields
  have I := H.hI0
  have hrd := H.rds
  have hl := (lfold_lists c.layout.k.val to_s.val clear.val (reads.val.map (·.val)) (c.clear.val.map (fun e => (e.1.val, e.2.val)))
    (c.reads.val.map (fun e => (e.1.val, e.2.val))) (sendOf c.in_transit.val) c.in_transit.val.length).2
  unfold landFold at hrd
  rw [fR]
  constructor
  · intro hs
    have e := H.hr hs
    have hm : (reads.val.map (·.val)) = [] := by rw [e]; rfl
    rw [hm, lfold_rd_nil] at hrd
    have : c.reads.val = [] := by rw [cR]; exact I.reads.1 hs
    rw [this] at hrd
    simpa using hrd
  · have := congrArg List.length hrd
    simp only [List.length_map] at this hl
    rw [H.shows, rS, List.length_append, List.length_map]
    have := I.reads.2; rw [← cR, ← cS] at this
    omega

theorem flying_placed {F : List (Usize × Reveal × packed.program.Ends)} {p0 : ℕ}
    (hplc : F.map (·.1.val) = (placed p0 (F.map (·.2.1))).map (·.1)) :
    F.map (fun e => (e.1.val, e.2.1)) = placed p0 (F.map (·.2.1)) := by
  apply pairs_ext
  · rw [List.map_map]; exact hplc
  · rw [List.map_map, placed_snd_w]; rfl

theorem LandCtx.isBoarded (H : LandCtx t seat keeps V V' vq cov γ n mw ms c c' to_s to_w clear reads c0 ms0 r p vals latV clV rdV x i2 v5) :
    (c'.named.val.take c'.next.val).map (fun e => (e.1.val, e.2.1)) =
      (placed 0 c'.reveals.val).filter fun p => p.2.kind ∈ [.Square, .Mixed, .Nx, .Tie] := by
  obtain ⟨-, -, -, -, -, -, -, fN, fNx, -, -, -, -, -, -, -, -, -, -, -, cS, -, -, -, -, -, -, -, -, -, rS, -, -⟩ := H.fields
  have I := H.hI0
  have hle : c0.next.val ≤ c.next.val := by
    by_contra hlt
    have hi : c.next.val < c0.named.val.length := by have := I.named.1; omega
    have h1 := I.named.2.2.2.1 (c0.named.val[c.next.val]) (List.mem_take_iff_getElem.2 ⟨c.next.val, by simp; omega, rfl⟩)
    have h2 := H.haft c.next.val le_rfl _ (List.getElem?_eq_getElem hi)
    rw [I.places.1] at h1; omega
  have hsh : (flat c0.reveals.val).length = placesTo t n := by rw [I.shows, roundsTo_length]
  rw [fN, fNx, H.shows, rS, cS, placed_append, List.filter_append, Nat.zero_add, hsh]
  rw [← List.take_append_drop c0.next.val (c0.named.val.take c.next.val), List.take_take, Nat.min_eq_left hle,
    List.map_append, I.boarded, H.hcons, ← flying_placed H.hplc, List.filter_map]
  rfl
end Refine.MoulinMajorityFull.Packed

import Refine.GlazeLasting.Proof.Coin
import Refine.GlazeProof.Proof.Runs
/-! # The premises on layout, program and lanes can be met -/
noncomputable section
namespace Refine.GlazeLasting.Coin
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting
open Glaze (F Words64 firstKept draws)

/-- One block of ten attempts, two groups, a chain of 13 bits and the comb of 128 points. -/
def small : Layout := ⟨10, 1, 2, 13, 7, false⟩
theorem small_masks : small.masks = 34 := by decide +kernel
theorem small_fits : small.Fits := by
  unfold Layout.Fits
  rw [Layout.used_eq, Layout.squares, small_masks]
  simp [small, Layout.coins, Layout.sources]
theorem small_of : Layout.of 10 1 2 13 128 false = some small := if_pos ⟨.inl rfl, small_fits⟩
theorem draws_some {α : Type} {d : ℕ → Option (α × ℕ)} (h : ∀ i, (d i).isSome) (n i) : (draws d n i).isSome := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨p, e⟩ := Option.isSome_iff_exists.1 ih
    obtain ⟨q, e'⟩ := Option.isSome_iff_exists.1 (h p.2)
    simp [draws, e, e']
theorem ones (i) : Mldsa.read (fun _ => 1) i 6 = List.replicate 6 1 := by simp [Mldsa.read]
theorem kept_some {α : Type} {keep : Common.Bytes → Option α} (h : (keep (List.replicate 6 1)).isSome) (i) : (firstKept 6 keep (fun _ => 1) i).isSome := by
  obtain ⟨v, e⟩ := Option.isSome_iff_exists.1 h
  rw [Glaze.firstKept_first (v := v) (by rw [ones, e])]; rfl
theorem words_some (L view l) : (words (fun _ _ _ => 1) L view l).isSome := by
  have n : number (List.replicate 6 (1 : Fin 256)) % 2 ^ 44 = 1103823438081 := by decide +kernel
  have a : ∀ i, (Glaze.Argument.sample (fun _ => 1) i).isSome := kept_some (by rw [n, if_pos (by decide +kernel)]; rfl)
  have b : ∀ i, (nonzero (fun _ => 1) i).isSome := kept_some (by
    dsimp only
    rw [dif_pos (by rw [n]; exact ⟨by decide +kernel, (by decide +kernel : ((1103823438081 : ℕ) : ZMod 16476570255361) ≠ 0)⟩)]; rfl)
  obtain ⟨p, e⟩ := Option.isSome_iff_exists.1 (draws_some a (L.masks + 1) 0)
  obtain ⟨q, e'⟩ := Option.isSome_iff_exists.1 (draws_some b L.sources p.2)
  have s : Glaze.stream (fun _ _ _ => 1) "glaze-lasting/lane" [view, le 1 l] = fun _ => 1 := rfl
  simp only [words, s, e, e', Option.bind_eq_bind, Option.bind_some]; rfl

/-- **The premises can be met.** The code makes a layout and starts its program on some shares and opened squares, and under a chosen family of streams,
which is not cSHAKE256, the text has lanes for each coin, group, record and view. -/
theorem met (w : Words64) : (∃ l, layout.Layout.new 10#usize 1#usize 2#usize 13#usize 128#usize false = ok (some l) ∧ LayoutIs l small ∧
      ∀ [Ext], ∃ slots squares opened p s, program.Program.start l 5#u64 slots squares true opened = ok (.Ok p) ∧ ProgramIs p s ∧ s.L = small) ∧
    ∃ H, ∀ L far ρ k g view, (Lanes.of H L far ρ k g view).isSome := by
  refine ⟨?_, fun _ _ _ => 1, fun L far ρ k g view => ?_⟩
  · obtain ⟨r, e, h⟩ := spec_imp_exists ((Layout.claim w).new 10#usize 1#usize 2#usize 13#usize 128#usize false)
    rw [show Layout.of (10#usize).val (1#usize).val (2#usize).val (13#usize).val (128#usize).val false = some small from small_of] at h
    cases h with | some h => ?_
    refine ⟨_, e, h, ?_⟩
    intro _
    have big := usize_big
    let z : Slice U64 := Slice.from (List.replicate 16384 moulin_core.field.Fp.ZERO) (by rw [List.length_replicate]; omega)
    let o : Slice U64 := Slice.from (List.replicate 200 moulin_core.field.Fp.ONE) (by rw [List.length_replicate]; omega)
    have hz : MoulinUnaided.Wire.Holding z.val ((List.range 16384).map fun _ => (0 : F)) := by
      rw [show z.val = _ from Slice.from_val ..]; exact (Has.replicate word_zero).holding_map
    have ho : MoulinUnaided.Wire.Holding (⟨o⟩ : alloc.vec.Vec U64).val ((List.range 200).map fun _ => (1 : F)) := by
      rw [show (⟨o⟩ : alloc.vec.Vec U64).val = _ from Slice.from_val ..]; exact (Has.replicate word_one).holding_map
    have u : small.used ≤ ((List.range 16384).map fun _ => (0 : F)).length := by rw [List.length_map, List.length_range]; exact small_fits.used_le
    obtain ⟨r, e, h⟩ := spec_imp_exists (program_start 5#u64 true h (by decide) hz hz u u ho)
    unfold Program.start need at h
    rw [if_pos (by rw [List.length_map, List.length_range]; rfl), if_pos fun x hx => by
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx
      exact ⟨one_ne_zero, IsSquare.one⟩] at h
    cases r with
    | Ok p => exact ⟨z, z, _, p, _, e, h, rfl⟩
    | Err _ => exact h.elim
  · unfold Lanes.of
    obtain ⟨f, hf⟩ : ∃ f : ℕ → _, ∀ l, words (fun _ _ _ => 1) L view l = some (f l) :=
      ⟨fun l => (words _ L view l).get (words_some L view l), fun l => (Option.some_get _).symm⟩
    simp [hf, List.range_succ]
/-- **The premises on true values can be met**, on a layout that fits and for each far. -/
theorem honest_met (far : ℕ) : ∃ a q t : ℕ → F, small.Fits ∧ a small.one = 1 ∧ (∀ m < small.masks, a (small.one + 1 + m) = a (small.sources + m) ^ 2) ∧
    (∀ i < small.sources, a i ≠ 0 ∧ q i = a i ^ 2) ∧ ∀ j ≤ small.masks, t j = ((List.range (small.rounds + 1)).flatMap (small.opens far a q t))[j]! :=
  let ⟨t, h⟩ := Program.opened small far 1 1
  ⟨1, 1, t, small_fits, rfl, fun _ _ => (one_pow 2).symm, fun _ _ => ⟨one_ne_zero, (one_pow 2).symm⟩, h⟩

end Refine.GlazeLasting.Coin

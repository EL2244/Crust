import Refine.GlazeLevers.Proof.Program
import Refine.GlazeLevers.Proof.Coin.Honest
import Refine.GlazeLevers.Proof.Layout
import Refine.GlazeLevers.Proof.Chain
import Refine.GlazeLevers.Proof.Class
import Refine.GlazeLevers.Witness.Layout
import Refine.GlazeLasting.Witness.Coin
/-! # The premises on program and lanes can be met -/
noncomputable section
namespace Refine.GlazeLevers.Coin
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_levers
open Glaze (F Words64)
open GlazeLasting.Coin (Has word_one draws_some kept_some)
open Lay (small small_fits small_real)

theorem words_some (L view l) : (words (fun _ _ _ => 1) L view l).isSome := by
  have n : number (List.replicate 6 (1 : Fin 256)) % 2 ^ 44 = 1103823438081 := by decide +kernel
  have a : ∀ i, (Glaze.Argument.sample (fun _ => 1) i).isSome := kept_some (by rw [n, if_pos (by decide +kernel)]; rfl)
  have b : ∀ i, (GlazeLasting.nonzero (fun _ => 1) i).isSome := kept_some (by
    dsimp only
    rw [dif_pos (by rw [n]; exact ⟨by decide +kernel, (by decide +kernel : ((1103823438081 : ℕ) : ZMod 16476570255361) ≠ 0)⟩)]; rfl)
  obtain ⟨p, e⟩ := Option.isSome_iff_exists.1 (draws_some a (L.masks + 1) 0)
  obtain ⟨q, e'⟩ := Option.isSome_iff_exists.1 (draws_some b L.sources p.2)
  have s : Glaze.stream (fun _ _ _ => 1) "glaze-lasting/lane" [view, le 1 l] = fun _ => 1 := rfl
  simp only [words, s, e, e', Option.bind_eq_bind, Option.bind_some]; rfl

/-- **The premises can be met.** The code starts the program of block 1 of a layout on some shares and opened squares, and under a chosen family of streams,
which is not cSHAKE256, the text has lanes for each coin, group, record and view. -/
theorem met (w : Words64) : (∀ [Ext], ∃ l slots products opened p s, LayoutIs l small ∧
      program.Program.start l 5#u64 1#usize slots products true opened = ok (.Ok p) ∧ ProgramIs p s ∧ s.L = small ∧ s.block = 1) ∧
    ∃ H, ∀ L far ρ k g view, (Lanes.of H L far ρ k g view).isSome := by
  refine ⟨?_, fun _ _ _ => 1, fun L far ρ k g view => ?_⟩
  · intro _
    have : Class.Laws := Class.claim
    have K := Layout.claim w
    obtain ⟨l, -, h, -⟩ := Lay.met.2 K (Chain.claim w)
    have big := usize_big
    have ones (n : ℕ) (hn : n ≤ 2 ^ 20) : ∃ z : Slice U64, MoulinUnaided.Wire.Holding z.val ((List.range n).map fun _ => (1 : F)) :=
      ⟨Slice.from (List.replicate n moulin_core.field.Fp.ONE) (by rw [List.length_replicate]; omega), by
        rw [Slice.from_val]; exact (Has.replicate word_one).holding_map⟩
    obtain ⟨z, hz⟩ := ones (2 ^ 20) le_rfl
    obtain ⟨o, ho⟩ := ones 40 (by omega)
    have u : small.Holds ((List.range (2 ^ 20)).map fun _ => (1 : F)) ((List.range (2 ^ 20)).map fun _ => (1 : F)) := by
      have := (Lay.values_le small_fits).2.1; have := Lay.products_length small_fits
      unfold Layout.Holds; rw [List.length_map, List.length_range]; omega
    obtain ⟨r, e, k⟩ := spec_imp_exists (program_start w 5#u64 1#usize (opened := ⟨o⟩) true h (by decide) (by decide) hz hz u ho)
    unfold Program.start GlazeLasting.need at k
    rw [if_pos (by rw [List.length_map, List.length_range]; rfl), if_pos fun x hx => by
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx
      exact ⟨one_ne_zero, IsSquare.one⟩] at k
    cases r with
    | Ok p => exact ⟨l, z, z, _, p, _, h, e, k, rfl, rfl⟩
    | Err _ => exact k.elim
  · unfold Lanes.of
    obtain ⟨f, hf⟩ : ∃ f : ℕ → _, ∀ l, words (fun _ _ _ => 1) L view l = some (f l) :=
      ⟨fun l => (words _ L view l).get (words_some L view l), fun l => (Option.some_get _).symm⟩
    simp [hf, List.range_succ]
/-- **The premises on true values can be met**, on a layout that fits and for each far. -/
theorem honest_met (far : ℕ) : ∃ a q t : ℕ → F, small.Fits ∧ small.Real ∧ a small.one = 1 ∧ (∀ m < small.masks, a (small.one + 1 + m) = a (small.sources + m) ^ 2) ∧
    (∀ x < small.crosses.length, a (small.crossed + x) = a small.crosses[x]!.1 * a small.crosses[x]!.2.1) ∧
    (∀ i < small.sources, a i ≠ 0 ∧ q i = a i ^ 2) ∧ ∀ j ≤ small.masks, t j = (Program.run small far a q t)[j]! :=
  let ⟨t, h⟩ := Program.opened small ⟨small_fits, small_real.symm⟩ far 1 1
  ⟨1, 1, t, small_fits, small_real.symm, rfl, fun _ _ => (one_pow 2).symm, fun _ _ => (one_mul 1).symm, fun _ _ => ⟨one_ne_zero, (one_pow 2).symm⟩, h⟩

end Refine.GlazeLevers.Coin

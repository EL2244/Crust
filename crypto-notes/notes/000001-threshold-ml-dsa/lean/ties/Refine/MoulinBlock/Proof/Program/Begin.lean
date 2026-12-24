import Refine.MoulinUnaided.Proof.Program.Begin
import Refine.MoulinBlock.Proof.Program.Follow
/-! # The layout's answers, and the start of a program -/
noncomputable section
namespace Refine.MoulinBlock.Prog
open Refine.MoulinUnaided Refine.MoulinUnaided.Prog
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_mpc moulin_block Finset
open Classical _root_.Block.Joined.Layout
open _root_.MoulinBlock.Engine (Form Var)

variable {k : Kind} {h : Holder} {L : layout.Layout} {p p' : program.Program} {c d : ℕ} {V : View}
theorem place_div (x : Fin 728 × Moulin.Engine.Cell) : place k (.inr x) / 16384 = k.cts + x.1.val := by
  have := x.2.2; simp only [place]; omega
theorem mem_shownOf {x} : place k (.inr x) ∈ shownOf k ↔ x ∈ shownSlots k := by
  refine ⟨fun h => ?_, fun h => List.mem_map_of_mem h⟩
  obtain ⟨y, hy, e⟩ := List.mem_map.1 h
  have a := y.2.2; have b := x.2.2
  simp only [place] at e
  rwa [show x = y from Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))]
/-- The program has begun on the shares σ, which lack those of the products. -/
structure Began (k : Kind) (h : Holder) (L : layout.Layout) (σ : ℕ → Fp) (c : ℕ) (p : program.Program) : Prop where
  layout : p.layout = L
  holds : p.holds_shares = match h with | .party .. => true | .coordinator => false
  same : ∀ w, w < 16384 * k.cts ∨ w = oneOf k → baseOf k h w = σ w
  fresh : Fresh ⟨0, σ⟩ p
  size : size p ≤ c
variable [moulin_unaided.Ext]
theorem answers (a : LayoutIs L k.cts k.pairs (shownOf k)) (b : LaidOut k L) : Answers k L := by
  have len : L.pairs.val.length = k.pairs.length := by rw [← a.pairs_eq, List.length_map]
  have c := a.cts_eq
  refine ⟨b, ⟨(spec_ok _).2 c, (spec_ok _).2 (by simpa using len)⟩, c ▸ fresh_spec (c ▸ a.small.1),
    c ▸ len ▸ products_spec ⟨c ▸ a.small.1, len ▸ a.small.2⟩, fun j hj => ?_,
    spec_mono (shown_count_spec a) fun n e => by rw [e, shownOf, List.length_map], fun j hj => ?_, fun w x hx e => ?_,
    fun i n hn => ⟨held_spec a hn, held_count_spec a hn⟩⟩
  · unfold layout.Layout.pair
    rw [alloc.vec.Vec.index_slice_index]
    refine spec_mono (alloc.vec.Vec.index_usize_spec L.pairs j (by simpa [len] using hj)) fun y e => ?_
    rw [← a.pairs_eq, List.getElem?_map, List.getElem?_eq_getElem (len ▸ hj), e]
    simp
  · refine spec_mono (opened_in_spec a hj) fun r e => ?_
    rw [e]
    refine ⟨fun x hx => (a.nonempty x (List.mem_of_mem_filter hx)).1.le, ?_⟩
    rw [filter_ranges _ _ fun r hr => ⟨(a.nonempty r hr).1, (a.nonempty r hr).2.1⟩, a.ranges, shownOf, List.filter_map]
    refine congrArg _ (List.filter_congr fun x _ => ?_)
    simp only [Function.comp, place_div, Nat.add_left_cancel_iff]
  · refine spec_mono (shown_spec a ⟨by rw [e, place]; omega, e ▸ place_lt hx⟩) fun b hb => by rw [hb, e, mem_shownOf]
theorem begin_spec (a : LayoutIs L k.cts k.pairs (shownOf k)) (ha : L.attempts.val ≤ 1024) {fresh}
    (s : Starts k h fresh) : begin h L fresh ⦃ p => ∃ σ, Began k h L σ (2 ^ 25) p ⦄ := by
  have len : L.pairs.val.length = k.pairs.length := by rw [← a.pairs_eq, List.length_map]
  have small : L.ciphertexts.val ≤ 656 ∧ L.pairs.val.length ≤ 728 := ⟨a.cts_eq ▸ a.small.1, len ▸ a.small.2⟩
  have sz {p : program.Program} (e : p.layout = L) : oneAt p = oneOf k ∧ oneAt p + 1 ≤ 2 ^ 25 := by
    have := (e ▸ a).one; have := a.small; unfold oneOf; omega
  rcases h with ⟨σ, least⟩ | _
  · have f := Spans.fps s (by unfold oneOf; omega)
    rw [Nat.sub_zero, ← a.cts_eq] at f
    refine spec_mono (new_spec small ha 0 f least) fun p ⟨f, l, o, z⟩ => ⟨_, l, o, fun w hw => ?_, f, z ▸ (sz l).2⟩
    rw [a.cts_eq, (sz l).1, baseOf]
    rcases hw with hw | rfl
    · rw [if_pos hw, if_pos (by unfold oneOf; omega), Nat.zero_add]
    · rw [if_neg (lt_irrefl _), if_neg (by unfold oneOf; omega), if_pos rfl]
  · exact spec_mono (public_spec small 0) fun p ⟨f, l, o, z⟩ => ⟨_, l, o, fun _ _ => rfl, f, z ▸ (sz l).2⟩
end Refine.MoulinBlock.Prog

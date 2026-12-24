import Refine.MoulinUnaided.Proof.Program.Top
import Refine.MoulinBlock.Proof.Program.Batch
import Refine.MoulinBlock.Proof.Program.Tables
import Refine.MoulinBlock.Proof.Program.Outs
/-! # The claim on the program of a block -/
noncomputable section
namespace Refine.MoulinBlock.Prog
open Refine.MoulinUnaided Refine.MoulinUnaided.Prog
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_mpc moulin_block Finset
open Classical _root_.Block.Joined.Layout
open _root_.MoulinBlock.Engine (Form Var)

variable {k : Kind} {h : Holder} {L : layout.Layout} {p : program.Program} {c : ℕ} {σ : ℕ → Fp}
  {cells : Fin 728 → Moulin.Engine.Cell → Fp} {y : _root_.MoulinBlock.Engine.Signs}
/-- The view of a run from the slots that the engine opened, with nothing shown yet. -/
def view₀ (k : Kind) (r : Moulin.Proof.Row) (cells : Fin 728 → Moulin.Engine.Cell → Fp) (y : _root_.MoulinBlock.Engine.Signs) : View :=
  ⟨k, r, fun s => Function.uncurry cells ((placing k).at k (.sign s)), fun l p => (0 : Moulin.Engine.Coin) l (spotNo p), signsOf y, 0⟩
theorem mem_shownSlots {x} : x ∈ shownSlots k ↔ ∃ s, s.Uses k ∧ (placing k).at k (.sign s) = x := by
  unfold shownSlots
  rw [List.mem_filter, decide_eq_true_iff]
  exact and_iff_right (List.pair_mem_product.2 ⟨List.mem_finRange _, List.mem_finRange _⟩)
theorem shown_few : (shownOf k).length ≤ 728 * 16384 := by
  rw [shownOf, List.length_map]
  exact (List.length_filter_le ..).trans_eq ((List.length_product _ _).trans (by rw [List.length_finRange, List.length_finRange]))
attribute [local irreducible] shownSlots
theorem inside_shown {x} (hx : x ∈ shownSlots k) : Inside k (.inr x) := by
  obtain ⟨s, hs, rfl⟩ := mem_shownSlots.1 hx
  exact (place_at (x := .sign s) ⟨hs, hs⟩).2
theorem seen_first (r y) : Seen (view₀ k r cells y) 4 0 [first k cells] := by
  have len : (first k cells).length = (shownOf k).length := by simp only [first, shownOf, List.length_map]
  refine ⟨⟨?_, fun x hx => ?_, fun j l e => ?_, fun _ _ => rfl⟩, ?_, fun x hx => ?_⟩
  · rw [before_low le_rfl, List.flatten_singleton, List.length_map]; exact len
  · have mem : (placing k).at k (.sign x) ∈ shownSlots k := mem_shownSlots.2 ⟨x, hx, rfl⟩
    obtain ⟨i, hi⟩ := List.getElem?_of_mem mem
    refine ⟨i, by rw [shownOf, List.getElem?_map]; exact congrArg _ hi, ?_⟩
    rw [List.flatten_singleton, first, List.map_map, List.getD_eq_getElem?_getD, List.getElem?_map, hi]
    rfl
  · rw [before_low le_rfl] at e; cases e
  · rw [before_low le_rfl, List.flatten_singleton, first, List.map_map, List.map_nil, List.append_nil, shownOf, List.map_map]
    exact List.map_congr_left fun x _ => evF_one _
  · rw [List.flatten_singleton] at hx
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
    exact supp_one (inside_shown hz)
/-- The views and values that fit what the engine opened. -/
abbrev Fits₀ (k : Kind) (h : Holder) (r : Moulin.Proof.Row) (cells : Fin 728 → Moulin.Engine.Cell → Fp) (y : _root_.MoulinBlock.Engine.Signs) :=
  Fit (view₀ k r cells y) (baseOf k h) ([first k cells].flatten.map (·.2))
theorem fits₀ (hk : k = .block) (h r cells y) : Fits₀ k h r cells y (0, fun i => ([first k cells].flatten.map (·.2)).getD i 0) :=
  (seen_first r y).now.fit hk (by rw [show (view₀ k r cells y).k = .block from hk]; decide)

variable [moulin_unaided.Ext]
theorem products_taken (hk : k = .block) (a : Began k h L σ c p) (hL : LayoutIs L k.cts k.pairs (shownOf k)) (hc : c ≤ 2 ^ 25)
    {shares opened} (hp : Products k h shares opened cells) (r y) :
    p.take_products shares opened ⦃ p' => p'.layout = L ∧ ∀ x, Fits₀ k h r cells y x →
      St ((view₀ k r cells y).re x.1) ⟨x.2, baseOf k h⟩ p' [] 0 (2 ^ 27) ⦄ := by
  have hL' := a.layout ▸ hL
  have few := shown_few (k := k)
  have sz := a.size
  have key (x) (hx : Fits₀ k h r cells y x) := take_products_spec (a.fresh.vals (v' := x.2)) hL' (shares := shares) (opened := opened)
    (σ' := baseOf k h) (fun w hw => a.same w (hw.imp_right fun e => e.trans hL'.one)) ?_ ?_ (by unfold Room; omega)
  · refine spec_mono (spec_all (fits₀ hk h r cells y) key) fun p' hp' => ⟨?_, fun x hx => ?_⟩
    · exact (hp' _ (fits₀ hk h r cells y)).2.1.layout.trans a.layout
    obtain ⟨g, l, o, v, -, u, z⟩ := hp' x hx
    exact ⟨g, l.layout ▸ hL', o.trans (List.append_nil _).symm, fun b hb => absurd hb (u b), v, by omega⟩
  · rw [a.holds]
    rcases h with ⟨τ, least⟩ | _
    · have f := Spans.fps hp.2 le_rfl
      rw [show 16384 * (k.cts + k.pairs.length) - 16384 * k.cts = 16384 * k.pairs.length by omega] at f
      exact ⟨f.1, fun i hi => (f.2 i hi).congr (if_pos (by unfold oneOf; omega)).symm⟩
    · rfl
  · have f := words_iff.1 hp.1
    have e : [first k cells].flatten.map (·.2) = (shownSlots k).map fun x => cells x.1 x.2 := by
      rw [List.flatten_singleton, first, List.map_map]; rfl
    have hist := hx.hist
    rw [e] at hist
    rw [List.length_map] at f hist
    rw [shownOf, List.length_map]
    exact ⟨f.1, fun i hi => (f.2 i hi).congr (hist i hi).symm⟩

theorem programs : Programs := fun wide c => by
  obtain ⟨Inv, H⟩ := block_staged
  have hk : Kind.block = .block := rfl
  refine spec_mono (tables_new wide) fun ⟨c', pl, mx, _⟩ ⟨ec, hpl, hmx⟩ =>
    ⟨ec, answers hpl.layout hpl.laid, fun G params r hr h fresh s => ?_⟩
  refine spec_mono (begin_spec hpl.layout (hpl.laid.attempts.trans_le (by norm_num)) s) fun p ⟨σ, b⟩ => ⟨b.layout, fun shares opened cells hp => ?_⟩
  refine spec_mono (spec_all (P := fun _ : _root_.MoulinBlock.Engine.Signs => True) (i₀ := 0) trivial fun y _ =>
    products_taken hk b hpl.layout le_rfl hp r y) fun p' all toss => ?_
  generalize hy₀ : signsIn Wire.calls (Wire.coinOf toss) = y
  obtain ⟨lay, st⟩ := all y trivial
  have f₀ := fits₀ hk h r cells y
  refine spec_mono (spec_all f₀ fun x hx =>
    (H _ _ h.least hx.told (baseOf_one h)).1 pl mx toss p' params hpl hmx (hy₀ ▸ rfl) hr (st _ hx)) fun ⟨z, q⟩ hz => ?_
  rcases z with s | e
  swap
  · exact ⟨(hz _ f₀).1, if_neg (hz _ f₀).2⟩
  dsimp only
  rw [show rounds G r cells y = _ from if_pos (hz _ f₀).1]
  refine ⟨nofun, ?_⟩
  have := follows (V₀ := view₀ .block r cells y) (G := G) hk h (L := pl.layout) (Inv := Inv)
    (KeepsV := fun V R s p => program.BlockProgram.keep s p ⦃ y => LoadedAt V R h.least y.loaded ∧
      List.Forall₂ (AttemptAt V R h.least) y.attempts.val ((List.range 238).filter fun a => (V.taken (tn a)).isSome) ⦄)
    (Keeps := fun s p o => p.layout = pl.layout ∧ program.BlockProgram.keep s p ⦃ y => LoadedAs h o y.loaded ∧
      List.Forall₂ (AttemptAs h o) y.attempts.val (live o) ⦄)
    (fun s vals T => (H _ _ h.least T (baseOf_one h)).2) (fun s vals t p l kp => ⟨l, ?_⟩)
    8 4 0 _ s q rfl le_rfl (seen_first r y) (fun x hx => ⟨(hz x hx).2.1, (hz x hx).2.2.1⟩) (fun h => absurd h (lt_irrefl _))
    ((hz _ f₀).2.2.2.trans lay)
  · rwa [if_pos ⟨nofun, nofun⟩, List.flatten_singleton] at this
  set V := (view₀ .block r cells y).re s
  refine spec_mono kp fun y ⟨ld, at'⟩ => ⟨loaded_as (V := V) hk ld, ?_⟩
  have all : List.finRange 238 = (List.range 238).map tn :=
    List.ext_getElem (by simp) fun i _ _ => by rw [List.getElem_map, List.getElem_range, List.getElem_finRange]; exact (Ord.tn_of _).symm
  rw [live, told_outs (V := V), all, List.filter_map, List.forall₂_map_right_iff]
  refine forall₂_mem at' fun x a ha ⟨e, d, t, c, v⟩ => ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact e.trans (Ord.tn_no (List.mem_range.1 (List.mem_of_mem_filter ha))).symm
  · exact stores_as (V := V) d (fun r => by rw [ofNat_val]) fun _ => nofun
  · exact stores_as (V := V) t (fun _ => rfl) fun _ => nofun
  · exact stores_as (V := V) c (fun _ => rfl) fun _ => nofun
  · exact stores_as (V := V) v (fun r => by rw [ofNat_val]) fun _ => nofun
end Refine.MoulinBlock.Prog

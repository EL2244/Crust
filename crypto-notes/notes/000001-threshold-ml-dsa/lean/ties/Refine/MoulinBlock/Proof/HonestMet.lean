import Refine.MoulinBlock.Proof.HonestStart
import Refine.MoulinBlock.Witness.Prepared
import Refine.MoulinBlock.Proof.HonestBlock
import Refine.MoulinBlock.Proof.BoxesMet
import Refine.MoulinUnaided.Proof.HonestMet
/-! # The long engine and the crate's program meet the premises on honest blocks -/
noncomputable section
namespace Refine.MoulinBlock.Honest
open Classical Common _root_.Moulin
open Refine.MoulinUnaided.Wire hiding signing outcome outcomes Finishes Possible Begin Form
open Refine.MoulinUnaided.Met (InForm InForm.app InForm.one in_claims fit fits_blocks fits_packed cut_lt passes_check passes_pure)
open _root_.Block.Joined.Layout (Kind)
open _root_.MoulinBlock.Engine (Setup Scene Scene.third Scene.T Results Form co nth E2 projCap)
open Refine.MoulinUnaided.Engine (bt)
open Refine.MoulinBlock.Engine (shape sent prBits Held Held.jointKey Held.upload)
variable {G : Setup}
set_option maxRecDepth 4000

variable {D E : Scene G} {opened : ℕ} {held : List ℕ} {j : Moulin.Engine.Party G}
theorem upload_form (L : E.L = D.L) (m pr) : InForm (shape D opened held .upload) (sent E j m pr .upload) := by
  simp only [shape, sent, L, MoulinUnaided.Engine.lines, MoulinUnaided.Engine.single]
  refine .app (.app (.app (.one ?_ ?_) (.one ?_ (.one ?_ .nil))) (.one ?_ (.one ?_ (.one ?_ .nil)))) (.one ?_ .nil)
  any_goals exact fit _ _ _ _ rfl
  exact List.forall₂_iff_get.2 ⟨by simp, fun i _ _ => by
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_replicate]; exact fit _ _ _ _ rfl⟩
theorem third_lt (y p c) : co (E.third j y p) c < 2 ^ bt E.T := by
  unfold Scene.third bt; dsimp only
  by_cases h : p ∈ E.pairs
  · rw [if_pos h, Moulin.Engine.co_onCo]; split
    · exact Int.emod_lt_of_pos _ (by positivity)
    · positivity
  · rw [if_neg h]; simp [co]
theorem multiply_form (t : E.t = D.t) (L : E.L = D.L) {m pr} (hm : ∀ p c, co (m (.x p)) c < 2 ^ bt E.T) (e2 : E2 true 1 pr) :
    InForm (shape D opened held .multiply) (sent E j m pr .multiply) := by
  have T : E.T = D.T := by unfold Scene.T; rw [t]
  rw [T] at hm
  simp only [shape, sent, T, L]
  refine .one (fits_blocks (fun p c => ?_) _) (List.forall₂_iff_get.2 ⟨by simp, fun c h1 h2 => ?_⟩)
  · unfold nth; split_ifs
    exacts [hm _ _, by simp [co]]
  simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range, List.getElem_ofFn]
  refine fits_packed fun r hr => ⟨?_, .inl rfl⟩
  have hc : c < 3 := by simpa using h2
  have := (Finset.single_le_sum (fun r _ => sq_nonneg _) (Finset.mem_univ ⟨r, hr⟩)).trans (e2 ⟨c, hc⟩)
  rw [nth, dif_pos hr]
  generalize pr ⟨c, hc⟩ ⟨r, hr⟩ = z at this ⊢
  interval_cases c <;> simp only [prBits] <;> norm_num [projCap] at this ⊢ <;> nlinarith
theorem commit_form {m pr} (h : ∀ c, co (m (.tau (.ko 0))) c / 2 ^ 47 < 2 ^ 71) : InForm (shape D opened held .commit) (sent E j m pr .commit) := by
  simp only [shape, sent, MoulinUnaided.Engine.lines, MoulinUnaided.Engine.single]
  refine .app (.app (in_claims _) (.one ?_ (.one ?_ (.one ?_ (.one ?_ .nil))))) (.one (fits_packed fun c _ => ⟨h c, .inl rfl⟩) (in_claims _))
  all_goals exact fit _ _ _ _ rfl
theorem respond_form {m pr} (rk : ∀ i, Moulin.Engine.size (m (.z (.rk j i))) ≤ 4600) (ck : Moulin.Engine.size (m (.z .ck)) ≤ 4600) :
    InForm (shape D opened held .respond) (sent E j m pr .respond) := by
  have le (x : Moulin.Engine.O) (h : Moulin.Engine.size x ≤ 4600) (c) : co x c + 2 ^ (14 - 1) < 2 ^ 14 := by have := Moulin.Engine.natAbs_le_size x c; omega
  simp only [shape, sent]
  refine .one (fits_packed fun c _ => ⟨le _ ?_ _, .inl rfl⟩) (.one (fits_packed fun c _ => ⟨le _ ck c, .inl rfl⟩) .nil)
  unfold nth; split_ifs
  exacts [rk _, by simp [Moulin.Engine.size, co]]
theorem multiply_passes {H} {s : Held G} (e : s.D.t = D.t ∧ s.D.L = D.L) (l a t f) :
    Passes (s.multiply H j l a t f) fun x => InForm (shape D opened held .multiply) x.2.1 := by
  refine passes_check (by simp [Tested]) fun _ => passes_check (by simp [Tested]) fun e2 => passes_pure ?_
  dsimp only
  exact multiply_form (by exact e.1) (by exact e.2) (fun p c => third_lt _ p c) e2
theorem upload_keeps' (H x f l a f' z) : let s := (Held.jointKey H j (Held.upload H j f { D with s := x }).1 l a f' z).1
    s.D.t = D.t ∧ s.D.L = D.L := by
  simp only [Held.jointKey, Held.upload, Engine.took, and_self]
theorem formed (H shown) (held : ℕ → ℕ → List ℕ) (i : Moulin.Engine.Party G) (n) :
    (Engine.lattice H i D shown held).Formed (Engine.lattice H j D shown held) n := by
  refine ⟨rfl, fun crs S k f => ⟨upload_form (D := D) (E := { D with s := Engine.strOf H crs })
    (opened := shown.length) (held := (List.range n).map fun i => (held i n).length) rfl _ 0, fun l a f' pad => ⟨?_, fun l' a' t f'' => ?_⟩⟩,
    fun e l a => ?_, fun e t w f => ?_, fun e l a t => ?_, fun e l a => ?_⟩
  · exact .cons (fits_packed fun c _ => ⟨cut_lt _ (.inl rfl) c, .inl rfl⟩) .nil
  · exact multiply_passes (s := (Held.jointKey H i _ l a f' _).1) (upload_keeps' ..) l' a' t f''
  · exact passes_check (by simp [Tested]) fun _ => trivial
  · refine passes_check (by simp [Tested]) fun _ => passes_pure ?_
    dsimp only [MoulinUnaided.Wire.Engine.Sends, Engine.lattice]
    exact commit_form fun c => cut_lt _ (.inr rfl) c
  · refine passes_check (by simp [Tested]) fun ok => passes_pure ?_
    obtain ⟨-, own, -, -, ck, -⟩ := ok
    dsimp only [MoulinUnaided.Wire.Engine.Sends, Engine.lattice]
    exact respond_form (fun e => (own i (Finset.mem_singleton_self i) e).1) (by simpa using ck)
  · exact passes_check (by simp [Tested]) fun _ => passes_check (by simp [Tested]) fun _ => passes_check (by simp [Tested]) fun _ => by
      unfold check; split_ifs; exacts [trivial, by simp [Passes, Tested]]
attribute [local irreducible] Met.shown shownSlots in
theorem forms_met : Forms := fun G D j σ ps H S e => ⟨fun s f hf => by
  have n : ps.signers.length = D.T := e ▸ S.length
  have few : Kind.block.pairs.length ≤ 728 := by decide +kernel
  have fine := Met.shape_fine (D := D) (opened := Met.shown.length) (held := Met.counts ps.signers.length) (ps := ps)
    ⟨S.count ▸ few, S.signers.2⟩ (by simp [Met.counts]) (fun m hm => by
      rcases List.mem_cons.1 hm with rfl | hm
      · have := Met.shown_few; omega
      · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hm
        rw [Met.held, List.length_map]
        unfold hidden
        exact (List.length_filter_le ..).trans (by rw [List.length_range']; omega)) s f hf
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hf
  have := Met.plain_shape s i f hi
  split_ifs at this
  · subst this
    exact ⟨rfl, fine, .inr (.inr ⟨rfl, _, rfl, by rw [S.count]; exact Nat.mul_pos (by norm_num) Met.pairs_pos⟩)⟩
  · exact ⟨this.src, fine, this.route.imp id .inl⟩, fun i => formed H _ _ i _⟩

theorem walk_along {β ω : Type} {read : List (Form × Fp) → ω} {S : List ℕ} {h : ℕ → Holder} {hc Q} {keep : Holder → Results → β}
    {End : (ℕ → β × ω) → β × ω → Prop} (e : ∀ o w, End (fun j => (keep (h j) o, w)) (keep hc o, w)) :
    ∀ (F : _root_.MoulinBlock.Engine.Rounds G (Option Results)) seen, Runs.Fine Q F →
      Along S End (fun j => Runs.walk read (h j) (keep (h j)) F seen) (Runs.walk read hc (keep hc) F seen)
  | .done none, _, _ => .stop (by simp [Tested])
  | .done (some o), _, _ => .done (fun _ _ => rfl) (e o _)
  | .step _ _ v next, _, f => .round (fun _ _ => ⟨rfl, by simp⟩) (by rw [List.length_map]; exact f.1.trans (by norm_num))
      (walk_along e _ _ (f.2 _))
variable [Grade]
theorem same_pub (h h' o) : (Runs.blockOf h o).1.pub = (Runs.blockOf h' o).1.pub := by dsimp only [Runs.blockOf, rowsOf]
theorem same_live (h h' o) : (Runs.blockOf h o).2 = (Runs.blockOf h' o).2 := by dsimp only [Runs.blockOf]
theorem alongs : Alongs := fun _ _ _ _ _ _ _ => walk_along (keep := fun h o => Runs.blockOf h o)
  (fun _ _ => ⟨fun _ _ => ⟨same_live .., same_pub ..⟩, (List.length_filter_le ..).trans List.length_finRange.le, trivial⟩) _ _ (Runs.fine_rounds ..)
omit [Grade] in
theorem runs : Honest.Runs := ⟨finishes, correct, possible, forms_met, ⟨ends, begin_ok, starts, alongs⟩⟩
end Refine.MoulinBlock.Honest

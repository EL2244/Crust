import Refine.MoulinUnaided.Proof.Program.Runs
import Refine.MoulinBlock.Proof.Program.Outputs
import Refine.MoulinBlock.Proof.Program.Top
import Refine.MoulinBlock.Proof.Online
/-! # The program meets the premise of the claims on a block -/
noncomputable section
namespace Refine.MoulinBlock.Runs
open Refine.MoulinUnaided Refine.MoulinUnaided.Wire Refine.MoulinUnaided.Runs
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin _root_.MoulinUnaided Rust moulin_mpc moulin_block Finset
open _root_.Refine.MoulinBlock.Prog
open _root_.Block.Joined.Layout (Kind Lab View steps placing Placing coinOf signsOf)
open Refine.MoulinUnaided.Prog (words_iff)
open _root_.MoulinBlock.Engine (Results)
variable {G : Moulin.Engine.Setup} {k : Kind} {h : Holder} {β ω : Type} {read : List (_root_.MoulinBlock.Engine.Form × Fp) → ω}

/-- Rounds are short, and outputs meet Q. -/
def Fine (Q : Results → Prop) : _root_.MoulinBlock.Engine.Rounds G (Option Results) → Prop
  | .done o => ∀ x ∈ o, Q x
  | .step _ _ v next => v.length ≤ 2 ^ 24 ∧ ∀ y, Fine Q (next y)
theorem fine_steps : ∀ f n (V : View), 0 < n → (∀ x : Lab, x.round V.k = 0 → V.sh x = 0) →
    Fine (fun o => (∀ x : Lab, x.round V.k = 0 → told o x = 0) ∧ coinOf o.told = V.pub) (steps (G := G) (placing V.k) none f n V)
  | 0, _, V, _, z => fun _ e => Option.some.inj e ▸
      ⟨fun x hx => (congrFun told_outs x).trans (z x hx), Block.Joined.Names.coinOf_outs _ V⟩
  | f + 1, n, V, hn, z => by
    rw [steps, Fine]
    refine ⟨?_, fun y => ?_⟩
    · rw [List.length_map, View.order, List.length_mergeSort, length_toList]
      exact (card_le_univ _).trans (Block.Joined.Names.card_lab.trans_le (by norm_num))
    dsimp only
    split_ifs
    · exact fine_steps f (n + 1) (V.hear _ _) (by omega) fun x hx =>
        (if_neg fun m => by have := (Block.Joined.Names.mem_order.1 m).2; change x.round V.k = 0 at hx; omega).trans (z x hx)
    · exact nofun
theorem fine_rounds (r c y) :
    Fine (fun o => (∀ x : Lab, x.round .block = 0 → told o x = 0) ∧ coinOf o.told = signsOf y) (rounds G r c y) := by
  show Fine _ (if _ then _ else _)
  split_ifs
  · exact fine_steps _ 4 (view₀ .block r c y) (by omega) fun _ _ => rfl
  · exact nofun
theorem least_eq (mine) : (role mine).2 = (holder mine).least := by rcases mine with _ | ⟨_, _, _⟩ <;> rfl
theorem shown_nodup : (shownSlots k).Nodup := ((List.nodup_finRange _).product (List.nodup_finRange _)).filter _
attribute [local irreducible] shownSlots

variable [X : moulin_unaided.Ext]
theorem walks {K : program.BlockProgram → program.Program → Results → Prop} {K' : program.BlockProgram → program.Program → β × ω → Prop}
    {keep Q} (hK : ∀ s p o seen, Q o → K s p o → Weighs k p seen → K' s p (keep o, read seen)) :
    ∀ (F : _root_.MoulinBlock.Engine.Rounds G (Option Results)) seen s p, Fine Q F → Follows k h K F seen s p →
      Walks program.BlockProgram.stage K' (walk read h keep F seen) s p
  | .done none, _, _, _, _, a => a
  | .done (some o), _, _, _, f, a => spec_mono a fun _ ⟨e, b, c⟩ => ⟨e, hK _ _ _ _ (f o rfl) b c⟩
  | .step _ _ v next, _, _, _, f, a => spec_mono a fun _ ⟨e, b, c⟩ => ⟨e, by simpa using f.1, b, fun y x hy hx =>
      spec_mono (c y ⟨0, 0, x⟩ hy (by simpa using hx)) fun _ d => walks hK _ _ _ _ (f.2 _) d⟩

variable {E ε : Type} {I : engine.Engine E} {En : Wire.Engine ε ω} {σ : Seat} {L : layout.Layout} (B : Box I L En σ)
section
variable (A : Refine.MoulinBlock.Answers k L)
include A
theorem sizes : B.nf = 16384 * k.cts ∧ B.np = 16384 * k.pairs.length := by
  obtain ⟨r, ⟨a, b⟩, c, d⟩ := same B.products A.products
  omega
include B in
theorem shown_length : En.shown.length = (shownSlots k).length := by
  obtain ⟨nf, np⟩ := sizes B A
  obtain ⟨-, small, -, chain, lt, -⟩ := B.places
  have both {x} (hx : Inside k (.inr x)) : place k (.inr x) - B.nf ∈ En.shown ↔ x ∈ shownSlots k := by
    have := place_lt hx
    have low : B.nf ≤ place k (.inr x) := by rw [nf, place]; omega
    unfold oneOf at this
    let i : Usize := .ofNatCore (place k (.inr x)) (by cases System.Platform.numBits_eq <;> simp only [UScalarTy.numBits, *] <;> omega)
    obtain ⟨b, h1, h2⟩ := same (B.shown i low (show place k (.inr x) < B.nf + B.np by omega)) (A.opens i x hx rfl)
    exact h1.symm.trans h2
  rw [← List.length_map (f := fun x => place k (.inr x) - B.nf)]
  refine ((List.perm_ext_iff_of_nodup (List.isChain_iff_pairwise.1 chain).nodup (shown_nodup.map_on fun x hx y hy e => ?_)).2
    fun a => ⟨fun ha => ?_, fun ha => ?_⟩).length_eq
  · have := x.2.2; have := y.2.2
    simp only [place, nf] at e
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · have := lt a ha
    have := pairs_le (k := k)
    let x : Fin 728 × Moulin.Engine.Cell := (⟨a / 16384, by omega⟩, ⟨a % 16384, by omega⟩)
    have e : place k (.inr x) - B.nf = a := by simp only [place, x, nf]; omega
    exact List.mem_map.2 ⟨x, (both (show a / 16384 < _ by omega)).1 (e ▸ ha), e⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
    exact (both (inside_shown hx)).2 hx
end
variable (A : Refine.MoulinBlock.Answers .block L)
include A
theorem starts {v : alloc.vec.Vec U64} {a b least} (hv : Holding v.val a) (len : a.length = B.nf) :
    Starts .block (holder (some (a, b, least))) v := by
  have f := words_iff.1 hv
  rw [len, (sizes B A).1] at f
  exact ⟨f.1, fun x _ _ lt => (f.2 _ lt).congr (List.getD_append _ _ _ _ (by rw [len, (sizes B A).1]; exact lt)).symm⟩
theorem began {mine p} (a : Wire.Began L p (started mine)) (len : ∀ x ∈ started mine, x.1.length = B.nf) :
    ∃ v, Starts .block (holder mine) v ∧ begin (holder mine) L v = ok p := by
  rcases mine with _ | ⟨x, y, least⟩
  · exact ⟨.new _, trivial, a⟩
  · obtain ⟨v, hv, e⟩ := a
    exact ⟨v, starts B A hv (len _ rfl), e⟩
theorem products {mine y z o} (a : Wire.Holds B.nf B.np En.shown.length mine y z o) :
    Products .block (holder mine) y z (cells o) ∧ ∀ x ∈ started mine, x.1.length = B.nf := by
  obtain ⟨nf, np⟩ := sizes B A
  obtain ⟨hz, len, m⟩ := a
  have e : ((shownSlots .block).map fun x => cells o x.1 x.2) = o := by
    refine List.ext_getElem (by rw [List.length_map, len, shown_length B A]) fun i h1 h2 => ?_
    rw [List.getElem_map, cells, shown_nodup.idxOf_getElem, List.getD_eq_getElem]
  rcases mine with _ | ⟨x, w, least⟩
  · exact ⟨⟨e.symm ▸ hz, trivial⟩, nofun⟩
  obtain ⟨l1, l2, hy⟩ := m
  have f := words_iff.1 hy
  refine ⟨⟨e.symm ▸ hz, by rw [f.1]; omega, fun v _ lo hi => (f.2 _ (by omega)).congr ?_⟩, fun _ e => Option.some.inj e ▸ l1⟩
  exact ((List.getD_append_right _ _ _ _ (by omega)).trans (by rw [l1, nf])).symm
theorem begins {Q : Holder → program.Program → Prop} (H : ∀ h v, Starts .block h v → begin h L v ⦃ Q h ⦄) : Begins L B.nf :=
  ⟨(spec_imp_exists (H .coordinator (.new _) trivial)).imp fun _ a => a.1, fun v _ least hv len =>
    (spec_imp_exists (H _ v (starts (b := []) (least := least) B A hv len))).imp fun _ a => a.1⟩
omit A in
theorem row_is {params size} (a : ParamsAre params size) : RowIs params (Joined.rowOf size) := by
  cases size <;> exact ⟨_, a, rfl, rfl⟩
omit A in
theorem meet : Meet := fun wide set G E ε ω I En σ read c t B e W => by
  obtain ⟨-, A, C⟩ := (spec_ok _).1 (e ▸ Prog.programs wide c)
  obtain ⟨q, a⟩ := exists_params set.size
  refine ⟨begins B A (C G q _ (row_is a)), A.tosses, fun params toss mine p y z o hp b x => ?_⟩
  obtain ⟨pr, len⟩ := products B A x
  obtain ⟨v, st, bg⟩ := began B A b len
  refine spec_mono (((spec_ok _).1 (bg ▸ C G params _ (row_is hp) _ v st)).2 y z _ pr) fun p h => spec_mono (h toss) fun ⟨r, q⟩ h => ?_
  rcases r with s | a
  · refine walks (fun s p o seen bare k w => ⟨W p seen k.1 w, spec_mono k.2 fun y ⟨l, a⟩ => ?_⟩) _ _ _ _ (fine_rounds ..) h.2
    rw [BlockKeeps, least_eq]
    exact ⟨kept_is l, live_rise, fun pk => a.imp fun z a b => ⟨b.1, rows_are bare.1 b ..⟩⟩
  · obtain ⟨rfl, h⟩ := h
    simp only [blockRun, h, walk]
end Refine.MoulinBlock.Runs

import Refine.SeedEngine.Main
/-! # States of the code on plans modulo the large prime -/
noncomputable section
namespace Refine.SeedEngine.Batch.Build.Wide
open Aeneas Aeneas.Std Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
set_option linter.unusedSimpArgs false

namespace Folded
def TT : keys.Terms := ⟨4#usize, 1#usize, Array.repeat 64#usize 0#u8, .Keccak, 1#usize⟩
def PP : Parties := ⟨15#u32, 0#u32, 7#u32, 3#u32, true⟩
theorem validT : Valid TT := by unfold Valid; simp [TT]
def madeOn (nodes : List Node) (steps : List Step) (publics : List Shown) (lines : List Line) (regions : List Region) : Program :=
  { new TT PP with plan.nodes := vec nodes, plan.steps := vec steps, plan.publics := vec publics, plan.lines := vec lines,
                           plan.regions := vec regions, refused := false }
theorem start0 : new TT PP = madeOn [] [] [] [] [] := by
  have : card 3#u32 = 2 ∧ card 15#u32 = 4 := by decide
  simp [madeOn, new, TT, PP, Within, seven, this]
def lin (a : ℕ) : Form := ⟨vec [], some (word a), none⟩
def shownStep (f : Form) (u : ℕ) : Step := { bare (word 1) .Open .Large (word 2) 7#u32 with form := some f, «public» := some (word u), slot := word 0 }
def openRow (f : Form) (u : ℕ) : Line := ⟨.Large, word 2, f, none, some (word u), some (word 0), ruled 1, none, vec [], word 0⟩
def a1 := [wireOf .Large 2 0 (.Drawn (word 0) (word 0))]
def a2 := a1 ++ [wireOf .Large 2 0 (.Drawn (word 1) (word 0)), wireOf .Large 2 1 .Shown]
def a3 := a2 ++ [wireOf .Large 2 0 .Given]
def k1 := madeOn a1 [] [] [] [area .Source .Large 2]
def k2 := madeOn a2 [kept .Large 2 (square 0) 1 2 0 false] [⟨.Large, word 2, word 1, false⟩] [row .Large 2 (square 0) 2] [area .Source .Large 2, area .Mask .Large 2]
def k3 := madeOn a3 [kept .Large 2 (square 0) 1 2 0 false] [⟨.Large, word 2, word 1, false⟩] [row .Large 2 (square 0) 2] [area .Source .Large 2, area .Mask .Large 2]
def k4 := madeOn a3 [kept .Large 2 (square 0) 1 2 0 false, shownStep (lin 3) 1] [⟨.Large, word 2, word 1, false⟩, ⟨.Large, word 2, word 1, false⟩]
  [row .Large 2 (square 0) 2, openRow (lin 3) 1] [area .Source .Large 2, area .Mask .Large 2]
attribute [local simp] a1 a2 a3 k1 k2 k3 k4
section
attribute [local simp] Call.next source given «open» opened told drawn drawnAs addNode need snoc madeOn new unitOf slotOf knows Admits Inner room vec_val
  word_val zero_word wireOf area word_inj List.range_succ List.filter_cons keep masked sends bare head formWires reads starWires
  readyOf most node addShown newNode addStep enrolled addLine Sendable Shaped Panel Starred StarOk IsWire Here wire Binary Within square
  lin kept shownStep row openRow seven then_eq pure_eq map_eq TT PP turnTo
theorem q1 : Call.next (madeOn [] [] [] [] []) (.source .All .Large (word 2)) = k1 := by
  simp (disch := first | decide | norm_num)
theorem q2 : Call.next k1 (.keep (square 0) 7#u32 (word 0)) = k2 := by
  simp (disch := first | decide | norm_num)
theorem q3 : Call.next k2 (.given .Large (word 2) (word 0) 0#u32) = k3 := by
  simp (disch := first | decide | norm_num)
theorem q4 : Call.next k3 (.open (lin 3) 7#u32 (word 0)) = k4 := by
  simp (disch := first | decide | norm_num)
end
theorem okL : RingOk .Large := .inr (.inr (.inr (.inr (.inl rfl))))
section
attribute [local simp] Call.Ok Call.cost Named Has head formWires reads starWires node madeOn vec_val word_val wireOf room square lin kept shownStep bare
  word_inj
theorem builtK : Built k4 400 := by
  have b0 : Built (madeOn [] [] [] [] []) 0 := by rw [← start0]; exact .new TT PP 0 validT (.inl rfl) (by norm_num)
  have b1 : Built k1 100 := q1 ▸ b0.call _ okL (by simp (disch := first | decide | norm_num)) (by norm_num)
  have b2 : Built k2 200 := q2 ▸ b1.call _ (by simp (disch := first | decide | norm_num))
    (by simp (disch := first | decide | norm_num)) (by norm_num)
  have b3 : Built k3 300 := q3 ▸ b2.call _ okL (by simp (disch := first | decide | norm_num)) (by norm_num)
  exact q4 ▸ b3.call _ (by simp (disch := first | decide | norm_num))
    (by simp (disch := first | decide | norm_num)) (by norm_num)
end
theorem passesK : (finish k4).isSome := by
  refine finish_passes builtK rfl vec_nil vec_nil ?_ ?_ (fun w hw => ?_) ?_ (.inr ⟨?_, (fun _ a => by cases (vec_nil ▸ a : _ ∈ [])), .inl rfl⟩) fun _ _ _ _ => nofun
  · simp (disch := first | decide | norm_num) [madeOn, vec_val]
  · simp (disch := first | decide | norm_num) [madeOn, vec_val, word_val, kept, shownStep, bare]
  · have : w < 4 := by simpa (disch := first | decide | norm_num) [madeOn, vec_val] using hw
    interval_cases w <;> simp (disch := first | decide | norm_num) [madeOn, vec_val, word_val, node, wireOf]
  · simp (disch := first | decide | norm_num) [ServeOnce, madeOn, vec_val, word_val, node, kept, shownStep, bare, wireOf]
  · simp (disch := first | decide | norm_num) [madeOn, vec_val, wireOf]
/-- A target passes Join on its own kept bytes, with a state of the code in which give_large may be called. The plan folds, keeps a product
modulo the large prime and has a check over the field of its sixth degree. -/
theorem state (W : Words64) (aes : Cipher) : ∃ r x, Reached aes x ∧ Runs r x ∧ x.MayGive 3 .Large 2 ∧ x.plan.parties.folds = true ∧
    (∃ s ∈ x.plan.steps.val, s.ring = .Large ∧ s.kind = .Kept ∧ ∃ g ∈ s.form, g.products.val ≠ []) ∧ ∃ f ∈ x.plan.folds.val, f.ring = .Large6 := by
  obtain ⟨P, hP⟩ := Option.isSome_iff_exists.1 passesK
  obtain ⟨-, h⟩ := Refine.SeedEngine.Batch.builds.2.2.1 W _ _ builtK
  obtain ⟨ro, fo, bi, ke, -⟩ := h P hP
  have p : P.parties = PP := ke.fixed.2.1
  have j0 : 0 ∈ allTargets P := by
    simp only [allTargets, preparers, p, PP]; decide +kernel
  obtain ⟨x, R, e, -, s, d0⟩ := Refine.SeedEngine.Batch.Witness.ready aes ro fo (by simpa [k4, madeOn, new] using ke.seals) j0
  obtain ⟨X, hX, aX⟩ := Refine.SeedEngine.Batch.Witness.aligned aes
  obtain ⟨-, ⟨r, hr⟩, -⟩ := Refine.SeedEngine.Batch.targetsHold.2.2.2.2.2.2.2 W X aes hX aX x R
  obtain ⟨more, hm⟩ := ke.lists.1
  have n3 : node P 3 = wireOf .Large 2 0 .Given ∧ 3 < P.nodes.val.length := by
    simp (disch := first | decide | norm_num) [node, ← hm, madeOn, vec_val]
  obtain ⟨ml, hl⟩ := ke.lists.2.2.2.1
  obtain ⟨f, hf, rf⟩ := bi.rings (row .Large 2 (square 0) 2) (by rw [← hl]; simp (disch := first | decide | norm_num) [madeOn, vec_val])
  refine ⟨r, x, R, hr, ⟨⟨e ▸ n3.2, by rw [e, n3.1]; rfl, by rw [e, n3.1]; exact word_val (by norm_num)⟩, by rw [e, n3.1]; rfl, .inl s, by rw [d0]; exact Nat.zero_le _⟩,
    by rw [e, p]; rfl, ⟨kept .Large 2 (square 0) 1 2 0 false, e ▸ ke.lists.2.1.subset (by simp [madeOn, vec_val]), rfl, rfl, _, rfl,
      by simp [square, vec_val]⟩, f, e ▸ hf, rf⟩
end Folded

/-- The code's outside runs on a plan with a source modulo the large prime, and p gives 256 reduced words. -/
theorem outside_large (w : Words64) (aes : Cipher) (id : Array U8 64#usize) : ∃ (X : seed_engine.Ext) (P : Plan) (k : keys.Keys) (o : draw.Outside)
    (l : Slice U64), Aes X aes ∧ (∃ c n, Built c n ∧ outside c = some P) ∧ (node P 0).ring = .Large ∧ @draw.outside X k P id = .ok o ∧ draw.Outside.p o 0#usize = .ok l ∧ l.val.length = 256 ∧ Large.RedP l.val := by
  have b0 : Built (made [] [] [] [] []) 0 := by rw [← start]; exact .new terms parties 0 valid (.inl rfl) (by norm_num)
  have b1 : Built g1 1000 := g1_eq ▸ b0.call _ (.inr (.inr (.inr (.inr (.inl rfl))))) (by simp (disch := first | decide | norm_num) [Call.cost, word_val, room]) (by norm_num)
  have ho : outside g1 = some { g1.plan with regions := vec (placed (g1.plan.regions.val.map fun G => { G with stream := .Release })) } := by
    rw [outside, if_pos (by simp (disch := first | decide | norm_num) [g1, m1, made, new, vec_val, wireOf])]
  generalize hP : ({ g1.plan with regions := vec (placed (g1.plan.regions.val.map fun G => { G with stream := .Release })) } : Plan) = P at ho
  obtain ⟨S, D, cv, sv⟩ := (Batch.builds.2.2.2.1 w g1 _ b1).2 P (by simp [ho])
  obtain ⟨X, a, b⟩ := Witness.aligned aes
  obtain ⟨k, fk, ek, -⟩ := SeedEngine.canHold.2.2 P.terms S.terms 0#usize (by have := S.terms; subst hP; simp [g1, made, new, terms])
  have n0 : node P 0 = wireOf .Large 256 0 (.Drawn (word 0) (word 0)) := by
    subst hP; simp (disch := first | decide | norm_num) [node, g1, m1, made, new, vec_val]
  have r0 : (region P 0).stream = .Release := by
    subst hP; simp (disch := first | decide | norm_num) [region, g1, m1, made, new, vec_val, placed, area]
  have len : 0 < P.nodes.val.length := by subst hP; simp (disch := first | decide | norm_num) [g1, m1, made, new, vec_val]
  have H := Batch.sources.2.2.2.2.2.1 w X aes a b P k id S D (Batch.sources.1.1 k fk.either) ek (by simp [cv, fk.tag.1]) fk.tag.2.2.1 (by subst hP; simp (disch := first | decide | norm_num) [g1, made, new, vec_val])
    (by subst hP; simp (disch := first | decide | norm_num) [g1, made, new, vec_val]) (by simp [GuardedAs, sv, g1, made, new, fk.plain])
  obtain ⟨o, eo, h⟩ := WP.spec_imp_exists H
  have r : (node P 0).ring = .Large := by rw [n0]; rfl
  obtain ⟨l, el, red, e⟩ := WP.spec_imp_exists ((h 0#usize len).2.2.2 r)
  refine ⟨X, P, k, o, l, a, ⟨_, _, b1, ho⟩, r, eo, el, ?_, red⟩
  have := congrArg List.length e
  simp (disch := first | decide | norm_num) [Batch.drawn, drawnOn, n0, wireOf, word_val, r0, total, Vec.larges] at this
  exact this
end Refine.SeedEngine.Batch.Build.Wide

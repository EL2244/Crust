import Selection.Proof.Sdith.Bound
import Selection.Proof.Sdith.Sketch
/-! The simulator for the compact table. -/
namespace Selection.Sdith
open Faest Faest.Enum Seeds Ratio
open Faest.Prog hiding pure bind
open Eval (ev ev_bind ev_pure det_bind)
variable {P : Params} (f : Fns P)

theorem covered {L hid} (v : Nat) (h0 : 0 < v) {u : Nat} (hu : u < 2 * L) (hd : Desc v u)
    (h1 : u ∉ (hiddenBelow L hid v).inner) (h2 : u ∉ (hiddenBelow L hid v).leaves) :
    ∃ c ∈ (hiddenBelow L hid v).cover, Desc c u := by
  fun_induction hiddenBelow L hid v with
  | case1 v h => exact ⟨v, by simp [Paths.cover], hd⟩
  | case2 v _ h il ir =>
    simp only [Paths.inner, Paths.leaves, List.mem_cons, List.mem_append, not_or] at h1 h2
    rcases hd.cases with e | e | e
    · exact absurd e h1.1
    · obtain ⟨c, hc, hd⟩ := il (by omega) e h1.2.1 h2.1
      exact ⟨c, List.mem_append_left _ hc, hd⟩
    · obtain ⟨c, hc, hd⟩ := ir (by omega) e h1.2.2 h2.2
      exact ⟨c, List.mem_append_right _ hc, hd⟩
  | case3 v _ h => exact absurd (by simp [Paths.leaves, hd.eq_of_leaf (L := L) (by omega) hu]) h2

theorem below_ge (salt v k) : ∀ x ∈ ev (S := O P) f (below salt v k), v ≤ x.1 := by
  fun_induction below (P := P) salt v k with
  | case1 v k h il ir =>
    simp only [ev_bind, ev_pure, List.mem_cons, List.mem_append]
    rintro x (rfl | hx | hx)
    · exact Nat.le_refl _
    · have := il _ x hx; omega
    · have := ir _ x hx; omega
  | case2 => simp

theorem foldl_outside {n u : Nat} (hu : u = 0 ∨ n ≤ u) {l : List (Nat × Block)} (hl : ∀ x ∈ l, 0 < x.1) (a : Array Block)
    (ha : a.size = n) : (l.foldl (fun a (x : Nat × Block) => a.setIfInBounds x.1 x.2) a).getD u 0 = a.getD u 0 := by
  induction l generalizing a with
  | nil => rfl
  | cons x l ih =>
    have := hl x (by simp)
    rw [List.foldl_cons, ih (fun y hy => hl y (by simp [hy])) _ (by simpa using ha)]
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
    split
    · rw [ite_eq_right (by omega), Array.getElem?_eq_none (by omega)]
    · rfl

theorem nodesOf_outside (salt) {z : List (Nat × Block)} (hz : ∀ x ∈ z, 0 < x.1) {u : Nat} (hu : u = 0 ∨ 2 * P.leaves ≤ u) :
    (nodesOf f salt z).getD u 0 = (Array.replicate (2 * P.leaves) 0).getD u 0 := by
  refine foldl_outside hu ?_ _ (by simp)
  simp only [List.mem_flatten, List.mem_map]
  rintro x ⟨_, ⟨y, hy, rfl⟩, hx⟩
  exact Nat.lt_of_lt_of_le (hz y hy) (below_ge f salt _ _ x hx)

theorem released_root (salt root) (ch : (compact P).Ch) :
    (compact P).phi (some ch) (sketch P (nodesOf f salt [(1, root)])) =
      (compact P).phi (some ch) (sketch P (nodesOf f salt (openingAt f salt root ch.2.paths).z)) := by
  refine releasedIgnoresHidden P ch _ _ fun v h1 h2 => ?_
  have hc : ∀ c ∈ ch.2.paths.cover, 0 < c := fun c hc => by have := cover_range ch.2 hc; omega
  by_cases hv : v = 0 ∨ 2 * P.leaves ≤ v
  · rw [nodesOf_outside f salt (by simp) hv, nodesOf_outside f salt (by simpa [openingAt] using hc) hv]
  · rw [nodes_root f salt root (by omega) (by omega)]
    exact (nodesOf_value f salt root hc (by omega) (covered 1 (by decide) (by omega) (.root (by omega)) h1
      fun h => h2 ((mem_paths_leaves ch.2).1 h))).symm

theorem ev_nodesBelow (salt z) : ev (S := O P) f (nodesBelow salt z) = nodesOf f salt z := by
  simp only [nodesBelow, ev_bind, ev_pure, ev_each, nodesOf]

theorem ex_compactSigner (pk w ch salt o g) : ex f ((compactTree P).signer pk w ch (salt, o)) g =
    g ((ev (S := O P) f (preWith pk w salt o)).1, (ev (S := O P) f (preWith pk w salt o)).2,
      (compact P).phi ch (sketch P (nodesOf f salt o.z))) := by
  simp only [compactTree, bind_eq, pure_eq, ex_bind, ex_pure, ex_det (det_expand ..), ex_det (det_prove ..), preWith,
    Eval.ev_bind']
  rw [show (ev (S := O P) f (expand salt o)).1 = _ from congrArg Prod.fst (ev_expand f salt o)]

theorem ex_compactSession (world pk w ch g) : ex f ((compactTree P).session world pk w ch) g =
    (index ch).expect fun i => ex f (world i.paths) fun o => ex f ((compactTree P).signer pk w ch o) g := by
  simp only [OneTree.session, bind_eq, ex_bind, ex_coinsOnly]; rfl

theorem ex_compactPre (pk w g) : ex f (compactPre pk w) g = avg fun salt => avg fun root =>
    g ((ev (S := O P) f (preFrom pk w salt root)).1, (ev (S := O P) f (preFrom pk w salt root)).2.1,
      sketch P (nodesOf f salt [(1, root)])) := by
  simp only [compactPre, bind_eq, pure_eq, ex_bind, ex_pure, ex_bits, ex_det (det_expand ..), ex_det (det_prove ..),
    preFrom, Eval.ev_bind', Eval.ev_pure']
  refine avg_congr fun salt => avg_congr fun root => ?_
  rw [show (ev (S := O P) f (expand salt _)).1 = _ from congrArg Prod.fst (ev_expand f salt _)]

theorem phi_none (x) : (compact P).phi none x = [] := rfl

theorem compact_real (pk w ch g) : ex f ((compact P).realTriple pk w ch) g =
    ex f ((compactTree P).session (treeReal children leafValues) pk w ch) g := by
  rw [ex_compactSession]
  simp only [Scheme.realTriple, treeReal, bind_eq, pure_eq, ex_bind, ex_pure, ex_bits, ex_compactPre,
    ex_det (det_walk_paths ..), ex_compactSigner, preWith_walk]
  cases ch with
  | none => simp only [Scheme.phi, Option.elim_none]; exact (expect_const ..).symm
  | some ch => exact avg_congr fun salt => avg_congr fun root => by rw [released_root, ev_walk]

theorem ex_compactSim (pk ch g) : ex f (compactSim pk ch) g = ex f (sim pk ch) fun t => g (t.1, t.2.1,
    (compact P).phi ch (sketch P (nodesOf f t.1.salt ((ch.elim [] (·.2.cover)).zip (t.2.2.map (·.val)))))) := by
  simp only [compactSim, released, bind_eq, pure_eq, ex_bind, ex_pure, ex_det (det_nodesBelow ..), ev_nodesBelow]

theorem preWith_salt (pk w salt o) : (ev (S := O P) f (preWith pk w salt o)).1.salt = salt := by
  simp only [preWith, prove, ev_bind, ev_pure]

theorem compact_ideal {pk w} (hk : KeyPair f pk w) (ch g) :
    ex f (compactSim pk ch) g = ex f ((compactTree P).session treeIdeal pk w ch) g := by
  rw [ex_compactSim, ideal_fits f hk, ex_session, ex_compactSession]
  cases ch with
  | none =>
    exact congrArg _ (funext fun i => ex_congr _ fun (salt, o) => by rw [ex_signer, ex_compactSigner, phi_none, phi_none])
  | some ch =>
    refine ex_congr_on (uniformOpening_fits _).2 fun (salt, o) ho => ?_
    have : ch.2.cover.zip ((shown (some ch) (o.z.map (·.2))).map (·.val)) = o.z := by
      rw [show ch.2.cover = _ from ho.1.symm]
      simp [shown, Function.comp_def, List.zip_map']
    rw [ex_signer, ex_compactSigner]
    simp only [Option.elim_some, preWith_salt, this]

theorem compactFits : CompactFits := fun P f pk w ch h =>
  ⟨compact_real f pk w ch, compact_ideal f (genGivesKeyPairs P f pk w h) ch⟩

theorem compactMinEntropy : CompactMinEntropy := by
  intro P (f : Fns P) pk ch pub a
  have (E : Pub P → Vector K 4 → Prop) {_ : ∀ t : (compact P).Triple, Decidable (E t.1 t.2.1)} :
      (compact P).probOthers f (do let t ← compactSim pk ch; pure (decide (E t.1 t.2.1))) =
        ex f (sim pk ch) fun t => ind (E t.1 t.2.1) := by
    rw [← ex_compactSim f pk ch fun t => ind (E t.1 t.2.1)]
    exact (Eval.ex_bind (F := f) _ _ _).trans (by simp only [Eval.ex_pure, decide_eq_true_eq, ind_ite]; rfl)
  have h := minEntropy P f pk ch pub a
  rw [prob_sim, prob_sim] at h
  rwa [this fun x y => x = pub ∧ y = a, this fun x _ => x = pub]

theorem compactPrfBound : CompactPrfBound := fun P f qp D =>
  (zkFromPrf _ _ _ _ (compactTree P) f compactSim P.tau P.depth qp D (compactFits P f) (shape P)).2.2

theorem cheap_compact {H : Hashes P} : Cheap H (compactTree P).signer := fun f pk w ch i o h => by
  have := fresh_bind_le' (fresh_costs (H := H) (f := f) (expand_calls o.1 i h.1)) fun r =>
    fresh_map (fresh_prove pk w o.1 r.2) fun t => (t.1, t.2, (compact P).phi ch (sketch P r.1))
  rwa [Rat.add_zero] at this

theorem treeAdv_compact (qp D) : (compactTree P).treeAdv qp D = (treeWith (compactTree P).signer).treeAdv qp D := by
  simp only [OneTree.treeAdv, OneTree.challenge]; rfl

theorem compactIdealBound' {hashes qp D q'} (h : Spent (P := P) hashes qp D q') :
    Within (mean hashes fun f => (compact P).advZk f compactSim qp D) (9 * q' / 2 ^ 128 + qp / 2 ^ P.level) :=
  averaged h (fun H => have ⟨a, b, c, d, e⟩ := labelsFit P H
    zkIdeal _ _ _ _ (compactTree P) (cipherIn H) compactSim _ _ P.saltBits P.tau P.depth 1 4 qp D
      (fun _ _ => compactFits P _) (shape P) a b c d (by omega) (by omega) e)
    (fun _ _ hD => by rw [treeAdv_compact]; exact mean_ideal qp hD cheap_compact) (numbers P).1.1 (numbers P).2.1

theorem compactIdealBound : CompactIdealBound := fun _ _ _ _ _ h => compactIdealBound' h.spent

end Selection.Sdith

import Selection.Proof.Sdith.Law
import Selection.Proof.Sdith.Keys
import Selection.Proof.Sdith.Tree
/-! SDitH is a scheme with one tree. -/
namespace Selection.Sdith
open Faest Faest.Enum Seeds
open Faest.Prog hiding pure bind
open Eval (ev ev_bind ev_pure)
variable {P : Params} (f : Fns P)

theorem ex_signer (pk w ch salt o g) : ex f ((tree P).signer pk w ch (salt, o)) g =
    g ((ev (S := O P) f (preWith pk w salt o)).1, (ev (S := O P) f (preWith pk w salt o)).2, shown ch (o.z.map (·.2))) := by
  simp only [tree, bind_eq, pure_eq, ex_bind, ex_pure, ex_det (det_preWith ..)]

theorem ex_session (world pk w ch g) : ex f ((tree P).session world pk w ch) g =
    (index ch).expect fun i => ex f (world i.paths) fun o => ex f ((tree P).signer pk w ch o) g := by
  simp only [OneTree.session, bind_eq, ex_bind, ex_coinsOnly]; rfl

theorem real_fits (pk w ch g) :
    ex f ((scheme P).realTriple pk w ch) g = ex f ((tree P).session (treeReal children leafValues) pk w ch) g := by
  rw [ex_session]
  simp only [Scheme.realTriple, pre, treeReal, bind_eq, pure_eq, ex_bind, ex_pure, ex_bits, ex_det (det_preFrom ..),
    ex_det (det_walk_paths ..), ex_signer, preWith_walk]
  cases ch with
  | none => exact (expect_const ..).symm
  | some ch =>
    refine avg_congr fun salt => avg_congr fun root => ?_
    rw [phi_walk]; simp [shown, Function.comp_def]

theorem ideal_fits {pk w} (hk : KeyPair f pk w) (ch g) :
    ex f (sim pk ch) g = ex f ((tree P).session treeIdeal pk w ch) g := by
  rw [ex_session, ex_sim]
  refine congrArg _ (funext fun i => ?_)
  simp only [treeIdeal, uniformOpening, bind_eq, pure_eq, ex_bind, ex_pure, ex_bits, ex_signer]
  refine avg_congr fun salt => ?_
  rw [show mapList _ i.paths.cover = tagged (fun _ => bits 128) i.cover from rfl, ex_tagged]
  refine ex_congr_on (all_mapList_length _ _) fun z hz => ?_
  rw [show mapList _ i.paths.leaves = tagged (fun _ => vec (bits 128) 11) i.paths.leaves from rfl, ex_tagged]
  let val (outs : List (Nat × Blocks 128 11)) : Rat :=
    g ((ev (S := O P) f (preWith pk w salt ⟨i.cover.zip z, outs⟩)).1,
      (ev (S := O P) f (preWith pk w salt ⟨i.cover.zip z, outs⟩)).2, shown ch z)
  have G : ∃ G : (Nat → Option (Blocks 128 11)) → Rat, ∀ outs, val outs = G fun v => outs.lookup v := by
    classical
    refine ⟨fun φ => if h : ∃ outs : List (Nat × Blocks 128 11), (fun v => outs.lookup v) = φ then val h.choose else 0,
      fun outs => ?_⟩
    have h : ∃ o : List (Nat × Blocks 128 11), (fun v => o.lookup v) = fun v => outs.lookup v := ⟨outs, rfl⟩
    simp only [dite_eq_left h, val, preWith, expand_congr salt _ (congrFun h.choose_spec)]
  obtain ⟨G, hG⟩ := G
  rw [List.map_snd_zip (Nat.le_of_eq hz)]
  refine Eq.symm ((ex_congr _ fun _ => hG _).trans ?_)
  rw [ex_named_perm (leaves_perm i) (nodup_paths_leaves i)]
  simp only [← hG]
  rw [ex_mapList_const, length_leaves, ex_vec_of (ex_vec 128 11), avg_leaves fun xs => val (i.leaves.zip xs)]
  exact avg_congr fun c => avg_streams f hk salt i z c fun t => g (t.1, t.2, shown ch z)

theorem treeFits : TreeFits := fun P =>
  ⟨fun f pk w ch h => ⟨real_fits f pk w ch, ideal_fits f (genGivesKeyPairs P f pk w h) ch⟩, shape P⟩

theorem prfBound : PrfBound := fun P f qp D =>
  (zkFromPrf _ _ _ _ (tree P) f sim P.tau P.depth qp D ((treeFits P).1 f) (treeFits P).2).2.2

end Selection.Sdith

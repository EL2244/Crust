import Selection.Proof.Seeds.Hybrids
/-! From the error of a simulator to the games on the tree. -/
namespace Selection.Seeds
open Faest
open Faest.Prog hiding pure bind
variable {α : Type} {S : Scheme} {lam s m : Nat}

theorem all_mass_pos (p : Prog Sig.empty α) : All (fun a => 0 < mass p a) p := by
  induction p with
  | pure a => simp [mass]; decide
  | unif n k ih =>
    refine fun i => (ih i).mono fun a ha => ?_
    have h0 (j) : 0 ≤ mass (k j) a := expect_nonneg _ fun x => by split <;> decide
    have h1 := le_lsum_of_mem (l := Enum.elems) (f := fun j => mass (k j) a) (fun j _ => h0 j) (Enum.complete i)
    show 0 < (unif n k).expect _
    rw [expect_unif, avg, Rat.div_def]
    exact Rat.mul_pos (Std.lt_of_lt_of_le ha h1) (Rat.inv_pos.2 card_pos')
  | query q => exact nomatch q

theorem ex_coinsOnly {O : Sig} {f : (q : O.Q) → O.R q} (p : Prog Sig.empty α) (g : α → Rat) :
    ex f (coinsOnly p) g = p.expect g := by
  induction p with
  | pure a => rfl
  | unif n k ih =>
    show (unif n fun i => withFns f (coinsOnly (k i))).expect g = _
    simp only [expect_unif]; exact avg_congr ih
  | query q => exact nomatch q

theorem zkGame_eq (X : OneTree S lam s m) (f : S.Others) (triple) (world) (qp D)
    (h : ∀ pk w ch, 0 < mass (withFns f S.gen) (pk, w) →
      SameLaw (withFns f (triple pk w ch)) (withFns f (X.session world pk w ch))) :
    S.probOthers f (S.zkGame triple qp D) = pr f (X.treeAdv qp D) world := by
  show ex f _ accept = _
  simp only [Scheme.zkGame, pr, OneTree.treeAdv, bind_eq, ex_bind]
  refine expect_congr_on (all_mass_pos _) fun (pk, w) hm => ?_
  simp only [ex_bind, pure_eq, ex_pure, stage]
  rw [ex_vec_toList _ _ fun l => ex f (D pk l) accept,
    ex_vec_toList X.challenge _ fun cs => ex f (mapList world (cs.map fun (_, _, i) => X.paths i)) fun os =>
      ex f (mapList (fun (x : (S.Row × Option S.Ch × X.Idx) × BitVec s × Opening lam m) =>
        (X.signer pk w x.1.2.1 x.2).bind fun t => .pure (x.1.1, t)) (cs.zip os)) fun l => ex f (D pk l) accept]
  simp only [ex_mapList_zip]
  rw [← ex_mapList_bind]
  refine ex_mapList_congr (fun _ _ g => ?_) _
  simp only [OneTree.challenge, bind_eq, pure_eq, ex_bind, ex_pure]
  refine ex_congr _ fun R => ex_congr _ fun ch => ?_
  refine (h pk w ch hm _).trans ?_
  show ex f _ _ = _
  simp only [OneTree.session, bind_eq, ex_bind]

theorem zkIsTree : ZkIsTree := by
  intro S lam s m X f sim qp D h
  rw [Scheme.advZk, adv_eq, zkGame_eq X f _ _ qp D fun pk w ch hm => (h pk w ch hm).1,
    zkGame_eq X f (fun pk _ => sim pk) _ qp D fun pk w ch hm => (h pk w ch hm).2]

theorem treeAdv_names (X : OneTree S lam s m) (qp D) {ok : Paths → Prop} (h : ∀ i, ok (X.paths i)) :
    (X.treeAdv qp D).Names qp ok := by
  refine always_iff.2 (all_bind.2 (all_of_forall (fun (pk, w) => all_bind.2 (all_of_forall (fun cs => ?_) _)) _))
  refine ⟨by simp, ?_⟩
  simp only [List.mem_map]
  rintro _ ⟨c, -, rfl⟩
  exact h _

theorem level_sublist (j : Nat) (t : Paths) : (t.level j).Sublist t.inner := by
  induction t generalizing j with
  | opened v => cases j <;> simp [Paths.level]
  | leaf v => cases j <;> simp [Paths.level]
  | node v l r il ir =>
    cases j with
    | zero => simp [Paths.level, Paths.inner]
    | succ j => exact ((il j).append (ir j)).cons _
  | free l r il ir =>
    cases j with
    | zero => simp [Paths.level]
    | succ j => exact (il j).append (ir j)

theorem zkFromPrf : ZkFromPrf := by
  intro S lam s m X f sim τ D qp Dist hf hs B
  have hB : B.Names qp fun t => ∃ i, t = X.paths i := treeAdv_names X qp Dist fun i => ⟨i, rfl⟩
  refine ⟨fun j => names_via hB _ ?_, names_via hB _ ?_, fun a b ha hb => ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact ⟨(level_sublist j _).nodup (List.nodup_append.1 (hs i).2.2.2).1, (hs i).2.1 j, i, (level_sublist j _).subset⟩
  · rintro _ ⟨i, rfl⟩
    exact ⟨(List.nodup_append.1 (hs i).2.2.2).2.1, (hs i).2.2.1, i, fun _ h => h⟩
  · rw [zkIsTree S lam s m X f sim qp Dist hf,
      treeHybrids _ _ _ _ f X.T X.Λ B qp D (treeAdv_names X qp Dist fun i => (hs i).1)]
    have := sumTo_le ha
    grind

end Selection.Seeds

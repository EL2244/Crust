import Proof.Shrincs.Wire
import Proof.Shrincs.Correct
/-! For SHRINCS, the family's signer computes the same as the signer on bytes. -/
open Classical
namespace Upgrade.Shrincs.Reference
open ManyKeys Scheme Key
variable {n : ℕ} {tree} (w : (shrincs n tree).World)

theorem pair_eq {f : Fin 2 → Word} {a b} (h0 : f 0 = a) (h1 : f 1 = b) : f = ![a, b] := by
  funext j; fin_cases j; exacts [h0, h1]

theorem val_tw (k c) : ∀ j ≤ 15, val w (.wotsTwLink k c (fin _ j)) = wotsTwLink w.H (w.seed .skSeed) k c j
  | 0, _ => val_prf w rfl
  | j + 1, h => by
    rw [show fin 16 (j + 1) = (fin 15 j).succ by simp [Fin.ext_iff]; omega, val_hash w (t := .wotsTwHash k c (fin _ j)) rfl,
      wotsTwLink, wotsTwChainIter, Nat.sub_zero, List.range'_concat, List.foldl_concat, one_mul, zero_add]
    refine congrArg (fun x => w.H (.hash _ fun _ => x)) (.trans (congrArg _ ?_) (val_tw k c j (by omega)))
    simp [Fin.ext_iff]; omega
theorem val_c (k c) : ∀ j ≤ 15, val w (.wotsCLink k c (fin _ j)) = wotsCLink w.H (w.seed .skSeed) k c j
  | 0, _ => val_prf w rfl
  | j + 1, h => by
    rw [show fin 16 (j + 1) = (fin 15 j).succ by simp [Fin.ext_iff]; omega, val_hash w (t := .wotsCHash k c (fin _ j)) rfl,
      wotsCLink, wotsCChainIter, Nat.sub_zero, List.range'_concat, List.foldl_concat, one_mul, zero_add]
    refine congrArg (fun x => w.H (.hash _ fun _ => x)) (.trans (congrArg _ ?_) (val_c k c j (by omega)))
    simp [Fin.ext_iff]; omega

theorem val_xmss (l t) : ∀ z ≤ 9, ∀ i, val w (.xmssNode l t (fin _ z) (fin _ i)) = xmssNode w.H (w.seed .skSeed) l t z i
  | 0, _, i => (val_hash w (t := .wotsTwPk (l, t, fin _ i)) rfl).trans
      (congrArg (fun x => w.H (.hash _ x)) (funext fun c => val_tw w _ c 15 le_rfl))
  | z + 1, h, i => by
    rw [show fin 10 (z + 1) = (fin 9 z).succ by simp [Fin.ext_iff]; omega,
      val_hash w (t := .xmssTree l t (fin _ z) (fin _ i)) rfl]
    refine congrArg (fun x => w.H (.hash _ x)) (pair_eq (.trans (congrArg _ ?_) (val_xmss l t z (by omega) _))
      (.trans (congrArg _ ?_) (val_xmss l t z (by omega) _))) <;> simp [Tw.ins, Tw.ar, Fin.ext_iff] <;> omega
theorem val_fors (t k) : ∀ z ≤ 13, ∀ i, val w (.forsNode t k (fin _ z) (fin _ i)) = forsNode w.H (w.seed .skSeed) t k z i
  | 0, _, i => (val_hash w (t := .forsLeaf t k (fin _ i)) rfl).trans
      (congrArg (fun x => w.H (.hash _ fun _ => x)) (val_prf w rfl))
  | z + 1, h, i => by
    rw [show fin 14 (z + 1) = (fin 13 z).succ by simp [Fin.ext_iff]; omega,
      val_hash w (t := .forsTree t k (fin _ z) (fin _ i)) rfl]
    refine congrArg (fun x => w.H (.hash _ x)) (pair_eq (.trans (congrArg _ ?_) (val_fors t k z (by omega) _))
      (.trans (congrArg _ ?_) (val_fors t k z (by omega) _))) <;> simp [Tw.ins, Tw.ar, Fin.ext_iff] <;> omega

theorem val_leaf (z i) (hz : z ≤ 255) (hi : i < 2 ^ 64) (e : tree (fin _ z) (fin _ i) = .leaf) :
    val w (.fxmssNode (fin _ z) (fin _ i)) = fxmssLeaf w.H (w.seed .skSeed) z i := by
  have a : (fin 256 z).val = z := Nat.mod_eq_of_lt (by omega)
  have b : (fin (2 ^ 64) i).val = i := Nat.mod_eq_of_lt hi
  unfold fxmssLeaf
  split_ifs with h
  · refine (val_hash w (t := .wotsCPk ⟨(⟨z, h.1⟩, ⟨i, hi⟩), h.2.2⟩) ?_).trans
      (congrArg (fun x => w.H (.hash _ x)) (funext fun c => val_c w _ c 15 le_rfl))
    simp only [Build.dfn, e]
    rw [dite_eq_left (by rw [a, b]; tauto)]
    congr 4; exacts [Fin.ext a, Fin.ext b]
  · refine val_const w ?_
    simp only [Build.dfn, e]
    rw [dite_eq_right (by rw [a, b]; tauto)]
theorem val_fxmss : ∀ z ≤ 255, ∀ i < 2 ^ 64,
    val w (.fxmssNode (fin _ z) (fin _ i)) = fxmssNode w.H (w.seed .skSeed) tree z i
  | 0, h, i, hi => by
    rw [fxmssNode]
    split <;> rename_i e
    · exact val_leaf w 0 i h hi e
    all_goals exact val_const w (by simp only [Build.dfn, show tree (fin _ 0) _ = _ from e]; try rfl)
  | z + 1, h, i, hi => by
    rw [fxmssNode]
    split <;> rename_i e
    · exact val_leaf w _ i h hi e
    · have s : fin 256 (z + 1) = (fin 255 z).succ := by simp [Fin.ext_iff]; omega
      rw [val_hash w (t := .fxmssTree (fin _ z) (fin _ i)) (by simp only [Build.dfn, e]; rw [s]; rfl)]
      refine congrArg (fun x => w.H (.hash _ x)) (pair_eq
        (.trans (congrArg _ ?_) (val_fxmss z (by omega) _ (Nat.mod_lt _ (by omega))))
        (.trans (congrArg _ ?_) (val_fxmss z (by omega) _ (Nat.mod_lt _ (by omega))))) <;>
        simp [Tw.ins, Tw.ar, Fin.ext_iff] <;> omega
    · exact val_const w (by simp only [Build.dfn, e])

theorem roots_eq : roots w = shrincsKeygen w.H (w.seed .skSeed) (w.seed .skPrf) tree :=
  Prod.ext ((val_xmss w 4 0 9 le_rfl 0).trans (root_eq ..).symm) (val_fxmss w 255 le_rfl 0 (by omega))

theorem sign_inl (k y) : signLayer w (.inl k) (.inl y) = some (none, xmssSign w.H (w.seed .skSeed) y k) := by
  obtain ⟨l, t, k⟩ := k
  rw [signLayer, grind, ite_eq_right (show ¬ Grinds (S := scheme n 1) (.inl _) from id)]
  refine congrArg (fun x => some (none, x)) ?_
  refine (congrArg (List.map _) (order_inl l t k y)).trans (List.map_append.trans (congrArg₂ _ ?_ ?_))
  · exact List.map_ofFn.trans (congrArg _ (funext fun c => val_tw w _ c _ (Nat.le_of_lt_succ (wotsTwIndex_lt _ _))))
  · exact List.map_map.trans (List.map_congr_left fun z hz => by
      simpa using val_xmss w l t z (by simp at hz; omega) _)

theorem sign_hypertree : ∀ m l t k p r, (scheme n 1).Stacks p (hypertree m l t k) r →
    ∃ ls, ((hypertree m l t k).mapM fun k => signLayer w (.inl k) (.inl (val w ((scheme n 1).signs k)))) = some ls ∧
      ls.flatMap (·.2) = hypertreeSign w.H (w.seed .skSeed) m l t k (val w p)
  | 0, _, _, _, _, _, _ => ⟨[], rfl, rfl⟩
  | m + 1, l, t, k, p, r, s => by
    obtain ⟨ls, a, b⟩ := sign_hypertree m _ _ _ _ r s.2
    have e := sign_inl w (fin _ l, fin _ t, fin _ k) (val w p)
    refine ⟨(none, xmssSign w.H (w.seed .skSeed) (val w p) (fin _ l, fin _ t, fin _ k)) :: ls, ?_, ?_⟩
    · rw [hypertree, List.mapM_cons, s.1, e, a]; rfl
    · rw [List.flatMap_cons, b, hypertreeSign, ← val_xmss w _ _ 9 le_rfl 0]; rfl

/-- A stateless request within the limit is answered with the signature on bytes. -/
theorem answer_signL (s m) (h : count s < 2 ^ 40) : (answer w s (.signL m)).1.map encode =
    some (signStateless w.H (w.seed .skSeed) (w.seed .skPrf) tree m) := by
  have e : search w m = some (w.H (.prfL (w.seed .skPrf) ((scheme n 1).bind .prfL (roots w) m) (0 : Fin 1))) := by
    simp [search, usable]
  rw [answer, ite_eq_left h, e]
  dsimp only
  generalize hd : digestL w m _ = d
  obtain ⟨ls, a, b⟩ := sign_hypertree w _ _ _ _ _ _ ((shrincs n tree).stacked d trivial)
  have f : ((scheme n 1).opens d).map (val w) = forsSign w.H (w.seed .skSeed) d (fin _ (digestTree d)) (fin _ (digestPair d)) :=
    List.map_flatMap.trans (List.flatMap_congr fun j _ => congrArg₂ _ (val_prf w rfl)
      (List.map_map.trans (List.map_congr_left fun z hz => val_fors w _ _ z (by simp at hz; omega) _)))
  have g := eval_few w.H (val w) d
  rw [evalP_val w _ ((shrincs n tree).fits d trivial) (usable d).2.1 fun _ _ => rfl, f] at g
  rw [finishL, a, signStateless, slhDsaSign_eq, signWords, ← roots_eq, ← val_xmss w 4 0 9 le_rfl 0]
  simp only [Option.map_some, encode, b, List.append_nil, g]
  rw [f, ← hd]; rfl

theorem find_range {α} (N) {p : Fin N → Bool} {p' : ℕ → Bool} {f : Fin N → α} {f' : ℕ → α} (a : ∀ c, p c = p' c)
    (b : ∀ c, f c = f' c) : ((List.finRange N).find? p).map f = ((List.range N).find? p').map f' := by
  rw [← List.map_coe_finRange_eq_range, List.find?_map, Option.map_map, funext a, funext b]; rfl

theorem signF_eq (p m) : (signF w p m).map encode = signStateful w.H (w.seed .skSeed) (w.seed .skPrf) tree p m := by
  rw [signF, signStateful, ← roots_eq, signLayer, grind, ite_eq_left (show Grinds (S := scheme n 1) (.inr p) from trivial),
    Option.map_map, Option.map_map, Option.map_map]
  have e (d) (c : Fin (2 ^ 16)) : hGrind w.H p d c = w.H (.ctr (.inr p) (.inr d) c) :=
    congrArg (fun c => w.H (.ctr _ _ c)) (fin_val c)
  refine find_range _ (fun c => by rw [e]; exact decide_eq_decide.2 (and_iff_right c.2)) fun c => ?_
  · simp only [Function.comp, encode, Option.elim_some, e]
    congr 2
    refine (congrArg (List.map _) (order_inr p _)).trans (List.map_append.trans (congrArg₂ _ ?_ ?_))
    · exact List.map_ofFn.trans (congrArg _ (funext fun c => val_c w _ c _ (Nat.le_of_lt_succ (base2b_lt _ _ 4 _))))
    · refine List.map_map.trans (List.map_congr_left fun z hz => val_fxmss w _ (by simp at hz; omega) _ ?_)
      have := Nat.div_le_self p.1.2 (2 ^ z); have := p.1.2.2
      rw [xor_one]; omega

theorem accepts_iff {V} [Inhabited V] {S : Scheme V} (H pk m σ) :
    (verify (S := S) pk m σ).eval H = PMF.pure true ↔ verifyP H pk m σ = true := by
  rw [ret_verify H pk m σ]
  exact ⟨fun h => (PMF.mem_support_pure_iff _ _).1 (h ▸ (PMF.mem_support_pure_iff _ _).2 rfl), congrArg _⟩

end Upgrade.Shrincs.Reference

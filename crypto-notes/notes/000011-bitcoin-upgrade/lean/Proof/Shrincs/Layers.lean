import Proof.Shrincs.Verify
/-! One layer, the hypertree and the few-time key, on lists of hash values. -/
open Classical
namespace Upgrade.Shrincs.Reference
open ManyKeys Scheme
variable {n tries : ℕ} (H : ∀ i : (scheme n tries).In, (scheme n tries).Out i) (v : Pos → Word)

theorem map_place : ∀ (ord : List Pos) (x : List Word), ord.Nodup → x.length = ord.length →
    ord.map (place (S := scheme n tries) ord x) = x
  | [], [], _, _ => rfl
  | a :: ord, b :: x, h, l => by
    obtain ⟨na, h⟩ := List.nodup_cons.1 h
    rw [List.map_cons, ← map_place ord x h (by simpa using l)]
    congr 1
    · simp [place]
    · rw [map_place ord x h (by simpa using l)]
      refine (List.map_congr_left fun p hp => ?_).trans (map_place ord x h (by simpa using l))
      simp [place, List.lookup_cons, beq_false_of_ne (show p ≠ a from fun e => na (e ▸ hp))]

theorem rootP_iff {pl ord} {f : (ℕ → Word) → Word} (nd : List.Nodup ord)
    (h : ∀ v, evalP H v pl = f ((ord.map v).getD · 0)) (x r) :
    rootP H pl ord [] x = some r ↔ x.length = ord.length ∧ f (x.getD · 0) = r := by
  rw [rootP, List.append_nil]
  split_ifs with e
  · rw [h, ← e]; simpa using fun _ => by simpa using congrArg List.length e
  · simpa using fun l => (e (map_place ord x nd l).symm).elim

theorem order_inl (l t k y) : order (S := scheme n tries) (.inl (l, t, k)) y =
    (List.ofFn fun c : Fin 35 => Pos.wotsTwLink (l, t, k) c (fin _ (wotsTwIndex y c))) ++
    (List.range 9).map fun z => .xmssNode l t (fin _ (0 + z)) (fin _ (k / 2 ^ z ^^^ 1)) :=
  congrArg _ (by convert siblings_xmss l t 9 0 k le_rfl)
theorem order_inr (p : KF) (y) : order (S := scheme n tries) (.inr p) y =
    (List.ofFn fun c : Fin 32 => Pos.wotsCLink p c (fin _ (base2b y 128 4 c))) ++
    (List.range (255 - p.1.1)).map fun z => .fxmssNode (fin _ (p.1.1 + z)) (fin _ (p.1.2 / 2 ^ z ^^^ 1)) :=
  congrArg _ (by convert siblings_fxmss (255 - p.1.1) p.1.1 p.1.2 (by omega))

theorem nodup_order (k y) : (order (S := scheme n tries) k y).Nodup := by
  rcases k with ⟨l, t, k⟩ | p <;> (first | rw [order_inl] | rw [order_inr]) <;>
    refine List.Nodup.append (List.nodup_ofFn.2 fun _ _ e => by simp_all)
      (List.nodup_range.map_on fun a ha b hb e => ?_) fun _ a b => ?_
  iterate 2
    · simp [Fin.ext_iff] at e ha hb; omega
    · obtain ⟨_, rfl⟩ := List.mem_ofFn.1 a
      obtain ⟨_, _, ⟨⟩⟩ := List.mem_map.1 b

theorem getD_left {m} (f : Fin m → Word) (l) (c : Fin m) : (List.ofFn f ++ l).getD c 0 = f c := by
  simp [List.getElem?_append_left]
theorem getD_right {m k} (f : Fin m → Word) (g : ℕ → Word) (j) (h : j < k) :
    (List.ofFn f ++ (List.range k).map g).getD (m + j) 0 = g j := by
  simp [h]

theorem getD_map {m k} (f : Fin m → Pos) (g : ℕ → Pos) : (∀ c : Fin m, ((List.ofFn f ++ (List.range k).map g).map v).getD c 0 = v (f c)) ∧
    ∀ j < k, ((List.ofFn f ++ (List.range k).map g).map v).getD (m + j) 0 = v (g j) := by
  simp only [List.map_append, List.map_ofFn, List.map_map]
  exact ⟨getD_left _ _, getD_right _ _⟩

theorem fin_val {m} [NeZero m] (j : Fin m) : fin m j = j := Fin.ofNat_val_eq_self j

theorem eval_inl (k y) : evalP H v (plan (.inl k) y) =
    xmssPubkeyFromSig H (((order (S := scheme n tries) (.inl k) y).map v).getD · 0) y k := by
  obtain ⟨l, t, k⟩ := k
  refine (eval_xmssPath H v l t 9 0 k _ le_rfl).trans ?_
  rw [order_inl]
  refine Eq.trans ?_ (merkle_congr _ _ _ _ _ fun j h => ((getD_map v _ _).2 j h).symm)
  congr 1
  refine congrArg (fun x => H (.hash _ x)) (funext fun c => (eval_chain H v (.inl _) c _
    (fun x j => H (.hash (.wotsTwHash (l, t, k) c (fin _ j)) fun _ => x)) (fun x j => by rw [fin_val]) _ (Fin.le_last _)).trans ?_)
  refine Eq.trans ?_ (congrArg (wotsTwChainIter H · _ _ _ _) ((getD_map v _ _).1 c).symm)
  simp [wotsTwChainIter, Nat.mod_eq_of_lt (wotsTwIndex_lt _ _)]

def fxmssRoot (p : KF) (y : Word) (s : ℕ → Word) : Word :=
  merkleRoot (fxmssHash H) (255 - p.1.1) p.1.1 p.1.2 (H (.hash (.wotsCPk p) fun c =>
    wotsCChainIter H (s c) (base2b y 128 4 c) 15 p c)) fun j => s (32 + j)

theorem eval_inr (p : KF) (y) : evalP H v (plan (.inr p) y) =
    fxmssRoot H p y (((order (S := scheme n tries) (.inr p) y).map v).getD · 0) := by
  refine (eval_fxmssPath H v _ _ _ _ (by omega)).trans ?_
  rw [order_inr]
  refine Eq.trans ?_ (merkle_congr _ _ _ _ _ fun j h => ((getD_map v _ _).2 j h).symm)
  congr 1
  refine congrArg (fun x => H (.hash _ x)) (funext fun c => (eval_chain H v (.inr _) c _
    (fun x j => H (.hash (.wotsCHash p c (fin _ j)) fun _ => x)) (fun x j => by rw [fin_val]) _ (Fin.le_last _)).trans ?_)
  refine Eq.trans ?_ (congrArg (wotsCChainIter H · _ _ _ _) ((getD_map v _ _).1 c).symm)
  simp [wotsCChainIter, Nat.mod_eq_of_lt (show base2b y 128 4 c < 16 from base2b_lt _ _ 4 _)]

theorem layer_inl (k y l r) : layerP H (.inl k) (.inl y) l = some r ↔
    l.1 = none ∧ l.2.length = 44 ∧ xmssPubkeyFromSig H (l.2.getD · 0) y k = r := by
  have g : ¬ Grinds (S := scheme n tries) (.inl k) := id
  obtain ⟨_ | c, x⟩ := l
  · have : (order (S := scheme n tries) (.inl k) y).length = 44 := by rw [order_inl]; simp
    simp only [layerP, digitsP, ite_eq_right g, Sum.getLeft?, Option.bind_some, true_and, ← this]
    exact rootP_iff H (f := fun s => xmssPubkeyFromSig H s y k) (nodup_order _ _) (eval_inl H · k y) _ _
  · simp [layerP, digitsP, g]

theorem layer_inr (p : KF) (d l r) : layerP H (.inr p) (.inr d) l = some r ↔ ∃ c : Fin (2 ^ 16), l.1 = some c ∧
    l.2.length = 32 + (255 - p.1.1) ∧ fxmssPubkeyFromSig H c (l.2.getD · 0) d p = some r := by
  have g : Grinds (S := scheme n tries) (.inr p) := trivial
  obtain ⟨_ | c, x⟩ := l
  · simp [layerP, digitsP, g]
  · have (y : Word) : (order (S := scheme n tries) (.inr p) y).length = 32 + (255 - p.1.1) := by
      rw [order_inr]; simp [-List.ofFn_succ]
    have e : hGrind H p d c = H (.ctr (.inr p) (.inr d) c) := congrArg (fun c => H (.ctr _ _ c)) (fin_val c)
    simp only [layerP, digitsP, ite_eq_left (And.intro g c.2), Option.some.injEq, exists_eq_left', fxmssPubkeyFromSig,
      wotsCPubkeyFromSig, e]
    split_ifs
    · rw [Option.bind_some, rootP_iff H (nodup_order _ _) (eval_inr H · p _), this]; simp only [fxmssRoot, Option.map_some, Option.some.injEq]; rw [e]
    · simp

theorem xmss_congr {s s' : ℕ → Word} (h : ∀ j < 44, s j = s' j) (y k) :
    xmssPubkeyFromSig H s y k = xmssPubkeyFromSig H s' y k := by
  rw [xmssPubkeyFromSig, xmssPubkeyFromSig, merkle_congr (p' := fun j => s' (35 + j)) _ _ _ _ _ fun j _ => h _ (by omega)]
  congr 1
  exact congrArg (fun x => H (.hash _ x)) (funext fun c : Fin 35 =>
    congrArg (wotsTwChainIter H · _ _ _ _) (h c (by omega)))

theorem layers_iff : ∀ m l t k y ls r, layersP H (hypertree m l t k) y ls = some r ↔ ls.length = m ∧
    (∀ L ∈ ls, L.1 = none ∧ L.2.length = 44) ∧ hypertreeRootFromSig H m l t k ((ls.flatMap (·.2)).getD · 0) y = r
  | 0, _, _, _, _, [], _ | 0, _, _, _, _, _ :: _, _ | _ + 1, _, _, _, _, [], _ => by
    simp [hypertree, layersP, hypertreeRootFromSig]
  | m + 1, l, t, k, y, L :: ls, r => by
    have := layer_inl H (fin _ l, fin _ t, fin _ k) y L
    simp only [hypertree, layersP, Option.bind_eq_some_iff, this, layers_iff m, hypertreeRootFromSig,
      List.length_cons, Nat.add_right_cancel_iff, List.forall_mem_cons, List.flatMap_cons]
    by_cases h : L.2.length = 44
    · rw [xmss_congr H (s := fun j => (L.2 ++ _).getD j 0) (s' := (L.2.getD · 0)) fun j hj => by
        simp [List.getElem?_append_left (h ▸ hj)]]
      simp only [← h, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left]
      simp; tauto
    · simp [h]

end Upgrade.Shrincs.Reference

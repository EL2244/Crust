import Selection.Proof.MqomOne.Line
/-! The table, `Rec`, the bijection, and the signer as an instance of `preWith`. -/
namespace Selection.MqomOne
open Faest Selection.Mqom
variable {P : Mqom.Params}

theorem det_finish (pk w salt t l) : Deterministic (finish (P := P) pk w salt t l) :=
  det_bind (det_equations _) fun _ => det_bind (det_tabulate fun _ => det_line _ _ _ _ _) fun _ => trivial
theorem det_preFrom (pk w salt r) : Deterministic (preFrom (P := P) pk w salt r) :=
  det_bind (det_expand _ _ _) fun _ => det_bind (det_leavesWith _ _ _) (det_finish _ _ _ _)
theorem det_fromSeeds (pk salt i s c aux a) : Deterministic (fromSeeds (P := P) pk salt i s c aux a) :=
  det_bind (det_equations _) fun _ => det_bind (det_leavesWith _ _ _) fun _ =>
    det_bind (det_tabulate fun _ => det_evalLine _ _ _ _ _ _ _ _) fun _ => trivial
theorem det_recompute (pk salt i z c aux a) : Deterministic (recompute (P := P) pk salt i z c aux a) :=
  det_bind (det_expandOpen _ _ _) fun _ => det_fromSeeds _ _ _ _ _ _ _
theorem det_preWith (pk w salt i z β c a b) : Deterministic (preWith (P := P) pk w salt i z β c a b) :=
  det_bind (det_expandOpen _ _ _) fun _ => det_bind (det_leavesWith _ _ _) (det_finish _ _ _ _)

/-! The table -/

theorem foldr_summands {n : Nat} (x : Vector K n) (idx : List Nat) :
    (List.finRange n).foldr (fun j acc =>
      (Vector.ofFn fun c : Fin n => (idx.map fun k => if c.val = k then (1 : K) else 0).sum)[j] * x[j] + acc) 0 =
    (idx.map (x.getD · 0)).sum := by
  simp only [Fin.getElem_fin, Vector.getElem_ofFn]
  have add (a b : Fin n → K) (l : List (Fin n)) : l.foldr (fun j acc => (a j + b j) * x[j.val] + acc) 0 =
      l.foldr (fun j acc => a j * x[j.val] + acc) 0 + l.foldr (fun j acc => b j * x[j.val] + acc) 0 := by
    induction l with
    | nil => exact (GF.add_zero _).symm
    | cons j l ih => simp only [List.foldr_cons, ih]; grind
  induction idx with
  | nil => simpa [List.filter_eq_nil_iff.2] using foldr_select (fun j => x[j.val]) (fun _ => False) (List.finRange n)
  | cons k idx ih =>
    simp only [List.map_cons, List.sum_cons, add, ih]
    congr 1
    rw [foldr_select (fun j => x[j.val]) (fun j : Fin n => j.val = k)]
    by_cases h : k < n
    · rw [filter_eq_single ⟨k, h⟩]; simp [Vector.getD, h, GF.add_zero]
    · rw [List.filter_eq_nil_iff.2 fun j _ => by have := j.isLt; simp; omega]; simp [Vector.getD, h]

theorem phi_table (tree : Heap K (shape P)) (ch : BitVec 32 × Indices P) :
    (scheme P).phi (some ch) (table tree) = (mask ch.2).opened tree := by
  show (rows ch.2).map _ = _
  rw [rows, List.map_map, ← Heap.summands_spec (tree.sum :: tree.firsts) (mask ch.2) tree [0] 1 [tree.sum] []
    (by simp) rfl (by simp [GF.add_zero])]
  refine List.map_congr_left fun idx _ => (foldr_summands (table tree) idx).trans ?_
  congr 2; funext k
  have := tree.length_firsts.trans size_shape
  by_cases h : k < leafCount P
  · simp [table, Vector.getD, h]
  · simp [table, Vector.getD, h, List.getD_eq_getElem?_getD, List.getElem?_eq_none (l := tree.sum :: tree.firsts)
      (show _ ≤ k by simp; omega)]

theorem tableReleases : TableReleases := fun _ => ⟨size_shape, phi_table⟩

/-! The mask -/

theorem pos_lt (e : Fin P.tau) {j : Nat} (hj : j < 2 ^ P.ell) : P.tau * j + e < leafCount P :=
  Nat.lt_of_lt_of_le (by rw [Nat.mul_succ]; omega) (Nat.mul_le_mul_left _ hj)

theorem getElem?_hide {α : Type} (i : Indices P) (t : Heap α (shape P)) {p : Nat} (hp : p < leafCount P) :
    ((mask i).hide t).toList[p]? = some (if (i.getD (p % P.tau) 0).toNat = p / P.tau then none else t.toList[p]?) := by
  have h1 : p < t.toList.length := by rwa [Heap.length_toList, size_shape]
  simp [Heap.toList_hide, mask, Heap.toList_ofFn, List.getElem?_zipWith, size_shape, hp, h1]

theorem seed_hide (i : Indices P) (t : Heap K (shape P)) (e : Fin P.tau) {j : Nat} (hj : j < 2 ^ P.ell) :
    ((mask i).hide t).toList.toArray.getD (P.tau * j + e) none =
      if j = i[e].toNat then none else some (t.toList.getD (P.tau * j + e) 0) := by
  have h1 : P.tau * j + e < t.toList.length := by rw [Heap.length_toList, size_shape]; exact pos_lt e hj
  have := e.isLt
  simp [Array.getD_eq_getD_getElem?, getElem?_hide i t (pos_lt e hj), Nat.mod_eq_of_lt this,
    Nat.mul_add_div (show 0 < P.tau by omega), Nat.div_eq_of_lt this, Vector.getD, eq_comm, h1]

theorem hide_fill (i : Indices P) (t : Heap K (shape P)) (β) :
    (mask i).hide (fill ((mask i).hide t) β) = (mask i).hide t := by
  apply Heap.toList_inj; apply List.ext_getElem?; intro p
  by_cases hp : p < leafCount P
  · rw [getElem?_hide _ _ hp, getElem?_hide _ _ hp]
    have h1 : p < t.toList.length := by rwa [Heap.length_toList, size_shape]
    split
    · rfl
    · rename_i h
      simp [fill, Heap.toList_ofFn, size_shape, hp, Array.getD_eq_getD_getElem?, getElem?_hide _ _ hp, ite_eq_right h, h1,
        -BitVec.ofNat_eq_ofNat]
  · simp [Heap.length_toList, size_shape, Nat.le_of_not_lt hp]

theorem fill_hide (i : Indices P) (t : Heap K (shape P)) :
    fill ((mask i).hide t) (.ofFn fun e => t.toList.getD (P.tau * i[e].toNat + e) 0) = t := by
  apply Heap.toList_inj; apply List.ext_getElem (by simp [Heap.length_toList]); intro p h1 h2
  have hp : p < leafCount P := by rwa [Heap.length_toList, size_shape] at h2
  have hm := Nat.mod_lt p (show 0 < P.tau by have := two_le_tau (P := P); omega)
  simp only [fill, Heap.toList_ofFn, List.getElem_map, List.getElem_range', Array.getD_eq_getD_getElem?,
    List.getElem?_toArray, Nat.zero_add, Nat.one_mul, getElem?_hide _ _ hp, Option.getD_some]
  split
  · rename_i h
    simp only [Vector.getD, Array.getD_eq_getD_getElem?, Vector.getElem?_toArray, Vector.getElem?_eq_getElem hm,
      Option.getD_some] at h
    simp [Vector.getD, hm, h, Nat.div_add_mod, h2]
  · simp [h2]

variable (f : Fns P)

theorem ev_leavesWith (salt) (i : Indices P) (t : Heap K (shape P)) (hd) :
    ev f (leavesWith salt ((mask i).hide t) hd) = .ofFn fun e =>
      rep P i[e].toNat (fun j => ev f (leaf salt e (t.toList.getD (P.tau * j + e) 0))) (hd e) := by
  simp only [leavesWith, ev_tabulate, ev_mapM, map_treeOfFn, rep]
  congr 1; funext e
  refine treeOfFn_congr fun j hj => ?_
  rw [seed_hide i t e hj]; split <;> rfl

theorem answer_of_lt (lines : Vector (Line P) P.tau) {e : Nat} (he : e < P.tau) :
    answer lines e = (lines[e].α₀, lines[e].α₁) := by simp [answer, he]

theorem slopes_assemble (pk salt) (lines : Vector (Line P) P.tau) :
    slopes (assemble pk salt lines).1 (assemble pk salt lines).2 = lines.map (·.α₁) := by
  have := two_le_tau (P := P)
  ext e he : 1
  simp only [slopes, assemble, Vector.getElem_ofFn, Vector.getElem_map]
  split
  · simp [Vector.getD, show e < P.tau - 2 by omega, answer_of_lt _ he]
  · split
    · simp [show P.tau - 2 = e by omega, answer_of_lt _ he]
    · simp [show P.tau - 1 = e by omega, answer_of_lt _ he]

variable (pk : PK P) (w : Vector K 2) (salt : K) (i : Indices P) (z : List K) (c : Vector (K × K) P.tau)

/-- A tree whose open leaves are those that `z` gives. -/
noncomputable def someTree : Heap K (shape P) := Classical.choose (openSeeds_eq_hide f salt (mask i) z)

theorem ev_expandOpen : ev f (expandOpen salt (mask i) z) = (mask i).hide (someTree f salt i z) :=
  Classical.choose_spec (openSeeds_eq_hide f salt (mask i) z)

noncomputable def repWith (e : Fin P.tau) (hd : Leaf) : Tree Leaf P.ell :=
  rep P i[e].toNat (fun j => ev f (leaf salt e ((someTree f salt i z).toList.getD (P.tau * j + e) 0))) hd

noncomputable def linesWith (θw : Vector (K × K) P.tau) (θv : Vector K P.tau) : Vector (Line P) P.tau := .ofFn fun e =>
  ev f (line (ev f (equations pk.seed)) w salt e (repWith f salt i z e ⟨c[e], θw[e], θv[e]⟩))

theorem ev_preWith (β θw θv) : ev f (preWith pk w salt i z β c θw θv) =
    ((assemble pk salt (linesWith f pk w salt i z c θw θv)).1, (assemble pk salt (linesWith f pk w salt i z c θw θv)).2,
      table (fill (openSeeds f salt (mask i) z) β)) := by
  simp only [preWith, finish, ev_bind, ev_tabulate, ev_pure, linesWith, repWith, openSeeds, ev_expandOpen,
    ev_leavesWith, Fin.getElem_fin, Vector.getElem_ofFn]

noncomputable def evalLines (aux : Vector (K × K) P.tau) (α₁ : Vector K P.tau) : Vector (Line P) P.tau := .ofFn fun e =>
  ev f (evalLine (ev f (equations pk.seed)) pk.y salt e i[e].toNat (repWith f salt i z e ⟨c[e], (0, 0), 0⟩) aux[e] α₁[e])

theorem ev_recompute (aux α₁) :
    ev f (recompute pk salt i z c aux α₁) = assemble pk salt (evalLines f pk salt i z c aux α₁) := by
  simp only [recompute, fromSeeds, ev_bind, ev_tabulate, ev_pure, evalLines, repWith, ev_expandOpen, ev_leavesWith,
    Fin.getElem_fin, Vector.getElem_ofFn]

theorem evalLines_spec (aux α₁) (e : Nat) (he : e < P.tau) : let l := (evalLines f pk salt i z c aux α₁)[e]
    l.aux = aux[e] ∧ l.α₁ = α₁[e] ∧ l.coms.get i[e].toNat = c[e] := by
  simp [evalLines, evalLine, Tree.get_map, repWith, get_rep (BitVec.isLt _)]

variable {f pk w} in
theorem evalLines_linesWith (h : KeyPair f pk w) (θw θv) :
    evalLines f pk salt i z c ((linesWith f pk w salt i z c θw θv).map (·.aux))
      ((linesWith f pk w salt i z c θw θv).map (·.α₁)) = linesWith f pk w salt i z c θw θv := by
  ext e he : 1
  simp only [evalLines, linesWith, Fin.getElem_fin, Vector.getElem_ofFn, Vector.getElem_map, (keyPair_iff ..).1 h]
  exact evalLine_rep f (BitVec.isLt _) ..

theorem cut_linesWith (θw θv) (e : Nat) (he : e < P.tau) :
    cut P (linesWith f pk w salt i z c θw θv)[e].aux.2 = (linesWith f pk w salt i z c θw θv)[e].aux.2 := by
  simp only [linesWith, Vector.getElem_ofFn, ev_line, cut_cut]

/-- The map from streams to masked values with the dropped bits, and free coefficients. -/
noncomputable def answers (θ : Vector (K × K) P.tau × Vector K P.tau) : Vector (K × K) P.tau × Vector K P.tau :=
  (.ofFn fun e => ((linesWith f pk w salt i z c θ.1 θ.2)[e].aux.1,
      (linesWith f pk w salt i z c θ.1 θ.2)[e].aux.2 + (θ.2[e] + cut P θ.2[e])),
    (linesWith f pk w salt i z c θ.1 θ.2).map (·.α₁))

theorem cut_answers (θ) : (answers f pk w salt i z c θ).1.map (fun a => (a.1, cut P a.2)) =
    (linesWith f pk w salt i z c θ.1 θ.2).map (·.aux) := by
  ext e he : 1
  simp only [answers, Vector.getElem_map, Vector.getElem_ofFn, Fin.getElem_fin]
  rw [← cut_linesWith, cut_join, cut_linesWith]
theorem snd_answers (θ) : (answers f pk w salt i z c θ).2 = (linesWith f pk w salt i z c θ.1 θ.2).map (·.α₁) := rfl
theorem rest_answers (θ) :
    (answers f pk w salt i z c θ).1.map (fun a => a.2 + cut P a.2) = θ.2.map fun v => v + cut P v := by
  ext e he : 1
  have := congrArg (·[e].2) (cut_answers f pk w salt i z c θ)
  simp only [answers, Vector.getElem_map, Vector.getElem_ofFn, Fin.getElem_fin] at this ⊢
  rw [this]; grind

theorem answers_inj (θ θ') (h : answers f pk w salt i z c θ = answers f pk w salt i z c θ') : θ = θ' := by
  have h1 := cut_answers f pk w salt i z c θ
  have h3 := rest_answers f pk w salt i z c θ
  rw [h, cut_answers] at h1
  rw [h, rest_answers] at h3
  have H e (he : e < P.tau) : θ.1[e] = θ'.1[e] ∧ θ.2[e] = θ'.2[e] :=
    line_rep_inj f (BitVec.isLt i[e]) _ (ev f (equations pk.seed)) w salt e c[e]
      (by simpa [linesWith, repWith] using congrArg (·[e]) h1.symm)
      (by simpa [answers, linesWith, repWith] using congrArg (·.2[e]) h) (by simpa using congrArg (·[e]) h3.symm)
  exact Prod.ext (Vector.ext fun e he => (H e he).1) (Vector.ext fun e he => (H e he).2)

theorem opened_fill (hz : z.length = (mask i).cover) (β) :
    (mask i).opened (fill (openSeeds f salt (mask i) z) β) = z :=
  opened_of_hide f salt hz (by rw [openSeeds, ev_expandOpen, hide_fill])

theorem recOfSigner : RecOfSigner := by
  intro P (f : Fns P) pk w salt i z β c θw θv pub a x hk h
  rw [yields_iff (det_preWith ..), ev_preWith] at h
  cases h
  rw [yields_iff (det_recompute ..), slopes_assemble, ev_recompute]
  exact congrArg _ (evalLines_linesWith salt i z c hk θw θv)

theorem pub_recompute {aux} {α₁ α₁' : Vector K P.tau} (H : ∀ e : Fin P.tau, e + 2 < P.tau → α₁[e] = α₁'[e]) :
    (ev f (recompute pk salt i z c aux α₁)).1 = (ev f (recompute pk salt i z c aux α₁')).1 := by
  simp only [ev_recompute, assemble, Pub.mk.injEq, true_and]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext e he : 1; simp only [evalLines, evalLine, ev_bind, ev_pure, Vector.getElem_map, Vector.getElem_ofFn]
  · ext e he : 1; simp only [evalLines, evalLine, ev_bind, ev_pure, Vector.getElem_map, Vector.getElem_ofFn]
  · ext e he : 1; simp only [evalLines, evalLine, ev_bind, ev_pure, Vector.getElem_map, Vector.getElem_ofFn]
  · ext e he : 1
    have := H ⟨e, by omega⟩ (by show e + 2 < _; omega)
    simp only [Fin.getElem_fin] at this
    simp only [Vector.getElem_ofFn, answer_of_lt _ (show e < P.tau by omega), evalLines, Fin.getElem_fin, this]

theorem copies_recompute (aux) (α₁ : Vector K P.tau) : let r := ev f (recompute pk salt i z c aux α₁)
    r.1.pk = pk ∧ r.1.salt = salt ∧ r.1.aux = aux ∧ slopes r.1 r.2 = α₁ ∧
      (Vector.ofFn fun e : Fin P.tau => r.1.coms[e].get i[e].toNat) = c := by
  simp only [ev_recompute, slopes_assemble]
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩ <;> ext e he : 1 <;>
    simp [assemble, evalLines_spec f pk salt i z c aux α₁ e he]

theorem recCopies : RecCopies := by
  intro P (f : Fns P) pk salt i z c aux α₁ α₁' pub a pub' a' h h'
  rw [yields_iff (det_recompute ..)] at h h'
  have := copies_recompute f pk salt i z c aux α₁
  have e := pub_recompute f pk salt i z c (aux := aux) (α₁ := α₁) (α₁' := α₁')
  simp only [h, h'] at this e
  exact ⟨this.2.2.1, this.2.2.2.1, e⟩

theorem streamsBijective : StreamsBijective := by
  intro P (f : Fns P) pk w salt i z β c aux α₁ Gives
  have H θ : Gives θ ↔ answers f pk w salt i z c θ = (aux, α₁) := by
    simp only [Gives, yields_iff (det_preWith ..), ev_preWith, Prod.mk.injEq]
    constructor
    · rintro ⟨_, _, _, ⟨rfl, rfl, rfl⟩, h1, h2, h3⟩
      refine Prod.ext (Vector.ext fun e he => ?_) ((slopes_assemble ..).symm.trans h2)
      have e1 := congrArg (·[e]) ((cut_answers f pk w salt i z c θ).trans h1)
      have e2 := congrArg (·[e]) ((rest_answers f pk w salt i z c θ).trans h3)
      simp only [Vector.getElem_map, Prod.mk.injEq] at e1 e2
      exact Prod.ext e1.1 (by grind)
    · intro h
      exact ⟨_, _, _, ⟨rfl, rfl, rfl⟩, (cut_answers ..).symm.trans (by rw [h]),
        (slopes_assemble ..).trans (congrArg Prod.snd h), (rest_answers f pk w salt i z c θ).symm.trans (by rw [h])⟩
  obtain ⟨θ, h⟩ := surj_of_inj (answers_inj f pk w salt i z c) (aux, α₁)
  exact ⟨θ, (H θ).2 h, fun θ' h' => answers_inj f pk w salt i z c _ _ (((H θ').1 h').trans h.symm)⟩

theorem preFrom_eq (root) : let tree := grown f salt (shape P) root
    let seed (e : Fin P.tau) := tree.toList.getD (P.tau * i[e].toNat + e) 0
    ev f (preFrom pk w salt root) =
      ev f (preWith pk w salt i ((mask i).opened tree) (.ofFn seed) (.ofFn fun e => (ev f (leaf salt e (seed e))).com)
        (.ofFn fun e => (ev f (leaf salt e (seed e))).w) (.ofFn fun e => (ev f (leaf salt e (seed e))).v)) := by
  intro tree seed
  have ho : ev f (expandOpen salt (mask i) ((mask i).opened tree)) = (mask i).hide tree := openSeeds_opened ..
  simp only [preFrom, preWith, ev_bind, ho, ev_leavesWith, seed, fill_hide]
  congr 2
  simp only [leavesWith, ev_tabulate, ev_mapM, map_treeOfFn, rep]
  congr 1; funext e
  refine treeOfFn_congr fun j hj => ?_
  have h1 : P.tau * j + e < tree.toList.length := by rw [Heap.length_toList, size_shape]; exact pos_lt e hj
  have : ((ev f (expand salt (shape P) root)).map some).toList.toArray.getD (P.tau * j + e) none =
      some (tree.toList.getD (P.tau * j + e) 0) := by
    show (tree.map some).toList.toArray.getD _ _ = _
    simp [Heap.toList_map, h1]
  rw [this]
  split
  · subst j; simp
  · rfl

theorem preIsPreWith : PreIsPreWith := by
  intro P (f : Fns P) pk w salt root i tree hidden h seed hh
  rw [yields_iff (det_expand ..)] at h
  subst h
  have : hidden = fun e : Fin P.tau => ev f (leaf salt e (seed e)) := funext fun e => ((yields_iff (det_leaf _ _ _)).1 (hh e)).symm
  rw [run_det (det_preFrom ..), run_det (det_preWith ..), preFrom_eq f pk w salt i root, this]; rfl

end Selection.MqomOne

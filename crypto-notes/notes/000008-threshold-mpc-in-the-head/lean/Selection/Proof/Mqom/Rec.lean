import Selection.Proof.Mqom.Line
/-! `Rec`, the bijection, and the signer as an instance of `preWith`. -/
namespace Selection.Mqom
open Faest
variable {P : Params} (f : Fns P)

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

variable (pk : PK P) (w : Vector K 2) (salt : K) (i : Indices P) (z : Paths P) (c : Vector (K × K) P.tau)

def linesWith (θw θv : Vector K P.tau) : Vector (Line P) P.tau := .ofFn fun e =>
  lineWith f salt e i[e].toNat z[e] (ev f (equations pk.seed)) w c[e] θw[e] θv[e]

def forestWith : Forest P := .ofFn fun e =>
  (opened f (nodeKey P salt e) i[e].toNat (z[e].getD · 0) P.ell).map (·.getD (w[0] + z[e].toList.sum))

theorem ev_preWith (θw θv) : ev f (preWith pk w salt i z c θw θv) =
    ((assemble pk salt (linesWith f pk w salt i z c θw θv)).1, (assemble pk salt (linesWith f pk w salt i z c θw θv)).2,
      table w[0] (forestWith f w salt i z)) := by
  simp only [preWith, finish, ev_bind, ev_tabulate, ev_pure, linesWith, lineWith, Fin.getElem_fin, Vector.getElem_ofFn]
  congr 3
  ext e he : 1
  simp only [Vector.getElem_map, Vector.getElem_ofFn, seeds_leavesWith, forestWith, Fin.getElem_fin]

def evalLines (aux α₁ : Vector K P.tau) : Vector (Line P) P.tau := .ofFn fun e =>
  ev f (evalLine (ev f (equations pk.seed)) pk.y salt e i[e].toNat
    (ev f (leavesWith salt e i[e].toNat z[e] ⟨0, c[e], 0, 0⟩)) aux[e] α₁[e])

theorem ev_recompute (aux α₁) :
    ev f (recompute pk salt i z c aux α₁) = assemble pk salt (evalLines f pk salt i z c aux α₁) := by
  simp only [recompute, ev_bind, ev_tabulate, ev_pure, evalLines]

theorem evalLines_spec (aux α₁) (e : Nat) (he : e < P.tau) : let l := (evalLines f pk salt i z c aux α₁)[e]
    l.aux = aux[e] ∧ l.α₁ = α₁[e] ∧ l.coms.get i[e].toNat = c[e] := by
  simp [evalLines, evalLine, Tree.get_map, get_leavesWith]

theorem keyPair_iff : KeyPair f pk w ↔
    pk.y = (ev f (equations pk.seed)).map fun q => dot (mulVec q.A (solution w) + q.b) (solution w) := by
  rw [KeyPair, yields_iff (det_publicKey _ _)]
  cases pk; simp [publicKey, eq_comm]

variable {f pk w} in
theorem evalLines_linesWith (h : KeyPair f pk w) (θw θv) :
    evalLines f pk salt i z c ((linesWith f pk w salt i z c θw θv).map (·.aux))
      ((linesWith f pk w salt i z c θw θv).map (·.α₁)) = linesWith f pk w salt i z c θw θv := by
  ext e he : 1
  simp only [evalLines, linesWith, Fin.getElem_fin, Vector.getElem_ofFn, Vector.getElem_map, (keyPair_iff ..).1 h]
  exact evalLine_lineWith f salt e _ _ (BitVec.isLt _) ..

theorem linesWith_inj {θ θ' : Vector K P.tau × Vector K P.tau}
    (h1 : (linesWith f pk w salt i z c θ.1 θ.2).map (·.aux) = (linesWith f pk w salt i z c θ'.1 θ'.2).map (·.aux))
    (h2 : (linesWith f pk w salt i z c θ.1 θ.2).map (·.α₁) = (linesWith f pk w salt i z c θ'.1 θ'.2).map (·.α₁))
    (h3 : θ.2.map (fun v => v + cut P v) = θ'.2.map fun v => v + cut P v) : θ = θ' := by
  have H e (he : e < P.tau) : θ.1[e] = θ'.1[e] ∧ θ.2[e] = θ'.2[e] :=
    lineWith_inj f salt e i[e].toNat z[e] (BitVec.isLt _) (ev f (equations pk.seed)) w c[e]
      (by simpa [linesWith] using congrArg (·[e]) h1) (by simpa [linesWith] using congrArg (·[e]) h2)
      (by simpa using congrArg (·[e]) h3)
  exact Prod.ext (Vector.ext fun e he => (H e he).1) (Vector.ext fun e he => (H e he).2)

theorem cut_linesWith (θw θv) (e : Nat) (he : e < P.tau) :
    cut P (linesWith f pk w salt i z c θw θv)[e].aux = (linesWith f pk w salt i z c θw θv)[e].aux := by
  simp only [linesWith, Vector.getElem_ofFn, lineWith, ev_line, cut_cut]

/-- The map from streams to masked values with the dropped bits, and free coefficients. -/
def answers (θ : Vector K P.tau × Vector K P.tau) : Vector K P.tau × Vector K P.tau :=
  (.ofFn fun e => (linesWith f pk w salt i z c θ.1 θ.2)[e].aux + (θ.2[e] + cut P θ.2[e]),
    (linesWith f pk w salt i z c θ.1 θ.2).map (·.α₁))

theorem cut_answers (θ) :
    (answers f pk w salt i z c θ).1.map (cut P) = (linesWith f pk w salt i z c θ.1 θ.2).map (·.aux) := by
  ext e he : 1
  simp only [answers, Vector.getElem_map, Vector.getElem_ofFn, Fin.getElem_fin]
  rw [← cut_linesWith, cut_join]
theorem snd_answers (θ) : (answers f pk w salt i z c θ).2 = (linesWith f pk w salt i z c θ.1 θ.2).map (·.α₁) := rfl
theorem rest_answers (θ) :
    (answers f pk w salt i z c θ).1.map (fun v => v + cut P v) = θ.2.map fun v => v + cut P v := by
  ext e he : 1
  have := congrArg (·[e]) (cut_answers f pk w salt i z c θ)
  simp only [answers, Vector.getElem_map, Vector.getElem_ofFn, Fin.getElem_fin] at this ⊢
  rw [this]; grind

theorem answers_inj (θ θ') (h : answers f pk w salt i z c θ = answers f pk w salt i z c θ') : θ = θ' :=
  linesWith_inj f pk w salt i z c (by rw [← cut_answers, h, cut_answers]) (congrArg Prod.snd h)
    (by rw [← rest_answers f pk w salt i z c, h, rest_answers])

theorem release_forestWith (n : BitVec 32) :
    (forestWith f w salt i z).release w[0] (n, i) = ev f (released salt i z) := by
  rw [release_eq, ev_released]
  · exact byDepth_congr fun e j _ => by simp only [forestWith, Fin.getElem_fin, Vector.getElem_ofFn]; apply side_fill
  · intro e
    simp only [forestWith, Fin.getElem_fin, Vector.getElem_ofFn, ← seeds_leavesWith f salt e _ _ ⟨_, (0, 0), 0, 0⟩]
    exact sum_seeds ..

theorem recOfSigner : RecOfSigner := by
  intro P (f : Fns P) pk w salt i z c θw θv pub a x hk h
  rw [yields_iff (det_preWith ..), ev_preWith] at h
  cases h
  rw [yields_iff (det_recompute ..), slopes_assemble, ev_recompute]
  exact congrArg _ (evalLines_linesWith salt i z c hk θw θv)

theorem pub_recompute {aux α₁ α₁' : Vector K P.tau} (H : ∀ e : Fin P.tau, e + 2 < P.tau → α₁[e] = α₁'[e]) :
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

theorem copies_recompute (aux α₁ : Vector K P.tau) : let r := ev f (recompute pk salt i z c aux α₁)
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
  intro P (f : Fns P) pk w salt i z c aux α₁ Gives
  have H θ : Gives θ ↔ answers f pk w salt i z c θ = (aux, α₁) := by
    simp only [Gives, yields_iff (det_preWith ..), ev_preWith, Prod.mk.injEq]
    constructor
    · rintro ⟨_, _, _, ⟨rfl, rfl, rfl⟩, h1, h2, h3⟩
      refine Prod.ext (Vector.ext fun e he => ?_) ((slopes_assemble ..).symm.trans h2)
      have e1 := congrArg (·[e]) ((cut_answers f pk w salt i z c θ).trans h1)
      have e2 := congrArg (·[e]) ((rest_answers f pk w salt i z c θ).trans h3)
      simp only [Vector.getElem_map] at e1 e2; grind
    · intro h
      exact ⟨_, _, _, ⟨rfl, rfl, rfl⟩, (cut_answers ..).symm.trans (by rw [h]),
        (slopes_assemble ..).trans (congrArg Prod.snd h), (rest_answers f pk w salt i z c θ).symm.trans (by rw [h])⟩
  obtain ⟨θ, h⟩ := surj_of_inj (answers_inj f pk w salt i z c) (aux, α₁)
  exact ⟨θ, (H θ).2 h, fun θ' h' => answers_inj f pk w salt i z c _ _ (((H θ').1 h').trans h.symm)⟩

theorem preFrom_eq (roots) : let leaves := ev f (allLeaves w[0] salt roots)
    ev f (preFrom pk w salt roots) =
      ev f (preWith pk w salt i (Forest.paths (leaves.map (·.map (·.seed))) i)
        (.ofFn fun e => (leaves[e].get i[e].toNat).com) (.ofFn fun e => (leaves[e].get i[e].toNat).w)
        (.ofFn fun e => (leaves[e].get i[e].toNat).v)) := by
  intro leaves
  simp only [preFrom, preWith, ev_bind, ev_tabulate]
  congr 2
  ext e he : 1
  obtain ⟨h1, h2⟩ := correlated_spec f (nodeKey P salt e) ell_pos w[0] roots[e]
  generalize ht : ev f (correlated (nodeKey P salt e) P.ell w[0] roots[e]) = t at h1 h2
  have hl : leaves[e] = t.map fun u => ev f (leaf salt e u) := by simp [leaves, allLeaves, ht]
  have hs : (leaves.map (·.map (·.seed)))[e] = t := by simp [hl, Tree.map_map, seed_leaf, Tree.map_id']
  have hf := fill_sibling f (nodeKey P salt e) i[e].toNat h1
  have ho := opened_paths f (leaves.map (·.map (·.seed))) i (nodeKey P salt e) ⟨e, he⟩
  have hsum := sum_seeds f salt e i[e].toNat (Forest.paths (leaves.map (·.map (·.seed))) i)[e] w[0] (0, 0) 0 0
  simp only [Fin.getElem_fin, hs] at ho
  rw [seeds_leavesWith, ho, sum_fill] at hsum
  rw [← hf, sum_fill] at h2
  have hg : w[0] + (Forest.paths (leaves.map (·.map (·.seed))) i)[e].toList.sum = t.get i[e].toNat := by grind
  simp only [Fin.getElem_fin, Vector.getElem_ofFn, ev_leavesWith, ho, hg]
  show leaves[e] = _
  rw [hl, Tree.get_map]
  conv => lhs; rw [← hf, Tree.map_map]
  congr 1; funext u
  cases u
  · simp only [Option.getD_none, Option.elim_none]
    have := seed_leaf f salt e (t.get i[e].toNat)
    generalize ev f (leaf salt e _) = l at this ⊢
    rw [← this]
  · rfl

theorem preIsPreWith : PreIsPreWith := by
  intro P (f : Fns P) pk w salt roots i leaves h
  rw [yields_iff (det_allLeaves ..)] at h
  subst h
  intro hidden
  rw [run_det (det_preFrom ..), run_det (det_preWith ..), preFrom_eq f pk w salt i roots]

end Selection.Mqom

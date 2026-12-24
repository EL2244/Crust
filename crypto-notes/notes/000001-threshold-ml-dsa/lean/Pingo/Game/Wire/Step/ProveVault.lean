import Pingo.Game.Wire.Step.ProveMirror
import Pingo.Game.Wire.Step.ProveReal

/-! # Pingo: the vault's answer in the step Prove, on both sides -/
noncomputable section
namespace Pingo.Game.Prove
open Classical Finset Function
open Common Common.Threshold Coin Relation
variable {Γ : Family}

/-- Weights and coins follow a proof. -/
theorem unfolded {C T} {l : Ledger Γ} (w : ∀ e l', e :: l' <:+ l → ∃ pick, Ledger.Allows C T l' pick e.1) {ct j}
    (n : l.proved ct j = none) : l.weighed ct j = none ∧ l.folded ct j = [] := by
  have first : ∀ x, l.Has x → ∃ l' pick, l' <:+ l ∧ Ledger.Allows C T l' pick x := fun x ⟨a, m⟩ => by
    obtain ⟨p, q, rfl⟩ := List.append_of_mem m
    obtain ⟨pick, h⟩ := w _ q (List.suffix_append ..)
    exact ⟨q, pick, (List.suffix_cons ..).trans (List.suffix_append ..), h⟩
  have a : ∀ x, ¬ l.Has (.weights ct j x) := fun x m => by
    obtain ⟨l', pick, s, h⟩ := first _ m
    exact h.1 (Ledger.proved_eq_none.2 fun k v m => Ledger.proved_eq_none.1 n k v (s.subset m))
  refine ⟨Ledger.weighed_eq_none.2 a, Ledger.folded_eq_nil.2 fun x m => ?_⟩
  obtain ⟨l', pick, s, h⟩ := first _ m
  exact h.1 (Ledger.weighed_eq_none.2 fun x m => a x (m.mono s))

/-- The ledger and the record hold the proof `π` with its chain. -/
def Chained (s : Mir Γ) (L : Rec Γ) (j : Place Γ) (n : Name Γ) (o : Score) (π : Proof) : Prop :=
  s.ledger.proved n.ct j = some (n.k, π.salt, π.leaf, π.later) ∧ ∃ (d : Fin 10 → Dig) (w : Fin 37 → F) (u : Fin 9 → F),
    L.Has (.first ⟨n, o, π.leaf, π.later⟩) (d 0, w) ∧
    (∀ n : Fin 9, L.Has (.level n (d n.castSucc) (π.pairs n)) (d n.succ, u n)) ∧ s.ledger.weighed n.ct j = some (w, π.pairs 0) ∧
    s.ledger.folded n.ct j = List.ofFn fun n : Fin 9 => (u n, if e : n.val + 1 < 9 then .inl (π.pairs ⟨_, e⟩) else .inr π.last)
theorem Chained.intro {s : Mir Γ} {L j n o salt u v d w} {t : Folding.Shown F 9} (a : s.ledger.proved n.ct j = some (n.k, salt, u, v))
    (b : L.Has (.first ⟨n, o, u, v⟩) (d, w)) (c : Levels L 0 d t) (e : s.ledger.weighed n.ct j = some (w, t.v 0))
    (f : s.ledger.folded n.ct j = coinsOf t) : Chained s L j n o ⟨salt, [], u, v, t.v, t.x⟩ := by
  obtain ⟨d, rfl, c⟩ := c
  exact ⟨a, d, w, t.s, b, fun i => Nat.zero_add i.val ▸ c i, e, f⟩
theorem foldOn_first (g : Table Γ) (μ n l h A B) : (foldOn g μ (n + 1) l h A B).1.v 0 = Folding.sent (2 ^ n) A B (μ l) := rfl
theorem Chained.quiet {C} {s s' : Mir Γ} {L L' j n o π} (c : Chained s L j n o π) (q : Quiet C s L s' L') : Chained s' L' j n o π := by
  obtain ⟨q1, q2, q3, -⟩ := quiet_folds q n.ct j
  obtain ⟨a, d, w, u, b, c, e, f⟩ := c
  exact ⟨q1.trans a, d, w, u, q.record.subset b, fun n => q.record.subset (c n), q2.trans e, q3.trans f⟩

namespace Proving
variable {X : Ctx Γ} {h : Ghost Γ} {ct : Dig} {j : Place Γ} {s₀ s : Mir Γ} {L₀ L : Rec Γ} (D : Proving X h ct j s₀ L₀ s L)
include D
/-- The proof shows the salt, and the input of the leaf is set. -/
theorem shown {pid b k Y a v} (pl : s.ledger.place ct = some (pid, b, Y)) (ha : s.truth.att pid b k j = some a)
    (al : Ledger.Allows X.C s.truth.tapes s.ledger s.truth.pick (.prove ct k j)) (vals vecs) :
    Proving X h ct j s₀ L₀ (moved s (⟨.prove ct k j, some (a.salt, maskedLeaf s.truth.tapes Y pid b j a, v)⟩ :: s.ledger)
      (update s.book.table (.other (.digest (.leaf pid b k (Y.S j) a.salt (maskedLeaf s.truth.tapes Y pid b j a))))
        (some (s.book.leaf pid b k j))) s.book.calls s.truth.bad vals vecs) L := by
  have f : Folds ct j (.prove ct k j) := ⟨rfl, rfl⟩
  have A := f.agree (some (a.salt, maskedLeaf s.truth.tapes Y pid b j a, v)) al
  have la : s.ledger.layout pid = some Y := Ledger.place_layout pl
  have gave := D.tabs.leaf pid b k j Y la a ha
  have pr : Ledger.proved (⟨.prove ct k j, some (a.salt, maskedLeaf s.truth.tapes Y pid b j a, v)⟩ :: s.ledger) ct j = some (k, _) :=
    (Ledger.proved_hit ..).trans (if_pos rfl)
  refine ⟨D.fine, A.tabs D.tabs (fun z x e => ?_) (fun z x e => ?_) fun y x m hit => ?_,
    names_fold D.names f al (D.agree.place ▸ D.owner) fun k' y e z hz => ?_, A.shut D.shut, D.record, D.agree.trans A, D.refold .., D.owner⟩
  · by_cases q : z = .other (.digest (.leaf pid b k (Y.S j) a.salt (maskedLeaf s.truth.tapes Y pid b j a)))
    · subst q; rw [update_self, D.tabs.mints _ _ (D.tabs.table _ _ e), ← D.tabs.mints _ _ gave]
    · rwa [update_of_ne q]
  · by_cases q : z = .other (.digest (.leaf pid b k (Y.S j) a.salt (maskedLeaf s.truth.tapes Y pid b j a)))
    · subst q; rw [update_self] at e; cases e
      refine .inr ⟨gave, _, rfl, ⟨Y, la, j, rfl, (D.tabs.att ..).1 (by simp [ha])⟩, fun ⟨Y', hY, p, hp, _, n⟩ => ?_⟩
      cases la.symm.trans hY; cases Y.S.injective hp
      exact n ⟨ct, _, pl, pr⟩
    · exact .inl (by rwa [update_of_ne q] at e)
  · by_cases ne : ∀ pid b k i salt v, y ≠ .digest (.leaf pid b k i salt v)
    · exact .inl ((A.hit y ne).2 hit)
    · push_neg at ne
      obtain ⟨pid', b', k', i, salt, u, rfl⟩ := ne
      obtain ⟨Y2, hY2, p2, hp2, a2, ha2, e2⟩ := D.tabs.leafOnly _ _ _ _ _ _ _ m hit
      obtain ⟨Y', hY, p, hp, ⟨a', ha', hs⟩, n⟩ := hit
      refine (Classical.em _).imp_right fun q => ?_
      obtain ⟨c, y, h1, h2⟩ := not_not.1 fun n' => q ⟨Y', hY, p, hp, ⟨a', ha', hs⟩, n'⟩
      have e : c = ct ∧ p = j := not_not.1 fun e => n ⟨c, y, h1, A.proved _ _ e ▸ h2⟩
      obtain ⟨rfl, rfl⟩ := e
      cases pl.symm.trans h1; cases pr.symm.trans h2; cases ha.symm.trans ha'; cases la.symm.trans hY2
      cases Y.S.injective (hp2.trans hp.symm); cases ha.symm.trans ha2
      subst hp hs e2
      rw [update_self, D.tabs.mints _ _ m, ← D.tabs.mints _ _ gave]
  · cases pr.symm.trans e; cases pl.symm.trans hz
    exact ⟨a, ha, rfl, rfl⟩

theorem prove (K : Calls) (U : Unmoved) {pid b k Y a tw c o pick v w y u msg} (pl : s.ledger.place ct = some (pid, b, Y))
    (ha : s.truth.att pid b k j = some a) (hv : v.att b k = some a) (ht : s.ledger.twist pid b k j = some tw)
    (hs : s.ledger.scored pid b k j = some (c, o)) (hw : w.tapes = s.truth.tapes)
    (al : Ledger.Allows X.C s.truth.tapes s.ledger s.truth.pick (.prove ct k j)) :
    X.Runs Y j y u msg (act (.prove ⟨pid, b, Y.S j, ct, k, pick⟩ (publicOf c tw o))) v w s L fun r v' w' s' L' =>
      v' = v ∧ w' = w ∧ Proving X h ct j s₀ L₀ s' L' ∧ ∀ π ∈ r, Chained s' L' j ⟨pid, b, Y.S j, ct, k, pick⟩ o π := by
  set n : Name Γ := ⟨pid, b, Y.S j, ct, k, pick⟩
  set P := publicOf c tw o
  refine .act ?_
  have real : X.real (Y.S j) (v.answer X.p.key.1.2 (X.part (Y.S j)) Y j (.prove n P)) w = (Γ.draws.radius a.held).bind fun ϱ =>
      .pure ((proofOn Y j X.g s.truth.tapes (X.part (Y.S j)) n P a ϱ, v), w) := by
    rw [Vault.answer, show v.att n.b n.k = some a from hv, Option.elim_some, X.real_map, real_prove _ _ _ _ rfl, PMF.map_bind, hw]
    simp only [PMF.pure_map]
  let ans (ϱ : ℤ) : Option (Salt × (Leaf → ℤ) × (Later → ℤ)) × Truth Γ :=
    (entries Y j s.truth.tapes (X.part (Y.S j)) n P a ϱ).elim (none, s.truth) fun val =>
      let v := val.masked (masks j (masksAt s.truth.tapes Y n j))
      if v.Lengths Γ.row then (some (a.salt, v.leaf, v.later),
        { s.truth with vals := fun c j' => if (c, j') = (ct, j) then some (P, val) else s.truth.vals c j' }) else (none, s.truth)
  have tru : truth X.C X.p.key X.part s.ledger (.prove ct k j) s.truth = ans <$> sample (Γ.draws.radius a.held) := by
    simp only [truth, pl, ha, ht, hs, Option.bind_some, Option.bind_eq_bind, Option.pure_def, Option.elim_some]
    rfl
  have run := M.run_straight X.g L al trivial (key := X.p.key) (part := X.part)
  rw [tru, hashed_map, hashed_sample, PMF.map_comp, PMF.map_comp] at run
  rw [real]
  refine Ctx.Both.shared run fun ϱ _ => .of_tri ?_
  simp only [comp, proofOn, ans]
  rcases e : entries Y j s.truth.tapes (X.part (Y.S j)) n P a ϱ with _ | val
  · exact .pure ⟨rfl, trivial, trivial, D.step (x := .prove ct k j) none ⟨rfl, rfl⟩ al rfl _ _, fun _ m => nomatch m⟩
  simp only [Option.elim_some]
  split
  swap
  · exact .pure ⟨rfl, trivial, trivial, D.step (x := .prove ct k j) none ⟨rfl, rfl⟩ al rfl _ _, fun _ m => nomatch m⟩
  have lf : (val.masked (masks j (masksAt s.truth.tapes Y n j))).leaf = maskedLeaf s.truth.tapes Y pid b j a :=
    funext fun x => by rw [maskedLeaf, ← entries_leaf e]; rfl
  have no := unfolded D.names.lawful (Ledger.proved_eq_none.2 fun k v m => al.1 k ⟨_, m⟩)
  generalize hV : val.masked (masks j (masksAt s.truth.tapes Y n j)) = V at lf ⊢
  obtain ⟨Vk, Vl, Vt⟩ := V
  dsimp only at lf ⊢
  subst lf
  have D1 := D.shown (v := Vt) pl ha al (fun c j' => if (c, j') = (ct, j) then some (P, val) else s.truth.vals c j') s.truth.vecs
  refine .book_seq (.change_seq ((D1.call K U _ (by simp)).seq (fun r s2 L2 ⟨e2, D2, q, has⟩ => ?_) fun _ =>
    .seq (.inner ..) fun _ => .seq (.folding ..) fun _ => .pure _))
  obtain ⟨q1, q2, q3, -⟩ := quiet_folds q ct j
  have pl2 := (congrFun (quiet_agree q ct j).place ct).trans pl
  have pr2 := q1.trans ((Ledger.proved_hit ..).trans (if_pos rfl))
  have va2 : s2.truth.vals ct j = some (P, val) := by rw [q.truth]; exact if_pos rfl
  have al2 : s2.ledger.Allows X.C s2.truth.tapes s2.truth.pick (.weights ct j r.2) := ⟨by simp [pr2], q2.trans no.1⟩
  set μ := foldMask s₀.truth.tapes Y ct k j
  set G := claim (Γ := Γ) P (val.map Int.cast) (μ none) r.2
  refine .after (M.run_sure _ _ al2 trivial (a := Folding.sent (2 ^ 8) G.X G.Y (levelAt μ 0)) (t := { s2.truth with
    vecs := fun c j' => if (c, j') = (ct, j) then (G.X, G.Y) else s2.truth.vecs c j' }) ?_) ?_
  · simp only [truth, pl2, pr2, va2, Option.bind_some, Option.bind_eq_bind, Option.pure_def, Option.elim_some, D2.tapes]
    rfl
  refine ((D2.step (x := .weights ct j r.2) _ ⟨rfl, rfl⟩ al2 rfl _ _).folding K U 8 0 rfl r.1 G.X G.Y pl2 pr2
    ((Ledger.weighed_hit ..).trans (if_pos rfl)) (congrArg List.length (q3.trans no.2)) ?_).seq
    (fun t s3 L3 ⟨e3, D3, g3, p3, w3, f3, l3⟩ => .pure ?_) fun _ => .pure _
  · exact if_pos rfl
  subst e2 e3
  have ev : ∀ v : Fin 9 → F × F, (fun l : Fin 9 => (List.ofFn v).getD l 0) = v := fun v => funext fun l => by
    rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact l.2), List.getElem_ofFn]
  refine ⟨?_, trivial, trivial, D3, fun π m => ?_⟩
  · simp only [ev, folded, D.tapes]; rfl
  · cases m
    simp only [ev]
    exact .intro p3 (g3.subset has) l3 (w3.trans (by rw [foldOn_first])) (f3.trans (congrArg (· ++ _) (q3.trans no.2)))
end Proving
end Pingo.Game.Prove

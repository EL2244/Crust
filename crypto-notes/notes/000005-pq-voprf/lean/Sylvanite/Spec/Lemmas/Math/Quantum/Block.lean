import Sylvanite.Spec.Lemmas.Math.Quantum.Swap
/-!
The quantum query `cquery` preserves the norm, acts blockwise on the register it touches, commutes with `swap` and
`take` on other registers, and with reads by extending the log.
-/
open ENNReal Function
set_option linter.unusedSectionVars false
namespace Sylvanite.Quantum
variable {Q : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  {M : Reg Q} {L L' : Log Q R} {q : Query R M}

theorem Query.keeps_symm (q : Query R M) (H w) : q.at' ((q.σ H).symm w) = q.at' w := by
  rw [← q.keeps H, Equiv.apply_symm_apply]

theorem Query.reads_symm (q : Query R M) {H H' w} (h : ∀ c, q.at' w = some c → H c = H' c) :
    (q.σ H).symm w = (q.σ H').symm w := by
  rw [Equiv.symm_apply_eq, q.reads H H' _ (by rwa [q.keeps_symm]), Equiv.apply_symm_apply]

/-! ### Views -/

theorem view_of_get {c r} (h : L.get c = some r) (db : Db R M) : view L db c = some r := by
  simp [view, h]

theorem view_of_none (x : M.D) (h : L.get x.1 = none) (db : Db R M) : view L db x.1 = db x := by
  simp [view, h]

theorem view_update_ne {x : M.D} {c} (h : c ≠ x.1) (db : Db R M) (o) :
    view L (update db x o) c = view L db c := by
  unfold view
  split_ifs with hc
  · rw [update_of_ne fun e => h (congrArg Subtype.val e)]
  · rfl

theorem view_update_shadow {x : M.D} (h : L.get x.1 ≠ none) (db : Db R M) (o) :
    view L (update db x o) = view L db := by
  funext c
  by_cases e : c = x.1
  · obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.1 h
    subst e; rw [view_of_get hr, view_of_get hr]
  · exact view_update_ne e db o

theorem view_cons_ne {c c'} (h : c ≠ c') (r : R c') (db : Db R M) :
    view (⟨c', r⟩ :: L) db c = view L db c := by simp [view, Log.get_cons_ne h]

theorem view_cons (c) (r : R c) (db : Db R M) :
    view (⟨c, r⟩ :: L) db = update (view L db) c (some r) := by
  funext c'
  by_cases e : c' = c
  · subst e; simp [view]
  · rw [view_cons_ne e, update_of_ne e]

theorem view_update (x : M.D) (h : L.get x.1 = none) (db : Db R M) (o) :
    view L (update db x o) = update (view L db) x.1 o := by
  funext c
  by_cases e : c = x.1
  · subst e; simp [view_of_none x h]
  · rw [view_update_ne e, update_of_ne e]

theorem view_same (h : L.Same L') (db : Db R M) : view L db = view L' db := by
  funext c; simp [view, h c]

/-! ### The register that a query touches -/

theorem target_eq_some {w} {x : M.D} :
    target L q w = some x ↔ q.at' w = some x.1 ∧ L.get x.1 = none := by
  unfold target
  split
  · next c h =>
    by_cases e : L.get c = none
    · simp only [e, if_true, Option.some.injEq, h]
      exact ⟨fun e' => e' ▸ ⟨rfl, e⟩, fun e' => Subtype.ext e'.1⟩
    · simp only [e, if_false, h, Option.some.injEq]
      exact ⟨nofun, fun e' => absurd (e'.1 ▸ e'.2) e⟩
  · next h => simp [h]

theorem target_congr {w w'} (h : q.at' w = q.at' w')
    (hL : ∀ c, q.at' w = some c → L.get c = L'.get c) : target L q w = target L' q w' :=
  Option.ext fun x => by
    rw [target_eq_some, target_eq_some, ← h]
    exact and_congr_right fun e => by rw [hL _ e]

theorem swapAt_of_some {b : Bas R M} {x} (h : target L q b.1 = some x) (ψ : Vec (Bas R M)) :
    swapAt L q ψ b = swap x ψ b := by simp [swapAt, h]

theorem swapAt_of_none {b : Bas R M} (h : target L q b.1 = none) (ψ : Vec (Bas R M)) :
    swapAt L q ψ b = ψ b := by simp [swapAt, h]

/-- The basis state from which `ctrl` takes its amplitude. -/
noncomputable def src (L : Log Q R) (q : Query R M) (b : Bas R M) : M.W :=
  (q.σ (view L b.2).total).symm b.1

theorem ctrl_apply (ψ : Vec (Bas R M)) (b : Bas R M) : ctrl L q ψ b = ψ (src L q b, b.2) := rfl

theorem at_src (b : Bas R M) : q.at' (src L q b) = q.at' b.1 := q.keeps_symm ..

theorem target_src (b : Bas R M) : target L' q (src L q b) = target L' q b.1 :=
  target_congr (at_src b) fun _ _ => rfl

theorem src_congr {b b' : Bas R M} (hw : b.1 = b'.1)
    (h : ∀ c, q.at' b.1 = some c → view L b.2 c = view L' b'.2 c) : src L q b = src L' q b' := by
  rw [src, src, ← hw]
  exact q.reads_symm fun c e => by simp [Part.total, h c e]

theorem src_put {b : Bas R M} {x : M.D} (h : target L q b.1 ≠ some x) (o) :
    src L q (put b x o) = src L q b := by
  refine src_congr rfl fun c e => ?_
  by_cases ec : c = x.1
  · subst ec
    rw [view_update_shadow fun e' => h (target_eq_some.2 ⟨e, e'⟩)]
  · exact view_update_ne ec ..

theorem src_injective (db : Db R M) : Injective fun w => src L q (w, db) :=
  (q.σ (view L db).total).symm.injective

/-- `ctrl` keeps the weighted norm `wsq m` for weights that see the adversary's register only through the input read. -/
theorem wsq_ctrl {m : Bas R M → ℝ≥0∞} (hm : ∀ w w' db, q.at' w = q.at' w' → m (w, db) = m (w', db))
    (ψ : Vec (Bas R M)) : wsq m (ctrl L q ψ) = wsq m ψ := by
  simp only [wsq, ctrl_apply]
  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun db _ => ?_
  refine Fintype.sum_bijective _ (Finite.injective_iff_bijective.1 (src_injective (L := L) (q := q) db)) _ _
    fun w => ?_
  rw [hm w _ db (at_src (L := L) (w, db)).symm]

theorem wsq_swapAt {m : Bas R M → ℝ≥0∞}
    (hm : ∀ b x o, target L q b.1 = some x → m (put b x o) = m b) (ψ : Vec (Bas R M)) :
    wsq m (swapAt L q ψ) = wsq m ψ := by
  classical
  have h : ∀ φ : Vec (Bas R M), wsq m φ =
      ∑ t : Option M.D, wsq (fun b => if target L q b.1 = t then m b else 0) φ := fun φ => by
    simp only [wsq]; rw [Finset.sum_comm]; simp [← Finset.sum_mul]
  rw [h, h ψ]
  refine Finset.sum_congr rfl fun t _ => ?_
  cases t with
  | none =>
    exact Finset.sum_congr rfl fun b _ => by
      by_cases e : target L q b.1 = none <;> simp [e, swapAt_of_none]
  | some x =>
    rw [← wsq_swap x (fun b o => by by_cases e : target L q b.1 = some x <;> simp [e, hm]) ψ]
    exact Finset.sum_congr rfl fun b _ => by
      by_cases e : target L q b.1 = some x
      · rw [swapAt_of_some e]
      · simp [e]

theorem cquery_eq (ψ : Vec (Bas R M)) :
    cquery L q ψ = swapAt L q (ctrl L q (swapAt L q ψ)) := rfl

theorem nsq_ctrl (ψ : Vec (Bas R M)) : nsq (ctrl L q ψ) = nsq ψ := by
  rw [← wsq_one, wsq_ctrl fun _ _ _ _ => rfl, wsq_one]

theorem nsq_swapAt (ψ : Vec (Bas R M)) : nsq (swapAt L q ψ) = nsq ψ := by
  rw [← wsq_one, wsq_swapAt fun _ _ _ _ => rfl, wsq_one]

theorem nsq_cquery (ψ : Vec (Bas R M)) : nsq (cquery L q ψ) = nsq ψ := by
  rw [cquery_eq, nsq_swapAt, nsq_ctrl, nsq_swapAt]

/-- In the block of `x` the query is `swap x ∘ ctrl ∘ swap x`. -/
theorem cquery_of_some {b : Bas R M} {x} (h : target L q b.1 = some x) (ψ : Vec (Bas R M)) :
    cquery L q ψ b = swap x (ctrl L q (swap x ψ)) b := by
  rw [cquery_eq, swapAt_of_some h]
  refine swap_congr fun o => ?_
  rw [ctrl_apply, ctrl_apply, swapAt_of_some ((target_src (put b x o)).trans h)]

theorem cquery_of_none {b : Bas R M} (h : target L q b.1 = none) (ψ : Vec (Bas R M)) :
    cquery L q ψ b = ctrl L q ψ b := by
  rw [cquery_eq, swapAt_of_none h, ctrl_apply, ctrl_apply, swapAt_of_none ((target_src b).trans h)]

/-- The amplitude after a query comes from states that read the same input and differ from `b`
only in the register touched. -/
theorem cquery_congr {ψ φ : Vec (Bas R M)} {b : Bas R M}
    (h : ∀ b' : Bas R M, q.at' b'.1 = q.at' b.1 →
      (∀ y, target L q b.1 ≠ some y → b'.2 y = b.2 y) → ψ b' = φ b') :
    cquery L q ψ b = cquery L q φ b := by
  cases e : target L q b.1 with
  | none => rw [cquery_of_none e, cquery_of_none e, ctrl_apply, ctrl_apply,
      h (src L q b, b.2) (at_src b) fun _ _ => rfl]
  | some x =>
    rw [cquery_of_some e, cquery_of_some e]
    refine swap_congr fun o => ?_
    rw [ctrl_apply, ctrl_apply]
    refine swap_congr fun o' => h _ (at_src (put b x o)) fun y hy => ?_
    have : y ≠ x := fun e' => hy (e' ▸ e)
    simp [update_of_ne this]

theorem cquery_of_agree (h : ∀ c ∈ M.D, L.get c = L'.get c) : cquery L q = cquery L' q := by
  have ht : ∀ w, target L q w = target L' q w := fun w =>
    target_congr rfl fun c e => h c (q.dom w c e)
  have h₁ : swapAt L q = swapAt L' q := by
    ext ψ b; simp [swapAt, ht]
  have h₂ : ctrl L q = ctrl L' q := LinearMap.ext fun ψ => funext fun b => by
    rw [ctrl_apply, ctrl_apply, src_congr (L' := L') (b' := b) rfl fun c e => by
      simp [view, h c (q.dom _ c e)]]
  rw [cquery, cquery, h₁, h₂]

/-! ### Operators on a register that a block does not touch -/

theorem ctrl_put {b : Bas R M} {x : M.D} (h : target L q b.1 ≠ some x) (o) (ψ : Vec (Bas R M)) :
    ctrl L q ψ (put b x o) = ψ (put (src L q b, b.2) x o) := by rw [ctrl_apply, src_put h]

theorem swap_ctrl {b : Bas R M} {x : M.D} (h : target L q b.1 ≠ some x) (ψ : Vec (Bas R M)) :
    swap x (ctrl L q ψ) b = ctrl L q (swap x ψ) b := by
  simp only [swap_apply, ctrl_put h, ctrl_apply]

theorem take_ctrl {b : Bas R M} {x : M.D} (h : target L q b.1 ≠ some x) (r) (ψ : Vec (Bas R M)) :
    take x r (ctrl L q ψ) b = ctrl L q (take x r ψ) b := by
  simp only [take_apply, ctrl_put h, ctrl_apply]

theorem swap_cquery {b : Bas R M} {x : M.D} (h : target L q b.1 ≠ some x) (ψ : Vec (Bas R M)) :
    swap x (cquery L q ψ) b = cquery L q (swap x ψ) b := by
  cases e : target L q b.1 with
  | none =>
    rw [cquery_of_none e, ← swap_ctrl h]
    exact swap_congr fun o => cquery_of_none (b := put b x o) e ψ
  | some y =>
    rw [cquery_of_some e, swap_comm y x ψ, swap_congr fun o => cquery_of_some (b := put b x o) e ψ,
      swap_comm]
    exact swap_congr fun o => swap_ctrl (b := put b y o) h _

theorem take_cquery {b : Bas R M} {x : M.D} (h : target L q b.1 ≠ some x) (r) (ψ : Vec (Bas R M)) :
    take x r (cquery L q ψ) b = cquery L q (take x r ψ) b := by
  cases e : target L q b.1 with
  | none =>
    rw [cquery_of_none e, ← take_ctrl h, take_apply, take_apply,
      cquery_of_none (b := put b x _) e]
  | some y =>
    have hxy : x ≠ y := fun e' => h (e' ▸ e)
    rw [cquery_of_some e, ← take_swap_of_ne hxy,
      ← swap_congr fun o => take_ctrl (b := put b y o) h r _, ← take_swap_of_ne hxy,
      take_apply, take_apply, cquery_of_some (b := put b x _) e]

/-- Reading `x` commutes with a query, the table growing by the entry read. -/
theorem read_cquery {x : M.D} (hx : L.get x.1 = none) (r) (ψ : Vec (Bas R M)) :
    take x r (swap x (cquery L q ψ)) = cquery (⟨x.1, r⟩ :: L) q (take x r (swap x ψ)) := by
  funext b
  by_cases h : target L q b.1 = some x
  · have h₁ := (target_eq_some.1 h).1
    have h' : target (⟨x.1, r⟩ :: L) q b.1 = none := Option.eq_none_iff_forall_ne_some.2 fun y e => by
      obtain ⟨e₁, e₂⟩ := target_eq_some.1 e
      obtain rfl : y = x := Subtype.ext (Option.some.inj (e₁.symm.trans h₁))
      simp at e₂
    rw [cquery_of_none h', ctrl_apply, take_apply, take_apply,
      swap_congr fun o => cquery_of_some (b := put (put b x (some r)) x o) h ψ, swap_swap,
      ctrl_apply, src_congr (L := L) (b := put b x (some r)) (L' := ⟨x.1, r⟩ :: L) (b' := b) rfl fun c _ => by
        rw [view_update x hx, view_cons]]
  · have ha : ∀ c, q.at' b.1 = some c → c ≠ x.1 := fun c e e' =>
      h (target_eq_some.2 ⟨e' ▸ e, hx⟩)
    have : ∀ φ : Vec (Bas R M), cquery (⟨x.1, r⟩ :: L) q φ b = cquery L q φ b := fun φ => by
      have ht : target (⟨x.1, r⟩ :: L) q b.1 = target L q b.1 :=
        target_congr rfl fun c e => Log.get_cons_ne (ha c e) ..
      have hs : ∀ db, src (⟨x.1, r⟩ :: L) q (b.1, db) = src L q (b.1, db) := fun db =>
        src_congr rfl fun c e => view_cons_ne (ha c e) ..
      cases e : target L q b.1 with
      | none => rw [cquery_of_none e, cquery_of_none (ht.trans e), ctrl_apply, ctrl_apply, hs]
      | some y =>
        rw [cquery_of_some e, cquery_of_some (ht.trans e)]
        exact swap_congr fun o => by rw [ctrl_apply, ctrl_apply, hs]
    rw [this, ← take_cquery h, take_apply, take_apply, swap_cquery (b := put b x _) h]

end Sylvanite.Quantum

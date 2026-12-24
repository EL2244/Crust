import KeyMoves.Proof.ShiftRows

/-! # A shift commutes with the steps of a repair -/
namespace KeyMoves
open Finset Function Common
variable {T : Sorts} {D : Design T} {σ : Shift T} {st : State T} {t t' δ : Pos T → Val T} {A : Prop} {p n : ℕ}

theorem ask_shift {K j names} : Moved σ t t' A (ask D st p K j names) (ask D (st.shift σ) p K j names) := by
  refine .same (member_shift p) ?_
  rintro ⟨own, u, G⟩ -
  exact .guard .rfl fun _ => .done (fun _ => rfl) fun _ => State.put_shift ..

theorem answer_shift {q} (h : A → ∀ K j, (st.place p).seat = some (K, j) → q.asker ≠ j → (K.line q.asker).isSome → ∀ y ∈ (st.place p).rows, y.1 ∈ q.names →
      y.2.row.isSome → let ct := (st.place p).toward p K q.asker; (δ (some ct.secret, D.H (.cellPad q p y.1 ct))).1 = - σ.cells p y.1 q.asker) :
    Moved σ t (t + δ) A (answer D st p q) (answer D (st.shift σ) p q) := by
  refine .same (member_shift p) ?_
  rintro ⟨K, j, G⟩ hm
  let ct := (st.place p).toward p K q.asker
  let F (t : Pos T → Val T) (y : T.Name × (ℕ → Cell T) × Sheet T) : T.Name × Cell T × Wrap T :=
    (y.1, y.2.1 q.asker + (t (some ct.secret, D.H (.cellPad q p y.1 ct))).1, ⟨.prf ct.secret (D.H (.saltPad q p y.1 ct)), [saltOf D p y.2.2.rid K q.asker]⟩)
  let L (x : Local T) := (if q.asker ≠ j ∧ (K.line q.asker).isSome then x.rows.filter (·.1 ∈ q.names) else []).filterMap fun y => y.2.row.map (y.1, ·)
  have e (hA : A) : (L ((st.place p).shift σ p)).map (F (t + δ)) = (L (st.place p)).map (F t) := by
    simp only [L]; split
    · simp only [Local.shift, List.filter_map, List.filterMap_map, List.map_filterMap]
      refine List.filterMap_congr fun y hy => ?_
      obtain ⟨h₁, h₂⟩ := List.mem_filter.1 hy
      have := h hA K j (member_of hm).1 ‹_ ∧ _›.1 ‹_ ∧ _›.2 y h₁ (by simpa using h₂)
      rcases y with ⟨name, v, _ | ⟨row, s⟩⟩
      · rfl
      · simp only [comp_def, Stored.shift, Option.map_some, F, Pi.add_apply, Prod.fst_add, ct, this rfl, add_add_add_comm _ (σ.cells ..), add_neg_cancel, add_zero]
    · rfl
  refine .guard .rfl fun _ => .get (val_mapM t _ _ (F t) fun _ _ => by simp only [val_bind, val_read, val_pure, Option.bind_some]; rfl)
    (val_mapM _ _ _ (F (t + δ)) fun _ _ => by simp only [val_bind, val_read, val_pure, Option.bind_some]; rfl) <| .done (fun hA => ?_) fun hA => ?_
  · exact congrArg _ (e hA)
  · have e' : ((st.shift σ).place p).rows.map (fun y => (K, y.1, G.key)) = (st.place p).rows.map fun y => (K, y.1, G.key) := List.map_map ..
    rw [State.tag_shift, State.wrap_shift, State.put_shift, e']
    exact congrArg (fun c : List (T.Name × Cell T × Wrap T) => State.tag D (State.wrap _ (c.map (·.2.2))) [(_, .answer q _ ⟨_, _, c⟩)]) (e hA).symm

theorem filed_shift {x : Local T} {j : ℕ} {cells cells' : List (T.Name × Cell T × Option (Key T))} {asked claims}
    (h : cells' = cells.map fun y => (y.1, y.2.1 + σ.filed p y.1 j, y.2.2)) :
    let F (x : Local T) (cells : List (T.Name × Cell T × Option (Key T))) : Local T :=
      { x with asked, claims, cells := fun name => update (x.cells name) j ((cells.lookup name).or (x.cells name j)) }
    (F x cells).shift σ p = F (x.shift σ p) cells' := by
  subst h
  simp only [Local.shift, lookup_map_snd cells fun name c => (c.1 + σ.filed p name j, c.2), ← Option.map_or]
  congr 1; funext name; exact update_map ..
theorem file_shift {a} (h : A → ∀ q j K u, (st.place p).asked n = some (q, j) → (st.place p).seat = some (K, u) → q.K = K → ∀ ct ∈ a.ct, ∀ y ∈ a.cells,
      y.1 ∈ q.names → σ.filed p y.1 j = - (δ (some (ct.open p), D.H (.cellPad q q.ct.target y.1 ct))).1) :
    Moved σ t (t + δ) A (file D st p n a) (file D (st.shift σ) p n a) := by
  refine .same (member_shift p) ?_
  rintro ⟨K, u, G⟩ hm
  refine .same rfl ?_
  rintro ⟨q, j⟩ hq
  refine .guard .rfl fun _ => ?_
  rcases a with ⟨claims, _ | ct, cells⟩
  · exact .get rfl rfl <| .done (fun _ => rfl) fun _ => State.put_eq (filed_shift rfl)
  let F (t : Pos T → Val T) (y : T.Name × Cell T × Wrap T) : T.Name × Cell T × Option (Key T) :=
    (y.1, y.2.1 - (t (some (ct.open p), D.H (.cellPad q q.ct.target y.1 ct))).1,
      if y.2.2.stream = .prf (ct.open p) (D.H (.saltPad q q.ct.target y.1 ct)) then y.2.2.keys.head? else none)
  refine .get (val_mapM t _ _ (F t) fun _ _ => by simp only [val_bind, val_read, val_pure, Option.bind_some]; rfl)
    (val_mapM _ _ _ (F (t + δ)) fun _ _ => by simp only [val_bind, val_read, val_pure, Option.bind_some]; rfl) <|
    .done (fun _ => rfl) fun hA => State.put_eq (filed_shift ?_)
  rw [List.map_map]; refine List.map_congr_left fun y hy => ?_
  split at hy
  · obtain ⟨h₁, h₂⟩ := List.mem_filter.1 hy
    simp only [F, comp_def, h hA q j K u hq (member_of hm).1 ‹_› ct rfl y h₁ (by simpa using h₂), Pi.add_apply, Prod.fst_add, sub_eq_add_neg, neg_add, add_assoc]
  · cases hy

theorem passes_shift {s : Sheet T} {K name j u} (h : ∀ c ∈ (st.place p).cells name j, (D.at p).Comb s.coin (σ.filed p name j) = 0 ∧
      (∀ salt ∈ c.2, s.meets (st.shift σ) j u salt (c.1 + σ.filed p name j) = s.meets st j u salt c.1) ∧
      s.meets (st.shift σ) u j (saltOf D p s.rid K j) (c.1 + σ.filed p name j) = s.meets st u j (saltOf D p s.rid K j) c.1) :
    let P (st : State T) := ∃ c ∈ (st.place p).cells name j,
      ((∃ salt ∈ c.2, s.meets st j u salt c.1) ∨ s.meets st u j (saltOf D p s.rid K j) c.1) ∧ (D.at p).Comb s.coin c.1 = s.hat (D.at p) j u
    P (st.shift σ) ↔ P st := by
  have e : ((st.shift σ).place p).cells name j = ((st.place p).cells name j).map fun c => (c.1 + σ.filed p name j, c.2) := rfl
  simp only [e]
  rcases hc : (st.place p).cells name j with _ | c
  · simp
  obtain ⟨k₁, k₂, k₃⟩ := h c hc
  simp only [Option.map_some, Option.mem_def, Option.some.injEq, exists_eq_left', Rings.Comb_add, k₁, add_zero, k₃]
  exact and_congr_left' (or_congr_left (exists_congr fun salt => and_congr_right fun hs => by rw [k₂ salt hs]))
theorem testCell_shift {s X j} (h : ∀ K u G, (st.place p).seat = some (K, u) → (st.place p).gen = some G → let name := D.H (.sheet s)
      s.key = G.key → K.f + 1 ≤ #X → (∀ j ∈ X, (K, j, name, G.key) ∈ (st.place p).claims) →
      ∀ c ∈ (st.place p).cells name j, (D.at p).Comb s.coin (σ.filed p name j) = 0 ∧
        (∀ salt ∈ c.2, s.meets (st.shift σ) j u salt (c.1 + σ.filed p name j) = s.meets st j u salt c.1) ∧
        s.meets (st.shift σ) u j (saltOf D p s.rid K j) (c.1 + σ.filed p name j) = s.meets st u j (saltOf D p s.rid K j) c.1) :
    Moved σ t t' A (testCell D st p s X j) (testCell D (st.shift σ) p s X j) :=
  .same (member_shift p) fun ⟨K, u, G⟩ hm => .guard .rfl fun hg => .guard (passes_shift (h K u G (member_of hm).1 (member_of hm).2 hg.1 hg.2.1 hg.2.2))
    fun _ => .done (fun _ => rfl) fun _ => rfl
theorem mend_shift {s X Q} (h : ∀ K u G, (st.place p).seat = some (K, u) → (st.place p).gen = some G → let name := D.H (.sheet s)
      s.key = G.key → K.f + 1 ≤ #X → (∀ j ∈ X, (K, j, name, G.key) ∈ (st.place p).claims) →
      (∀ j ∈ Q, ∀ c ∈ (st.place p).cells name j, (D.at p).Comb s.coin (σ.filed p name j) = 0 ∧
        (∀ salt ∈ c.2, s.meets (st.shift σ) j u salt (c.1 + σ.filed p name j) = s.meets st j u salt c.1) ∧
        s.meets (st.shift σ) u j (saltOf D p s.rid K j) (c.1 + σ.filed p name j) = s.meets st u j (saltOf D p s.rid K j) c.1) ∧
      (A → (∀ y, σ.cells p name y = (D.at p).through Q (σ.filed p name) ((D.at p).pt y)) ∧ σ.stored p name = (σ.cells p name 0).1)) :
    Moved σ t t' A (mend D st p s X Q) (mend D (st.shift σ) p s X Q) := by
  refine .same (member_shift p) ?_
  rintro ⟨K, u, G⟩ hm
  refine .guard .rfl fun hg => ?_
  obtain ⟨h₁, h₂⟩ := h K u G (member_of hm).1 (member_of hm).2 hg.1 hg.2.1 hg.2.2
  refine .guard (and_congr_right fun _ => forall₂_congr fun j hj => passes_shift (h₁ j hj)) fun hg => keepRow_shift fun hA => ⟨fun y => ?_, (h₂ hA).2⟩
  rw [(h₂ hA).1, ← Rings.through_add]
  refine Rings.through_congr _ (fun j hj => ?_) _
  obtain ⟨c, hc, -⟩ := hg.2 j hj
  simp only [State.shift_place, Local.shift, show _ = some c from hc, Option.map_some, Option.getD_some]

end KeyMoves

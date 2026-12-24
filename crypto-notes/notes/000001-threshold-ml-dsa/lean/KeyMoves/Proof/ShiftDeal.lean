import KeyMoves.Proof.ShiftTools

/-! # A shift commutes with the deal and with the reply to it -/
namespace KeyMoves
open Finset Function Common
variable {T : Sorts} {D : Design T} {σ : Shift T} {st : State T} {t δ : Pos T → Val T} {A : Prop} {p n : ℕ} {M : Type} [AddCommGroup M]

theorem zipWith_cancel {a a' b b' : List M} (ha : a'.length = a.length) (hb : b'.length = b.length) (h : ∀ c ∈ List.zipWith (· + ·) a' b', c = 0) :
    List.zipWith (· + ·) (List.zipWith (· + ·) a a') (List.zipWith (· + ·) b b') = List.zipWith (· + ·) a b := by
  refine List.ext_getElem (by simp [ha, hb]) fun i h₁ h₂ => ?_
  simp only [List.length_zipWith, lt_min_iff] at h₁
  have := h _ (List.getElem_mem (n := i) (by simp [h₁.1.2, h₁.2.2]))
  simp only [List.getElem_zipWith] at this ⊢
  rw [add_add_add_comm, this, add_zero]
theorem getD_zipWith_add {a b : List M} (h : a.length = b.length) (i : ℕ) : (List.zipWith (· + ·) a b).getD i 0 = a.getD i 0 + b.getD i 0 := by
  by_cases e : i < a.length
  · simp [List.getD_eq_getElem?_getD, e, h ▸ e]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_zipWith, List.getElem?_eq_none (not_lt.1 e), List.getElem?_eq_none (h ▸ not_lt.1 e)]
theorem getD_zipWith_sub {g a b : List M} (h : g.length = a.length) (h' : a.length = b.length) (i : ℕ) :
    (List.zipWith (· - ·) g (List.zipWith (· + ·) a b)).getD i 0 = (List.zipWith (· - ·) g a).getD i 0 + (b.map (- ·)).getD i 0 := by
  rw [← getD_zipWith_add (by simp [h, h'])]; congr 1
  exact List.ext_getElem (by simp [h, h']) fun i _ _ => by simp only [List.getElem_zipWith, List.getElem_map]; abel

theorem deal_shift (h : A → ∀ r ∈ (st.place p).runs n, ∀ old new, (∃ S R S' ticket, r.invite = .rows old S R new S' ticket) → ∀ l ∈ r.others ++ roles ∅ r.sets.2,
      let a := dealtV D δ (D.at p) (.seed p n) old.f new.f l; let b := r.padsV D δ l r.me l a.1.length
      (∀ c ∈ List.zipWith (· + ·) a.1 b.1, c = 0) ∧ (l.new = false → a.2 + b.2 = 0)) :
    Moved σ t (t + δ) A (deal D st p n) (deal D (st.shift σ) p n) := by
  refine .bind (rowsRun_shift p n 2) ?_
  rintro ⟨r, old, new⟩ hr
  obtain ⟨hr, hs, hi⟩ := rowsRun_of hr
  let F (t : Pos T → Val T) (l : Role) : List (Val T) := let x := dealtV D t (D.at p) (.seed p n) old.f new.f l; let y := r.padsV D t l r.me l x.1.length
    (List.zipWith (· + ·) x.1 y.1).map ofCell ++ if l.new then [] else [ofCheck (x.2 + y.2)]
  refine .guard .rfl fun _ => .get (val_mapM t _ _ (F t) fun l _ => ?_) (val_mapM _ _ _ (F (t + δ)) fun l _ => ?_) <|
    .done (fun hA => congrArg _ (List.map_congr_left fun l hl => ?_)) fun _ => State.putRun_eq ?_
  · simp only [val_bind, val_dealt, val_pads, val_pure, Option.bind_some, F]
  · simp only [val_bind, val_dealt, val_pads, val_pure, Option.bind_some, F]; rfl
  · obtain ⟨h₁, h₂⟩ := h hA r hr old new hi l hl
    simp only [length_dealtV] at h₁ h₂
    simp only [F, length_dealtV]
    rw [dealtV_add, Run.padsV_add, zipWith_cancel (by simp only [length_dealtV]) (by simp only [length_padsV]) h₁]
    cases e : l.new
    · simp only [e] at h₂; simp only [add_add_add_comm _ (dealtV D δ ..).2, h₂ trivial, add_zero]
    · rfl
  · cases r; cases hs; rfl

theorem State.bound_shift {s s' : State T} {b b'} (e : s.shift σ = s') (e' : b.map (fun y => (y.1, y.2 + σ.bound y.1)) = b') :
    ({ s with bound := b } : State T).shift σ = { s' with bound := b' } := e ▸ e' ▸ rfl
theorem bind_new {r : Run T} {row row' : List (Cell T)} {L : List ℕ} {salt : ℕ → Key T} {x : ℕ → T.A} (hs : r.step < 4) (hm : σ.mask p n = 0)
    (hc : σ.share p n = 0) (hr : (row.mapIdx fun h c => c + σ.row p n h) = row')
    (hb : ∀ u ∈ L, σ.bound (salt u) = poly ((List.range row.length).map (σ.row p n)) (x u)) (th : T.Name) (S : Finset ℕ) :
    let F (st : State T) (r : Run T) (row : List (Cell T)) : State T :=
      let r := { r with step := 4, th }; let cells := L.map fun u => (u, salt u, poly row (x u)); let mine := cells.map fun y => (y.1, Seal.honest y.2.1)
      { (st.putRun p n (some { r with row, seals := [(r.me.index, mine)] })).tag D (r.tags 3 ((roles S ∅).map (·, .seals mine))) with
        bound := st.bound ++ cells.map (·.2) }
    (F st r row).shift σ = F (st.shift σ) (r.shift σ p n) row' := by
  subst hr
  refine State.bound_shift ?_ ?_
  · simp only [List.map_map, comp_def, State.tag_shift, State.putRun_shift, Option.map_some, Run.shift, if_neg (not_le.2 hs), le_refl, if_true, hm, hc, add_zero]
    rfl
  · simp only [List.map_map, comp_def, List.map_append, State.shift]
    exact congrArg _ (List.map_congr_left fun u hu => by rw [poly_mapIdx_add, hb u hu])
theorem bind_old {r : Run T} {m m' : Cell T} {c c' : T.B} (hm : m + σ.mask p n = m') (hc : c + σ.share p n = c') (th : T.Name) :
    let F (st : State T) (r : Run T) (m : Cell T) (c : T.B) : State T :=
      let r := { r with step := 4, th, mask := m, share := c }; (st.putRun p n (some r)).tag D (r.tags 3 (r.others.map (·, .empty)))
    (F st r m c).shift σ = F (st.shift σ) (r.shift σ p n) m' c' := by
  subst hm hc
  simp only [State.tag_shift, State.putRun_shift]; rfl
theorem bind_shift {seeds got} (h : A → ∀ r ∈ (st.place p).runs n, ∀ old new, (∃ S R S' ticket, r.invite = .rows old S R new S' ticket) →
      let R := D.at p; let S := r.sets.1; let w := #S - old.f; let c := if r.me.new then new.f + 1 else 1
      let clear (i : ℕ) : List (Cell T) × T.B := if (⟨false, i⟩ : Role) = r.me then dealtV D δ R (.seed p n) old.f new.f r.me else
        let y := r.padsV D δ ⟨false, i⟩ ⟨false, i⟩ r.me c; (y.1.map (- ·), - y.2)
      let row (h : ℕ) := R.joinCell w (R.outputs S w fun i => (clear i).1.getD h 0)
      if r.me.new then (∀ h < c, σ.row p n h = row h) ∧ σ.mask p n = 0 ∧ σ.share p n = 0 ∧
        ∀ u ∈ new.all.erase r.me.index, σ.bound (saltOf D p r.rid new u) = poly ((List.range c).map (σ.row p n)) (R.pt u)
      else σ.mask p n = row 0 ∧ σ.share p n = R.joinCoin w (R.outputs S w fun i => (clear i).2)) :
    Moved σ t (t + δ) A (bind D st p n seeds got) (bind D (st.shift σ) p n seeds got) := by
  refine .bind (f := fun y => (y.1.shift σ p n, y.2)) ?_ ?_
  · rw [val_orElse _ (plain_rowsRun ..), val_orElse _ (plain_rowsRun ..), rowsRun_shift (t := t), rowsRun_shift (t := t), Option.map_or]
  rintro ⟨r, old, new⟩ hr
  rw [val_orElse _ (plain_rowsRun ..)] at hr
  obtain ⟨hr, hs, hi⟩ : (st.place p).runs n = some r ∧ r.step < 4 ∧ ∃ S R S' ticket, r.invite = .rows old S R new S' ticket := by
    rcases Option.or_eq_some_iff.1 hr with e | ⟨-, e⟩ <;> exact ⟨(rowsRun_of e).1, by have := (rowsRun_of e).2.1; omega, (rowsRun_of e).2.2⟩
  replace h := fun hA => h hA r hr old new hi
  extract_lets R S w c clear row at h
  let F (t : Pos T → Val T) (i : ℕ) : List (Cell T) × T.B := if (⟨false, i⟩ : Role) = r.me then dealtV D t R (.seed p n) old.f new.f r.me else
    let y := r.padsV D t ⟨false, i⟩ ⟨false, i⟩ r.me c; (List.zipWith (· - ·) (got i).1 y.1, (got i).2 - y.2)
  let G (t : Pos T → Val T) (i : ℕ) := (((rising S).map fun i => (i, F t i)).lookup i).getD ([], 0)
  have hG (t i) (hi : i ∈ S) : G t i = F t i := by simp only [G, lookup_map_pair, mem_rising, if_pos hi, Option.getD_some]
  refine .guard .rfl fun _ => .guard .rfl fun hg => .get (val_mapM t _ _ (fun i => (i, F t i)) fun l _ => ?_)
    (val_mapM _ _ _ (fun i => (i, F (t + δ) i)) fun l _ => ?_) ?_
  · simp only [val_ite, val_map, val_bind, val_dealt, val_pads, val_pure, Option.bind_some, Option.map_some, F]; split <;> rfl
  · simp only [val_ite, val_map, val_bind, val_dealt, val_pads, val_pure, Option.bind_some, Option.map_some, F]
    by_cases e : (⟨false, l⟩ : Role) = r.me
    · rw [if_pos e, if_pos (show _ = (r.shift σ p n).me from e)]; rfl
    · rw [if_neg e, if_neg (show ¬ _ = (r.shift σ p n).me from e)]; rfl
  have h₁ (a : ℕ) : R.joinCell w (R.outputs S w fun i => (G (t + δ) i).1.getD a 0) = R.joinCell w (R.outputs S w fun i => (G t i).1.getD a 0) + row a := by
    rw [← map_add, ← R.outputs_add]; refine congrArg _ (R.outputs_congr w fun i hi => ?_)
    simp only [hG _ i hi, F, clear]; split
    · rw [dealtV_add, getD_zipWith_add (by simp only [length_dealtV])]
    · rw [Run.padsV_add, getD_zipWith_sub (by rw [length_padsV]; exact hg i hi ‹_›) (by simp only [length_padsV])]
  have h₂ : R.joinCoin w (R.outputs S w fun i => (G (t + δ) i).2) =
      R.joinCoin w (R.outputs S w fun i => (G t i).2) + R.joinCoin w (R.outputs S w fun i => (clear i).2) := by
    rw [← map_add, ← R.outputs_add]; refine congrArg _ (R.outputs_congr w fun i hi => ?_)
    simp only [hG _ i hi, F, clear]; split
    · rw [dealtV_add]
    · rw [Run.padsV_add, sub_add_eq_sub_sub, sub_eq_add_neg]
  refine .ite .rfl (fun e => .done (fun _ => rfl) fun hA => ?_) fun e => .done (fun _ => rfl) fun hA => ?_
  · obtain ⟨k₁, k₂, k₃, k₄⟩ := (if_pos e).mp (h hA)
    refine bind_new hs k₂ k₃ (List.ext_getElem (by simp; rfl) fun a _ ha => ?_) (fun u hu => ?_) _ S
    · simp only [List.getElem_mapIdx, List.getElem_map, List.getElem_range]
      rw [k₁ a (by rwa [List.length_map, List.length_range] at ha)]; exact (h₁ a).symm
    · rw [List.length_map, List.length_range]; exact k₄ u (mem_rising.1 hu)
  · obtain ⟨k₁, k₂⟩ := (if_neg e).mp (h hA)
    refine bind_old ?_ (k₂ ▸ h₂.symm) _
    have : c = 1 := if_neg e
    show ((List.range c).map _).headD 0 + _ = ((List.range c).map _).headD 0
    rw [this, k₁]; exact (h₁ 0).symm

end KeyMoves

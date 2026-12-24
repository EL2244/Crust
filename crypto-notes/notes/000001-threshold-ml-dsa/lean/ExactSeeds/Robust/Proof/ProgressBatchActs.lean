import ExactSeeds.Robust.Proof.ProgressCourse
/-! Progress: what the parties do with approvals, names, joins, offers and verdicts. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Progress.Batch
open Classical Finset Function Common Engine Setup Relation
open Shares (Rg)
open Protocol (partsOf newOf)
variable {Y : Scene} {w w' w'' : Desk Y} {y : Y.G.Answer Y.ρ} {i : Y.G.H} {b : ℕ}

/-- The step keeps all that is fixed, and the record of accounts. -/
structure Held (w w' : Desk Y) : Prop where
  good : Acc.Good Y.μ w'.m w'.st w'.tl
  kept : Acc.Kept w.m w.st w'.m w'.st
  proved : w'.m.proved = w.m.proved
  signed : w'.m.signed = w.m.signed
theorem Held.trans (h : Held w w') (h' : Held w' w'') : Held w w'' :=
  ⟨h'.good, h.kept.trans h'.kept, h'.proved.trans h.proved, h'.signed.trans h.signed⟩
theorem Held.refl (g : Acc.Good Y.μ w.m w.st w.tl) : Held w w := ⟨g, Acc.Level.kept ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl, rfl, rfl⟩
theorem held_of {x} (a : Asks x w y w') (g : Acc.Good Y.μ w.m w.st w.tl) (q : ¬ Acc.Special (X := Y.X) (Q₀ := Empty) (.inr x)) : Held w w' :=
  let ⟨a, b, c, d⟩ := a.1.leaves (g.front q _ _); ⟨a, b, c, d⟩

theorem ask_fix (a : Asks (.fix Y.known Y.key) Desk.start y w) :
    w = ⟨{ (Mem.start Y.G Y.ρ).name none Y.key with known := some Y.known }, .start (ExactSeeds.Held.empty _), .start _, .start _⟩ := by
  obtain ⟨p, l, -⟩ := a
  have e : real Y.X Y.μ (.inr (.fix Y.known Y.key)) (Mem.start _ _, .start (ExactSeeds.Held.empty _), .start _) =
      pure (.plain .done, { (Mem.start Y.G Y.ρ).name none Y.key with known := some Y.known }, .start (ExactSeeds.Held.empty _), .start _) := by
    simp only [real, front]
    exact if_pos rfl
  obtain ⟨m, st, tl, L⟩ := w
  cases path_pure.1 (e ▸ p)
  cases l
  rfl
theorem ask_approve {msg} (a : Asks (.plain (.approve i msg)) w y w') :
    w' = { w with st := put w.st i { w.st.party i with approves := msg :: (w.st.party i).approves }, L := { w.L with last := msg } } := by
  obtain ⟨p, l, -⟩ := a
  obtain ⟨m, st, tl, L⟩ := w'
  cases path_pure.1 p
  cases l
  rfl
theorem ask_name {q} (a : Asks (.plain (.name q)) w y w') : w' = { w with
    m := { w.m with reqs := w.m.reqs ++ [q] }, st := { w.st with batches := w.st.batches ++ [⟨q, false, false, false⟩] } } := by
  obtain ⟨p, l, -⟩ := a
  obtain ⟨m, st, tl, L⟩ := w'
  cases path_pure.1 p
  cases l
  rfl
theorem ask_join {B} (a : Asks (.plain (.join i b)) w y w') (e : w.st.batches[b]? = some B) (k : i ∉ Y.X.C ∧ MayJoin w.st i b B.req) :
    w' = { w with m := { w.m with offers := fun g => (w.m.offers g).filter (·.b ≠ b) }, st := put w.st i (joinAt (w.st.party i) b B.req) } := by
  obtain ⟨p, l, -⟩ := a
  obtain ⟨m, st, tl, L⟩ := w'
  simp only [real, front, parties, memory, host, e, if_pos k] at p
  cases path_pure.1 p
  cases l
  rfl
theorem ask_offer {o} (a : Asks (.offer o) w y w') (k : w.m.known ≠ none) :
    ∃ g, y = .digest g ∧ w' = { w with
      m := w.m.offer g o, L := { w.L with drawn := (g, w.L.plan) :: w.L.drawn, asked := w.L.asked ++ [(o.b, w.L.last)] } } := by
  obtain ⟨p, l, -⟩ := a
  obtain ⟨m, st, tl, L⟩ := w'
  simp only [real, front, if_neg k] at p
  obtain ⟨g, -, e⟩ := path_map.1 p
  cases e
  cases l
  exact ⟨g, rfl, rfl⟩
theorem ask_go {g o B} (a : Asks (.go g) w y w') (e : w.m.offers g = some o) (e' : w.st.batches[o.b]? = some B)
    (k : B.going = false ∧ 2 * Y.Γ.f + 1 ≤ #B.req.prep ∧ (∀ j ∈ B.req.prep, j ∉ Y.X.C → (w.st.party j).joined o.b ≠ none) ∧
      w.st.count + B.req.attempts.length ≤ Y.cap ∧ ∀ g k, 0 ≤ o.named g k ∧ o.named g k ≤ Y.Γ.f * 1023) :
    ∃ v ow, (∀ x : Name, x.1 ≠ o.b → v.kept x = w.st.values.kept x ∧ v.fresh x = w.st.values.fresh x ∧ v.parts x = w.st.values.parts x) ∧
      w' = { w with
        m := { w.m with digest := update w.m.digest o.b (some g) }
        st := { w.st with
          batches := w.st.batches.set o.b { B with going := true }, count := w.st.count + B.req.attempts.length, owner := ow, values := v } } := by
  obtain ⟨p, l, -⟩ := a
  obtain ⟨m, st, tl, L⟩ := w'
  simp only [real, front, parties, memory, host, e, e', if_pos k, map_bind, map_pure, bind_assoc, pure_bind] at p
  obtain ⟨v, hv, p⟩ := path_bind.1 p
  have := hv.leaves (Acc.go_values Y.X.A o.b B.req o.z o.named w.st.values)
  cases path_pure.1 p
  cases l
  exact ⟨v, _, fun x n => ⟨(this.1 x n).1, (this.1 x n).2.1, (this.1 x n).2.2.2.1⟩, rfl⟩
theorem ask_verdict {B pts} (a : Asks (.verdict i b true pts) w y w') (e : w.st.batches[b]? = some B)
    (k : i ∉ Y.X.C ∧ (w.st.party i).joined b = some true ∧ (True → B.going ∧ !B.spoiled)) :
    w' = { w with
      m := Acc.judged w.m b true pts
      st := { put w.st i ((w.st.party i).verdict b B.req true) with batches := w.st.batches.set b { B with passed := true } } } := by
  obtain ⟨p, l, -⟩ := a
  obtain ⟨m, st, tl, L⟩ := w'
  simp only [real, front, parties, memory, host, e, if_pos k, map_pure, pure_bind, Bool.or_true] at p
  cases path_pure.1 p
  cases l
  simp only [Acc.judged]
  rfl

/-- The state with new memories at the members of a set. -/
def putAll (st : Y.X.St) (D : Finset Y.G.H) (f : Local Y.Γ → Local Y.Γ) : Y.X.St :=
  { st with party := fun j => if j ∈ D then f (st.party j) else st.party j }
theorem putAll_empty (st : Y.X.St) (f) : putAll st ∅ f = st := by simp [putAll]
theorem put_putAll {st : Y.X.St} {D f} (n : i ∉ D) : put (putAll st D f) i (f ((putAll st D f).party i)) = putAll st (insert i D) f := by
  simp only [put, putAll, if_neg n]
  congr 1
  funext j
  by_cases e : j = i
  · subst e; simp
  · simp [e]
variable {O : Finset Y.G.H} {o : Y.G.H → Y.G.Answer Y.ρ}
theorem all_approve {msg} (g : Acc.Good Y.μ w.m w.st w.tl) (ne : (O \ Y.X.C).Nonempty)
    (r : Runs (toAll Y.H Y.E O fun j => .plain (.approve j msg)) w o w') : Held w w' ∧
      w' = { w with st := putAll w.st (O \ Y.X.C) fun p => { p with approves := msg :: p.approves }, L := { w.L with last := msg } } := by
  have := (runs_toAll (fun D w₁ => Held w w₁ ∧ w₁ = { w with
      st := putAll w.st D fun p => { p with approves := msg :: p.approves }, L := { w.L with last := if D = ∅ then w.L.last else msg } })
    (fun _ _ _ => True) (fun D j w₁ y w₂ _ _ n ⟨h, e⟩ a => ⟨⟨h.trans (held_of a h.good id), by
      rw [ask_approve a, e, ← put_putAll n, if_neg (insert_ne_empty _ _)]⟩, trivial, fun _ _ _ _ => trivial⟩)
    ⟨.refl g, by rw [putAll_empty, if_pos rfl]⟩ r).1
  rwa [if_neg ne.ne_empty] at this
theorem all_join {B} (g : Acc.Good Y.μ w.m w.st w.tl) (e : w.st.batches[b]? = some B) (big : 2 * Y.Γ.f + 1 ≤ #B.req.prep)
    (fresh : ∀ j, (w.st.party j).joined b = none) (new : ∀ k, (partsOf B.req k).Nodup ∧ ∀ x ∈ partsOf B.req k, x.1 = b ∧ x.2 < newOf B.req k)
    (r : Runs (toAll Y.H Y.E B.req.prep fun j => .plain (.join j b)) w o w') :
    Held w w' ∧ ∃ off, w' = { w with m := { w.m with offers := off }, st := putAll w.st (B.req.prep \ Y.X.C) (joinAt · b B.req) } :=
  (runs_toAll (fun D w₁ => Held w w₁ ∧ ∃ off, w₁ = { w with m := { w.m with offers := off }, st := putAll w.st D (joinAt · b B.req) })
    (fun _ _ _ => True) (fun D j w₁ y w₂ _ hj n ⟨h, off, e₁⟩ a => ⟨⟨h.trans (held_of a h.good id), fun g => (off g).filter (·.b ≠ b), by
      subst e₁
      rw [← put_putAll n]
      exact ask_join a e ⟨(mem_sdiff.1 hj).2, (mem_sdiff.1 hj).1, big, (congrArg (fun p : Local Y.Γ => p.joined b) (if_neg n)).trans (fresh j),
        fun k => ⟨(new k).1, fun x hx => (if_pos ((new k).2 x hx).1).mpr ((new k).2 x hx).2⟩⟩⟩,
      trivial, fun _ _ _ _ => trivial⟩) ⟨.refl g, w.m.offers, by rw [putAll_empty]⟩ r).1
theorem judged_twice (m : Y.X.Mem) (pts) : Acc.judged (Acc.judged m b true pts) b true pts = Acc.judged m b true pts := by
  refine if_neg fun k => k.2 ?_
  unfold Acc.judged
  split_ifs with c
  · simp
  · simpa using c
theorem all_verdict {B pts} (g : Acc.Good Y.μ w.m w.st w.tl) (e : w.st.batches[b]? = some B) (go : B.going ∧ !B.spoiled)
    (joined : ∀ j ∈ O \ Y.X.C, (w.st.party j).joined b = some true) (ne : (O \ Y.X.C).Nonempty)
    (r : Runs (toAll Y.H Y.E O (.verdict · b true pts)) w o w') :
    Held w w' ∧ w' = { w with
      m := Acc.judged w.m b true pts
      st := { putAll w.st (O \ Y.X.C) (·.verdict b B.req true) with batches := w.st.batches.set b { B with passed := true } } } := by
  have lt := (List.getElem?_eq_some_iff.1 e).1
  have := (runs_toAll (fun D w₁ => Held w w₁ ∧ w₁ = if D = ∅ then w else { w with
      m := Acc.judged w.m b true pts
      st := { putAll w.st D (·.verdict b B.req true) with batches := w.st.batches.set b { B with passed := true } } })
    (fun _ _ _ => True) (fun D j w₁ y w₂ _ hj n ⟨h, e₁⟩ a => ⟨⟨h.trans (held_of a h.good id), ?_⟩, trivial, fun _ _ _ _ => trivial⟩)
    ⟨.refl g, (if_pos rfl).symm⟩ r).1
  · rwa [if_neg ne.ne_empty] at this
  rw [if_neg (insert_ne_empty _ _), ← put_putAll n]
  split_ifs at e₁ with c
  · subst c e₁
    rw [ask_verdict a e ⟨(mem_sdiff.1 hj).2, joined j hj, fun _ => go⟩, putAll_empty]
  · subst e₁
    rw [ask_verdict (B := { B with passed := true }) a (List.getElem?_set_self lt)
      ⟨(mem_sdiff.1 hj).2, (congrArg (fun p : Local Y.Γ => p.joined b) (if_neg n)).trans (joined j hj), fun _ => go⟩]
    simp only [judged_twice, List.set_set]
    rfl
end ExactSeeds.Robust.Proof.Progress.Batch

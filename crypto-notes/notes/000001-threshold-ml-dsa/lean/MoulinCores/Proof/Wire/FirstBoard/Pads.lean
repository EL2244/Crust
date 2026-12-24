import MoulinCores.Proof.Wire.FirstBoard.Pads.Message

/-! # The pads of the first kind are gone -/
noncomputable section
namespace MoulinCores.Wire.First.Mid
namespace Pairs
open Common Common.KeyOnly SeedEngine MoulinCores.Wire.First.Mid.Lift Finset Function Classical
open scoped ENNReal
variable {p : Profile} {R : Rings p} (panel : p.Crew → Finset p.Party) (C C' : Finset p.Party)
attribute [-instance] instDecidableEqSum

def pairs (j : p.Party) : List (Sym2 p.Party) := univ.toList.filter fun s => @decide (j ∈ s) (Classical.propDecidable _)
theorem mem_pairs {j : p.Party} {s : Sym2 p.Party} : s ∈ pairs j ↔ j ∈ s := by simp [pairs]
/-- The terms of all signers, as code of the game. -/
def terms₀ (J : Job R) (l : Label R) : Code R ((p.Party → Finset p.Party → l.Msg) × (p.Party → Twin R)) := do
  let from' (y : Lot) : Code R (p.Party → y.Msg R) := (fun h j => ∑ i ∈ (panel J.crew \ p.signers J.crew) \ C, h i j) <$> look (.hands y)
  let x ← from' (.pool l.kit.1); let y ← from' (.kit l.kit); let z ← from' (.nonce J.nonce)
  let ξ : p.Party → Twin R ← (match l with | .answer a v e => look (.keys a v e) | _ => pure 0)
  let s ← First.hidden l.kit
  pure (fun j => term panel C' J.crew J.named s J.base.values (J.noise j) (joined (x j) (y j) (z j)) (ξ j) j l, ξ)
theorem lift_terms (J : Job R) (l : Label R) : lift (terms₀ panel C C' J l) = terms panel C C' J l := by cases l <;> rfl
theorem still_terms (J : Job R) (l : Label R) : Still (terms panel C C' J l) := by
  cases l
  · exact fun _ _ _ _ _ _ => trivial
  · exact fun _ _ _ _ _ _ => trivial
  · exact fun _ _ _ _ _ _ => trivial
  · exact fun _ _ _ _ _ _ _ => trivial
theorem send_split (J : Job R) (j : p.Party) (l : Label R) :
    (send panel C C' J.crew J.named J.base.values (J.noise j) J.nonce j l).via split = terms panel C C' J l >>= fun t =>
      readList l univ.toList >>= fun w => cover J.crew (t.2 j) j l (plain C J.crew j l t.1 w) := by
  have c (ξ m) : (cover (Q := Bytes) (A := fun _ => Out) J.crew ξ j l m).via split = cover J.crew ξ j l m := by cases l <;> rfl
  have d : (look (Q := Bytes) (A := fun _ => Out) (.pads l)).via split = readList l univ.toList := via_call ..
  cases l <;> simp only [send, via_bind, c, d] <;> rfl

/-- The real board, where a signer reads its own pads alone. -/
def few : Side R
  | .inr (.send j l J), B => if B.1.Allows panel C B.2.1.who (.send j l J) then do
      let t ← terms panel C C' J l; let w ← readList l (pairs j)
      let m ← cover J.crew (t.2 j) j l (plain C J.crew j l t.1 w)
      pure (l.shown j m, B.1.note (.send j l J) (l.shown j m), { B.2.1 with who := update B.2.1.who l (insert j (B.2.1.who l)) },
        keep B.2.2 j l m)
    else pure (0, B)
  | .inl z, B => (host (realBoard panel C C') (.inl z) B).via split
  | .inr (.fix a y), B => (host (realBoard panel C C') (.inr (.fix a y)) B).via split
  | .inr (.hash z), B => (host (realBoard panel C C') (.inr (.hash z)) B).via split
  | .inr (.give j y J), B => (host (realBoard panel C C') (.inr (.give j y J)) B).via split
  | .inr (.test a j v r), B => (host (realBoard panel C C') (.inr (.test a j v r)) B).via split
theorem blur_few (x : Bytes ⊕ Post R) (B : Board R) :
    Blur (ν R) ((host (realBoard panel C C') x B).via split) (few panel C C' x B) := by
  rcases x with z | ⟨a, y⟩ | z | ⟨j, l, J⟩ | ⟨j, y, J⟩ | ⟨a, j, v, r⟩
  · exact .refl _
  · exact .refl _
  · exact .refl _
  · obtain ⟨B, M, kept⟩ := B
    simp only [Lift.host, realBoard, board, few]
    split_ifs
    · simp only [via_map, send_split, map_bind, Functor.map_map]
      refine Blur.right _ fun t => ?_
      refine (blur_read l (j ∈ ·) _ _ fun w w' e => ?_).trans ?_
      · exact congrArg (fun m => _ <$> cover J.crew (t.2 j) j l m) (plain_congr _ j l t.1 e)
      · simp only [← bind_pure_comp]; exact .refl _
    · exact .refl _
  · exact .refl _
  · exact .refl _

theorem jobs_note (B : Record R) (x : Post R) (r : x.Reply) : (B.note x r).jobs =
    match x with | .send _ l J => update B.jobs l (some J) | _ => B.jobs := by
  rcases x with _ | _ | ⟨j, l, J⟩ | _ | _
  · rfl
  · rfl
  · cases l <;> simp only [Record.note]
    split_ifs <;> rfl
  · rfl
  · rfl
theorem keep_cover {c ξ j} {l : Label R} {y : l.Msg} {T : Tab (V R)} {r} (kept)
    (hr : r ∈ (lawWith (ro (ν R)) (cover (Q := Bytes ⊕ Cell R) (A := Two (fun _ => Out) Cell.Val) c ξ j l y) T).support) :
    keep kept j l r.1 = keep kept j l y := by
  cases l with
  | stage a s v => rw [mem_lawWith_pure.1 hr]
  | _ => rfl

/-- The two boards agree but for the notes on what was sent, which are the messages on the pads that were drawn. -/
structure Inv (u u' : Board R × Tab (V R)) : Prop where
  record : u.1.1 = u'.1.1
  who : u.1.2.1.who = u'.1.2.1.who
  kept : u.1.2.2 = u'.1.2.2
  agree : Agree u.2 u'.2
  cells : ∀ l s, u.2 (at' l s) ≠ none → ∃ i ∈ s, i ∈ u.1.2.1.who l
  sent : ∀ l, ∀ i ∈ u.1.2.1.who l, ∃ J t, u.1.1.jobs l = some J ∧ Gives (terms panel C C' J l) u'.2 t ∧ i ∈ p.signers J.crew ∧
    (∀ s, i ∈ s → u.2 (at' l s) ≠ none) ∧ u'.1.2.1.sent l i = plain C J.crew i l t.1 fun s => (u.2 (at' l s)).getD 0
variable {panel C C'}
theorem Inv.grow {B B' : Board R} {T' U' T U : Tab (V R)} (h : Inv panel C C' (B, T') (B', T)) (k : Lifted T' T U' U) :
    Inv panel C C' (B, U') (B', U) := by
  refine ⟨h.record, h.who, h.kept, k.1, fun l s e => h.cells l s fun z => e ((k.2.1 (.pad l s)).trans z), fun l i hi => ?_⟩
  obtain ⟨J, t, a, b, c, d, e⟩ := h.sent l i hi
  exact ⟨J, t, a, b.grow k.2.2, c, fun s m z => d s m ((k.2.1 (.pad l s)).symm.trans z),
    e.trans (congrArg _ (funext fun s => congrArg (·.getD 0) (k.2.1 (.pad l s)).symm))⟩
/-- A call that is no message changes the record alike on both sides. -/
theorem Inv.note {B B' : Board R} {T' T : Tab (V R)} (h : Inv panel C C' (B, T') (B', T)) {x : Post R} (r : x.Reply)
    (hx : (B.1.note x r).jobs = B.1.jobs) : Inv panel C C' ((B.1.note x r, B.2), T') ((B'.1.note x r, B'.2), T) :=
  ⟨congrArg (·.note x r) h.record, h.who, h.kept, h.agree, h.cells, fun l i hi => hx.symm ▸ h.sent l i hi⟩
/-- The invariant after a message. -/
theorem Inv.send {B B' : Record R} {M M' : Notes R} {kept kept' k₁} {T' T : Tab (V R)} (h : Inv panel C C' ((B, M, kept), T') ((B', M', kept'), T))
    {j l J} (ok : B.Allows panel C M.who (.send j l J)) {t} (has : Gives (terms panel C C' J l) T t) (ω : Sym2 p.Party → l.Msg) (out : l.Msg) :
    Inv panel C C' ((B.note (.send j l J) out, { M with who := update M.who l (insert j (M.who l)) }, k₁), fill l ω (pairs j) T')
      ((B'.note (.send j l J) out, noted M' j l (plain C J.crew j l t.1 (got l ω (pairs j) T')), k₁), T) := by
  have a : M.who = M'.who := h.who
  have c : B = B' := h.record
  refine ⟨by simp only [c], by simp only [a, noted], rfl, ⟨fun z => (fill_other _ _ _ _ (by simp)).trans (h.agree.1 z),
    fun z => (fill_other _ _ _ _ (by simp)).trans (h.agree.2 z)⟩, fun l' s e => ?_, fun l' i hi => ?_⟩
  · by_cases k : l' = l
    · subst k
      dsimp only at e ⊢
      rw [fill_cell] at e
      rw [update_self]
      split_ifs at e with m
      · exact ⟨j, mem_pairs.1 m, mem_insert_self _ _⟩
      · obtain ⟨i, hi, w⟩ := h.cells _ s e
        exact ⟨i, hi, mem_insert_of_mem w⟩
    · dsimp only at e ⊢
      rw [fill_other _ _ _ _ (by simp [k])] at e
      rw [update_of_ne k]; exact h.cells l' s e
  · simp only [jobs_note, noted]
    by_cases k : l' = l
    · subst k
      dsimp only at hi ⊢
      rw [update_self] at hi
      simp only [update_self]
      by_cases e : i = j
      · subst e
        refine ⟨J, t, rfl, has, (mem_sdiff.1 ok.1).1, fun s m => by simp [fill_cell, mem_pairs, m], ?_⟩
        rw [update_self]
        exact plain_congr _ i l' t.1 fun s m => by simp [got, fill_cell, mem_pairs, m]
      · obtain ⟨J', t', a₁, a₂, a₃, a₄, a₅⟩ := h.sent l' i ((mem_insert.1 hi).resolve_left e)
        obtain rfl : J' = J := by
          rcases ok.2.2.2.1 with z | z <;> rw [z] at a₁
          · cases a₁
          · exact (Option.some.inj a₁).symm
        have same (s) (m : i ∈ s) : fill l' ω (pairs j) T' (at' l' s) = T' (at' l' s) := by
          obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (a₄ s m)
          dsimp only at hv
          rw [fill_cell, hv]; simp
        refine ⟨J', t', rfl, a₂, a₃, fun s m => (same s m).symm ▸ a₄ s m, ?_⟩
        rw [update_of_ne e]
        exact a₅.trans (plain_congr _ i l' t'.1 fun s m => by rw [same s m])
    · dsimp only at hi ⊢
      rw [update_of_ne k] at hi
      obtain ⟨J', t', a₁, a₂, a₃, a₄, a₅⟩ := h.sent l' i hi
      have same (s) : fill l ω (pairs j) T' (at' l' s) = T' (at' l' s) := fill_other _ _ _ _ (by simp [k])
      simp only [update_of_ne k, same]
      exact ⟨J', t', a₁, a₂, a₃, a₄, a₅⟩

/-- A step that runs one piece of code with no pad on both sides. -/
theorem quiet {β γ : Type} {B B' : Board R} {T' T : Tab (V R)} (h : Inv panel C C' (B, T') (B', T)) (q : Code R β)
    {f f' : β → γ × Board R} (k : ∀ b U' U, (b, U) ∈ (lawWith (ro (ν R)) (lift q) T).support → Inv panel C C' (B, U') (B', U) →
      (f b).1 = (f' b).1 ∧ Inv panel C C' ((f b).2, U') ((f' b).2, U)) :
    Coupled (fun r r' => r.1.1 = r'.1.1 ∧ Inv panel C C' (r.1.2, r.2) (r'.1.2, r'.2)) 1 0
      (lawWith (ro (ν R)) (f <$> lift q) T') (lawWith (ro (ν R)) (f' <$> lift q) T) := by
  rw [lawWith_map, lawWith_map]
  refine Coupled.map ((Wire.Pads.coupled_and (both q h.agree) fun _ hb => hb).mono ?_ le_rfl le_rfl)
  rintro ⟨b, U'⟩ ⟨_, U⟩ ⟨⟨rfl, e⟩, m⟩
  exact k b U' U m (h.grow e)

theorem few_sim : Sim (Inv panel C C') (under (ro (ν R)) (few panel C C')) (under (ro (ν R)) (padSide panel C C')) := by
  rintro x ⟨⟨B, M, kept⟩, T'⟩ ⟨⟨B', M', kept'⟩, T⟩ h
  obtain rfl : B = B' := h.record
  obtain rfl : kept = kept' := h.kept
  have w : M.who = M'.who := h.who
  refine Coupled.map ?_
  dsimp only
  rcases x with z | ⟨a, y⟩ | z | ⟨j, l, J⟩ | ⟨j, y, J⟩ | ⟨a, j, v, r⟩
  · exact quiet h (call (R := V₀ R) (.inl z)) fun _ _ _ _ e => ⟨rfl, e⟩
  · simp only [few, Lift.host, realBoard, padSide, side, board, ← w]
    split_ifs
    · exact Coupled.pure ⟨trivial, h.note (x := .fix a y) () rfl⟩
    · exact Coupled.pure ⟨trivial, h⟩
  · simp only [few, Lift.host, realBoard, padSide, side, board, ← w]
    split_ifs
    · simp only [Functor.map_map, via_map]
      exact quiet h (look (.hash z)) fun b _ _ _ e => ⟨rfl, e.note (x := .hash z) b rfl⟩
    · exact Coupled.pure ⟨rfl, h⟩
  rotate_left
  · simp only [few, Lift.host, realBoard, padSide, side, board, ← w]
    split_ifs
    · exact quiet h (give panel C C' J.crew J.named J.base.values J.kit j y) (f := fun d => (d, B.note (.give j y J) d, M, kept))
        (f' := fun d => (d, B.note (.give j y J) d, M', kept)) fun b _ _ _ e => ⟨rfl, e.note (x := .give j y J) b rfl⟩
    · exact Coupled.pure ⟨rfl, h⟩
  · simp only [few, Lift.host, realBoard, padSide, side, board, trueTest, ← w]
    split_ifs
    · simp only [Functor.map_map, via_map]
      exact quiet h (look .tagKeys) fun b _ _ _ e => ⟨rfl, e.note (x := .test a j v r) _ rfl⟩
    · exact Coupled.pure ⟨rfl, h⟩
  simp only [few, padSide, side, ← w]
  split_ifs with ok
  swap
  · exact Coupled.pure ⟨rfl, h⟩
  simp only [map_bind, map_pure]
  rw [lawWith_seq, lawWith_seq]
  have first := Wire.Pads.coupled_and (both (terms₀ panel C C' J l) h.agree)
    (by rw [lift_terms]; exact gives_run (still_terms panel C C' J l) T)
  rw [lift_terms] at first
  refine coupled_seq first ?_
  rintro ⟨t, U'⟩ ⟨_, U⟩ ⟨⟨rfl, k⟩, has⟩
  dsimp only at k has ⊢
  replace h := h.grow k
  rw [lawWith_seq, read_law, PMF.bind_map, lawWith_sample_seq]
  refine coupled_seq (Wire.Pads.coupled_of_law (fun ω => plain C J.crew j l t.1 (got l ω (pairs j) U'))
    (fun u => l.gather J.crew j fun O => if (O \ C).erase j ⊆ M.who l then
      ∑ i ∈ O \ C, t.1 i O - ∑ i ∈ (O \ C).erase j, M'.sent l i else u) fun G => ?_) ?_
  · refine Eq.trans (mean_congr _ fun ω _ => congrArg G (plain_congr _ j l t.1 fun s m => if_pos (mem_pairs.2 m)))
      (message_law (entry_entry J.crew l) (gather_eq (mem_sdiff.1 ok.1).1 l) (M.who l) (fun s => U' (at' l s)) _ _
        (fun i hi => ?_) (fun O hO sub ω => ?_) G)
    · by_contra e
      obtain ⟨i', m, n⟩ := h.cells l _ e
      rcases Sym2.mem_iff.1 m with rfl | rfl
      exacts [ok.2.1 n, hi n]
    · have each (i) (hi : i ∈ (O \ C).erase j) : (∀ s, i ∈ s → U' (at' l s) ≠ none) ∧ i ∈ p.signers J.crew ∧
          M'.sent l i = plain C J.crew i l t.1 fun s => (U' (at' l s)).getD 0 := by
        obtain ⟨J', t', a₁, a₂, a₃, a₄, a₅⟩ := h.sent l i (sub hi)
        obtain rfl : J' = J := by
          rcases ok.2.2.2.1 with z | z <;> rw [z] at a₁
          · cases a₁
          · exact (Option.some.inj a₁).symm
        obtain rfl := a₂.unique has
        exact ⟨a₄, a₃, a₅⟩
      rw [← completes J.crew l t.1 (mem_sdiff.2 ⟨hO, (mem_sdiff.1 ok.1).2⟩) _ _ fun i hi => (each i hi).2]
      refine congrArg _ (congrArg _ (sum_congr rfl fun i hi => ?_))
      obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 ((each i hi).1 s(j, i) (Sym2.mem_mk_right _ _))
      simp only [hv, Option.getD_some]
  · intro ω u e
    dsimp only [Function.comp]
    rw [← e, bind_pure_comp, bind_pure_comp, ← lift_cover]
    refine quiet (B := (B.note (.send j l J) 0, { M with who := update M.who l (insert j (M.who l)) }, kept))
      (B' := (B.note (.send j l J) 0, noted M' j l (plain C J.crew j l t.1 (got l ω (pairs j) U')), kept)) (h.send ok has ω 0) _
      fun b W' W m i => ⟨rfl, ?_⟩
    rw [lift_cover] at m
    have := keep_cover kept m
    dsimp only at this ⊢
    rw [this, show B.note (.send j l J) (l.shown j b) = B.note (.send j l J) 0 by cases l <;> rfl]
    exact ⟨rfl, i.who, rfl, i.agree, i.cells, i.sent⟩

end Pairs
open Common in
theorem pads {p : Profile} {R : Rings p} (panel : p.Crew → Finset p.Party) (C C' : Finset p.Party) : Pads (R := R) panel C C' := fun D => by
  rw [Lift.pr_run₀]
  refine ENNReal.toReal_mono (mean_ind_ne_top _ _) ?_
  refine (((Pairs.under_split _ _).trans (Blur.run (Pairs.blur_few panel C C') _ _)).trans (Pairs.few_sim.under ?_)) Prop D ind ind_le_one
  exact ⟨rfl, rfl, rfl, ⟨fun _ => rfl, fun _ => rfl⟩, fun _ _ e => (e rfl).elim, fun _ _ e => by cases e⟩

end MoulinCores.Wire.First.Mid

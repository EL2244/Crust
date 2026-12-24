import Graupel.Flat.Proof.Order.Ties
/-! # Flat Graupel: the requests of P1 to P3 are allowed -/
noncomputable section
namespace Graupel.Flat.Order
open Classical Finset Function Common Scene
variable {E : Evaluator} {V : Scene E} {s : Record E} {st : State E} {r n : ℕ} {p : Secrets}

theorem step_start {t} (h : Pre V s st r n (.start t)) (e : st.run r = .idle) :
    V.Wp (Post V s st r n (.start t)) (step (.asked V.F V.C st.secrets n) st r (.start t)) s := by
  simp only [step, e]
  refine .ite (fun c string => (Soft.hash _).then fun tid s₁ u hv => ?_) fun _ => h.same
  obtain ⟨low, high⟩ := h.start t rfl
  have hv := h.handle ▸ hv _ (.refl _)
  refine Wp.bind' (Wp.map (Wp.op (P := fun c s₂ => s₂ = s₁.note V.g V.table (.coin n st.secrets.id t tid) c)
    ⟨mem_sdiff.2 ⟨c.1, h.honest⟩, h.T ▸ c.2.1, u.next ▸ low, high, hv⟩ fun _ _ => rfl) ?_)
  rintro c _ rfl
  have e' (ρ : Run E) : (st.put r ρ).run r = ρ := update_self ..
  refine ⟨rfl, fun _ ne => update_of_ne ne .., fun _ => .inr trivial, ⟨u.listed, u.passed⟩, .inr ⟨t, rfl, rfl⟩, fun m => ?_,
    fun _ _ => .inl (u.phase ▸ rfl), fun _ => .inr low, fun τ v => (e' _ ▸ v : Holds (.coinCommitted ..) τ).elim, ?_,
    fun rid => (h.batch rid).keep ⟨u.listed, u.passed⟩ fun _ _ => u.phase ▸ rfl, fun _ v => .inl (u.named ▸ v)⟩
  · by_cases c : m = n
    · exact .inr ⟨c, .inr low⟩
    · exact .inl ((update_of_ne c ..).trans (u.lot ▸ rfl))
  · rw [e']; exact ⟨update_self .., hv.2, by simp only [Record.note]; omega⟩

theorem step_reveal {t string tid o c L} (h : Pre V s st r n (.coinCommitments L))
    (e : st.run r = .coinCommitted t string tid o c) :
    V.Wp (Post V s st r n (.coinCommitments L)) (step (.asked V.F V.C st.secrets n) st r (.coinCommitments L)) s := by
  have b := h.run
  rw [e] at b
  simp only [step, e]
  refine .ite (fun w => ?_) fun _ => h.stop (.refl _)
  refine Wp.map (Wp.map (Wp.op (P := fun c s₂ => s₂ = s.note V.g V.table (.reveal n st.secrets.id t tid L) c)
    ⟨⟨c, b.1, w.2⟩, w.1, b.2.1⟩ fun _ _ => rfl) (P' := fun _ s₂ => s₂ = { s with lot := update s.lot n (.shown st.secrets.id t L) })
    fun _ _ e => e) ?_
  rintro c _ rfl
  exact h.shift (m := some n) (D := fun _ => False) (rid := 0) (B := st.batch)
    ⟨⟨List.Subset.refl _, List.Subset.refl _⟩, rfl, fun _ ne => update_of_ne (fun e => ne (congrArg some e.symm)) .., fun _ _ _ => rfl, fun _ => .inl⟩
    (fun _ v => ⟨(Option.some.inj v).symm, e ▸ trivial⟩) nofun nofun (by simp [e]) (fun _ => e ▸ trivial) (fun _ => id)
    ⟨update_self .., b.2⟩ (fun _ _ => rfl) ((h.batch 0).keep ⟨List.Subset.refl _, List.Subset.refl _⟩ fun _ _ => rfl)

theorem soft_toss (t : Task) (tid L o) : V.Soft (fun c s => ∀ coin, c = some coin → ∃ y : Party → Digest,
    (∀ k ∈ t.signers, ((tid, k), (L k).getD 0, y k) ∈ s.passed) ∧ coin = V.g (.label (.coin tid L (t.signers.sort.map y))))
    ((Acts.asked V.F V.C p n).toss t tid L o) := by
  refine (Soft.each (Q := fun k y s => ∀ d, y = some d → ((tid, k), (L k).getD 0, d) ∈ s.passed) fun k => ?_).bind fun y => ?_
  · split
    · exact .test _ _ _ _
    · exact .pure fun _ => nofun
  · split
    next all =>
      refine (Soft.oracle _).map fun c s u v coin e => ⟨fun k => (y k).getD 0, fun k hk => ?_, Option.some.inj e ▸ u⟩
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 (all k hk)
      simpa [hd] using v k d hd
    next => exact .pure fun _ _ => nofun

theorem step_fix {t string tid own L o} (h : Pre V s st r n (.coinOpeners o)) (e : st.run r = .coinOpened t string tid own L) :
    V.Wp (Post V s st r n (.coinOpeners o)) (step (.asked V.F V.C st.secrets n) st r (.coinOpeners o)) s := by
  have b := h.run
  rw [e] at b
  obtain ⟨shown, rfl, below⟩ := b
  simp only [step, e]
  refine .ite (fun _ => h.stop (.refl _)) fun _ => (soft_toss _ _ _ _).then fun c s₁ u₁ hc => ?_
  rcases c with _ | coin
  · exact h.stop u₁
  refine (Soft.each (Q := fun b x _ => x.1 = V.g (.label (.blockId coin (b.castLE t.extra.2))) ∧ x.2 = V.g (.label (.streams x.1)))
    fun b => (Soft.oracle _).bind fun _ => (Soft.oracle _).map fun _ _ u v => ⟨v, u⟩).then fun α s₂ u₂ hα => ?_
  have hα := hα _ (.refl _)
  generalize hb : (List.ofFn fun b => (α b, E.eval st.secrets.id st.secrets.table.toTable (α b).2)) = blocks
  refine (Soft.hash _).then fun sid s₃ u₃ hsid => (Soft.mapM (fun _ => Soft.hash _) _).then fun hs s₄ u₄ hhs =>
    (Soft.hash _).then fun rid s₅ u₅ hrid => ?_
  have u := u₁.trans (u₂.trans (u₃.trans (u₄.trans u₅)))
  refine .ite (fun c => ?_) fun _ => h.stop u
  have fresh := h.batch rid
  rw [c.2] at fresh
  let place (a : Attempt) (b : (Seed × Streams) × E.Block) : Place E := ⟨t.signers, string, (rid, a), b.1.1, b.1.2, b.2⟩
  refine (Wp.forEach (j := st.secrets.id) (n := some n) (rid := rid)
    (fun s => s.lot n = .shown st.secrets.id t L ∨ s.lot n = .bound st.secrets.id t L rid)
    (fun a b x y => x.1 = place a b ∧ y = .fixed (place a b)) (fun a b s₆ v u₆ lot w => ?_) (.inl (u.lot ▸ shown))).bind
    fun y s₆ v => ?_
  · refine Wp.map (Wp.map (Wp.op (P := fun c s₇ => s₇ = s₆.note V.g V.table (.fix n st.secrets.id t L (place a b)) c) ?_
      fun _ _ => rfl) (P' := fun _ s₇ => s₇ = s₆.note V.g V.table (.fix n st.secrets.id t L (place a b)) 0) fun _ _ e => e) ?_
    · obtain ⟨lt, v'⟩ := List.getElem?_eq_some_iff.1 v
      have mem : b ∈ blocks := v' ▸ List.getElem_mem _
      subst hb
      rw [List.length_ofFn] at lt
      rw [List.getElem_ofFn] at v'
      obtain ⟨y, passed, toss⟩ := hc _ (u₂.1.trans (u₃.1.trans (u₄.1.trans (u₅.1.trans u₆.1)))) _ rfl
      refine ⟨lot, rfl, by simp only [Task.Has, place]; omega, w.trans (u.phase ▸ fresh a), ?_, v' ▸ (hα _).2,
        v' ▸ h.table ▸ rfl, c.1 b mem, y, sid, hs, passed, ?_, toss ▸ hsid _ (u₄.1.trans (u₅.1.trans u₆.1)), hrid _ u₆.1, ?_⟩
      · refine le_trans (card_le_card (t := s.named ∪ univ.image (rid, ·)) fun τ w => ?_) ?_
        · rcases mem_insert.1 w with rfl | w
          · exact mem_union_right _ (mem_image_of_mem _ (mem_univ a))
          · exact mem_union.2 ((u₆.named τ w).elim (fun w => .inl (u.named ▸ w)) fun w =>
              .inr (mem_image.2 ⟨τ.2, mem_univ _, w.2.1 ▸ rfl⟩))
        · exact (card_union_le ..).trans ((Nat.add_le_add_left (card_image_le.trans (by simp)) _).trans (h.room o rfl))
      · subst v'
        refine (hα _).1.trans (toss ▸ congrArg (fun b => V.g (.label (.blockId coin b))) (Fin.ext ?_))
        have := t.extra.2
        simp [place]; omega
      · have all := hhs _ (u₅.1.trans u₆.1)
        have lt' : a.val / 7 < hs.length := by rw [← all.length_eq, List.length_ofFn]; exact lt
        have := all.get (i := a.val / 7) (by rwa [List.length_ofFn]) lt'
        refine ⟨hs[a.val / 7], List.getElem?_eq_getElem lt', ?_⟩
        rw [List.get_eq_getElem, List.getElem_ofFn, v'] at this
        exact this
    · rintro c _ rfl
      exact ⟨⟨⟨List.Subset.refl _, List.Subset.refl _⟩, rfl, fun _ ne => update_of_ne (fun e => ne (congrArg some e.symm)) ..,
        fun _ _ h => put_other _ h, fun τ w => (mem_insert.1 w).symm.imp_right fun e => ⟨rfl, e⟩⟩,
        .inr (update_self ..), rfl, put_self ..⟩
  · refine h.store (u.shift.trans v.1) (fun _ v => ⟨(Option.some.inj v).symm, e ▸ trivial⟩) (fun _ τ w => ⟨fun a => (y a).map (·.2.2), w.1 ▸ rfl, ?_⟩)
      (fun τ w => ⟨w.1, .inr ?_⟩) (by simp [e]) False.elim (fun _ => False.elim) trivial fun a x w => ?_
    · rw [Option.isSome_map, v.2.1]; exact w.2
    · obtain ⟨_, a⟩ := τ; obtain ⟨rfl, -⟩ := w
      rw [fresh a]; trivial
    · obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 w
      obtain ⟨b, -, e₁, e₂⟩ := v.2.2 a z hz
      exact ⟨e₁ ▸ rfl, e₁ ▸ e₂⟩
end Graupel.Flat.Order

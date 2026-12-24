import Model.AR.FnC
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
variable {K : Kem1} {c : Cx} {s : RWorld K} {x y : SB K} {σ : Sh K} {z v : RW K} {Q Q' : RProc K} {rid : Y}

theorem fn_zip {α β γ : Type} {f : α → β} {l : List α} {r : List γ} {e : β × γ} : e ∈ (l.map f).zip r ↔ ∃ u ∈ l.zip r, e = (f u.1, u.2) := by
  rw [List.zip_map_left, List.mem_map]
  exact ⟨fun ⟨u, a, b⟩ => ⟨u, a, b.symm⟩, fun ⟨u, a, b⟩ => ⟨u, a, b.symm⟩⟩
theorem fn_one (I : Inv0 c none s x σ z) (E : Ends c s σ Q rid) {ids l} (h : .vk rid Q.i true ids l ∈ x.1.names) :
    ∃ k, SealedAt x Q rid true (others c.U Q) k ∧ x.1.name k = .vk rid Q.i true ids l := by
  obtain ⟨Q', k, t, ei, _, sl, nm, _⟩ := (I.fvk _ _ _ _ h).resolve_left fun ⟨_, _, _, _, a, b⟩ => by rw [fn_hon I E.two a] at b; cases b
  obtain ⟨kn, eh, _⟩ := fn_kin I E.two t ei.symm E.batch
  have o : others c.U Q' = others c.U Q := by unfold others; rw [eh, ei]
  rw [o] at sl
  obtain ⟨r, r1, r2, r3⟩ := sl.name
  exact ⟨k, ⟨sl.lt, ⟨r, r1, fun e he => by rw [kn.pk _ (List.of_mem_zip he).1, ← ei]; exact r2 e he, ei ▸ r3⟩,
    fun j hj => by rw [kn.pk j hj, ← ei]; exact sl.sent j hj⟩, nm⟩
theorem fn_vkey (I : Inv c none s x σ z) (E : Ends c s σ Q rid) (wm : WarmAt x rid true)
    (sent : ∀ j ∈ others c.U Q, (valAt x.1 (x.1.name (Q.pk j)) (.vtag Q.i j rid true)).isSome) :
    Tri c No (getH (.vkey rid Q.i true ((others c.U Q).map fun j => (j, Q.pk j))))
      (loc c.cd c.nk c.cm σ (getH (.vkey rid Q.i true ((others c.U Q).map fun j => (j, Q.pk j))))) x z fun k y k' v => k' = k ∧
        Inv0 c none s y { σ with frecs := (y.1.name k, rid, Q.hd) :: σ.frecs } v ∧
        Mono s x σ z s y { σ with frecs := (y.1.name k, rid, Q.hd) :: σ.frecs } v ∧ SealedAt y Q rid true (others c.U Q) k ∧ Taken' y σ ∧
        ∀ r i ids l, (look y.1.opened (.vk r i true ids l)).isSome → .vk r i true ids l = y.1.name k ∨ r ∈ σ.burnt ∨ Gone y (.vk r i true ids l) := by
  refine (Tri.vkey I.same I.sound _ _ _ _ (fun ids u h _ => ?_) (fun e he => ?_) wm).mono (fun k y k' v ⟨e, st, o⟩ => ?_) fun _ _ d => d
  · obtain ⟨k, sl, nm⟩ := fn_one I.toInv0 E h
    obtain ⟨r, r1, r2, r3⟩ := sl.name
    have := r3.symm.trans nm
    injection this with _ _ _ a b
    refine ⟨r, by simpa using r1, fun e he => ?_, a.symm, b.symm⟩
    rw [List.map_map] at he
    obtain ⟨u, hu, rfl⟩ := fn_zip.1 he
    exact r2 u hu
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 he
    exact em_shape (fn_key I.toInv0 E.two hj)
  have B := I.toInv0.ground
  have M := fn_mono (s := s) (σ := σ) st ((y.1.name k, rid, Q.hd) :: σ.frecs)
  obtain ⟨r, r1, r2, r3⟩ := o.name
  have sl : SealedAt y Q rid true (others c.U Q) k := by
    refine ⟨by rw [o.names, o.idx]; simp, ⟨r, by simpa using r1, fun e he => ?_, r3⟩, fun j hj => ?_⟩
    · rw [M.pkTwo B E.two.1 (List.of_mem_zip he).1]
      exact r2 ((e.1, x.1.name (Q.pk e.1)), e.2) (by rw [List.map_map]; exact fn_zip.2 ⟨e, he, rfl⟩)
    · rw [M.pkTwo B E.two.1 hj]; exact twSome (fun _ => st.grow.val) (sent j hj)
  have nw : ∀ {n}, n ∈ y.1.names → n ∈ x.1.names ∨ n = y.1.name k := fun h => by
    rw [o.names] at h; exact (List.mem_append.1 h).imp_right List.mem_singleton.1
  have op : ∀ {n}, (look y.1.opened n).isSome → n.opens ≠ some .tag → (look x.1.opened n).isSome ∨ n = y.1.name k := fun {n} h nt => by
    rcases o.opened n with q | ⟨_, q | q⟩
    · exact .inl (q ▸ h)
    · exact absurd q nt
    · exact .inr q.1
  refine ⟨e, fn_left I.toInv0 st _ (fun _ _ _ _ _ ne h => (nw h).resolve_right fun q => by rw [r3] at q; cases q; exact ne rfl)
    ⟨o.pend.1 ▸ I.pend.1, fun e he => .inl (o.pend.1 ▸ he)⟩ (fun a u h => (o.priv a u h).imp_right fun q => .inl q.1)
    (fun r' i ids l h => ?_) (fun e he => .inl (o.link ▸ he))
    (fun n h q _ => .inl ((op h fun g => by rw [g] at q; rcases q with q | q <;> cases q).resolve_right fun g => by
      rw [g, r3] at q; rcases q with q | q <;> cases q)) (I.src.grow st.grow o.link),
    M, sl, fun th i ids l => (I.msgs th i ids l).trans ⟨twSome (st.grow.opened _), fun h => (op h nofun).resolve_right fun q => by
      rw [r3] at q; cases q⟩, fun r' i ids l h => (op h nofun).elim (fun q => .inr ((I.burns _ _ _ _ q).imp_right (·.grow st.grow))) .inl⟩
  by_cases q : KN.vk r' i true ids l = y.1.name k
  · have q' := q; rw [r3] at q'; injection q' with a b
    subst a b
    exact .inr ⟨Q, k, E.two, rfl, E.batch, sl, q.symm, by rw [em_look_cons, if_pos q.symm], E.log⟩
  · exact (fvk_keep I.toInv0 (fn_mono st σ.frecs) rfl r' i ids l ((nw h).resolve_right q)).imp_right
      fun ⟨Q', k', a1, a2, a3, a4, a5, a6, a7⟩ => ⟨Q', k', a1, a2, a3, a4, a5, by rw [em_look_cons, if_neg (Ne.symm q)]; exact a6, a7⟩
theorem fn_oldest {b : ISt K} {n : KN K} {o : Pend K} (h : b.oldest n = some o) : o ∈ b.pend ∧ o.sk = n := by
  have := List.mem_filter.1 (List.mem_of_getLast? h); exact ⟨this.1, by simpa using this.2⟩
theorem fn_seal (I : Inv c none s x σ z) (E : Ends c s σ Q rid) {k : Nat} (sl : SealedAt x Q rid true (others c.U Q) k) :
    Tri c No (getBytes (.seal k rid Q.i true ({}, []) (Q.seeds ++ Q.rk.map (·.2))))
      (loc c.cd c.nk c.cm σ (getBytes (.seal k rid Q.i true ({}, []) (Q.seeds ++ Q.rk.map (·.2))))) x z fun a y a' v =>
        a' = a ∧ Inv c none s y σ v ∧ Mono s x σ z s y σ v := by
  have I0 := I.toInv0
  obtain ⟨ids, l, nm, mem⟩ := SealedAt.isVk sl
  have ng := fn_warm I0 E.two sl
  have es : (Q.seeds ++ Q.rk.map (·.2)).map x.1.name = secretsOf x.1 Q := rfl
  have pe : ∀ d ∈ x.1.pend, isFail d.sk = true → (Gone x d.sk ∧ ∀ a ∈ d.hs, Hot x a) ∨
      d.m = ({}, []) ∧ ∃ Q' r a b, Two σ Q' r ∧ d.sk = .vk r Q'.i true a b ∧ d.hs = secretsOf x.1 Q' :=
    fun d hd f => by
      have := I.pend.2 d hd (by revert f; rcases d.sk with _ | _ | _ | _ | _ | ⟨_, _, _ | _, _, _⟩ <;> simp [isFail, isPh])
      rwa [if_pos f] at this
  have at' : ∀ d ∈ x.1.pend, d.sk = x.1.name k → d.m = ({}, []) ∧ ∃ Q', Two σ Q' rid ∧ Q.i = Q'.i ∧ d.hs = secretsOf x.1 Q' := fun d hd e => by
    obtain ⟨a, Q', r, _, _, t, e1, e2⟩ := (pe d hd (by rw [e, nm]; rfl)).resolve_left fun q => ng (e ▸ q.1)
    rw [e, nm] at e1; injection e1 with e1 e3
    exact ⟨a, Q', e1 ▸ t, e3, e2⟩
  refine (Tri.sealF I.same I.sound _ _ _ _ _ ⟨ids, l, nm⟩ (fun a ha => ?_) (fun d hd e => ?_) fun e he => ?_).mono
    (fun a y a' v ⟨e, st, o⟩ => ?_) fun _ _ d => d
  · obtain ⟨p, hp⟩ := List.mem_iff_getElem?.1 (show x.1.name a ∈ secretsOf x.1 Q from List.mem_map_of_mem ha)
    rcases fn_secret I0 E.two hp with ⟨_, g⟩ | ⟨_, g | ⟨_, _, _, g⟩, _⟩
    · exact .inr (.inl (g.opens I0))
    · exact .inl g
    · exact .inr (.inr (by rw [g]; rfl))
  · obtain ⟨a, Q', t, ei, eh⟩ := at' d hd e
    obtain ⟨ln, ps⟩ := fn_pos I0 E.two t ei E.batch
    refine ⟨a, by rw [eh, ln, ← es, List.length_map], fun p a b ha hb => (ps p a b (eh ▸ ha) hb).imp_right fun q => ⟨q.1.pos I0, q.2.pos I0⟩⟩
  · rcases seed_mem I0 he with ⟨_, _, _, _, _, _, _, _, _, a, b⟩ | ⟨_, _, _, a, b⟩
    · rw [a, b]; rfl
    · rw [a.pos I0, b.pos I0]
  rw [es] at o
  have M : Mono s x σ z s y σ v := fn_mono st σ.frecs
  have two : ∀ {d : Pend K} {p a b}, x.1.oldest (x.1.name k) = some d → d.hs[p]? = some a → (secretsOf x.1 Q)[p]? = some b → a ≠ b →
      SeedOf x σ a rid Q.i p ∧ SeedOf x σ b rid Q.i p := fun h ha hb ne => by
    obtain ⟨_, Q', t, ei, eh⟩ := at' _ (fn_oldest h).1 (fn_oldest h).2
    exact ((fn_pos I0 E.two t ei E.batch).2 _ _ _ (eh ▸ ha) hb).resolve_left ne
  have new : y.1.pend ≠ x.1.pend → (∀ d ∈ x.1.pend, d.sk = x.1.name k → d.m = ({}, []) → d.hs ≠ secretsOf x.1 Q) ∧
      ∃ a b, y.1.pend = ⟨x.1.name k, ({}, []), secretsOf x.1 Q, a, b⟩ :: x.1.pend := fun ne => (o.pend.resolve_left fun q => ne q.1).2
  have sub : ∀ d ∈ x.1.pend, d ∈ y.1.pend := st.grow.pend
  have fl : isFail (x.1.name k) = true := by rw [nm]; rfl
  refine ⟨e, ⟨fn_left I0 st σ.frecs (fun _ _ _ _ _ _ h => o.names ▸ h) ?_ (.of_eq o.priv _)
    (fun r i ids l h => fvk_keep I0 M rfl r i ids l (o.names ▸ h)) (fun e he => ?_) (fun n h q _ => ?_) fun e he a ha => ?_,
    fun th i ids l => by rw [o.vk]; exact I.msgs th i ids l, 
    fun r i ids l => by rw [o.vk]; exact fun h => (I.burns r i ids l h).imp_right (·.grow st.grow), I.warm.grow I.sound st.grow⟩, M⟩
  · rcases o.pend with ⟨q, _⟩ | ⟨_, _, a, b, q⟩ <;> rw [q]
    · exact ⟨I.pend.1, fun e he => .inl he⟩
    · refine ⟨by rw [List.filter_cons_of_neg (by simp [fl])]; exact I.pend.1, fun e he => (List.mem_cons.1 he).elim (fun g => .inr ?_) .inl⟩
      rw [g]; exact ⟨fl, rfl, Q, rid, ids, l, E.two, nm, (secrets_grow I0.ground st.grow E.two.1).symm⟩
  · refine (o.link e he).imp_right fun ⟨d, p, a, h1, h2, h3, ne, h4, _⟩ => ?_
    obtain ⟨g, g'⟩ := two h1 h2 h3 ne
    exact ⟨rid, Q.i, p, g', h4 ▸ g.root I0⟩
  · rcases o.opened n h with g | ⟨g, a, ha, cl⟩ | ⟨d, p, a, b, h1, h2, h3, ne, np, cl, why⟩
    · exact .inl g
    · exact .inr (fn_expo I0 E.two ((I.burns _ _ _ _ (nm ▸ g)).resolve_right (nm ▸ ng)) ha cl q)
    · obtain ⟨ga, gb⟩ := two h1 h2 h3 ne
      have old : ∀ {u}, SeedOf x σ u rid Q.i p → (look x.1.opened u).isSome → rid ∈ σ.burnt ∨ Aud c s x σ rid Q.i p := fun g op => by
        obtain ⟨Q', r, a', d', t, e1, e2, e3⟩ := ((I.expo _ op).resolve_left (g.not_hot I0)).2 (g.opens I0)
        obtain ⟨rfl, ei, rfl⟩ := SeedOf.fn I0 (⟨Q', d', t, rfl, e1, e2⟩ : SeedOf x σ _ r Q'.i a') g
        exact ei ▸ e3
      have no : ∀ e ∈ x.1.link, b = e.1 ∨ b = e.2.1 → False := fun e he hb => by
        obtain ⟨d', d1, d2, d3, d4⟩ := I.src e he b hb
        obtain ⟨dm, Q', r, u, w, t, e1, e2⟩ := (pe d' d1 d2).resolve_left fun q => gb.not_hot I0 (q.2 b d4)
        obtain ⟨rfl, ei, eq⟩ := fn_same I0 E.two t E.batch h3 gb (e2 ▸ d4)
        obtain ⟨k', sl', nm'⟩ := fn_one I0 E (ei ▸ e1 ▸ d3)
        exact (new np).1 d' d1 (by rw [e1, ei, ← nm']; exact SealedAt.same sl' sl rfl fun _ _ => rfl) dm (e2.trans eq)
      refine .inr (.inr ⟨rid, Q.i, p, cl.elim (ga.cls I0) (gb.cls I0), ?_⟩)
      rcases why with g | g | g | ⟨e, he, g⟩
      · exact old ga g
      · exact old gb g
      · obtain ⟨r, g⟩ := Option.isSome_iff_exists.1 g; exact (no _ (bx_mem g) (.inl rfl)).elim
      · exact (no e he (.inr g.symm)).elim
  · have kp : ∀ e ∈ x.1.link, ∀ a, a = e.1 ∨ a = e.2.1 → ∃ d ∈ y.1.pend, isFail d.sk = true ∧ d.sk ∈ y.1.names ∧ a ∈ d.hs :=
      fun e he a ha => let ⟨d, d1, d2, d3, d4⟩ := I.src e he a ha; ⟨d, sub d d1, d2, o.names ▸ d3, d4⟩
    rcases o.link e he with g | ⟨d, p, b, h1, h2, h3, _, h4, np⟩
    · exact kp e g a ha
    · rcases ha with rfl | rfl
      · obtain ⟨u, w, q⟩ := (new np).2
        exact ⟨_, q ▸ List.mem_cons_self, fl, o.names ▸ mem, List.mem_of_getElem? h3⟩
      · rw [h4]; unfold ISt.root
        cases g : look x.1.link b with
        | none => exact ⟨d, sub d (fn_oldest h1).1, (fn_oldest h1).2 ▸ fl, by rw [(fn_oldest h1).2, o.names]; exact mem, List.mem_of_getElem? h2⟩
        | some r => exact kp _ (bx_mem g) _ (.inr rfl)

end E2E.AR

import Model.TR.PsA
import Model.TR.PhP
namespace E2E.TR
set_option linter.unusedSectionVars false
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
variable {K : Kem1} [Tb K] {c : Cx} {s : RWorld K} {x y : SB K} {σ : Sh K} {z v : RW K} {P Pe Q : RProc K} {κ : Kap} {k : Key}
  {nm th th' : Y} {m : Inner} {γ δ : Type} {F : γ → SB K → Prop} {S : γ → SB K → δ → RW K → Prop}

theorem padv_tri {T : BP K γ} {k' : Inner × Sh K → M K δ} (H : RInv c s x σ z) {ρ : PRec K} (h : PSent c s x σ P ρ.κ ρ.k ρ.nm th ρ.th m)
    (e : ρ.P.pk = P.pk ∧ ρ.P.i = P.i ∧ ρ.P.hd = P.hd) {ids l} (a : AllBegun c s x σ P.hd ρ.κ ρ.k ρ.nm th ρ.th) (hD : Doom c.U s → Post c T x F)
    (hk : ∀ σ' v, RInv c s x σ' v → σ' = { σ with lau := σ'.lau, pm := σ'.pm, precs := σ'.precs } →
      x.1.pend.filter (·.sk = .vk th P.i none ids l) = v.x.1.pend.filter (·.sk = .vk th P.i none ids l) → Tri c F T (k' (m, σ')) x v S) :
    Tri c F T ((padvance c.U c.cap σ (.vk th P.i none ids l) ρ).bind k') x z S := by
  obtain ⟨Q, _, _, _, _, St, er, tw⟩ := ps_partySlot H.inv h
  obtain ⟨μ, mu⟩ := h.mu
  unfold padvance
  rw [Ph.bind_assoc, e.2.2, ← tw.eqs.1]
  refine launch_tri H St (tw.more.2.2.2.1.trans h.key.2) er.symm (fun j hj => (a j (tw.eqs.1 ▸ hj)).1) mu hD fun σ₁ W H₁ l₁ e₁ _ => ?_
  have h₁ : PSent c s x σ₁ P ρ.κ ρ.k ρ.nm th ρ.th m := h.sh (by rw [e₁])
  obtain ⟨Q₁, _, _, _, _, S₁, er₁, tw₁⟩ := ps_partySlot H₁.inv h₁
  rw [Ph.bind_assoc, e.2.1, ← tw₁.eqs.2.1]
  refine seed_tri H₁ S₁ er₁.symm l₁ (tw₁.eqs.2.1 ▸ h₁.beg) fun u pl W₂ H₂ _ _ eu _ => ?_
  have q := tw₁.rest
  have eo : Q₁.out = P.out ∧ Q₁.share = P.share := by rw [q]; exact ⟨rfl, rfl⟩
  have em : u.ent = m.1.ent := by rw [eu, h.ent, eo.1, eo.2]
  have e2 : (({ ent := m.1.ent }, m.2) : Inner) = m := by rw [h.ent]; exact Prod.ext h.ent.symm rfl
  dsimp only
  rw [Ph.bind_assoc, em, toG_eq e.2.2 e.2.1]
  refine Tri.bindR (R := fun u z'' => z'' = (z.pw W).pw W₂ ∧ u.1 = m.2) ((Tri.sTagsR (P := P) H₂.inv.same e h.tags).mono
    (fun _ _ _ _ q => ⟨q.1, q.2.1, by rw [q.2.2]⟩) fun _ _ d => d) fun tg z'' ⟨g1, g2⟩ => ?_
  subst g1
  rw [g2, e2, tw₁.eqs.2.1]
  have h₂ : PSent c s x { σ₁ with pm := pl } P ρ.κ ρ.k ρ.nm th ρ.th m := h₁.sh rfl
  have pd := fun d hd q => (ps_pend (ids := ids) (l := l) H₂.inv h₂ d hd q).1
  exact hk _ (advZ _ _ m) (ps_patch H₂ rfl pd).1 (by rw [e₁]) (patch_filter _ _ H₂.inv.same.pend pd)

theorem ps_due (I : Inv c none s x σ z) (h : PSent c s x σ P κ k nm th th' m) {j : Id} :
    dueAt x.1 (x.1.name (P.pk j), .vtag P.i j th none) = [] ∨ ∃ ρ Q m' ids l,
      dueAt x.1 (x.1.name (P.pk j), .vtag P.i j th none) = [.vk th Q.i none ids l] ∧ look σ.precs (.vk th Q.i none ids l) = some ρ ∧
      PSent c s x σ Q ρ.κ ρ.k ρ.nm th ρ.th m' ∧ (ρ.P.pk = Q.pk ∧ ρ.P.i = Q.i ∧ ρ.P.hd = Q.hd) ∧
      AllBegun c s x σ Q.hd ρ.κ ρ.k ρ.nm th ρ.th := by
  have key : ∀ n ∈ dueAt x.1 (x.1.name (P.pk j), .vtag P.i j th none), ∃ ρ Q m' ids l sk, n = .vk th Q.i none ids l ∧ Q.i = j ∧
      SealedAt x Q th none (pG c.U Q) sk ∧ x.1.name sk = n ∧ look σ.precs n = some ρ ∧
      PSent c s x σ Q ρ.κ ρ.k ρ.nm th ρ.th m' ∧ (ρ.P.pk = Q.pk ∧ ρ.P.i = Q.i ∧ ρ.P.hd = Q.hd) ∧
      AllBegun c s x σ Q.hd ρ.κ ρ.k ρ.nm th ρ.th := fun n hn => by
    obtain ⟨_, _, d1, t, i, w', ids, l, e, d2, kn⟩ := mem_dueAt.1 hn
    have ex : i = j ∧ t = th ∧ w' = none := byContradiction fun ne => due_nil.1 I.sound.due n ⟨d1, t, i, w', ids, l, e, d2,
      fun u hu => (kn u hu).resolve_right fun q => by injection q with _ q; injection q with _ a b d; exact ne ⟨a, b, d⟩⟩
    obtain ⟨rfl, rfl, rfl⟩ := ex
    obtain ⟨ρ, m', Q, sk, fr, a, b, sl, nn, ei⟩ := ps_named I (e ▸ d1)
    refine ⟨ρ, Q, m', ids, l, sk, by rw [e, ei], ei, sl, nn.trans e.symm, e ▸ fr, a, b, a.begun I fun j' hj' => ?_⟩
    obtain ⟨r, r1, r2, r3⟩ := sl.name
    have nn := r3.symm.trans nn
    injection nn with _ _ _ n4 n5
    obtain ⟨u, hu⟩ := em_zip_left r1 j' hj'
    rcases em_comp (r2 _ hu) with ⟨q, _⟩ | ⟨q, eu⟩
    · exact .inl q
    · have := kn u (by rw [← n4, ← n5, em_zip_self]; exact (List.of_mem_zip hu).2)
      dsimp only at eu; rw [eu] at this
      rcases this with (⟨w, g⟩ | g) | g
      · dsimp only at g; rw [g] at q; cases q
      · exact .inr (.inl (ei ▸ g))
      · injection g with _ g2; injection g2 with g2
        exact .inr (.inr ⟨P, _, _, _, _, _, h, g2.symm⟩)
  have nd := nodup_dueAt x.1 (x.1.name (P.pk j), .vtag P.i j th none)
  match e : dueAt x.1 (x.1.name (P.pk j), .vtag P.i j th none) with
  | [] => exact .inl rfl
  | [n] =>
    obtain ⟨ρ, Q, m', ids, l, _, a, _, _, _, b, d⟩ := key n (e ▸ List.mem_cons_self)
    exact .inr ⟨ρ, Q, m', ids, l, by rw [a], a ▸ b, d⟩
  | a :: b :: l =>
    rw [e] at key nd
    obtain ⟨_, P₁, _, _, _, _, _, i₁, s₁, n₁, _, p₁, _⟩ := key a List.mem_cons_self
    obtain ⟨_, P₂, _, _, _, _, _, i₂, s₂, n₂, _, p₂, _⟩ := key b (List.mem_cons_of_mem _ List.mem_cons_self)
    have tw := ((p₁.same I p₂).2.2.2.2.2 (i₁.trans i₂.symm)).1
    exact absurd (n₁.symm.trans ((SealedAt.same s₁ (pG_eq tw.eqs.1 tw.eqs.2.1 ▸ s₂) tw.eqs.2.1 fun j hj => tw.pk j (pG_others hj)).trans n₂))
      fun q => (List.nodup_cons.1 nd).1 (q ▸ List.mem_cons_self)

theorem ps_grow (H : RInv c s x σ z) (h : PSent c s x σ P κ k nm th th' m) (st : SealStep x z y v) : PSent c s y σ P κ k nm th th' m :=
  (ps_mono (pr := σ.precs) st fun _ _ h => h).psent H.inv.toInv0.ground h
theorem ps_vtag (H : RInv c s x σ z) (h : PSent c s x σ P κ k nm th th' m) {j : Id} (hj : j ∈ pG c.U P)
    (hd : ∀ n ∈ dueAt x.1 (x.1.name (P.pk j), .vtag P.i j th none), isPh n = true ∧ x.1.pend.filter (·.sk = n) = z.x.1.pend.filter (·.sk = n)) :
    Tri c No (getBig (.eval (P.pk j) (.vtag P.i j th none))) (loc c.cd c.nk c.cm σ (getBig (.eval (P.pk j) (.vtag P.i j th none)))) x z
      fun a y b v => b = a ∧ RInv c s y σ v ∧ PSent c s y σ P κ k nm th th' m ∧ Grow x y ∧
        (valAt y.1 (y.1.name (P.pk j)) (.vtag P.i j th none)).isSome := by
  refine (Tri.vtag H.inv.same H.inv.sound _ _ _ _ _ fun n hn => (hd n hn).2).mono (fun a y b v ⟨e, st, o⟩ => ?_) fun _ _ d => d
  have nn : y.1.name (P.pk j) = x.1.name (P.pk j) := st.grow.name (h.lt j hj)
  have h' := ps_grow H h st
  refine ⟨e, ps_left (pr := σ.precs) H st (fun _ _ h => h) (fun _ _ _ _ _ h => o.names ▸ h) (fun n f op q => ?_) (o.pend.1 ▸ H.inv.pend.1) o.link
    (fun e he => .inl (o.pend.1 ▸ he)) (fun _ _ h => .inl h) (fun _ _ _ _ h => .inl (o.names ▸ h))
    (fun g u q => (o.priv g u q).imp_right fun q => ?_), h', st.grow, nn ▸ o.sent⟩
  · have sec : n.opens = some .seed ∨ n.opens = some .run → (look x.1.opened n).isSome := fun q =>
      (o.opened n op q).resolve_right fun ⟨d, d1, d2, a, ha, _⟩ => by
        rw [(H.inv.ps.pend d d1 (hd _ d2).1).1] at ha; cases ha
    rcases q with q | q | ⟨_, _, _, _, _, rfl⟩
    · exact sec (.inl q)
    · exact sec (.inr q)
    · exact ((o.vk ..).1 op).resolve_right fun g => by rw [(hd _ g).1] at f; cases f
  · subst q
    exact ⟨fun _ _ _ e => (by cases e), fun _ _ _ e => (by cases e), nofun, nofun, fun _ _ _ e => by cases e; exact ⟨P, _, _, _, _, _, h', rfl, hj, nn⟩⟩
theorem ps_mapL {α β γ : Type} {D : γ → SB K → Prop} {T : BP K α} {T' : M K β} {R : α → SB K → β → RW K → Prop} (g : α → γ)
    (h : Tri c No T T' x z R) : Tri c D (T.map g) T' x z fun a y b v => ∃ a₀, a = g a₀ ∧ R a₀ y b v := fun f g' H1 _ H3 H4 => by
  rw [Prog.E_run_map]
  exact h _ g' (fun r r' q => H1 (g r.1, r.2) r' ⟨r.1, rfl, q⟩) (fun _ d => d.elim) H3 H4
theorem ps_loop (e1 : Pe.pk = P.pk) (e2 : Pe.i = P.i) : ∀ (l : List Id) (x : SB K) (σ : Sh K) (z : RW K), (∀ j ∈ l, j ∈ pG c.U P) →
    RInv c s x σ z → PSent c s x σ P κ k nm th th' m →
    Tri c (fun _ _ => Doom c.U s) (each (fun j => (getBig (.eval (P.pk j) (.vtag P.i j th none))).map fun b : Big => (j, b.take 48)) l)
      (sVtags c.cd c.U c.cap c.nk c.cm Pe th none l σ) x z fun vt y r v => r.1 = vt ∧ RInv c s y r.2 v ∧ PSent c s y r.2 P κ k nm th th' m ∧
        Grow x y ∧ ∀ j ∈ l, (valAt y.1 (y.1.name (P.pk j)) (.vtag P.i j th none)).isSome
  | [], x, σ, z, _, H, h => Tri.ret ⟨rfl, H, h, .refl x, fun _ h => by cases h⟩
  | j :: l, x, σ, z, hl, H, h => by
    have hj := hl j List.mem_cons_self
    have fin : ∀ σ₁ z₁, RInv c s x σ₁ z₁ → PSent c s x σ₁ P κ k nm th th' m →
        (∀ n ∈ dueAt x.1 (x.1.name (P.pk j), .vtag P.i j th none), isPh n = true ∧ x.1.pend.filter (·.sk = n) = z₁.x.1.pend.filter (·.sk = n)) →
        Tri c (fun _ _ => Doom c.U s)
          (each (fun j => (getBig (.eval (P.pk j) (.vtag P.i j th none))).map fun b : Big => (j, b.take 48)) (j :: l))
          ((loc c.cd c.nk c.cm σ₁ (getBig (.eval (P.pk j) (.vtag P.i j th none)))).bind fun u =>
            (sVtags c.cd c.U c.cap c.nk c.cm Pe th none l σ₁).bind fun r => .ret ((j, u.take 48) :: r.1, r.2)) x z₁
          fun vt y r v => r.1 = vt ∧ RInv c s y r.2 v ∧ PSent c s y r.2 P κ k nm th th' m ∧
            Grow x y ∧ ∀ j' ∈ j :: l, (valAt y.1 (y.1.name (P.pk j')) (.vtag P.i j' th none)).isSome := fun σ₁ z₁ H₁ h₁ hd => by
      refine Tri.bind (ps_mapL _ (ps_vtag H₁ h₁ hj hd)) fun a y b v ⟨a₀, q1, q2, H₂, h₂, g₂, q3⟩ => ?_
      subst q1 q2
      refine Tri.bind ((ps_loop e1 e2 l y σ₁ v (fun j h => hl j (List.mem_cons_of_mem _ h)) H₂ h₂).mono (fun _ _ _ _ h => h)
        fun _ _ d => Post.ret d) fun vt y' r v' ⟨g1, H₃, h₃, g₃, g3⟩ => Tri.ret ⟨by rw [g1], H₃, h₃, g₂.trans g₃, fun j' q => ?_⟩
      rcases List.mem_cons.1 q with rfl | q
      · rw [g₃.name (h₂.lt _ hj)]; exact twSome (fun _ => g₃.val) q3
      · exact g3 j' q
    unfold sVtags
    refine Tri.get ?_
    rw [e1, e2, H.inv.same.name, H.inv.same.dueAt]
    rcases ps_due H.inv h (j := j) with e | ⟨ρ, Q, m', ids, u, e, fr, a, b, al⟩
    · rw [e]; exact fin σ z H h fun n q => by rw [e] at q; cases q
    · rw [e]; dsimp only [before]; rw [fr]; dsimp only
      rw [Ph.bind_assoc]
      refine padv_tri H a b al (fun d _ _ => d) fun σ₁ v H₁ e₁ pd => fin σ₁ v H₁ (h.sh e₁) fun n q => ?_
      rw [e, List.mem_singleton] at q; subst q
      exact ⟨rfl, pd⟩

end E2E.TR

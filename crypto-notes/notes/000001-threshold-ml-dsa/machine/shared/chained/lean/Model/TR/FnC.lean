import Model.TR.FnB
import Model.TR.EmU
import Model.TR.Box
namespace E2E.TR
set_option linter.unusedSectionVars false
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
variable {K : Kem1} [Tb K] {c : Cx} {s : RWorld K} {x y : SB K} {σ : Sh K} {z v : RW K} {Q Pe : RProc K} {rid : Y}

structure Ends (c : Cx) (s : RWorld K) (σ : Sh K) (Q : RProc K) (rid : Y) : Prop where
  two : Two σ Q rid
  batch : Q.hd.kind = .batch
  log : .failed Q.hd rid Q.i ∈ s.log
theorem Ends.mono {σ' z z'} (h : Ends c s σ Q rid) (M : Mono s x σ z s y σ' z') : Ends c s σ' Q rid := ⟨M.twoM h.two, h.batch, h.log⟩
theorem fn_due (I : Inv0 c none s x σ z) (E : Ends c s σ Q rid) {j : Id} :
    dueAt x.1 (x.1.name (Q.pk j), .vtag Q.i j rid true) = [] ∨ ∃ ids l,
      dueAt x.1 (x.1.name (Q.pk j), .vtag Q.i j rid true) = [.vk rid j true ids l] ∧
      look σ.frecs (.vk rid j true ids l) = some (rid, Q.hd) ∧ AllFailed c s σ Q.hd rid := by
  have key : ∀ n ∈ dueAt x.1 (x.1.name (Q.pk j), .vtag Q.i j rid true), ∃ ids l Q' sk, n = .vk rid j true ids l ∧ Two σ Q' rid ∧ Q'.i = j ∧
      SealedAt x Q' rid true (others c.U Q') sk ∧ x.1.name sk = n ∧ look σ.frecs n = some (rid, Q.hd) ∧ AllFailed c s σ Q.hd rid :=
    fun n hn => by
    obtain ⟨_, _, d1, th, i, w', ids, l, e, d2, kn⟩ := mem_dueAt.1 hn
    have ex : i = j ∧ th = rid ∧ w' = true := byContradiction fun ne => due_nil.1 I.sound.due n ⟨d1, th, i, w', ids, l, e, d2,
      fun u hu => (kn u hu).resolve_right fun q => by injection q with _ q; injection q with _ a b d; exact ne ⟨a, b, d⟩⟩
    obtain ⟨rfl, rfl, rfl⟩ := ex
    obtain ⟨Q', sk, t, ei, _, sl, nm, fr, lg⟩ := I.fvk _ _ _ _ (e ▸ d1)
    have eh := (I.ground.two_task t E.two).1
    refine ⟨ids, l, Q', sk, e, t, ei, sl, nm.trans e.symm, by rw [e, ← eh]; exact fr, eh ▸ fn_all I t (ei ▸ lg) fun j' hj' => ?_⟩
    obtain ⟨r, r1, r2, r3⟩ := sl.name
    have nn := r3.symm.trans nm
    injection nn with _ _ _ n4 n5
    obtain ⟨u, hu⟩ := em_zip_left r1 j' hj'
    rcases em_comp (r2 _ hu) with ⟨q, _⟩ | ⟨q, eu⟩
    · exact .inl (.inl q)
    · have := kn u (by rw [← n4, ← n5, em_zip_self]; exact (List.of_mem_zip hu).2)
      dsimp only at eu; rw [eu] at this
      rcases this with (⟨w, g⟩ | g) | g
      · dsimp only at g; rw [g] at q; cases q
      · exact .inl (.inr (ei ▸ g))
      · injection g with _ g2; injection g2 with g2
        have g3 : j' = Q.i := g2
        exact .inr ⟨by rw [g3, eh]; exact E.log, Q, E.two, g3.symm⟩
  have nd := nodup_dueAt x.1 (x.1.name (Q.pk j), .vtag Q.i j rid true)
  match e : dueAt x.1 (x.1.name (Q.pk j), .vtag Q.i j rid true) with
  | [] => exact .inl rfl
  | [n] =>
    obtain ⟨ids, l, _, _, a, _, _, _, _, b, d⟩ := key n (e ▸ List.mem_cons_self)
    exact .inr ⟨ids, l, by rw [a], a ▸ b, d⟩
  | a :: b :: l =>
    rw [e] at key nd
    obtain ⟨_, _, P₁, _, _, t₁, i₁, s₁, n₁, _⟩ := key a List.mem_cons_self
    obtain ⟨_, _, P₂, _, _, t₂, i₂, s₂, n₂, _⟩ := key b (List.mem_cons_of_mem _ List.mem_cons_self)
    obtain ⟨kn, eh, _⟩ := fn_kin I t₁ t₂ (i₁.trans i₂.symm) ((I.ground.two_task t₁ E.two).1 ▸ E.batch)
    have o : others c.U P₂ = others c.U P₁ := by unfold others; rw [eh, i₁, i₂]
    exact absurd (n₁.symm.trans ((SealedAt.same s₁ (o ▸ s₂) (i₂.trans i₁.symm) kn.pk).trans n₂))
      fun q => (List.nodup_cons.1 nd).1 (q ▸ List.mem_cons_self)
theorem fn_vtag (I : Inv c none s x σ z) (E : Ends c s σ Q rid) {j : Id} (hj : j ∈ others c.U Q)
    (hd : ∀ n ∈ dueAt x.1 (x.1.name (Q.pk j), .vtag Q.i j rid true), rid ∈ σ.burnt ∧ ∃ ids l, n = .vk rid j true ids l) :
    Tri c No (getBig (.eval (Q.pk j) (.vtag Q.i j rid true))) (loc c.cd c.nk c.cm σ (getBig (.eval (Q.pk j) (.vtag Q.i j rid true)))) x z
      fun a y b v => b = a ∧ Inv c none s y σ v ∧ Mono s x σ z s y σ v ∧
        (valAt y.1 (y.1.name (Q.pk j)) (.vtag Q.i j rid true)).isSome := by
  refine (Tri.vtag I.same I.sound _ _ _ _ _ fun n hn => I.same.fail_filter (by obtain ⟨_, _, _, e⟩ := hd n hn; rw [e]; rfl)).mono
    (fun a y b v ⟨e, st, o⟩ => ?_) fun _ _ d => d
  have M : Mono s x σ z s y σ v := fn_mono st σ.frecs
  have nm : y.1.name (Q.pk j) = x.1.name (Q.pk j) := M.pkTwo I.toInv0.ground E.two.1 hj
  refine ⟨e, ⟨fn_left I.toInv0 st σ.frecs (fun _ _ _ _ _ _ h => o.names ▸ h) ⟨o.pend.1 ▸ I.pend.1, fun e he => .inl (o.pend.1 ▸ he)⟩
    (fun k u h => (o.priv k u h).imp_right fun q => ⟨Q.i, j, rid, by rw [q], Q, E.two, rfl, E.batch, hj, by rw [q]; exact nm, E.log⟩)
    (fun r i ids l h => fvk_keep I.toInv0 M rfl r i ids l (o.names ▸ h)) (fun e he => .inl (o.link ▸ he)) (fun n op k => ?_)
    (I.src.grow st.grow o.link), fun th i ids l => (I.msgs th i ids l).trans ?_, fun r i ids l h => ?_⟩, M, nm ▸ o.sent⟩
  · rcases o.opened n op k with q | ⟨e, he, d, a, ha, cl⟩
    · exact .inl q
    · obtain ⟨b, ids, l, en⟩ := hd _ d
      have := I.pend.2 e he (by rw [en]; rfl)
      rw [if_pos (by rw [en]; rfl)] at this
      obtain ⟨_, Q', r, _, _, t, e1, e2⟩ := this
      rw [en] at e1; injection e1 with e1
      exact .inr (fn_expo I.toInv0 t (e1 ▸ b) (e2 ▸ ha) cl k)
  · rw [o.vk]; exact ⟨.inl, fun h => h.resolve_right fun q => by obtain ⟨_, _, _, e⟩ := hd _ q; cases e⟩
  · rcases (o.vk ..).1 h with q | q
    · exact I.burns _ _ _ _ q
    · obtain ⟨b, _, _, e⟩ := hd _ q; injection e with e; exact e ▸ b
theorem fn_mapL {α β γ : Type} {D : γ → SB K → Prop} {T : BP K α} {T' : M K β} {R : α → SB K → β → RW K → Prop} (g : α → γ)
    (h : Tri c No T T' x z R) : Tri c D (T.map g) T' x z fun a y b v => ∃ a₀, a = g a₀ ∧ R a₀ y b v := fun f g' H1 _ H3 H4 => by
  rw [Prog.E_run_map]
  exact h _ g' (fun r r' q => H1 (g r.1, r.2) r' ⟨r.1, rfl, q⟩) (fun _ d => d.elim) H3 H4
theorem Burnt.inv {σ' : Sh K} (b : Burnt c none s x σ z rid σ' v) (hm : Taken' x σ)
    (hb : ∀ y i ids l, (look x.1.opened (.vk y i true ids l)).isSome → y = rid ∨ y ∈ σ.burnt) : Inv c none s x σ' v :=
  ⟨b.1, by rw [b.2.2.2.1]; exact hm, fun y i ids l h => (b.2.2.2.2.2.2.1 y).2 (hb y i ids l h)⟩
theorem fn_loop (e1 : Pe.pk = Q.pk) (e2 : Pe.i = Q.i) : ∀ (l : List Id) (x : SB K) (σ : Sh K) (z : RW K), (∀ j ∈ l, j ∈ others c.U Q) →
    Inv c none s x σ z → Ends c s σ Q rid →
    Tri c (fun _ _ => Doom c.U s) (each (fun j => (getBig (.eval (Q.pk j) (.vtag Q.i j rid true))).map fun b : Big => (j, b.take 48)) l)
      (sVtags c.cd c.U c.cap c.nk c.cm Pe rid true l σ) x z fun vt y r v => r.1 = vt ∧ Inv c none s y r.2 v ∧ Mono s x σ z s y r.2 v ∧
        r.2.w = σ.w ∧ ∀ j ∈ l, (valAt y.1 (y.1.name (Q.pk j)) (.vtag Q.i j rid true)).isSome
  | [], x, σ, z, _, I, _ => Tri.ret ⟨rfl, I, .refl .., rfl, fun _ h => by cases h⟩
  | j :: l, x, σ, z, hl, I, E => by
    have hj := hl j List.mem_cons_self
    have fin : ∀ σ₁ z₁, Inv c none s x σ₁ z₁ → Mono s x σ z s x σ₁ z₁ → σ₁.w = σ.w →
        (∀ n ∈ dueAt x.1 (x.1.name (Q.pk j), .vtag Q.i j rid true), rid ∈ σ₁.burnt ∧ ∃ ids l, n = .vk rid j true ids l) →
        Tri c (fun _ _ => Doom c.U s)
          (each (fun j => (getBig (.eval (Q.pk j) (.vtag Q.i j rid true))).map fun b : Big => (j, b.take 48)) (j :: l))
          ((loc c.cd c.nk c.cm σ₁ (getBig (.eval (Q.pk j) (.vtag Q.i j rid true)))).bind fun u =>
            (sVtags c.cd c.U c.cap c.nk c.cm Pe rid true l σ₁).bind fun r => .ret ((j, u.take 48) :: r.1, r.2)) x z₁
          fun vt y r v => r.1 = vt ∧ Inv c none s y r.2 v ∧ Mono s x σ z s y r.2 v ∧ r.2.w = σ.w ∧
            ∀ j' ∈ j :: l, (valAt y.1 (y.1.name (Q.pk j')) (.vtag Q.i j' rid true)).isSome := fun σ₁ z₁ I₁ M₁ hw hd => by
      refine Tri.bind (fn_mapL _ (fn_vtag I₁ (E.mono M₁) hj hd)) fun a y b v ⟨a₀, q1, q2, I₂, M₂, q3⟩ => ?_
      subst q1 q2
      refine Tri.bind ((fn_loop e1 e2 l y σ₁ v (fun j h => hl j (List.mem_cons_of_mem _ h)) I₂ (E.mono M₁)).mono (fun _ _ _ _ h => h)
        fun _ _ d => Post.ret d) fun vt y' r v' ⟨g1, I₃, M₃, g2, g3⟩ =>
          Tri.ret ⟨by rw [g1], I₃, (M₁.trans M₂).trans M₃, g2.trans hw, fun j' h => ?_⟩
      rcases List.mem_cons.1 h with rfl | h
      · rw [M₃.pkTwo I₂.toInv0.ground (E.mono M₁).two.1 hj]; exact twSome (fun _ => M₃.grow.val) q3
      · exact g3 j' h
    unfold sVtags
    refine Tri.get ?_
    rw [e1, e2, I.same.name, I.same.dueAt]
    rcases fn_due I.toInv0 E (j := j) with e | ⟨ids, u, e, fr, al⟩
    · rw [e]; exact fin σ z I (.refl ..) rfl fun n h => by rw [e] at h; cases h
    · rcases fn_burn I.toInv0 I.msgs E.two E.batch al with d | b
      · exact Tri.doom fun _ _ => d
      · rw [e]; dsimp only [before]; rw [fr]; dsimp only
        refine Tri.bindR b fun σ₁ v B => fin σ₁ v (B.inv I.msgs fun y i ids l h => .inr (I.burns y i ids l h)) B.2.1 B.2.2.1 fun n h => ?_
        rw [e, List.mem_singleton] at h
        exact ⟨(B.2.2.2.2.2.2.1 rid).2 (.inl rfl), ids, u, h⟩

end E2E.TR

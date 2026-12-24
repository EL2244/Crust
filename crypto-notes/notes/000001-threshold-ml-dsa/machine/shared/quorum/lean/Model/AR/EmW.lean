import Model.AR.EmL
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
variable {K : Kem1} {c : Cx} {s s' : RWorld K} {x y : SB K} {σ σ' : Sh K} {z z' : RW K} {P Q C : RProc K} {m m' : Inner}
  {hs hs' : List Nat} {ρ ρ' : Rec K} {cur : Option (RProc K)}

theorem Same.emName (h : Same x z) : z.x.1.name = x.1.name := by rw [h.rest]; rfl
theorem em_postT {α : Type} {T : BP K α} {p : Prop} (h : p) : Post c T x fun _ _ => p := fun _ _ => h
theorem em_mapD {α β γ : Type} {D₀ : α → SB K → Prop} {D : γ → SB K → Prop} {T : BP K α} {T' : M K β}
    {S : α → SB K → β → RW K → Prop} (g : α → γ) (h : Tri c D₀ T T' x z S) (hD : ∀ a y, D₀ a y → D (g a) y) :
    Tri c D (T.map g) T' x z fun a y b v => ∃ a₀, a = g a₀ ∧ S a₀ y b v := fun f g' H1 H2 H3 H4 => by
  rw [Prog.E_run_map]
  exact h _ g' (fun r r' q => H1 (g r.1, r.2) r' ⟨r.1, rfl, q⟩) (fun r d => H2 (g r.1, r.2) (hD _ _ d)) H3 H4
structure EmLI (c : Cx) (s : RWorld K) (C : RProc K) (m : Inner) (hs : List Nat) (ρ : Rec K) (x : SB K) (σ : Sh K) (z : RW K) : Prop where
  inv : Inv c (some C) s x σ z
  sent : Sent c s x C m hs ρ
  anc : Anc σ C
/-- One tag of any kind under a hot key, or the tag of a known record. -/
theorem em_tag (I : Inv0 c cur s x σ z) (h : Nat) (i j : Id) (th : Y) (w : Wt)
    (al : Hot x (x.1.name h) ∨ (w = some false ∧ ∃ P m hs ρ, Known c cur s x σ P m hs ρ ∧ P.i = i ∧ P.th = th ∧
      j ∈ peers c.U P.hd P.i P.round ∧ x.1.name (P.pk j) = x.1.name h))
    (hp : ∀ n ∈ dueAt x.1 (x.1.name h, .vtag i j th w), x.1.pend.filter (·.sk = n) = z.x.1.pend.filter (·.sk = n) ∧
      ((∀ e ∈ x.1.pend, e.sk = n → ∀ a ∈ e.hs, Hot x a) ∨ ∃ P m' ρ', n = x.1.name P.sk ∧ Open c s x σ P m' ρ')) :
    Tri c No (getBig (.eval h (.vtag i j th w))) (loc c.cd c.nk c.cm σ (getBig (.eval h (.vtag i j th w))))
      x z fun a y b v => b = a ∧ Inv0 c cur s y σ v ∧ Mono s x σ z s y σ v ∧ SealStep x z y v ∧ VtagOut x z h (.vtag i j th w) y v := by
  refine (Tri.vtag I.same I.sound _ _ _ _ _ fun n h => (hp n h).1).mono (fun a y b v ⟨e, st, o⟩ => ?_) fun _ _ d => d
  have B := I.ground
  have M : Mono s x σ z s y σ v := em_mono (.refl s) st.grow (.refl σ) (.of st.right)
  refine ⟨e, em_same I st.grow (.refl σ) rfl (.of st.right) st.same st.sound (fun _ _ _ _ _ h => o.names ▸ h) o.pend.1 o.link
    (fun n h k nh => (o.opened n h k).imp_right fun ⟨d, hd, q, a, ha, cl⟩ => ?ga) fun k u h => (o.priv k u h).imp_right fun q => ?gb, M, st, o⟩
  case ga =>
    obtain ⟨P, m', ρ', e1, op⟩ := (hp _ q).2.resolve_left fun g => nh ((hot_cls I (g d hd rfl a ha) cl).grow st.grow)
    obtain ⟨⟨hs', r⟩, _⟩ := id op
    obtain ⟨_, _, e2, _⟩ := r.sealed.isVk
    have := (I.pend.2 d hd (by rw [e1, e2]; rfl)).resolve_left fun g => em_regwarm B.toBase r (e1 ▸ g.1)
    rw [if_neg (by rw [e1, e2]; simp [isFail])] at this
    obtain ⟨P₁, hs₁, ρ₁, r₁, e3⟩ := this
    cases (e1 ▸ r₁.entry).symm.trans r.entry
    obtain ⟨rfl, _, rfl⟩ := B.toBase.one_rec r₁.sent r.sent
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 (e3 ▸ ha)
    exact ⟨P₁, _, hs₁, _, P₁, m', _, r₁.sent, r₁.anc, M.opn B op, rfl, rfl, rfl, rfl, rfl, t, ht, cl⟩
  case gb =>
    subst q
    rcases al with g | ⟨rfl, P, m, hs, ρ, k, a1, a2, a3, a4⟩
    · exact .inl (.inl (g.grow st.grow))
    · obtain ⟨_, co⟩ := k.sent.1.core'
      exact .inr ⟨i, j, th, rfl, P, m, hs, ρ, M.knownS B (.inr rfl) k, a1, a2, a3, (M.pkName B co (peers_others a3)).trans a4⟩
theorem em_vtag (I : Inv0 c (some C) s x σ z) (S : Sent c s x C m hs ρ) (A : Anc σ C) {j} (hj : j ∈ peers c.U C.hd C.i C.round)
    (hm : ∀ th i ids l, (look σ.msgs (.vk th i false ids l)).isSome ↔ (look x.1.opened (.vk th i false ids l)).isSome ∨
      .vk th i false ids l ∈ dueAt x.1 (x.1.name (C.pk j), .vtag C.i j C.th false))
    (hb : ∀ a i ids l, (look x.1.opened (.vk a i true ids l)).isSome → a ∈ σ.burnt ∨ Gone x (.vk a i true ids l)) (hw : Warm x)
    (hp : ∀ n ∈ dueAt x.1 (x.1.name (C.pk j), .vtag C.i j C.th false), x.1.pend.filter (·.sk = n) = z.x.1.pend.filter (·.sk = n) ∧
      ∃ P m' ρ', n = x.1.name P.sk ∧ Open c s x σ P m' ρ') :
    Tri c No (getBig (.eval (C.pk j) (.vtag C.i j C.th false))) (loc c.cd c.nk c.cm σ (getBig (.eval (C.pk j) (.vtag C.i j C.th false))))
      x z fun a y b v => b = a ∧ EmLI c s C m hs ρ y σ v ∧ Mono s x σ z s y σ v ∧
        (valAt y.1 (y.1.name (C.pk j)) (.vtag C.i j C.th false)).isSome := by
  refine (em_tag I _ _ _ _ _ (.inr ⟨rfl, C, m, hs, ρ, .inr ⟨rfl, S, A⟩, rfl, rfl, hj, rfl⟩) fun n h => ⟨(hp n h).1, .inr (hp n h).2⟩).mono
    (fun a y b v ⟨e, I', M, st, o⟩ => ?_) fun _ _ d => d
  obtain ⟨_, co⟩ := S.core'
  have nm : y.1.name (C.pk j) = x.1.name (C.pk j) := M.pkName I.ground co (peers_others hj)
  refine ⟨e, ⟨⟨I', fun th i ids l => (hm th i ids l).trans (o.vk _ _ _ _ _).symm, fun a i ids l h => ?_, hw.grow I.sound st.grow⟩,
    S.grow M.ext M.grow, A⟩, M, nm ▸ o.sent⟩
  rcases (o.vk _ _ _ _ _).1 h with h | h
  · exact (hb _ _ _ _ h).imp_right (·.grow st.grow)
  · obtain ⟨P, _, _, e1, ⟨_, r⟩, _⟩ := (hp _ h).2
    obtain ⟨_, _, e2, _⟩ := r.sealed.isVk
    rw [e2] at e1; cases e1
theorem em_loop (hA : StAdvance K) {Pe : RProc K} (e1 : Pe.pk = C.pk) (e2 : Pe.i = C.i) : ∀ (l : List Id) (x : SB K) (σ : Sh K) (z : RW K),
    (∀ j ∈ l, j ∈ peers c.U C.hd C.i C.round) → EmLI c s C m hs ρ x σ z →
    Tri c (fun _ _ => Doom c.U s)
      (each (fun j => (getBig (.eval (C.pk j) (.vtag C.i j C.th false))).map fun b : Big => (j, b.take 64)) l)
      (sVtags c.cd c.U c.cap c.nk c.cm Pe C.th false l σ) x z
      fun vt y r v => r.1 = vt ∧ EmLI c s C m hs ρ y r.2 v ∧ Mono s x σ z s y r.2 v ∧ r.2.w = σ.w ∧
        ∀ j ∈ l, (valAt y.1 (y.1.name (C.pk j)) (.vtag C.i j C.th false)).isSome
  | [], x, σ, z, _, L => Tri.ret ⟨rfl, L, .refl .., rfl, fun _ h => by cases h⟩
  | j :: l, x, σ, z, hl, L => by
    have hj := hl j List.mem_cons_self
    have I := L.inv
    have fin : ∀ σ₁ z₁, Inv0 c (some C) s x σ₁ z₁ → Mono s x σ z s x σ₁ z₁ → σ₁.w = σ.w →
        (∀ th i ids l, (look σ₁.msgs (.vk th i false ids l)).isSome ↔ (look x.1.opened (.vk th i false ids l)).isSome ∨
          .vk th i false ids l ∈ dueAt x.1 (x.1.name (C.pk j), .vtag C.i j C.th false)) →
        (∀ n ∈ dueAt x.1 (x.1.name (C.pk j), .vtag C.i j C.th false), x.1.pend.filter (·.sk = n) = z₁.x.1.pend.filter (·.sk = n) ∧
          ∃ P m' ρ', n = x.1.name P.sk ∧ Open c s x σ₁ P m' ρ') →
        Tri c (fun _ _ => Doom c.U s)
          (each (fun j => (getBig (.eval (C.pk j) (.vtag C.i j C.th false))).map fun b : Big => (j, b.take 64)) (j :: l))
          ((loc c.cd c.nk c.cm σ₁ (getBig (.eval (C.pk j) (.vtag C.i j C.th false)))).bind fun u =>
            (sVtags c.cd c.U c.cap c.nk c.cm Pe C.th false l σ₁).bind fun r => .ret ((j, u.take 64) :: r.1, r.2)) x z₁
          fun vt y r v => r.1 = vt ∧ EmLI c s C m hs ρ y r.2 v ∧ Mono s x σ z s y r.2 v ∧ r.2.w = σ.w ∧
            ∀ j' ∈ j :: l, (valAt y.1 (y.1.name (C.pk j')) (.vtag C.i j' C.th false)).isSome := fun σ₁ z₁ I₁ M₁ hw hm hp => by
      refine Tri.bind (em_mapD _ (em_vtag I₁ L.sent (M₁.anc L.anc) hj hm (fun a i ids l h => (I.burns a i ids l h).imp_left (M₁.burnt _)) I.warm hp)
        fun _ _ d => d.elim) fun a y b v ⟨a₀, q1, q2, L₂, M₂, q3⟩ => ?_
      subst q1 q2
      refine Tri.bind ((em_loop hA e1 e2 l y σ₁ v (fun j h => hl j (List.mem_cons_of_mem _ h)) L₂).mono (fun _ _ _ _ h => h)
        fun _ _ d => em_postT d) fun vt y' r v' ⟨g1, L₃, M₃, g2, g3⟩ =>
          Tri.ret ⟨by rw [g1], L₃, (M₁.trans M₂).trans M₃, g2.trans hw, fun j' h => ?_⟩
      rcases List.mem_cons.1 h with rfl | h
      · obtain ⟨_, co⟩ := L₂.sent.core'
        rw [M₃.pkName L₂.inv.toInv0.ground co (peers_others hj)]; exact twSome (fun _ => M₃.grow.val) q3
      · exact g3 j' h
    unfold sVtags
    refine Tri.get ?_
    rw [e1, e2, I.same.emName, I.same.dueAt]
    rcases em_due_cases I L.sent L.anc (j := j) with e | ⟨P, m', hs', ρ', e, r, D | d⟩
    · rw [e]; exact fin σ z I.toInv0 (.refl ..) rfl (fun _ _ _ _ => by rw [e]; simpa using I.msgs _ _ _ _) (by rw [e]; nofun)
    · rw [e]; dsimp only; unfold before; dsimp only; rw [r]; dsimp only
      refine Tri.bindR (R := fun σ₁ v => Advanced c (some C) s x σ z P m' (m', σ₁) v)
        (Tri.bindR (hA c _ s x σ z P m' hs' ρ' D) fun u v h => Tri.ret ⟨rfl, rfl, h.2⟩) fun σ₁ v ⟨_, a2, a3, a4, a5, _, _, _, a9⟩ => ?_
      dsimp only at a2 a3 a4 a5
      refine fin σ₁ v a2 a3 a4 (fun th i ids l => ?_) fun n hn => ?_
      · rw [e, a5, em_look_cons, List.mem_singleton]; split
        · exact ⟨fun _ => .inr (Eq.symm ‹_›), fun _ => rfl⟩
        · rename_i ne; rw [I.msgs]; exact ⟨.inl, fun h => h.resolve_right fun q => ne q.symm⟩
      · rw [e, List.mem_singleton] at hn; subst hn
        refine ⟨a9 ▸ patch_filter _ _ I.same.pend fun d hd q => ?_, P, m', ρ', rfl, ⟨hs', a3.reg I.toInv0.ground D.reg⟩,
          by rw [a5, em_look_cons, if_pos rfl]⟩
        obtain ⟨_, _, e2, _⟩ := D.reg.sealed.isVk
        have := (I.pend.2 d hd (by rw [q, e2]; rfl)).resolve_left fun g => em_regwarm I.toInv0.base D.reg (q ▸ g.1)
        rw [if_neg (by rw [q, e2]; simp [isFail])] at this
        obtain ⟨Q, _, ρ₂, g, _⟩ := this
        cases g.entry.symm.trans (q ▸ r)
        exact (I.toInv0.base.one_rec g.sent D.reg.sent).2.1
    · exact Tri.doom (em_postT d)

end E2E.AR

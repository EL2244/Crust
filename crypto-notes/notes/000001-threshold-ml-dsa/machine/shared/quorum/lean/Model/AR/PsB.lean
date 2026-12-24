import Model.AR.PhJ
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
variable {K : Kem1} {c : Cx} {s : RWorld K} {x y : SB K} {σ σ' : Sh K} {z v : RW K} {h t : Nat} {P Pe Q : RProc K} {m : Inner}
  {ρ : Rec K} {rid th th' : Y} {k : Key} {cm : Common} {κ : Kap} {γ δ : Type} {F : γ → SB K → Prop} {S : γ → SB K → δ → RW K → Prop}
  {T : BP K γ}

theorem padv_tri {k' : Inner × Sh K → M K δ} (H : RInv c s x σ z) {r : PRec K} (h : PSent c s x σ P r.κ th r.th m)
    (e : r.P.pk = P.pk ∧ r.P.i = P.i ∧ r.P.hd = P.hd) {ids l} (ng : ¬ Gone x (.vk th P.i none ids l)) (b : Bound c s x σ r.κ)
    (hD : Doom c.U s → Post c T x F)
    (hk : ∀ σ' v, RInv c s x σ' v → Mono s x σ z s x σ' v →
      x.1.pend.filter (·.sk = .vk th P.i none ids l) = v.x.1.pend.filter (·.sk = .vk th P.i none ids l) → Tri c F T (k' (m, σ')) x v S) :
    Tri c F T ((padvance c.U σ (.vk th P.i none ids l) r).bind k') x z S := by
  unfold padvance
  rw [Ph.bind_assoc, e.2.1]
  refine seed_tri H h b hD fun σ₁ W _ H₁ M₁ => ?_
  have h₁ := M₁.psent H.inv.toInv0.ground h
  have e2 : (({ ent := m.1.ent }, m.2) : Inner) = m := by rw [h.ent]; exact Prod.ext h.ent.symm rfl
  dsimp only
  rw [Ph.bind_assoc, toG_eq e.2.2 e.2.1]
  refine Tri.bindR (R := fun u z'' => z'' = z.pw W ∧ u.1 = m.2) ((Tri.sTagsR (P := P) H₁.inv.same e h.tags).mono
    (fun _ _ _ _ q => ⟨q.1, q.2.1, by rw [q.2.2]⟩) fun _ _ d => d) fun tg z'' ⟨g1, g2⟩ => ?_
  subst g1
  rw [g2, e2]
  have pd := fun d hd q => (ps_pend (ids := ids) (l := l) H₁.inv h₁ ng d hd q).1
  exact hk _ (advZ _ _ m) (ps_patch H₁ rfl pd).1 (M₁.trans (ps_patch H₁ rfl pd).2) (patch_filter _ _ H₁.inv.same.pend pd)

theorem Inv.due_ng {cur} (I : Inv c cur s x σ z) {k n} (h : n ∈ dueAt x.1 k) : ¬ Gone x n := fun g => by
  obtain ⟨_, _, d1, _, _, _, _, _, _, d2, _⟩ := mem_dueAt.1 h
  have := I.gone n d1 g
  rw [d2] at this; cases this
theorem ps_due (I : Inv c none s x σ z) {a j : Id} (g₀ : KN K) (h : Hot x g₀ ∨ PTied c s x σ g₀ a j th) :
    dueAt x.1 (g₀, .vtag a j th none) = [] ∨ ∃ ρ Q m' ids l,
      dueAt x.1 (g₀, .vtag a j th none) = [.vk th Q.i none ids l] ∧ look σ.precs (.vk th Q.i none ids l) = some ρ ∧
      PSent c s x σ Q ρ.κ th ρ.th m' ∧ (ρ.P.pk = Q.pk ∧ ρ.P.i = Q.i ∧ ρ.P.hd = Q.hd) ∧ Bound c s x σ ρ.κ := by
  have key : ∀ n ∈ dueAt x.1 (g₀, .vtag a j th none), ∃ (ρ : PRec K) (Q : RProc K) (m' : Inner), ∃ ids l sk, n = .vk th Q.i none ids l ∧ Q.i = j ∧
      SealedAt x Q th none (bound c.U Q.hd Q.i (ρ.κ.2.2.2.take 32)) sk ∧ x.1.name sk = n ∧ look σ.precs n = some ρ ∧
      PSent c s x σ Q ρ.κ th ρ.th m' ∧ (ρ.P.pk = Q.pk ∧ ρ.P.i = Q.i ∧ ρ.P.hd = Q.hd) ∧ Bound c s x σ ρ.κ := fun n hn => by
    obtain ⟨_, _, d1, t, i, w', ids, l, e, d2, kn⟩ := mem_dueAt.1 hn
    have ex : i = j ∧ t = th ∧ w' = none := byContradiction fun ne => due_nil.1 I.sound.due n ⟨d1, t, i, w', ids, l, e, d2,
      fun u hu => (kn u hu).resolve_right fun q => by injection q with _ q; injection q with _ a b d; exact ne ⟨a, b, d⟩⟩
    obtain ⟨rfl, rfl, rfl⟩ := ex
    obtain ⟨ρ, m', Q, sk, fr, p, b, sl, nn, ei, -⟩ := ps_named I (e ▸ d1) (e ▸ I.due_ng hn)
    refine ⟨ρ, Q, m', ids, l, sk, by rw [e, ei], ei, sl, nn.trans e.symm, e ▸ fr, p, b, p.full I fun j' hj' => ?_⟩
    obtain ⟨r, r1, r2, r3⟩ := sl.name
    have nn := r3.symm.trans nn
    injection nn with _ _ _ n4 n5
    obtain ⟨u, hu⟩ := em_zip_left r1 j' hj'
    rcases em_comp (r2 _ hu) with ⟨q, _⟩ | ⟨q, eu⟩
    · exact .inl (.ofVal q)
    · have := kn u (by rw [← n4, ← n5, em_zip_self]; exact (List.of_mem_zip hu).2)
      dsimp only at eu; rw [eu] at this
      rcases this with (⟨w, g⟩ | g) | g
      · dsimp only at g; rw [g] at q; cases q
      · exact ps_tagged I g
      · injection g with g1 g2; injection g2 with g2
        exact h.imp (fun q => by rw [show x.1.name (Q.pk j') = g₀ from g1]; exact q) fun q => by rw [show j' = a from g2]; exact q.tagged
  have nd := nodup_dueAt x.1 (g₀, .vtag a j th none)
  match e : dueAt x.1 (g₀, .vtag a j th none) with
  | [] => exact .inl rfl
  | [n] =>
    obtain ⟨ρ, Q, m', ids, l, _, a, _, _, _, b, d⟩ := key n (e ▸ List.mem_cons_self)
    exact .inr ⟨ρ, Q, m', ids, l, by rw [a], a ▸ b, d⟩
  | a :: b :: l =>
    rw [e] at key nd
    obtain ⟨_, P₁, _, _, _, _, _, i₁, s₁, n₁, _, p₁, _⟩ := key a List.mem_cons_self
    obtain ⟨_, P₂, _, _, _, _, _, i₂, s₂, n₂, _, p₂, _⟩ := key b (List.mem_cons_of_mem _ List.mem_cons_self)
    have sm := p₁.same I p₂
    have tw := (sm.2.2.2 (i₁.trans i₂.symm)).1
    rw [sm.1, tw.eqs.1, tw.eqs.2.1] at s₂
    exact absurd (n₁.symm.trans ((SealedAt.same s₁ s₂ tw.eqs.2.1 fun j hj => tw.pk j (pG_others (bound_pG hj))).trans n₂))
      fun q => (List.nodup_cons.1 nd).1 (q ▸ List.mem_cons_self)

theorem ps_vtag (H : RInv c s x σ z) {a j : Id} (u : Nat) (h : Hot x (x.1.name u) ∨ PTied c s x σ (x.1.name u) a j th)
    (hd : ∀ n ∈ dueAt x.1 (x.1.name u, .vtag a j th none), isPh n = true ∧ x.1.pend.filter (·.sk = n) = z.x.1.pend.filter (·.sk = n)) :
    Tri c No (getBig (.eval u (.vtag a j th none))) (loc c.cd c.nk c.cm σ (getBig (.eval u (.vtag a j th none)))) x z
      fun p y b v => b = p ∧ RInv c s y σ v ∧ Mono s x σ z s y σ v ∧ (valAt y.1 (x.1.name u) (.vtag a j th none)).isSome := by
  refine (Tri.vtag H.inv.same H.inv.sound _ _ _ _ _ fun n hn => (hd n hn).2).mono (fun _ y b v ⟨e, st, o⟩ => ?_) fun _ _ d => d
  have M : Mono s x σ z s y σ v := ps_mono (pr := σ.precs) st fun _ _ h => h
  refine ⟨e, ps_left (pr := σ.precs) H st (fun _ _ h => h) (fun _ _ _ _ _ h => o.names ▸ h) (fun n f op q => ?_) (o.pend.1 ▸ H.inv.pend.1) o.link
    (fun e he => .inl (o.pend.1 ▸ he)) (fun _ _ h => .inl h) (fun _ _ _ _ h => .inl (o.names ▸ h))
    (fun g u q => (o.priv g u q).imp_right fun q => ?_), M, o.sent⟩
  · have sec : n.opens = some .seed ∨ n.opens = some .run → (look x.1.opened n).isSome := fun q =>
      (o.opened n op q).resolve_right fun ⟨d, d1, d2, a, ha, _⟩ => by
        rw [(H.inv.ps.pend d d1 (hd _ d2).1).1] at ha; cases ha
    rcases q with q | q | ⟨_, _, _, _, _, rfl⟩
    · exact sec (.inl q)
    · exact sec (.inr q)
    · exact ((o.vk ..).1 op).resolve_right fun g => by rw [(hd _ g).1] at f; cases f
  · subst q
    exact ⟨fun _ _ _ e => (by cases e), fun _ _ _ e => (by cases e), nofun,
      fun _ _ _ e => by cases e; exact ps_tied H.inv.toInv0.ground M h⟩
/-- One tag, after the seal that it opens. -/
theorem ps_one (H : RInv c s x σ z) {a j : Id} (u : Nat) (h : Hot x (x.1.name u) ∨ PTied c s x σ (x.1.name u) a j th)
    {kk : Big → BP K γ} {k' : Sh K → Big → M K δ}
    (hD : Doom c.U s → ∀ p y, F p y)
    (hk : ∀ p y σ' v, RInv c s y σ' v → Mono s x σ z s y σ' v → (valAt y.1 (x.1.name u) (.vtag a j th none)).isSome →
      Tri c F (kk p) (k' σ' p) y v S) :
    Tri c F ((getBig (.eval u (.vtag a j th none))).bind kk) (.get fun b =>
      M.bind (match dueAt b (b.name u, .vtag a j th none) with
        | [] => .ret σ
        | [n] => before c.U c.cap σ none n
        | _ => .fail) fun σ => (loc c.cd c.nk c.cm σ (getBig (.eval u (.vtag a j th none)))).bind (k' σ)) x z S := by
  have fin : ∀ σ₁ z₁, RInv c s x σ₁ z₁ → Mono s x σ z s x σ₁ z₁ →
      (∀ n ∈ dueAt x.1 (x.1.name u, .vtag a j th none), isPh n = true ∧ x.1.pend.filter (·.sk = n) = z₁.x.1.pend.filter (·.sk = n)) →
      Tri c F ((getBig (.eval u (.vtag a j th none))).bind kk)
        ((loc c.cd c.nk c.cm σ₁ (getBig (.eval u (.vtag a j th none)))).bind (k' σ₁)) x z₁ S := fun σ₁ z₁ H₁ M₁ hd =>
    Tri.bind ((ps_vtag H₁ u (ps_tied H.inv.toInv0.ground M₁ h) hd).mono (fun _ _ _ _ h => h) fun _ _ d => d.elim)
      fun p y b v ⟨q, H₂, M₂, w⟩ => q ▸ hk p y σ₁ v H₂ (M₁.trans M₂) w
  refine Tri.get ?_
  rw [H.inv.same.name, H.inv.same.dueAt]
  rcases ps_due H.inv (j := j) (x.1.name u) h with e | ⟨ρ, Q, m', ids, l, e, fr, p, b, al⟩
  · rw [e]; exact fin σ z H (.refl ..) fun n q => by rw [e] at q; cases q
  · rw [e]; dsimp only [before]; rw [fr]; dsimp only
    rw [Ph.bind_assoc]
    refine padv_tri H p b (H.inv.due_ng (e ▸ List.mem_cons_self)) al (fun d _ _ => hD d _ _) fun σ₁ v H₁ M₁ pd => fin σ₁ v H₁ M₁ fun n q => ?_
    rw [e, List.mem_singleton] at q; subst q
    exact ⟨rfl, pd⟩
theorem ps_assoc {Q A α β γ : Type} (T : Prog Q A α) (k : α → Prog Q A β) (l : β → Prog Q A γ) :
    (T.bind k).bind l = T.bind fun a => (k a).bind l := by
  induction T with
  | ret a => rfl
  | ask q f ih => simp only [Prog.bind, ih]
  | coin d f ih => simp only [Prog.bind, ih]
theorem ps_mapL {α β γ : Type} {D : γ → SB K → Prop} {T : BP K α} {T' : M K β} {R : α → SB K → β → RW K → Prop} (g : α → γ)
    (h : Tri c No T T' x z R) : Tri c D (T.map g) T' x z fun a y b v => ∃ a₀, a = g a₀ ∧ R a₀ y b v := fun f g' H1 _ H3 H4 => by
  rw [Prog.E_run_map]
  exact h _ g' (fun r r' q => H1 (g r.1, r.2) r' ⟨r.1, rfl, q⟩) (fun _ d => d.elim) H3 H4
/-- View tags from P, or those that P expects once the request is launched. -/
theorem ps_loop (e1 : Pe.pk = P.pk) (e2 : Pe.i = P.i) (out : Bool) : ∀ (l : List Id) (x : SB K) (σ : Sh K) (z : RW K), (∀ j ∈ l, j ∈ pG c.U P) →
    RInv c s x σ z → PSent c s x σ P κ th th' m → (out = false → Bound c s x σ κ) →
    Tri c (fun _ _ => Doom c.U s) (vtags P th out l) (pVtags c.cd c.U c.cap c.nk c.cm Pe th out l σ) x z fun vt y r v =>
      r.1 = vt ∧ RInv c s y r.2 v ∧ Mono s x σ z s y r.2 v ∧
        (out = true → ∀ j ∈ l, (valAt y.1 (y.1.name (P.pk j)) (.vtag P.i j th none)).isSome)
  | [], x, σ, z, _, H, _, _ => Tri.ret ⟨rfl, H, .refl .., fun _ _ h => by cases h⟩
  | j :: l, x, σ, z, hl, H, h, hb => by
    have hj := hl j List.mem_cons_self
    have G := H.inv.toInv0.ground
    have fin : ∀ (p : Big) y σ' v, RInv c s y σ' v → Mono s x σ z s y σ' v →
        (out = true → (valAt y.1 (x.1.name (P.pk j)) (.vtag P.i j th none)).isSome) →
        Tri c (fun _ _ => Doom c.U s) ((vtags P th out l).map ((j, p.take 64) :: ·))
          ((pVtags c.cd c.U c.cap c.nk c.cm Pe th out l σ').bind fun r => .ret ((j, p.take 64) :: r.1, r.2)) y v fun vt y r v =>
          r.1 = vt ∧ RInv c s y r.2 v ∧ Mono s x σ z s y r.2 v ∧
            (out = true → ∀ j' ∈ j :: l, (valAt y.1 (y.1.name (P.pk j')) (.vtag P.i j' th none)).isSome) := fun p y σ' v H₂ M₂ w =>
      Tri.bind ((ps_loop e1 e2 out l y σ' v (fun j h => hl j (List.mem_cons_of_mem _ h)) H₂ (M₂.psent G h) fun o => M₂.bound G (hb o)).mono
        (fun _ _ _ _ h => h) fun _ _ d => Post.ret d) fun vt y' r v' ⟨g1, H₃, M₃, g3⟩ =>
          Tri.ret ⟨by rw [g1], H₃, M₂.trans M₃, fun o j' q => by
            rcases List.mem_cons.1 q with rfl | q
            · rw [(M₂.trans M₃).grow.name (h.lt _ hj)]; exact twSome (fun _ => M₃.grow.val) (w o)
            · exact g3 o j' q⟩
    unfold pVtags
    rw [e1, e2]
    show Tri c _ (((getBig _).bind _).bind _) _ x z _
    rw [ps_assoc]
    cases out with
    | true => exact ps_one H _ (.inr ⟨P, κ, th', m, h, .inl ⟨rfl, hj, rfl⟩⟩) (fun d _ _ => d) fun p y σ' v H₂ M₂ w => fin p y σ' v H₂ M₂ fun _ => w
    | false => exact ps_one H _ (.inr ⟨P, κ, th', m, h, .inr (hb rfl)⟩) (fun d _ _ => d) fun p y σ' v H₂ M₂ _ => fin p y σ' v H₂ M₂ nofun

end E2E.AR

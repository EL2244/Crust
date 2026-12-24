import Model.AR.LoopB
import Model.AR.PsB
/-! Tags for disclosures and phases, and the last step. -/
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
variable {K : Kem1} {c : Cx} {s : RWorld K} {x y : SB K} {σ : Sh K} {z v : RW K} {e : AK.Await} {n : KN K} {L : AK.LSt K}

theorem Mi.rinv (J : Mi c s x σ z) (w : Warm x) : RInv c s x σ z := ⟨⟨J.inv, J.msgs, J.burns, w⟩, J.shadow, J.procs, J.len⟩
theorem Tagged.rinv (T : Tagged c s x σ z e y v) (H : RInv c s x σ z) (w : e.w ≠ some false)
    (b : e.w = some true → dueAt x.1 (keyAt x e) ≠ [] → e.th ∈ σ.burnt) : RInv c s y σ v := by
  have I := H.inv; have so := I.sound
  refine ⟨⟨T.inv, fun _ _ _ _ => (I.msgs ..).trans ((T.vk ..).trans ⟨fun q => q.resolve_right fun q => ?_, .inl⟩).symm, fun r i ids l q => ?_,
    I.warm.grow so T.fix.grow⟩, H.shadow, fun P a d => T.mono.pinv I.toInv0.ground (H.procs P a d), H.len⟩
  · obtain ⟨_, _, _, _, _, q, _⟩ := lp_due so q; injection q with _ _ q; exact w q.symm
  · rcases (T.vk ..).1 q with q | q
    · exact (I.burns _ _ _ _ q).imp_right (·.grow T.fix.grow)
    · obtain ⟨_, _, _, _, _, u, _⟩ := lp_due so q
      injection u with u1 _ u3
      exact .inl (u1 ▸ b u3.symm (List.ne_nil_of_mem q))
theorem lp_disc (m : e ∈ L.cold) (h : L.hot e.x.2 = true) (o : ¬ OwnE L e) (w : e.w = some true) : OneTag c s L (RInv c s) e :=
  fun x σ z kk k' S H eL hk => by
  subst eL
  have I := H.inv; have so := I.sound
  obtain ⟨hot, pr⟩ := lp_key so m h
  have fl : ∀ n ∈ dueAt x.1 (keyAt x e), ∃ ids l, n = .vk e.th e.i true ids l := fun n hn => by
    obtain ⟨_, _, _, ids, l, q, _⟩ := lp_due so hn; exact ⟨ids, l, w ▸ q⟩
  have key : ∀ n ∈ dueAt x.1 (keyAt x e), ∃ Q sk, Two σ Q e.th ∧ Q.i = e.i ∧ Q.hd.kind = .batch ∧ SealedAt x Q e.th true (others c.U Q) sk ∧
      x.1.name sk = n ∧ look σ.frecs n = some (e.th, Q.hd) ∧ AllFailed c s σ Q.hd e.th := fun n hn => by
    obtain ⟨ids, l, rfl⟩ := fl n hn
    obtain ⟨Q, sk, t, ei, k, sl, nm, fr, lg⟩ := (I.fvk _ _ _ _ (lp_due so hn).2.1).resolve_left fun g => I.due_ng hn g.1
    refine ⟨Q, sk, t, ei, k, sl, nm, fr, fun i hi => ?_⟩
    have hi := tw_mem_hon.1 hi
    by_cases q : i = Q.i
    · exact q ▸ ⟨ei ▸ lg, Q, t, rfl⟩
    have ot : i ∈ others c.U Q := List.mem_filter.2 ⟨hi.1, by simpa using q⟩
    have cd : Cold x (x.1.name (Q.pk i)) := by
      obtain ⟨P, _, _, co, _, _, eq⟩ := I.toInv0.two_core t
      have h2 := hi.2
      rw [eq] at ot h2 ⊢; exact (I.toInv0.says co).cold i ot h2
    obtain ⟨_, a⟩ := Option.isSome_iff_exists.1 (((lp_parts so hot hn sl nm).2.2.2 i ot).resolve_left (·.not_cold cd))
    obtain ⟨Q', t', b, _, _, _, d⟩ := (I.ftag _ _ _ _ _ a).resolve_left (·.not_cold cd)
    exact ⟨(I.toInv0.ground.two_task t t').1 ▸ d, Q', t', b⟩
  have fin : ∀ σ₁ z₁, RInv c s x σ₁ z₁ → (dueAt x.1 (keyAt x e) ≠ [] → e.th ∈ σ₁.burnt) →
      Tri c (Dm c s) ((getBig e.call).bind kk) ((loc c.cd c.nk c.cm σ₁ (getBig e.call)).bind fun _ => k' σ₁) x z₁ S := fun σ₁ z₁ H₁ hb => by
    have I₁ := H₁.inv
    refine lp_fin (lp_tag I₁.toInv0 hot pr (fun n hn => I₁.same.fail_filter (by obtain ⟨_, _, q⟩ := fl n hn; rw [q]; rfl))
      fun d d1 d2 a ha n cl k => ?_) fun a y v T => hk a y σ₁ v (T.rinv H₁ (by rw [w]; nofun) fun _ => hb) T.fix T.sent
    obtain ⟨ids, l, en⟩ := fl _ d2
    have := (I₁.pend.2 d d1 (by rw [en]; rfl)).resolve_left fun g => I₁.due_ng d2 g.1
    rw [if_pos (by rw [en]; rfl)] at this
    obtain ⟨_, Q', r, _, _, t, e1, e2⟩ := this
    rw [en] at e1; injection e1 with e1
    exact .inr (fn_expo I₁.toInv0 t (e1 ▸ hb (List.ne_nil_of_mem d2)) (e2 ▸ ha) cl k)
  unfold lpPre; rw [if_neg fun q => o (own_iff.1 q)]
  rcases lp_one _ key (fun a ha b hb => by
    obtain ⟨P₁, _, t₁, i₁, k₁, s₁, n₁, _⟩ := key a ha; obtain ⟨P₂, _, t₂, i₂, _, s₂, n₂, _⟩ := key b hb
    obtain ⟨kn, eh, _⟩ := fn_kin I.toInv0 t₁ t₂ (i₁.trans i₂.symm) k₁
    have o : others c.U P₂ = others c.U P₁ := by unfold others; rw [eh, i₁, i₂]
    exact n₁.symm.trans ((SealedAt.same s₁ (o ▸ s₂) (i₂.trans i₁.symm) kn.pk).trans n₂)) with q | ⟨n, q, Q, _, t, -, k, -, -, fr, al⟩
  · rw [q]; exact fin σ z H fun g => absurd q g
  · rcases fn_burn I.toInv0 I.msgs t k al with d | b
    · exact Tri.doom fun _ _ => d
    · rw [q, w]; dsimp only [before]; rw [fr]; dsimp only
      exact Tri.bindR b fun σ₁ v ⟨b1, b2, b3, b4, _, _, b7, _⟩ => fin σ₁ v ⟨⟨b1, by rw [b4]; exact I.msgs,
        fun _ _ _ _ g => (I.burns _ _ _ _ g).imp_left (b2.burnt _), I.warm⟩, b3.trans H.shadow,
        fun P a d => b2.pinv I.toInv0.ground (H.procs P a d), H.len⟩ fun _ => (b7 _).2 (.inl rfl)
theorem lp_phase (m : e ∈ L.cold) (h : L.hot e.x.2 = true) (o : ¬ OwnE L e) (w : e.w = none) : OneTag c s L (RInv c s) e :=
  fun x σ z kk k' S H eL hk => by
  subst eL
  have so := H.inv.sound
  obtain ⟨hot, pr⟩ := lp_key so m h
  have fin : ∀ σ₁ z₁, RInv c s x σ₁ z₁ → (∀ n ∈ dueAt x.1 (keyAt x e), x.1.pend.filter (·.sk = n) = z₁.x.1.pend.filter (·.sk = n)) →
      Tri c (Dm c s) ((getBig e.call).bind kk) ((loc c.cd c.nk c.cm σ₁ (getBig e.call)).bind fun _ => k' σ₁) x z₁ S := fun σ₁ z₁ H₁ hp => by
    refine lp_fin (lp_tag H₁.inv.toInv0 hot pr hp fun d d1 d2 a ha => ?_)
      fun a y v T => hk a y σ₁ v (T.rinv H₁ (by rw [w]; nofun) (by rw [w]; nofun)) T.fix T.sent
    obtain ⟨_, _, _, _, _, q, _⟩ := lp_due so d2
    rw [(H₁.inv.ps.pend d d1 (by rw [q, w]; rfl)).1] at ha; cases ha
  unfold lpPre; rw [if_neg fun q => o (own_iff.1 q)]
  have ek : keyAt x e = (x.1.name e.x.2, .vtag e.x.1 e.i e.th none) := by unfold keyAt; rw [w]
  rw [ek] at fin ⊢
  rcases ps_due H.inv (a := e.x.1) (j := e.i) (th := e.th) (x.1.name e.x.2) (.inl hot) with q | ⟨ρ, Q, m', ids, l, q, fr, p, b, al⟩
  · rw [q]; exact fin σ z H fun n g => by rw [q] at g; cases g
  · rw [q, w]; dsimp only [before]; rw [fr]; dsimp only
    rw [Ph.bind_assoc]
    refine padv_tri H p b (H.inv.due_ng (q ▸ List.mem_cons_self)) al (fun d _ _ => d) fun σ₁ v H₁ _ pd => fin σ₁ v H₁ fun n g => ?_
    rw [q, List.mem_singleton] at g; subst g; exact pd

/-- Tags that have been sent leave the list. -/
theorem lp_last (H : RInv c s x σ z) (h : ∀ e ∈ x.2.L.cold, x.2.L.hot e.x.2 = true → SentE x e) :
    RInv c s (setL x x.2.L.sent) σ { z with x := setL z.x x.2.L.sent } := by
  have I := H.inv; have so := I.sound; have lb := so.lab
  have sub : ∀ e ∈ x.2.L.sent.cold, e ∈ x.2.L.cold ∧ x.2.L.hot e.x.2 = false := fun e m => by simpa [AK.LSt.sent] using m
  have g : Grow x (setL x x.2.L.sent) := { Grow.refl x with
    lg := ⟨fun _ => ⟨id, fun _ => id⟩, rfl, rfl, fun _ _ => rfl, fun _ _ => id, fun e m => .inl (sub e m).1, fun _ _ => id⟩ }
  have so' : Sound (setL x x.2.L.sent) := { so.toSound0 with
    lab := { lb with
      memo := fun n h m q => (lb.memo n h m q).imp_right (·.imp_right fun a => ⟨a.1.grow g, a.2⟩)
      lab := fun e m => (lb.lab e m).imp_left (·.grow g)
      hot := fun h n a b d => lb.hot h n a b (by cases n <;> first | exact d | cases b)
      opn := fun m a => (lb.opn m a).imp_right fun f k i j q ct u => (f k i j q ct u).imp_right (·.grow g)
      cover := fun th i w ids l m u hu => (lb.cover th i w ids l m u hu).elim .inl fun ⟨e, a, f, b, d⟩ => by
        cases q : x.2.L.hot e.x.2 with
        | false => exact .inr ⟨e, List.mem_filter.2 ⟨a, by simp [q]⟩, f, b, d⟩
        | true =>
          have := h e a q
          obtain ⟨_, _, t, _⟩ := f.lp_part
          cases t
          exact .inl (.inr (by rw [← b, ← d]; exact this))
      cold := fun e m => lb.cold e (sub e m).1 } }
  have sm : Same (setL x x.2.L.sent) { z with x := setL z.x x.2.L.sent } :=
    ⟨I.same.tau, by unfold setL; dsimp only; rw [I.same.rest], I.same.pend, I.same.fail, I.same.gamE, I.same.early⟩
  have M : Mono s x σ z s (setL x x.2.L.sent) σ { z with x := setL z.x x.2.L.sent } := Mono.box g rfl rfl rfl
  exact ⟨⟨I.toInv0.left M (.refl s) so' sm rfl rfl (known_same I.toInv0.ground M (.inl rfl))
    (lp_seals I.toInv0 M so' rfl rfl rfl fun _ q _ => .inl q) (.of_eq rfl _), I.msgs,
    fun _ _ _ _ q => (I.burns _ _ _ _ q).imp_right (·.grow g), I.warm.grow so g⟩, H.shadow,
    fun P a d => M.pinv I.toInv0.ground (H.procs P a d), H.len⟩

end E2E.AR

import Model.AR.LoopC
/-! The tags that a corruption has turned hot. -/
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
variable {K : Kem1} {c : Cx} {s : RWorld K} {L : AK.LSt K}

theorem lp_loop {J : SB K → Sh K → RW K → Prop} (sm : ∀ x σ z, J x σ z → Same x z) {r : List AK.Await} {S : SB K → Sh K → RW K → Prop} :
    ∀ (l : List AK.Await) x σ z, (∀ e ∈ l, OneTag c s L J e) → J x σ z → x.2.L = L →
      (∀ y σ' v, J y σ' v → Fix x y → (∀ e ∈ l, SentE y e) →
        Tri c (Dm c s) (each (fun e : AK.Await => getBig e.call) r) (sends c.cd c.U c.cap c.nk c.cm L r σ') y v fun _ => S) →
      Tri c (Dm c s) (each (fun e : AK.Await => getBig e.call) (l ++ r)) (sends c.cd c.U c.cap c.nk c.cm L (l ++ r) σ) x z fun _ => S
  | [], x, σ, z, _, j, _, hk => hk x σ z j (.refl x) nofun
  | e :: l, x, σ, z, h, j, eL, hk => by
    have := h e List.mem_cons_self x σ z (fun b => (each (fun e : AK.Await => getBig e.call) (l ++ r)).map (b :: ·))
      (sends c.cd c.U c.cap c.nk c.cm L (l ++ r)) (fun _ => S) j eL fun a y σ' v j' F t =>
      (em_mapD (D := Dm c s) (a :: ·) (lp_loop sm l y σ' v (fun e m => h e (List.mem_cons_of_mem _ m)) j' (F.L.trans eL) fun y' σ₂ v' j₂ F' t' =>
        hk y' σ₂ v' j₂ (F.trans F') fun e' m => (List.mem_cons.1 m).elim (fun q => q ▸ F'.sent t) (t' e')) fun _ _ d => d).mono
        (fun _ _ _ _ ⟨_, _, q⟩ => q) fun _ _ d => d
    unfold keyAt at this
    rw [← (sm x σ z j).dueAt, ← (sm x σ z j).name] at this
    exact this

theorem stLoop (K : Kem1) : StLoop K := fun c s x σ z J => by
  generalize eL : x.2.L = L
  have mem : ∀ {p : AK.Await → Bool} {e}, e ∈ (L.cold.filter fun e => L.hot e.x.2).filter p ↔ (e ∈ L.cold ∧ L.hot e.x.2 = true) ∧ p e = true := by
    intro p e; rw [List.mem_filter, List.mem_filter]
  have rest : ∀ {w e}, e ∈ ((L.cold.filter fun e => L.hot e.x.2).filter (not ∘ fun e => e.l.all fun y => !L.shut y.2)).filter (·.w = w) ↔
      e ∈ L.cold ∧ L.hot e.x.2 = true ∧ ¬ OwnE L e ∧ e.w = w := by
    intro w e; rw [List.mem_filter, mem, ← own_iff]; simp [and_assoc]
  rw [← List.append_nil L.due]
  unfold AK.LSt.due
  rw [List.partition_eq_filter_filter]; dsimp only
  rw [List.append_assoc, List.append_assoc, List.append_assoc]
  refine lp_loop (fun _ _ _ j => j.inv.same) _ x σ z (fun e m => lp_own (mem.1 m).1.1 (mem.1 m).1.2 (own_iff.1 (mem.1 m).2)) J eL
    fun x₁ σ₁ z₁ J₁ F₁ t₁ => ?_
  have e₁ := F₁.L.trans eL
  have u₁ : ∀ e ∈ L.cold, L.hot e.x.2 = true → OwnE L e → SentE x₁ e := fun e a b d => t₁ e (mem.2 ⟨⟨a, b⟩, own_iff.2 d⟩)
  refine lp_loop (fun _ _ _ j => j.inv.same) _ x₁ σ₁ z₁ (fun e m => let ⟨a, b, d, f⟩ := rest.1 m; lp_round a b d f) (J₁.mi (e₁ ▸ u₁)) e₁
    fun x₂ σ₂ z₂ J₂ F₂ t₂ => ?_
  have e₂ := F₂.L.trans e₁
  have u₂ : ∀ e ∈ L.cold, L.hot e.x.2 = true → e.w = some false ∨ OwnE L e → SentE x₂ e := fun e a b d =>
    (Classical.em (OwnE L e)).elim (fun o => F₂.sent (u₁ e a b o)) fun o => t₂ e (rest.2 ⟨a, b, o, d.resolve_right o⟩)
  refine lp_loop (fun _ _ _ j => j.inv.same) _ x₂ σ₂ z₂ (fun e m => let ⟨a, b, d, f⟩ := rest.1 m; lp_disc a b d f)
    (J₂.rinv (by unfold Warm; rw [e₂]; exact u₂)) e₂ fun x₃ σ₃ z₃ J₃ F₃ t₃ => ?_
  have e₃ := F₃.L.trans e₂
  refine lp_loop (fun _ _ _ j => j.inv.same) _ x₃ σ₃ z₃ (fun e m => let ⟨a, b, d, f⟩ := rest.1 m; lp_phase a b d f) J₃ e₃
    fun x₄ σ₄ z₄ J₄ F₄ t₄ => ?_
  have e₄ := F₄.L.trans e₃
  refine Tri.ret ⟨e₄, e₄ ▸ lp_last J₄ fun e a b => ?_⟩
  rw [e₄] at a b
  by_cases o : OwnE L e
  · exact (F₃.trans F₄).sent (u₂ e a b (.inr o))
  · match w : e.w with
    | some false => exact (F₃.trans F₄).sent (u₂ e a b (.inl w))
    | some true => exact F₄.sent (t₃ e (rest.2 ⟨a, b, o, w⟩))
    | none => exact t₄ e (rest.2 ⟨a, b, o, w⟩)

end E2E.AR

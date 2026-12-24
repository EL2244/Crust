import Model.AR.EmW
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
variable {K : Kem1} {c : Cx} {s s' : RWorld K} {x y : SB K} {σ σ' : Sh K} {z z' : RW K} {P Q C : RProc K} {m m' : Inner}
  {hs hs' : List Nat} {ρ ρ' : Rec K} {cur : Option (RProc K)}

noncomputable def regSh (σ : Sh K) (n : KN K) (ρ : Rec K) : Sh K := if (look σ.recs n).isSome then σ else { σ with recs := (n, ρ) :: σ.recs }
theorem regSh_eq (σ : Sh K) (n ρ) : regSh σ n ρ = { σ with recs := (regSh σ n ρ).recs } := by unfold regSh; split <;> rfl
theorem regSh_look (σ : Sh K) (n ρ n') : look (regSh σ n ρ).recs n' = if n = n' ∧ look σ.recs n = none then some ρ else look σ.recs n' := by
  unfold regSh; split <;> rename_i h
  · rw [if_neg fun q => by rw [q.2] at h; cases h]
  · have : look σ.recs n = none := by simpa using h
    simp only [em_look_cons, this, and_true]
theorem regSh_sh (σ : Sh K) (n ρ) : EmSh σ (regSh σ n ρ) :=
  ⟨by rw [regSh_eq], by rw [regSh_eq], fun a r h => by rw [regSh_look, if_neg fun q => by rw [q.1, h] at q; cases q.2]; exact h⟩
theorem em_notFail (h : Sealed c.U x P) : isFail (x.1.name P.sk) = false := by obtain ⟨_, _, e, _⟩ := h.isVk; rw [e]; rfl
theorem em_notPh (h : Sealed c.U x P) : isPh (x.1.name P.sk) = false := by obtain ⟨_, _, e, _⟩ := h.isVk; rw [e]; rfl
theorem em_pend_of (I : Inv0 c cur s x σ z) (g : Grow x y) (so : Sound y) (S : Sent c s y C m hs ρ) (sl : Sealed c.U y C) :
    ∀ d ∈ x.1.pend, d.sk = y.1.name C.sk → d.m = m ∧ d.hs = hs.map y.1.name := fun d hd q => by
  have M : Mono s x σ z s y σ z := em_mono (.refl s) g (.refl σ) (.of rfl)
  have := (I.pend.2 d hd (by rw [q, em_notPh sl])).resolve_left fun w => em_warm (I.base.grow (s' := s) g so rfl) S sl (q ▸ w.1.grow g)
  rw [if_neg (by rw [q, em_notFail sl]; decide)] at this
  obtain ⟨Q, hs₁, r, a, b⟩ := this
  have a' := M.reg I.ground a
  have t := em_sk_eq a'.sealed sl (a'.name.trans q)
  have tw := (I.base.grow (s' := s) g so rfl).twin a'.sent S t.1 t.2
  refine ⟨tw.2.1, b.trans (Eq.trans ?_ tw.2.2.2.2.2.2.1)⟩
  refine List.map_congr_left fun e he => ?_
  obtain ⟨u, co, _, e'⟩ := a.sent.core
  obtain ⟨_, _, _, _, q⟩ := hs_spec I.base co (e' ▸ he)
  exact (g.name (co.seeds_lt e (List.mem_of_getElem? q))).symm
theorem em_reg (L : EmLI c s C m hs ρ x σ z) (S : EmSk s s') (k : Nat) (g : Grow x y) (so : Sound y) (same : Same y z') (R : EmR z y z')
    (sl : Sealed c.U y { C with sk := k }) (nm : y.1.names = x.1.names ++ [y.1.name k]) (hp : NewP x y fun a => Hot y a.1)
    (pd : y.1.pend = x.1.pend ∨ (∀ d ∈ x.1.pend, d.sk ≠ y.1.name k) ∧ ∃ a b, y.1.pend = ⟨y.1.name k, m, hs.map y.1.name, a, b⟩ :: x.1.pend)
    (wt : look y.1.opened (y.1.name k) = none → ∃ e ∈ y.1.pend, e.sk = y.1.name k) (lk : y.1.link = x.1.link)
    (op : ∀ n, (look y.1.opened n).isSome → n.opens = some .seed ∨ n.opens = some .run → (look x.1.opened n).isSome) :
    Inv0 c none s' y (regSh σ (y.1.name k) { ρ with P := { ρ.P with sk := k } }) z' ∧
    Mono s x σ z s' y (regSh σ (y.1.name k) { ρ with P := { ρ.P with sk := k } }) z' ∧
    ∃ Q hs' ρ', Reg c s' y (regSh σ (y.1.name k) { ρ with P := { ρ.P with sk := k } }) (y.1.name k) Q m hs' ρ' := by
  have I := L.inv; have B := I.toInv0.ground
  have nf := em_notFail sl; have np := em_notPh sl
  dsimp only at nf np
  generalize hn : y.1.name k = n at *
  have H := regSh_sh σ n { ρ with P := { ρ.P with sk := k } }
  have lk' := regSh_look σ n { ρ with P := { ρ.P with sk := k } }
  generalize regSh σ n { ρ with P := { ρ.P with sk := k } } = σ' at *
  have M : Mono s x σ z s' y σ' z' := em_mono S.ext g H R
  have B' : Base c s' y := B.toBase.grow g so (by rw [S.rest])
  have S' := (L.sent.grow S.ext g).setSk k
  have A' : Anc σ' { C with sk := k } := M.anc L.anc
  have rg : ∃ Q hs' ρ', Reg c s' y σ' n Q m hs' ρ' := by
    cases q : look σ.recs n with
    | none => exact ⟨_, _, _, S', sl, A', hn, by rw [lk', if_pos ⟨rfl, q⟩]⟩
    | some r =>
      obtain ⟨Q, m₂, hs₂, a⟩ := (I.recs _ _ q).resolve_right fun w => em_warm B' S' sl (by rw [show y.1.name k = n from hn]; exact w.1.grow g)
      have a := M.reg B a
      have := em_sk_eq a.sealed sl (a.name.trans hn.symm)
      exact ⟨Q, hs₂, r, (B'.twin a.sent S' this.1 this.2).2.1 ▸ a⟩
  obtain ⟨Q₁, hs₁, ρ₁, r₁⟩ := rg
  have te := em_sk_eq r₁.sealed sl (r₁.name.trans hn.symm)
  obtain ⟨_, c₁⟩ := r₁.sent.core'; obtain ⟨_, c₂⟩ := S'.core'
  have sm := c₁.same_th so c₂ te.2
  refine ⟨em_left I.toInv0 S g H R same so (fun P m₂ hs₂ ρ₂ h => ?_) (fun a r h => ?_) (fun th i ids l h => ?_) ?_
    (fun a P m₂ hs₂ r h o _ => ?_) (fun th i ids l h => ?_) (fun th i ids l h => ?_) lk (fun a o q _ => .inl (op a o q))
    fun k v h => (hp k v h).imp_right fun q => .inl (.inl q), M, Q₁, hs₁, ρ₁, r₁⟩
  · obtain ⟨_, co⟩ := h.sent.1.core'
    rcases h with h | ⟨e, h, _⟩
    · exact ⟨P, hs₂, ρ₂, .inl (by rw [g.name h.sealed.lt]; exact M.reg B h), rfl, rfl, rfl, rfl, rfl, fun j hj => M.pkName B co hj⟩
    · cases e
      have t := B'.twin r₁.sent ((h.grow S.ext g).setSk k) te.1 te.2
      refine ⟨Q₁, hs₁, ρ₁, .inl (by rw [r₁.name, ← t.2.1]; exact r₁), te.1, te.2, sm.2.1, sm.2.2.2.1, t.2.2.2.2.1, fun j hj => ?_⟩
      have : j ∈ others c.U Q₁ := by unfold others at hj ⊢; rw [sm.2.1, te.1]; exact hj
      exact (t.1.pk j this).trans (M.pkName B co hj)
  · rw [lk'] at h; split at h
    · rename_i q; cases h; exact .inl ⟨_, m, hs, S', sl, A', hn.trans q.1, by rw [lk', if_pos q]⟩
    · exact (I.recs a r h).imp (fun ⟨P, m₂, hs₂, a⟩ => ⟨P, m₂, hs₂, M.reg B a⟩) fun w => ⟨w.1.grow g, w.2⟩
  · rw [nm] at h
    rcases List.mem_append.1 h with h | h
    · exact twSome (M.recs _) (I.vk _ _ _ _ h)
    · rw [List.mem_singleton.1 h, r₁.entry]; rfl
  · exact pd.imp_right fun ⟨no, a, b, e⟩ => ⟨_, Q₁, hs₁, ρ₁, e, nf, no, r₁, (B'.twin r₁.sent S' te.1 te.2).2.2.2.2.2.2.1.symm⟩
  · by_cases e : a = n
    · subst e; exact wt o
    · have en := h.entry; rw [lk', if_neg fun q => e q.1.symm] at en
      have h' := reg_back I.toInv0 M B' h en
      obtain ⟨d, hd, q⟩ := I.waits a P m₂ hs₂ r h' (by
        cases q : look x.1.opened a with
        | none => rfl
        | some t => rw [g.opened _ _ q] at o; cases o) fun q => by
          cases q
          exact e (h.name.symm.trans (((B'.twin h.sent S' rfl rfl).2.2.2.2.2.2.2 h.sealed sl).trans hn))
      exact ⟨d, g.pend d hd, q⟩
  · rw [nm] at h
    exact (List.mem_append.1 h).resolve_right fun q => by rw [← List.mem_singleton.1 q] at nf; cases nf
  · rw [nm] at h
    exact (List.mem_append.1 h).resolve_right fun q => by rw [← List.mem_singleton.1 q] at np; cases np
theorem em_one (L : EmLI c s C m hs ρ x σ z) : ∀ ids u, .vk C.th C.i false ids u ∈ x.1.names →
    look x.1.opened (.vk C.th C.i false ids u) = none → ∃ r : List (Id × KN K),
      r.length = ((peers c.U C.hd C.i C.round).map fun j => (j, C.pk j)).length ∧
      (∀ e ∈ (((peers c.U C.hd C.i C.round).map fun j => (j, C.pk j)).map fun a => (a.1, x.1.name a.2)).zip r, CompN x C.th C.i false e.1 e.2) ∧
      ids = r.map (·.1) ∧ u = r.map (·.2) := fun ids u h no => by
  have I := L.inv
  obtain ⟨ρ', hr⟩ := Option.isSome_iff_exists.1 (I.vk _ _ _ _ h)
  obtain ⟨P, m', hs', r⟩ := (I.recs _ _ hr).resolve_right fun q => by have := I.gone _ h q.1; rw [no] at this; cases this
  obtain ⟨rr, r1, r2, r3⟩ := r.sealed.name
  have nm := r3.symm.trans r.name
  injection nm with n1 n2 _ n4 n5
  obtain ⟨_, c₁⟩ := r.sent.core'; obtain ⟨_, c₂⟩ := L.sent.core'
  have sm := c₁.same_th I.sound c₂ n1
  have tw := (I.toInv0.base.twin r.sent L.sent n2 n1).1
  rw [sm.2.1, n2, sm.2.2.2.1] at r1 r2
  refine ⟨rr, by rw [r1, List.length_map], fun e he => ?_, n4.symm, n5.symm⟩
  rw [List.map_map, List.zip_map_left] at he
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 he
  have := r2 d hd
  have o : d.1 ∈ others c.U P := by
    have := peers_others (P := C) (List.of_mem_zip hd).1
    unfold others at this ⊢; rw [sm.2.1, n2]; exact this
  rw [tw.pk _ o, n1] at this; exact this
structure EmEnd (c : Cx) (s : RWorld K) (x : SB K) (σ : Sh K) (z : RW K) (s' : RWorld K) (C : RProc K) (m : Inner) (hs : List Nat) (ρ : Rec K)
    (y : SB K) (σ' : Sh K) (v : RW K) : Prop where
  inv : Inv c none s' y σ' v
  mono : Mono s x σ z s' y σ' v
  shw : σ'.w = σ.w
  sent : Sent c s' y C m hs ρ
  sealed : Sealed c.U y C
  entry : (look σ'.recs (y.1.name C.sk)).isSome
theorem EmEnd.from {s₀ x₀ σ₀ z₀} (M : Mono s₀ x₀ σ₀ z₀ s x σ z) (hw : σ.w = σ₀.w) {v} (E : EmEnd c s x σ z s' C m hs ρ y σ' v) :
    EmEnd c s₀ x₀ σ₀ z₀ s' C m hs ρ y σ' v := ⟨E.inv, M.trans E.mono, E.shw.trans hw, E.sent, E.sealed, E.entry⟩
theorem em_secret (I : Inv0 c cur s x σ z) (S : Sent c s x C m hs ρ) (A : Anc σ C) : ∀ a ∈ hs, Secret (x.1.name a) := fun _ ha =>
  let ⟨_, b, _⟩ := S.seedOf I A ha; .inr (.inl (b.opens I))
theorem em_seal_open (I : Inv c none s x σ z) (S : Sent c s x C m hs ρ) (A : Anc σ C) (sl : Sealed c.U x C)
    (ho : (look x.1.opened (x.1.name C.sk)).isSome) (en : (look σ.recs (x.1.name C.sk)).isSome) :
    Tri c No (getBytes (.seal C.sk C.th C.i false m hs)) (loc c.cd c.nk c.cm σ (getBytes (.seal C.sk C.th C.i false m hs))) x z
      fun a y a' v => a' = a ∧ EmEnd c s x σ z s C m hs ρ y σ v := by
  have B := I.toInv0.ground
  obtain ⟨ids, l, ev, _⟩ := sl.isVk
  refine (Tri.sealV I.same I.sound C.sk C.th C.i m m m hs ⟨ids, l, ev⟩ (em_secret I.toInv0 S A) I.pend.1
    (em_pend_of I.toInv0 (.refl x) I.sound S sl) rfl (if_neg fun q => by rw [← em_bytes sl, q] at ho; cases ho).symm).mono
    (fun a y a' v ⟨e, st, o⟩ => ?_) fun _ _ d => d
  have M : Mono s x σ z s y σ v := em_mono (.refl s) st.grow (.refl σ) (.of st.right)
  obtain ⟨m₁, hm⟩ := Option.isSome_iff_exists.1 (ev ▸ (I.msgs _ _ _ _).2 (ev ▸ ho))
  obtain ⟨Q, hs₁, ρ₁, r⟩ := (I.true_msg _ _ hm).resolve_right (em_warm B.toBase S sl)
  have t := em_sk_eq r.sealed sl r.name
  obtain ⟨_, c₁⟩ := r.sent.core'; obtain ⟨_, c₂⟩ := S.core'
  have sm := c₁.same_th I.sound c₂ t.2
  have oq : Open c s x σ Q m₁ ρ₁ := ⟨⟨hs₁, r.name ▸ r⟩, r.name ▸ hm⟩
  refine ⟨e, ⟨em_same I.toInv0 st.grow (.refl σ) rfl (.of st.right) st.same st.sound (fun _ _ _ _ _ h => o.names ▸ h)
    (o.pend.elim (·.1) fun q => by rw [q.1] at ho; cases ho) o.link (fun n h _ _ => (o.opened n h).imp_right fun ⟨_, a, ha, cl⟩ => ?_)
    fun k v h => .inl (o.priv ▸ h), fun _ _ _ _ => by rw [o.vk]; exact I.msgs _ _ _ _, 
    fun _ _ _ _ h => (I.burns _ _ _ _ (o.vk .. ▸ h)).imp_right (·.grow st.grow), I.warm.grow I.sound st.grow⟩,
    M, rfl, S.grow M.ext st.grow, M.sealed B c₂ sl, by rw [st.grow.name sl.lt]; exact en⟩
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 ha
  exact ⟨C, m, hs, ρ, Q, m₁, ρ₁, S, A, M.opn B oq, sm.1, t.1, sm.2.1, sm.2.2.2.1, c₁.same_cs I.sound c₂ t.2, d, hd, cl⟩

end E2E.AR

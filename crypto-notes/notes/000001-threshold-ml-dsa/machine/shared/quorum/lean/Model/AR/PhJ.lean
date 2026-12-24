import Model.AR.PsA
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
variable {K : Kem1} {c : Cx} {s : RWorld K} {x y : SB K} {σ σ' : Sh K} {z : RW K} {h t : Nat} {P Q : RProc K} {m : Inner} {ρ : Rec K}
  {P' : Proc} {rid th th' : Y} {cs : List Common} {k : Key} {cm : Common} {κ : Kap} {γ δ : Type} {F : γ → SB K → Prop}
  {S : γ → SB K → δ → RW K → Prop} {T : BP K γ}

theorem pj_meet (p q : Id → Bool) (l : List Id) :
    (l.filter p).length + (l.filter q).length ≤ l.length + (l.filter fun j => p j && q j).length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih => cases e : p a <;> cases f : q a <;> simp only [List.filter_cons, e, f, List.length_cons] <;> simp <;> omega
theorem pj_gap {p q : Id → Bool} {l : List Id} {n : Nat} (a : n ≤ (l.filter p).length) (b : n ≤ (l.filter q).length) :
    2 * n - l.length ≤ (l.filter fun j => p j && q j).length := by have := pj_meet p q l; omega
/-- Two launched requests of one run are equal or have no common item, unless Doom holds: their quorums meet in 2t − w holders. -/
theorem Bound.apart (I : Inv c none s x σ z) (b : Bound c s x σ κ) {κ'} (b' : Bound c s x σ κ') (e : κ'.1 = κ.1) :
    Doom c.U s ∨ κ' = κ ∨ ∀ a ∈ κ.2.2.1, a ∉ κ'.2.2.1 := by
  refine Classical.or_iff_not_imp_left.2 fun nd => Classical.or_iff_not_imp_left.2 fun ne a ha ha' => nd ?_
  obtain ⟨P, th, t, m, L, ps, w, al⟩ := b
  obtain ⟨Q, u, t', m', L', ps', w', al'⟩ := b'
  rw [(ps.task I ps').1 e] at w' al'
  obtain ⟨_, _, ρ, _, a1, -, er, rd, -⟩ := ps.rdy
  obtain ⟨_, co⟩ := a1.core'
  have g := pj_gap w.1 w'.1
  have st : ∀ {κ R th t m j}, PSent c s x σ R κ th t m → a ∈ κ.2.2.1 → j = R.i ∨ Sends c s x σ κ j → .started κ.1 j a th ∈ s.log :=
    fun h ha q => q.elim (fun q => q ▸ h.log.2 a ha) fun ⟨_, _, _, _, r, q⟩ => by rw [← q, h.sign.fn r.sign]; exact r.log.2 a ha
  refine doom_phase (a := a) (th := th) (th' := u) co.static.ok (I.toInv0.opens co (by have := rd.2.1; omega))
    (by unfold Supports; rw [if_pos ps.batch]; exact ⟨(nodup_of_ltL co.static.ok.S_sorted).filter _, List.filter_sublist.subset, g⟩)
    (fun q => ne (by subst q; exact (ps.same I ps').1)) fun j hj => ?_
  obtain ⟨j1, j2⟩ := tw_mem_hon.1 hj
  obtain ⟨j3, j4⟩ := List.mem_filter.1 j1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at j4
  rw [er]
  exact ⟨st ps ha (j4.1.imp_right (al j (tw_mem_hon.2 ⟨j3, j2⟩))), e ▸ st ps' ha' (j4.2.imp_right (al' j (tw_mem_hon.2 ⟨j3, j2⟩)))⟩
theorem pj_codes {R : Par} (ok : R.Ok) (b : R.kind = .batch) {a : Nat} (h : a ∈ R.codes cs) : a < 32 ∨ (1024 ≤ a ∧ a - 1024 < R.nph cs) := by
  unfold Par.codes tab at h
  rcases List.mem_append.1 h with h | h
  · exact .inl ((ok.K_ok b).1 ▸ List.mem_range.1 h)
  · obtain ⟨p, q, rfl⟩ := List.mem_map.1 h
    have := List.mem_range.1 q
    exact .inr ⟨Nat.le_add_right .., by omega⟩
theorem seed_tri {k' : Vec × Sh K → M K δ} (H : RInv c s x σ z) (h : PSent c s x σ P κ th th' m) (b : Bound c s x σ κ)
    (hD : Doom c.U s → Post c T x F)
    (hk : ∀ σ' W, σ' = { σ with said := (κ.1, P.i, .psi κ.2.2.1 (κ.2.2.2.drop 32), m.1.ent) :: σ.said } → RInv c s x σ' (z.pw W) →
      Mono s x σ z s x σ' (z.pw W) → Tri c F T (k' (m.1.ent, σ')) x (z.pw W) S) :
    Tri c F T ((seedOf σ κ P.i).bind k') x z S := by
  have I := H.inv
  by_cases dm : Doom c.U s
  · exact Tri.doom (hD dm)
  obtain ⟨Q, m₁, ρ, P', cm, k, St, er, tw⟩ := ps_partySlot I h
  have q := tw.rest
  have eo : Q.out = P.out ∧ Q.share = P.share ∧ csOf Q = csOf P := by rw [q]; exact ⟨rfl, rfl, rfl⟩
  have sd := fun j w v => said_iff I (St.mem I) (j := j) (w := w) (v := v)
  obtain ⟨sh, -, had⟩ := h.ok
  rw [← tw.eqs.1, ← eo.2.2, ← er] at had
  have kb : (c.U.par Q.hd).kind = .batch := St.batch
  have pn : phNo κ.2.2.1 < (c.U.par Q.hd).nph (csOf Q ++ [cm]) := by
    rw [PA.nph_prefix kb (List.prefix_append _ _) (by rw [St.hcs.2, kH_eq c.U St.batch]; unfold kH; split <;> omega)]
    have l := sh.2.2.2.1
    have mem : κ.2.2.1.getLastD 0 ∈ κ.2.2.1 := (List.mem_cons.1 (List.getLastD_mem_cons (l := κ.2.2.1) (a := 0))).resolve_left (by omega)
    rcases had _ mem with a | ⟨_, _, _, _, -, a⟩
    · exact ((pj_codes St.ok kb a).resolve_left (by omega)).2
    · have := _root_.of_decide_eq_true (List.mem_filter.1 a).2; omega
  have fr : Fresh (z.w.1.Said (σ.num ρ.rid)) κ.2.2.1 (κ.2.2.2.drop 32) := by
    refine ⟨fun j J M v a => ?_, fun a ha l => ?_⟩
    · obtain ⟨κ', b', e1, rfl, rfl⟩ := I.said.psi _ _ _ _ _ ((sd ..).1 a)
      exact ((b.apart I b' (e1.trans er)).resolve_left dm).imp_left fun e => by rw [e]; exact ⟨rfl, rfl⟩
    · rcases had a (List.dropLast_subset _ ha) with d | ⟨j, J, g, u, d, e⟩
      · have := sh.2.2.2.2.2.1 a ha; have := pj_codes St.ok kb d; omega
      · exact ⟨j, J, g, u, (sd ..).2 d, e⟩
  have sp := speaks_psi (u := z.w.2) St.up St.kind St.par St.len ⟨sh, pn, fr⟩
  have ev : form c.E Q.out Q.share.sec (.psi κ.2.2.1 (κ.2.2.2.drop 32)) = m.1.ent := by rw [h.ent, eo.1, eo.2.1]
  rw [St.pi] at sp
  unfold seedOf
  rw [← er, ← tw.eqs.2.1]
  refine speak_tri H St sp (fun _ _ q => by cases q; exact ⟨κ, b, er.symm, rfl, rfl⟩) fun σ' W e H' M' => ?_
  rw [ev] at e ⊢
  exact hk σ' W (by rw [e, er, tw.eqs.2.1]) H' M'
theorem seeds_tri {k' : Sh K → M K δ} {e : Id → Vec} (hD : Doom c.U s → Post c T x F) : ∀ (l : List Id) (σ : Sh K) (z : RW K),
    RInv c s x σ z → Bound c s x σ κ → (∀ j ∈ l, ∃ Q th th' m, PSent c s x σ Q κ th th' m ∧ Q.i = j ∧ e j = m.1.ent) →
    (∀ σ' z', RInv c s x σ' z' → Mono s x σ z s x σ' z' → (∀ j ∈ l, (κ.1, j, .psi κ.2.2.1 (κ.2.2.2.drop 32), e j) ∈ σ'.said) →
      Tri c F T (k' σ') x z' S) → Tri c F T ((seedsOf κ l σ).bind k') x z S
  | [], σ, z, H, _, _, hk => hk σ z H (.refl ..) nofun
  | j :: l, σ, z, H, b, hl, hk => by
    have G := H.inv.toInv0.ground
    obtain ⟨Q, th, th', m, ps, ei, ev⟩ := hl j List.mem_cons_self
    unfold seedsOf
    rw [Ph.bind_assoc, ← ei]
    refine seed_tri H ps b hD fun σ₁ W e₁ H₁ M₁ => seeds_tri (e := e) hD l σ₁ _ H₁ (M₁.bound G b) (fun i q => ?_) fun σ₂ z₂ H₂ M₂ sd =>
      hk σ₂ z₂ H₂ (M₁.trans M₂) fun i q => ?_
    · obtain ⟨R, a, d, u, f, g⟩ := hl i (List.mem_cons_of_mem _ q)
      exact ⟨R, a, d, u, M₁.psent G f, g⟩
    · rcases List.mem_cons.1 q with rfl | q
      · exact M₂.said _ (by rw [e₁, ev, ei]; exact List.mem_cons_self)
      · exact sd i q

end E2E.AR

import Model.AR.PsC
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
variable {K : Kem1} {c : Cx} {s : RWorld K} {x y : SB K} {σ σ' : Sh K} {z : RW K} {h t : Nat} {P Q : RProc K} {rid th th' : Y}
  {cs : List Common} {k : Key} {cm : Common} {φ : RPhase} {γ δ : Type} {F : γ → SB K → Prop} {S : γ → SB K → δ → RW K → Prop}

theorem pi_vtags (e1 : Q.pk = P.pk) (e2 : Q.i = P.i) : vtags Q = vtags P := by
  funext y w G; unfold vtags; rw [e1, e2]
theorem pi_same {α : Type} {l : List α} {h : Nat} {a : α} (e : l[h]? = some a) : l.set h a = l := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 e; exact List.set_getElem_self lt
theorem begin_tri (H : RInv c s x σ z) (cool : Cool x) (hP : s.procs[h]? = some P) (nf : ¬ Corrupted c.U P.p)
    (hd : P.dead = false) (hr : P.rid = some rid) (hc : P.cs = some cs)
    (hk : P.hd.kh = some k) (ms : Bytes) (J : List Nat) (M : Bytes) :
    Tri c (Lost c.U) (rbegin c.U c.E s h P rid cs k ms J M) (sBegin c.cd c.U c.cap c.nk c.cm σ h (eraseP P) rid cs k ms J M) x z (Rel c) := by
  unfold rbegin sBegin
  refine tri_ite (fun _ => Tri.ret ⟨rfl, H⟩) fun ok => ?_
  obtain ⟨kb, len, sh, un, mk⟩ := Classical.not_not.1 ok
  refine rinv_loc H (AllQ.liftB (fun _ => .inl ⟨_, rfl⟩) _) (Post.mu _ _) fun μ y₁ z₁ H₁ mu g₀ _ => ?_
  refine rinv_loc H₁ (AllQ.hashP (.inr ⟨_, rfl⟩)) (Post.hashP _) fun th y₂' z₂' H₂' hth g _ => ?_
  refine rinv_loc H₂' (AllQ.hashP (.inr ⟨_, rfl⟩)) (Post.hashP _) fun th' y₂ z₂ H₂ hth' g' _ => ?_
  have hth := hth.grow g'
  have mu := (mu.grow g).grow g'
  have et : (ms ++ M).take 32 = ms := List.take_left' mk.1
  have ed : (ms ++ M).drop 32 = M := List.drop_left' mk.1
  have nb : ∀ {p : Prop}, (P.cs.getD []).length ≠ (c.U.par P.hd).k + 9 ∨ P.hd.kind ≠ .batch → p := fun e => by
    rw [hc] at e; exact e.elim (fun e => absurd len e) fun e => absurd kb e
  have el : σ.w.log = s.log := by rw [H.shadow]; rfl
  have ep : σ.w.procs[h]? = some (eraseP P) := by rw [H.shadow]; show (s.procs.map eraseP)[h]? = _; rw [List.getElem?_map, hP]; rfl
  let lg : List REv := .begun P.hd rid P.i P.th J (ms ++ M) :: J.map (fun a => .started rid P.i a th) ++ s.log
  let σ₁ : Sh K := { σ with w := { σ.w with log := lg } }
  have H₃ : RInv c { s.put h P with log := lg } y₂ σ₁ z₂ := by
    refine H₂.real (P₂ := P) hP rfl id (fun _ => ⟨rfl, rfl, rfl⟩) lg (fun e he => by simp [lg, he]) (fun e he => ?_)
      (by unfold RWorld.put; rw [pi_same ep]) fun _ => ⟨⟨fun _ a => .inl a, id⟩, fun _ a => .inl a⟩
    simp only [lg, List.cons_append, List.mem_cons, List.mem_append, List.mem_map] at he
    rcases he with rfl | ⟨a, -, rfl⟩ | he
    · exact .inr ⟨nofun, nofun⟩
    · exact .inr ⟨nofun, nofun⟩
    · exact .inl he
  have hP₁ : ({ s.put h P with log := lg } : RWorld K).procs[h]? = some P := List.getElem?_set_self (List.getElem?_eq_some_iff.1 hP).1
  obtain ⟨_, _, _, _, _, He⟩ := here_of H₃ hP₁ nf hd hr hc hk (.inl ⟨kb, len⟩)
  obtain ⟨P₂, m₂, hs₂, ρ₂, b1, b2, b3, b4, b5⟩ := He.rdy
  have ⟨_, _, _, _, _, _, _, eP₂⟩ := b4
  have e2 : P₂.i = P.i ∧ P₂.hd = P.hd ∧ P₂.pk = P.pk ∧ P₂.out = P.out ∧ P₂.share = P.share := by
    rw [eP₂]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨ei, eh, ek, eo, es⟩ := e2
  have e3 : (eraseP P).p = P₂.p ∧ (eraseP P).rk = P₂.rk ∧ (eraseP P).t.tr = P₂.t.tr := by rw [eP₂]; exact ⟨rfl, rfl, rfl⟩
  have tf : tagsFor c.U P th' .wListed (fun _ => form c.E P.out P.share.sec (.psi J M)) = RO.mkTags P₂.pk P₂.i th'
      ((toG c.U P₂ .wListed).map fun e => (e.1, e.2, tval (P₂.at c.U).f e.1 (form c.E P.out P.share.sec (.psi J M)) e.2)) := by
    rw [← tagsFor_eq c.U P₂ th' .wListed (form c.E P.out P.share.sec (.psi J M)) (fun _ => form c.E P.out P.share.sec (.psi J M)) fun _ => rfl]
    unfold tagsFor RProc.at; rw [ei, eh, ek]
  dsimp only
  rw [el, tf]
  refine Tri.bindL (Tri.mkTags H₃.inv.same H₃.inv.sound) fun tg y₃ z₃ ⟨B, _, _, en, tg1, np⟩ => ?_
  have G := H₃.inv.toInv0.ground
  have Mo := B.mono (σ := σ₁) (.refl { s.put h P with log := lg }) σ₁.w List.prefix_rfl []
  obtain ⟨_, co₂⟩ := b1.core'
  have ps : PSent c { s.put h P with log := lg } y₃ σ₁ P₂ (rid, P.th, J, ms ++ M) th th' ({ ent := form c.E P.out P.share.sec (.psi J M) }, tg) := by
    refine ⟨⟨m₂, hs₂, ρ₂, P, b1.grow Mo.ext Mo.grow, Mo.sealed G co₂ b2, b3, Mo.ready G b4 b2.lt, rfl⟩,
      ⟨sh, by dsimp only; rw [et, eh, ei]; exact mk, fun a e => by rw [eh, b5]; exact He.unused a (un a e)⟩,
      ⟨by rw [eh, ei]; exact List.mem_cons_self, fun a e => ?_⟩, hth.grow B.grow, hth'.grow B.grow, by dsimp only; rw [ed, eo, es], tg1⟩
    rw [ei]; exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.2 ⟨a, e, rfl⟩))
  have H₄ : RInv c { s.put h P with log := lg } y₃ σ₁ z₃ := H₃.allow B (np.mono fun a ⟨e, he, ea⟩ => by
    subst ea
    rw [toG_pG ps.batch] at he
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 he
    exact Allowed.aside ⟨P₂, _, _, _, ps, rfl, rfl, hj, rfl⟩)
  let P₃ : Nat → RProc K := fun u => { P with
    unused := P.unused.filter (· ∉ J), psk := P.psk ++ [u], phases := P.phases ++ [{ I := J, ms := ms, M := M, μ := μ, th1 := th, th := th' }] }
  have := ps_tail (Pe := eraseP P) (F := Lost c.U) (S := Rel c) (hh := h) (N := fun u => eraseP (P₃ u)) (G := bound c.U P.hd P.i ms)
    (f := fun vt u a => (.sealed vt [] a, { s.put h (P₃ u) with log := lg })) H₄ ps ⟨ek.symm, ei.symm, eh.symm⟩ e3
    (cool.grow H.inv.sound (((g₀.trans g).trans g').trans B.grow)) (by dsimp only; rw [et, eh, ei])
    (fun d _ _ _ _ => d.mono fun _ a => a) fun vt u a y₅ σ₅ z₅ H₅ M₅ sl => ⟨rfl, ?_⟩
  · rw [pi_vtags ek ei, ek, ei, eh] at this
    exact this
  have g₂ := B.grow.trans M₅.grow
  have R := H₅.real (P₂ := P₃ u) (σ' := { σ₅ with w := σ₅.w.put h (eraseP (P₃ u)) }) hP₁ rfl id nb lg (fun _ a => a)
    (fun _ a => .inl a) (by rw [H₅.shadow]; rfl) fun _ => ⟨⟨fun _ a => .inl (List.mem_filter.1 a).1, fun q => ?_⟩, fun φ e => ?_⟩
  · simpa only [RWorld.put, List.set_set] using R
  · refine ⟨by show (P.psk ++ [u]).length = (P.phases ++ [_]).length; simp [show P.psk.length = P.phases.length from q.1], fun t φ e => ?_⟩
    have ql : P.psk.length = P.phases.length := q.1
    have e : (P.phases ++ [_])[t]? = some φ := e
    show SealedAt y₅ (P₃ u) φ.th1 none (bound c.U P.hd P.i φ.ms) ((P.psk ++ [u]).getD t 0)
    by_cases lt : t < P.phases.length
    · rw [List.getElem?_append_left lt] at e
      have d2 := q.2 t φ e
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (ql ▸ lt), ← List.getD_eq_getElem?_getD]
      exact ⟨d2.1, d2.2, d2.3⟩
    · have l2 := (List.getElem?_eq_some_iff.1 e).1
      have et : t = P.psk.length := by simp at l2; omega
      rw [List.getElem?_append_right (by omega)] at e
      cases List.mem_singleton.1 (List.mem_of_getElem? e)
      rw [et, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      obtain ⟨s1, s2, s3⟩ := sl
      rw [ek, ei] at s2 s3
      exact ⟨s1, s2, s3⟩
  · refine (List.mem_append.1 e).imp id fun e r k' q1 q2 => ?_
    cases List.mem_singleton.1 e; cases hr.symm.trans q1; cases hk.symm.trans q2
    exact ⟨M₅.sends H₄.inv.toInv0.ground ⟨P₂, _, _, _, ps, ei⟩, mk.1, hth.grow g₂, mu.grow g₂, fun _ => hth'.grow g₂, fun e => absurd rfl e⟩

theorem keeps_request (c : Cx) (h : Nat) (ms : Bytes) (J : List Nat) (M : Bytes) : Keeps (K := K) c (.request h ms J M) := fun s x σ z H cool nf => by
  unfold rstep sstep0; dsimp only
  have e : σ.w.procs[h]? = (s.procs[h]?).map eraseP := by rw [H.shadow]; exact List.getElem?_map
  rw [e]
  cases hP : s.procs[h]? with
  | none => exact Tri.ret ⟨rfl, H⟩
  | some P =>
    show Tri c _ (match P.dead, P.rid, P.cs, P.hd.kh with
      | false, some rid, some cs, some k => _ | _, _, _, _ => _) (match P.dead, P.rid, P.cs, P.hd.kh with
      | false, some rid, some cs, some k => _ | _, _, _, _ => _) x z _
    cases hd : P.dead <;> cases hr : P.rid <;> cases hc : P.cs <;> cases hk : P.hd.kh <;>
      first | exact begin_tri H cool hP (nf _ (by show (s.procs[h]?).map _ = _; rw [hP]; rfl)) hd hr hc hk ms J M | exact Tri.ret ⟨rfl, H⟩

end E2E.AR

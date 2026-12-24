import Model.TR.PhP
namespace E2E.TR
set_option linter.unusedSectionVars false
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
variable {K : Kem1} [Tb K] {c : Cx} {s : RWorld K} {x : SB K} {σ : Sh K} {z : RW K} {h : Nat} {P Q : RProc K} {m : Inner} {ρ : Rec K}
  {P' : Proc} {rid nm : Y} {cs : List Common} {k : Key} {cm : Common} {γ δ : Type} {F : γ → SB K → Prop} {S : γ → SB K → δ → RW K → Prop}

def nmAt (φ : RPhase) : Tn := if φ.r = 1 then .wListed else .gv φ.picks
def lenAt (φ : RPhase) : Nat × Nat := if φ.r = 1 then (10, 0) else (φ.picks.length, 0)
theorem echo_lift {A B : At} {tg tn v len y e} (h : A.echo [] tn v len (· = .none) y = .ok e) (e1 : B.G = A.G) (e2 : B.f = A.f) (e3 : B.i = A.i)
    (H : ∀ j ∈ A.G, j ≠ A.i → B.C j = true ∨ (B.link j = true ∧ ⟨B.n, tn, j, B.i, B.th, e j⟩ ∈ tg)) :
    B.echo tg tn v len (· = .none) y = .ok e := by
  obtain ⟨a, b, d, f⟩ := ph_judge.1 h
  unfold At.echo; rw [e1, e3]
  exact ph_judge.2 ⟨a, fun j hj ne => ⟨(b j (e1 ▸ hj) (e3 ▸ ne)).1, f ▸ H j (e1 ▸ hj) (e3 ▸ ne)⟩, by rw [e1, e2]; exact d, f⟩
structure PTook (c : Cx) (s : RWorld K) (x : SB K) (σ : Sh K) (z : RW K) (P : RProc K) (rid : Y) (cs : List Common) (k : Key)
    (φ : RPhase) (pcs : List Common) (a : Common) (prv : Priv) (v : Vec) : Prop where
  len : pcs.length = φ.r ∧ (φ.r = 1 ∨ φ.r = 2)
  pub : PhPub c x σ P.hd k cs (rid, P.th, φ.I, φ.M) φ.μ pcs φ.picks
  sent : PEnt σ (rid, P.th, φ.I, φ.M) P.i φ.r v
  lau : (rid, P.th, φ.I, φ.M) ∈ σ.lau
  beg : ((rid, P.th, φ.I, φ.M), P.i) ∈ σ.beg
  acc : Acc c σ P.hd (rid, P.th, φ.I, φ.M) φ.r a
  takes : (P.at c.U).echo [] (nmAt φ) v (lenAt φ) (· = .none) ⟨a, prv⟩ = .ok a.ents
  tags : ∀ j ∈ (c.U.par P.hd).hon (c.U.par P.hd).S, j ≠ P.i →
    (⟨σ.num rid, nmAt φ, j, P.i, (cs, some (φ.I, φ.M, pcs)), a.ents j⟩ : PTag) ∈ z.w.1.tags

variable {φ : RPhase} {pcs : List Common} {a : Common} {prv : Priv} {v : Vec}
theorem PTook.cases (He : Here c s x σ z P rid cs k Q m ρ P' cm) (T : PTook c s x σ z P rid cs k φ pcs a prv v) :
    ∃ φ', P'.phases[(σ.lau.filter (·.1 = rid)).idxOf (rid, P.th, φ.I, φ.M)]? = some φ' ∧
      (σ.lau.filter (·.1 = ρ.rid))[(σ.lau.filter (·.1 = rid)).idxOf (rid, P.th, φ.I, φ.M)]? = some (rid, P.th, φ.I, φ.M) ∧
      PhIdeal c x σ z Q P' k cs (rid, P.th, φ.I, φ.M) φ' ∧ φ'.μ = φ.μ ∧ (2 ≤ φ.r → φ.picks = φ'.picks) ∧
      (look σ.pm ((rid, P.th, φ.I, φ.M), P.i, φ.r) = none → φ'.cs = pcs ∧ φ'.picks = φ.picks ∧
        (P'.at (wide c.U c.cap) (σ.num ρ.rid) (cs, some (φ'.I, φ'.M, φ'.cs))).echo z.w.1.tags (nmAt φ) φ'.sent (lenAt φ) (· = .none)
          ⟨a, prv⟩ = .ok a.ents) := by
  obtain ⟨q1, q2, -⟩ := He.eqs
  obtain ⟨φ', a', b, d⟩ := He.partySlot.phase T.lau He.hrid.symm
  rw [← He.hcs] at b
  have ok := He.partySlot.ok
  have le : φ.r ≤ φ'.cs.length := by
    have := T.sent; unfold PEnt at this; split at this
    · omega
    · obtain ⟨u, e, -⟩ := this
      have := (b.kept (φ.r - 1)).1 (by rw [q1, e]; rfl); omega
  obtain ⟨p0, p1, p2⟩ := pub_le (q2 ▸ ok) T.pub (q2 ▸ b.pub) (T.len.1 ▸ le)
  refine ⟨φ', a', d, b, p0.symm, T.len.1 ▸ p2, fun no => ?_⟩
  have nk : ¬ φ.r < φ'.cs.length := fun e => by have := (b.kept _).2 e; rw [q1, no] at this; cases this
  have el : φ'.cs.length = φ.r := by omega
  have ec : φ'.cs = pcs := by rw [p1, T.len.1, ← el, List.take_length]
  have u := T.pub; have w := b.pub; rw [ec, q2] at w
  have ep : φ'.picks = φ.picks := by
    by_cases l : 2 ≤ pcs.length
    · exact (p2 l).symm
    · have u := u.hpick; have w := w.hpick; rw [if_neg l] at u w; rw [u, w]
  refine ⟨ec, ep, ?_⟩
  have es : φ'.sent = v := PEnt.fn (el ▸ b.sent) (q1 ▸ T.sent)
  rw [es]
  obtain ⟨eG, ef⟩ := ph_atB (c := c) He.batch
  have pa := ph_at (n := σ.num ρ.rid) He.partySlot.kind He.partySlot.par (cs, some (φ'.I, φ'.M, φ'.cs))
  refine echo_lift T.takes (by rw [pa.2, eG, q2]) (by rw [pa.1, ef, q2]) (He.partySlot.pi.trans q1) fun j hj ne => ?_
  show ((wide c.U c.cap).par P'.hd).C j = true ∨ (P'.link j = true ∧ (⟨_, _, j, P'.i, _, _⟩ : PTag) ∈ _)
  rw [He.partySlot.par, q2, He.partySlot.link, He.partySlot.pi, q1, He.hrid, b.head.1, b.head.2.1, ec]
  cases e : (c.U.par P.hd).C j with
  | true => exact .inl rfl
  | false => exact .inr ⟨rfl, T.tags j (tw_mem_hon.2 ⟨eG ▸ hj, e⟩) ne⟩
theorem ph_snoc {α : Type} {p : List α} {t : Nat} (e : p.length = t) (a d : α) : (p ++ [a]).getD t d = a := by subst e; simp

theorem msg_tri (H : RInv c s x σ z) (He : Here c s x σ z P rid cs k Q m ρ P' cm) (T : PTook c s x σ z P rid cs k φ pcs a prv v)
    (r1 : φ.r = 1) {L} (nx : PhPub c x σ P.hd k cs (rid, P.th, φ.I, φ.M) φ.μ (pcs ++ [a]) L) {T₀ : BP K γ} {k' : Msg × Sh K → M K δ}
    (hk : ∀ u l W, RInv c s x { σ with pm := l } (z.pw W) → Mono s x σ z s x { σ with pm := l } (z.pw W) →
      look l ((rid, P.th, φ.I, φ.M), P.i, φ.r) = some u →
      u.ent = form c.E P.out P.share.sec (.v P.st φ.I (withKits φ.I ((c.U.par P.hd).kits cs φ.I) L)) →
      (∀ j ∈ (c.U.par P.hd).S, j ≠ P.i → (⟨σ.num rid, .gv L, P.i, j, (cs, some (φ.I, φ.M, pcs ++ [a])), u.ent⟩ : PTag) ∈ W.tags) →
      Tri c F T₀ (k' (u, { σ with pm := l })) x (z.pw W) S) :
    Tri c F T₀ ((phaseMsg σ P.i (rid, P.th, φ.I, φ.M) φ.r ⟨a, prv⟩).bind k') x z S := by
  obtain ⟨q1, q2, -, -, q7, q8⟩ := He.eqs
  obtain ⟨φ', a', d, b, h2, -, no⟩ := T.cases He
  have ok := He.partySlot.ok
  have er := He.hrid
  have l0 : pcs.length = 1 := T.len.1.trans r1
  have l1 : (pcs ++ [a]).length = 2 := by simp [l0]
  have h1 : φ'.I = φ.I := b.head.1
  have hM : φ'.M = φ.M := b.head.2.1
  have ad := b.head.2.2.2
  rw [r1] at no hk ⊢
  unfold phaseMsg
  cases e0 : look σ.pm ((rid, P.th, φ.I, φ.M), P.i, 1) with
  | some u =>
    have lt : 1 < φ'.cs.length := (b.kept _).1 (by rw [q1, e0]; rfl)
    obtain ⟨-, p1, p2⟩ := pub_le (q2 ▸ ok) nx (q2 ▸ b.pub) (by omega)
    rw [l1] at p1 p2
    have v1 := (b.vals _ u (q1 ▸ e0)).2.1 rfl
    rw [q7, q8, q2, He.st, h1, ← p2 (Nat.le_refl _)] at v1
    refine hk u σ.pm z.w.1 H (.refl ..) e0 v1 fun j hj ne => ?_
    have := He.partySlot.tag H.inv a' d (He.hcs ▸ b) (r := 2) ⟨lt, Nat.le_refl _⟩ (v := u.ent) ⟨u, q1 ▸ e0, rfl⟩ (q2 ▸ hj) (q1 ▸ ne)
    rw [← p1, q1, q2, ← He.hcs, er] at this
    rw [p2 (Nat.le_refl _)]; exact this
  | none =>
    obtain ⟨o2, o3, tk⟩ := no e0
    have up := He.partySlot.up; rw [← He.hcs] at up
    have eo : z.w.2.1.out (σ.num ρ.rid) P'.i = P.out := by
      rw [He.partySlot.pi, ← q7]; exact He.partySlot.cur.out (by rw [He.partySlot.hcs.1]; nofun)
    have ek : z.w.2.1.key (σ.num ρ.rid) P'.i = P.share := by rw [He.partySlot.pi, ← q8]; exact He.partySlot.cur.key
    have el : φ'.cs.length = 1 := o2 ▸ l0
    have np := nx.hpick
    rw [if_pos (by omega), ph_snoc l0, show cs.getLastD .nil = cm by rw [He.hcs]; simp, ← He.wh.2, ← He.wh.1] at np
    have pr := He.partySlot.par.trans (congrArg c.U.par q2)
    unfold nmAt lenAt at tk; rw [if_pos r1, if_pos r1] at tk
    generalize ev : form c.E P.out P.share.sec (.v P.st φ.I (withKits φ.I ((c.U.par P.hd).kits cs φ.I) L)) = v₁ at hk
    have hD := pdoes_r1 (u := z.w.2) up a' b.len.2 ad He.partySlot.kind pr el tk (L := L)
      (by rw [h1, h2]; exact np _ fun _ _ e => H.inv.same.tau ▸ e) (v := v₁) (by rw [eo, ek, He.st, h1, ev])
    have R := step_ideal H He.partySlot T.lau er.symm (ψ := { φ' with cs := φ'.cs ++ [a], sent := v₁, picks := L }) a' d (q1 ▸ T.beg)
      (u := { ent := v₁ }) (by rw [q1, el]; exact e0) (some (.gv L))
      (fun M => ⟨⟨h1, hM, b.head.2.2.1, M.admits ad⟩, ⟨by simp [el], b.len.2⟩,
        M.phPub (by rw [q2, ← He.hcs]; show PhPub c x σ _ _ _ _ φ'.μ (φ'.cs ++ [a]) L; rw [o2, h2]; exact nx), ?_, fun t => ?_,
        fun t u e' => ?_⟩) fun t ht => ?_
    · rw [Ph.bind_assoc]
      rw [q1, el, ← He.hcs] at R; rw [q1, er] at hD; rw [er] at R
      refine ph_doesM hD ?_
      refine hk _ _ _ R.1 R.2 (if_pos rfl) rfl fun j hj ne => ?_
      refine List.mem_append_left _ ?_
      have := mem_mkTags (c := c) (n := σ.num rid) (th := (cs, some (φ'.I, φ'.M, φ'.cs ++ [a]))) (nm := .gv L)
        (v := fun _ => v₁) He.partySlot.kind pr He.partySlot.link (j := j) hj (by rwa [He.partySlot.pi, q1])
      rw [← h1, ← hM, ← o2, ← q1, ← He.partySlot.pi]; exact this
    · unfold PEnt; rw [if_neg (by simp)]
      exact ⟨_, by show look (_ :: _) _ = _; rw [pm_cons, if_pos (by simp)], rfl⟩
    · show (look (_ :: _) _).isSome ↔ t < (φ'.cs ++ [a]).length
      rw [pm_cons, List.length_append]
      have := b.kept t
      split
      · simp; omega
      · rw [this]; simp; omega
    · have e' : look (_ :: _) _ = _ := e'
      rw [pm_cons] at e'; split at e'
      · rename_i e2; cases e'; rw [← e2, el]
        refine ⟨nofun, fun _ => ?_, nofun⟩
        show v₁ = form _ _ _ (.v _ φ'.I (withKits φ'.I (Par.kits _ _ φ'.I) L))
        rw [q7, q8, q2, He.st, h1, ← He.hcs, ev]
      · have lt := (b.kept t).1 (by rw [e']; rfl)
        exact ⟨(b.vals t u e').1, fun q => by omega, fun q => by omega⟩
    · by_cases le : t ≤ 1
      · refine .inl ⟨by omega, ?_, by show (_, _, (φ'.cs ++ [a]).take t) = _; rw [List.take_append_of_le_length (by omega)]⟩
        match t, le with
        | 0, _ => rfl
        | 1, _ => rfl
      · have e1 : t = 2 := by omega
        exact .inr ⟨by simp [el, e1], by omega, by rw [e1]; rfl, rfl⟩

end E2E.TR

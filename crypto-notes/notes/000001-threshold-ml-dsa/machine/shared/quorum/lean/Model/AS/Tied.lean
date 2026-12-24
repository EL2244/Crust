import Model.AS.Link
/-! The ideal processes of key generations. -/
namespace E2E.AS
open MM Fields Classical Skel E2E E2E.RO E2E.SK E2E.AR E2E.AX
open E2E.SKC (Lb TP Tied1 sdAt)
variable {K : Kem1} {c : Cx} {s : RWorld K} {x : SB K} {σ : Sh K} {z : RW K}

theorem wordAt {U rid hd cs th} (h : Chain x U rid hd cs th) : ∀ (n : Nat) a, cs[n]? = some a → WordAt x U rid hd n a := by
  induction h with
  | first _ _ _ w => intro n a e; cases n <;> simp at e; exact e ▸ w
  | @view cs _ _ _ _ w _ ih =>
    intro n a e
    by_cases l : n < cs.length
    · exact ih n a (List.getElem?_append_left l ▸ e)
    · rw [List.getElem?_append_right (Nat.le_of_not_lt l)] at e
      have : n = cs.length := by
        have := (List.getElem?_eq_some_iff.1 e).1; simp at this; omega
      subst this; simp at e; exact e ▸ w
theorem partySlot_of (H : RInv c s x σ z) {P' : Proc} (hP : P' ∈ z.w.1.procs) (st : Stands c.W z.w.1 P') {n ns} (hr : P'.run = some (n, ns)) (hk : P'.hd.kind = .keygen) :
    ∃ P m ρ, Top c s x σ P m ρ ∧ n = σ.num ρ.rid ∧ Cur c s x σ z P ρ.rid P' ∧ ρ.rid ∉ σ.burnt := by
  have I := H.inv.toInv0
  obtain ⟨h, e⟩ := List.mem_iff_getElem?.1 hP
  obtain ⟨rid, e1⟩ := (I.iproc h P' e).resolve_left fun ⟨_, _, _, a, b, g⟩ => by rw [st _ _ _ a b] at g; cases g
  obtain ⟨Q, P'', tw, qi, e2, al, src⟩ := I.hs _ _ _ e1
  cases e.symm.trans e2
  have nb : rid ∉ σ.burnt := fun b => by
    obtain ⟨Q', _, tw', kb, _⟩ := I.burnt rid b
    obtain ⟨A, _, _, a1, _, a2, a3⟩ := I.two_core tw
    obtain ⟨B, _, _, b1, _, b2, b3⟩ := I.two_core tw'
    have := (a1.same_rid I.sound b1 (a2.trans b2.symm)).1
    have k1 : Q.hd.kind = .keygen := by rw [al.2.1] at hk; exact hk
    rw [a3] at k1; rw [b3] at kb
    have k1 : A.hd.kind = .keygen := k1
    have kb : B.hd.kind = .batch := kb
    rw [this, kb] at k1; cases k1
  obtain ⟨P₀, m₀, ρ₀, o, ox, r1, r2⟩ := src.resolve_left nb
  obtain ⟨P, m, ρ, T, t1, t2⟩ := o.to_top ox
  have er : ρ.rid = rid := t1.trans r1
  obtain ⟨_, P₁, g1, cu⟩ := I.top P m ρ T (er ▸ nb)
  have : σ.proc ρ.rid P.i = h := by unfold Sh.proc; rw [er, t2, r2, e1]; rfl
  rw [this, e] at g1; cases g1
  have := al.2.2.2.2.2.1; rw [hr] at this; cases this
  exact ⟨P, m, ρ, T, by rw [er], cu, er ▸ nb⟩
theorem num_at (H : RInv c s x σ z) {y : Y} (h : y ∈ s.rids) : s.rids[σ.num y]? = some y := by
  unfold Sh.num; rw [H.inv.rids]
  rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem h)]; exact congrArg _ (List.getElem_idxOf _)
/-- The ideal process holds the common parts of its last record. -/
theorem held (H : RInv c s x σ z) {P m ρ P'} (T : Top c s x σ P m ρ) (cu : Cur c s x σ z P ρ.rid P') (kg : P.hd.kind = .keygen) :
    (∀ cs, P'.cs = some cs → csOf P <+: cs ∧ (cs = csOf P ∨ 25 ≤ (csOf P).length)) ∧ (23 ≤ (csOf P).length → P'.cs ≠ none) := by
  have I := H.inv.toInv0
  obtain ⟨hs, rg⟩ := T.1.1
  obtain ⟨u, co⟩ := rg.sent.core'
  by_cases f : (ρ.rid, P.i) ∈ σ.fin
  · obtain ⟨cm, _, g, _⟩ := cu.last f
    obtain ⟨_, Q, m', ρ', T', q1, q2, q3, _⟩ := I.fin _ _ f
    have le := T.2.2 Q m' ρ' T'.1 T'.2.1 q1 q2
    obtain ⟨_, rg'⟩ := T'.1.1
    obtain ⟨_, co'⟩ := rg'.sent.core'
    have eh := (co'.same_rid I.sound co q1).1
    have l27 : lastRound (c.U.par Q.hd) = 27 := by rw [eh]; unfold lastRound; rw [show (c.U.par P.hd).kind = .keygen from kg]
    have := (I.says co).round
    rw [g]
    exact ⟨fun _ e => by cases e; exact ⟨List.prefix_append .., .inr (by omega)⟩, fun _ => nofun⟩
  · rw [(cu.live f).2.1]
    refine ⟨fun cs e => by unfold csOf; rw [e]; exact ⟨List.prefix_rfl, .inl rfl⟩, fun l e => ?_⟩
    have := co.pr.keep.2 e
    unfold csOf at l
    rw [e, Option.getD_none, List.length_map] at l
    have := tw_stop_le (c.U.par P.hd) P.i
    omega
theorem tied_of (H : RInv c s x σ z) {lb : Lb} (hl : ∀ n y, s.rids[n]? = some y → lb n = some y) :
    Tied1 c.W (standing c.W z.w.1) lb fun p => look z.x.1.ro (.pub (.tie p.1 p.2.1 p.2.2)) := by
  intro P' hP n ns cs a b d e
  have I := H.inv.toInv0
  obtain ⟨P, m, ρ, T, en, cu, -⟩ := partySlot_of H (List.mem_filter.1 hP).1 (of_decide_eq_true (List.mem_filter.1 hP).2) a b
  obtain ⟨hs, rg⟩ := T.1.1
  obtain ⟨u, co⟩ := rg.sent.core'
  have sy := I.says co
  have kg : P.hd.kind = .keygen := by rw [cu.alike.2.1] at b; exact b
  have at23 : 24 ≤ (csOf P).length ∧ cs.getD 23 .nil = (csOf P).getD 23 .nil := by
    obtain ⟨⟨l, g⟩, o⟩ := (held H T cu kg).1 cs d
    have l24 : 24 ≤ (csOf P).length := o.elim (fun o => o ▸ e) fun _ => by omega
    exact ⟨l24, by rw [← g, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]⟩
  have ch := sy.chain (fun q => by rw [q] at at23; exact absurd at23.1 (by decide))
  rw [if_neg T.2.1] at ch
  have w := wordAt ch 23 _ (List.getElem?_eq_getElem (by omega))
  unfold WordAt at w
  rw [if_neg (fun q => by rw [kg] at q; cases q.1), if_pos ⟨kg, rfl⟩] at w
  obtain ⟨bs, w1, w2, w3⟩ := w
  have eg : (csOf P).getD 23 .nil = (csOf P)[23]'(by omega) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  refine ⟨ρ.rid, bs, hl _ _ (en ▸ num_at H sy.rid.2.1), w1, fun l v q => ?_, by rw [at23.2, eg]; exact w3⟩
  have ep : c.W.par P'.hd = c.U.par P.hd := by rw [cu.alike.2.1]; exact I.par_eq sy.rid.2.1
  unfold sdAt; dsimp only
  rw [ep, at23.2, eg, I.same.rest]
  exact (bx_filter (fun k => !hidC k) rfl).trans (w2 l v q)
theorem level_of (H : RInv c s x σ z) : Level c.W z.w.1 := by
  intro P' hP n ns cs st a b d e j hj
  have I := H.inv.toInv0
  obtain ⟨P, m, ρ, T, en, cu, nb⟩ := partySlot_of H hP st a b
  by_cases ej : j = P.i
  · exact ⟨P', hP, ns, cs, a, ej ▸ cu.alike.2.2.1, d, List.take_prefix ..⟩
  have kg : P.hd.kind = .keygen := by rw [cu.alike.2.1] at b; exact b
  obtain ⟨⟨l, g⟩, o⟩ := (held H T cu kg).1 cs d
  have l23 : 23 ≤ (csOf P).length := o.elim (fun o => o ▸ e) fun _ => by omega
  have core : ∀ {Q m ρ}, Open c s x σ Q m ρ → ∃ u, Core c s x Q u ρ := fun ⟨⟨_, r⟩, _⟩ => r.sent.core'
  have far : ∀ {Q m ρ i}, Open c s x σ Q m ρ → ρ.x ≠ none → Q.hd.kind = .keygen → 4 ≤ Q.round → i ∈ (c.U.par Q.hd).places → i ≠ Q.i →
      (c.U.par Q.hd).C i = false → ∃ Q' m' ρ', Open c s x σ Q' m' ρ' ∧ ρ'.x ≠ none ∧ ρ'.rid = ρ.rid ∧ Q'.i = i ∧ Q'.round = Q.round :=
    fun o nx k r p ne hc => by
      obtain ⟨Q', m', ρ', o', e1, e2, -⟩ := H.inv.all_open o (.inl r) (by
        rw [peers_eq (by rw [k]; nofun) (by rw [k]; nofun)]; exact List.mem_filter.2 ⟨p, by simpa using ne⟩) hc
      obtain ⟨_, c1⟩ := core o
      obtain ⟨_, c2⟩ := core o'
      have sm := c2.same_th I.sound c1 e2
      exact ⟨Q', m', ρ', o', fun q => nx ((c2.same_sort I.sound c1 sm.1 sm.2.2.2.1).1 q), sm.1, e1, sm.2.2.2.1⟩
  obtain ⟨_, co⟩ := core T.1
  have rd := (I.says co).round
  rw [cu.alike.2.1, I.par_eq (I.says co).rid.2.1] at hj
  obtain ⟨Q, _, ρ', oq, q0, q1, q2, q3⟩ := far T.1 T.2.1 kg (by omega) (List.mem_append_left _ (List.mem_filter.1 hj).1) ej
    (by simpa using (List.mem_filter.1 hj).2)
  obtain ⟨R, _, ρR, TR, t1, t2⟩ := oq.to_top q0
  obtain ⟨_, cr⟩ := core TR.1
  have le := TR.2.2 _ _ _ oq q0 t1.symm t2.symm
  have eh := (cr.same_rid I.sound co (t1.trans q1)).1
  obtain ⟨S, _, _, os, s0, s1, s2, s3⟩ := far (i := P.i) TR.1 TR.2.1 (eh ▸ kg) (by omega) (eh ▸ co.static.place)
    (by rw [t2, q2]; exact Ne.symm ej) (eh ▸ co.static.hon)
  have ge := T.2.2 _ _ _ os s0 (s1.trans (t1.trans q1)) s2
  have ec := cr.same_cs I.sound co (I.open_same TR.1 T.1 TR.2.1 (t1.trans q1) (by omega)).1
  obtain ⟨_, R', g1, cu'⟩ := I.top _ _ _ TR (by rw [t1, q1]; exact nb)
  have hR := held H TR cu' (eh ▸ kg)
  obtain ⟨cs', e'⟩ := Option.ne_none_iff_exists'.1 (hR.2 (ec ▸ l23))
  refine ⟨R', List.mem_of_getElem? g1, _, cs', by rw [en, ← q1, ← t1]; exact cu'.alike.2.2.2.2.2.1, cu'.alike.2.2.1.trans (t2.trans q2), e', ?_⟩
  rw [← g, List.take_append_of_le_length l23]
  exact (List.take_prefix ..).trans (ec ▸ (hR.1 _ e').1)

end E2E.AS

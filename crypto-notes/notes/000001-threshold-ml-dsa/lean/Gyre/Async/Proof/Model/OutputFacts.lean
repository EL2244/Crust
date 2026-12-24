import Gyre.Async.Proof.Model.OutputInvDef

set_option linter.unusedSectionVars false

namespace Gyre.Async

namespace Output

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]

variable {c : Ctx K A P} {σ : State P A} {s : Sid P A}

theorem held_log (h : Inv c σ) {e : Entry P A} (he : σ.Had (.held e)) : σ.Had (.echoed e) ∧ LogOk c σ e := by
  obtain ⟨pid, x, hx, hm⟩ := had_get he
  obtain ⟨⟨w, hw⟩, he2, -⟩ := h.facts pid x hx _ hm
  exact ⟨⟨x, List.mem_of_getElem? hx, he2⟩, h.logs pid x hx w e hw⟩

theorem held_joined (h : Inv c σ) {b : ℕ} {D : Stmts P A} (he : σ.Had (.held (.deal s b D))) : σ.Joined s := by
  obtain ⟨pid, x, hx, hm⟩ := had_get he
  obtain ⟨j, sh, hj⟩ := (h.facts pid x hx _ hm).2.2 s _ rfl
  exact ⟨j, sh, x, List.mem_of_getElem? hx, hj⟩

theorem sig_ack (h : Inv c σ) {p : P} {r : ℕ} {z : Share A} (hs : σ.SignedBy p (.ack s r z)) :
    ∃ x ∈ σ.procs, x.party = p ∧ ∃ j v, positionIn s.hd.target p = some j ∧ Fact.decoded s v ∈ x.mem ∧
      z = c.encryptShare p s j r v := by
  obtain ⟨y, hy, rfl, e⟩ := hs
  obtain ⟨x, hx, e1, h2⟩ := h.sigs y hy
  rw [e] at h2
  obtain ⟨j, v, h3, h4, h6⟩ := h2
  rw [e1] at h3 h6
  exact ⟨x, List.mem_of_getElem? hx, e1, j, v, h3, h4, h6⟩

theorem sig_out (h : Inv c σ) {p : P} {o : Out P A} (hs : σ.SignedBy p (.out o)) :
    ∃ x ∈ σ.procs, x.party = p ∧ SigOk c x (.out o) := by
  obtain ⟨y, hy, rfl, e⟩ := hs
  obtain ⟨x, hx, e1, h2⟩ := h.sigs y hy
  exact ⟨x, List.mem_of_getElem? hx, e1, e ▸ h2⟩

theorem openOk_keygen (h : Ctx.openOk Faults.none s = true) : s.hd.kind = .keygen ↔ s.src = [] := by
  simp only [Ctx.openOk, Faults.none, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2⟩

theorem out_nil (h : s.src = []) : s.out = none := by simp [Sid.out, h]

theorem out_cons {y : Head P × Body P A} {rest : List (Head P × Body P A)} (h : s.src = y :: rest) :
    s.out = some ⟨⟨y.1, rest⟩, y.2⟩ := by simp [Sid.out, h]

theorem fromBlank_of_key {y : A × A} (h : s.key = some y) : s.fromBlank = false := by
  obtain ⟨o, ho, hk⟩ := Option.bind_eq_some_iff.1 h
  simp [Sid.fromBlank, ho, hk]

theorem mkOut_key (acks : Acks A) (cs rho pb : List A) : (c.mkOut Faults.none s acks cs rho pb).body.key =
    if s.fromBlank then some (c.circ.key rho pb) else s.key := by
  simp [Ctx.mkOut, Ctx.newKey, Faults.none]

theorem mkOut_congr {F : Faults} {acks : Acks A} {cs rho pb rho' pb' : List A}
    (h : s.fromBlank = true → rho = rho' ∧ pb = pb') :
    c.mkOut F s acks cs rho pb = c.mkOut F s acks cs rho' pb' := by
  cases hb : s.fromBlank with
  | true => rw [(h hb).1, (h hb).2]
  | false => simp [Ctx.mkOut, Ctx.newKey, hb]

theorem mkOut_isSome (ho : Ctx.openOk Faults.none s = true) (hk : s.hd.kind ≠ .sign) (acks : Acks A)
    (cs rho pb : List A) : (c.mkOut Faults.none s acks cs rho pb).body.key.isSome = true ↔ s.src ≠ [] := by
  rw [mkOut_key]
  cases hsrc : s.src with
  | nil => simp [Sid.fromBlank, Sid.key, out_nil hsrc]
  | cons y rest =>
    have hh : s.hd.kind = .reshare := by
      have := openOk_keygen ho
      cases e : s.hd.kind <;> simp_all
    cases hy : y.2.key <;> simp [Sid.fromBlank, Sid.key, out_cons hsrc, hh, hy]

end Output

end Gyre.Async

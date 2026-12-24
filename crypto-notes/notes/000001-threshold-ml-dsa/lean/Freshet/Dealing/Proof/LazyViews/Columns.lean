import Freshet.Dealing.Proof.LazyViews.Quiet
/-! # Columns and decoding on both sides

A holder's column value at `x_j` differs between the two runs by the free part at `(x_j, x_l)`, which is 0 at a corrupt
receiver. So the values that a party decodes differ by a row, the decoding passes on both sides or on neither, and the
decoded rows differ by the free part. -/
noncomputable section
namespace Freshet.Dealing.LazyViews
open Common ShortLived Classical Finset Function
open scoped ENNReal

variable {G : Setting} {a : Rho × Mat} {τ : Joint G} {κ : Fin G.U} {l : Party G}

theorem columns_core (hG : G.Valid) (j : Party G) (hl : l ∉ G.C) (h : Rel κ τ) (hr : SessReady κ τ) (sL : Synced κ τ.L)
    (sR : Synced κ τ.R.l) :
    Both a τ (lRun (act τ.L.s κ l a (.columns j))) (runO (act τ.R.l.s κ l a (.columns j)))
      fun r r' σ' => Good κ r.1 r'.1 (σ'.setS r.2 r'.2 σ'.VS) := by
  have sp := h.link.same.proc κ l
  have refuse : Both a τ (lRun (pure (none, τ.L.s) : O G (Option (Ask.columns j).Value × State G)))
      (runO (pure (none, τ.R.l.s) : O G (Option (Ask.columns j).Value × State G)))
      fun r r' σ' => Good κ r.1 r'.1 (σ'.setS r.2 r'.2 σ'.VS) := Both.pure (.inr ⟨rfl, h⟩)
  simp only [act, ← sp.deal]
  rcases hd : (τ.L.s.proc κ l).deal with _ | d
  · exact refuse
  simp only [← h.link.same.holdsDeal]
  by_cases hc : τ.L.s.HoldsDeal κ l d ∧ j ∉ d.base
  swap
  · rw [if_neg hc, if_neg hc]; exact refuse
  rw [if_pos hc, if_pos hc]
  have held : heldDeal τ.L.s κ = some d := (heldDeal_iff hG).2 ⟨l, hl, hc.1⟩
  obtain ⟨φ, ρ, w⟩ := h.sessOK hG hr held
  have col := column_shift hG h.link w sL sR hl hd
  by_cases hj : j ∈ G.C
  · rw [if_pos hj, if_pos hj]
    refine Both.pure (.inr ⟨?_, h⟩)
    show some (some _) = some (some _)
    congr 2; funext v k
    rw [col, shift_left _ hj, add_zero]
  rw [if_neg hj, if_neg hj]
  have spj := h.link.same.proc κ j
  have q : Quiet { τ.L.s.proc κ j with
      inbox := update (τ.L.s.proc κ j).inbox l (some fun v k => (τ.L.s.proc κ l).column d v k (G.x j)) }
      (τ.L.s.proc κ j) := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine Both.pure (.inr ⟨rfl, h.putQuiet hG (hr (by simp [held])) ?_ q rfl rfl rfl rfl (fun l' v hl' => ?_) ?_⟩)
  · refine ⟨spj.deal, spj.plan, spj.keys, spj.table, spj.v1, spj.v3, spj.gotC, spj.gotH, fun i => ?_, spj.rows⟩
    by_cases e : i = l
    · subst e; simp
    · simp only [update_of_ne e]; exact spj.inbox i
  · rw [put_field Process.v1 (by rfl)]; exact h.link.votes.v1 l' v hl'
  · refine ⟨d, φ, ρ, w.put rfl q (fun i u u' e e' v k => ?_) (w.rows j)⟩
    by_cases hi : i = l
    · subst hi
      simp only [update_self, Option.some.injEq] at e e'
      rw [← e, ← e']; exact col v k _
    · simp only [update_of_ne hi] at e e'; exact w.inbox j i u u' e e' v k

/-- **Columns.** -/
theorem columnsStep (hG : G.Fit) (hs : SessionStep G) (j : Party G) : AskStep (.columns j) := by
  intro a κ l σ hl h hb
  exact ready_session hs h hb fun σ' r1 r2 => both_act
    (columns_core hG.1 j hl (r1.sync hG.1) (r2.sync κ) (synced_syncL κ _) (synced_syncL κ _))

/-- The values from which party `l` decodes. -/
def decodeVal (p : Process G) (d : Deal G) (l : Party G) (vals : Party G → Fin G.V → Fin 4 → G.F) (j : Party G) :
    Fin G.V → Fin 4 → G.F :=
  if j = l then fun v k => p.column d v k (G.x l) else if j ∈ G.C then vals j else (p.inbox j).getD 0 + vals j

theorem decode_core (hG : G.Valid) (senders : Finset (Party G)) (vals : Party G → Fin G.V → Fin 4 → G.F) (hl : l ∉ G.C)
    (h : Rel κ τ) (hr : SessReady κ τ) (sL : Synced κ τ.L) (sR : Synced κ τ.R.l) :
    Both a τ (lRun (act τ.L.s κ l a (.decode senders vals))) (runO (act τ.R.l.s κ l a (.decode senders vals)))
      fun r r' σ' => Good κ r.1 r'.1 (σ'.setS r.2 r'.2 σ'.VS) := by
  have sp := h.link.same.proc κ l
  have refuse : Both a τ (lRun (pure (none, τ.L.s) : O G (Option (Ask.decode senders vals).Value × State G)))
      (runO (pure (none, τ.R.l.s) : O G (Option (Ask.decode senders vals).Value × State G)))
      fun r r' σ' => Good κ r.1 r'.1 (σ'.setS r.2 r'.2 σ'.VS) := Both.pure (.inr ⟨rfl, h⟩)
  have e1 : ∀ s : State G, act s κ l a (.decode senders vals) = match (s.proc κ l).deal with
      | some d =>
        if s.HoldsDeal κ l d ∧ l ∉ d.base ∧ (s.proc κ l).rows = none ∧ 2 * G.f + 1 ≤ #(insert l senders) ∧
            (∀ j ∈ senders, j ∉ G.C → j ≠ l → ((s.proc κ l).inbox j).isSome) ∧
            ∃ rows : Fin G.V → Fin 4 → Row G, ∀ j ∈ insert l senders, ∀ v k,
              Locks.evalRow (rows v k) (G.x j) = decodeVal (s.proc κ l) d l vals j v k then
          pure (some (), s.put κ l { s.proc κ l with rows := some (Classical.epsilon fun rows : Fin G.V → Fin 4 → Row G =>
            ∀ j ∈ insert l senders, ∀ v k, Locks.evalRow (rows v k) (G.x j) = decodeVal (s.proc κ l) d l vals j v k) })
        else pure (none, s)
      | none => pure (none, s) := fun s => rfl
  rw [e1, e1, ← sp.deal]
  rcases hd : (τ.L.s.proc κ l).deal with _ | d
  · exact refuse
  dsimp only
  by_cases hh : τ.L.s.HoldsDeal κ l d
  swap
  · rw [if_neg fun c => hh c.1, if_neg fun c => hh (h.link.same.holdsDeal.2 c.1)]; exact refuse
  have held : heldDeal τ.L.s κ = some d := (heldDeal_iff hG).2 ⟨l, hl, hh⟩
  obtain ⟨φ, ρ, w⟩ := h.sessOK hG hr held
  have col := column_shift hG h.link w sL sR hl hd
  by_cases hin : ∀ j ∈ senders, j ∉ G.C → j ≠ l → ((τ.L.s.proc κ l).inbox j).isSome
  swap
  · rw [if_neg fun c => hin c.2.2.2.2.1, if_neg fun c => hin fun j h1 h2 h3 => sp.inbox j ▸ c.2.2.2.2.1 j h1 h2 h3]
    exact refuse
  have val : ∀ j ∈ insert l senders, ∀ v k, decodeVal (τ.L.s.proc κ l) d l vals j v k =
      decodeVal (τ.R.l.s.proc κ l) d l vals j v k + Locks.shift G.x G.C (φ v k) (G.x l) (G.x j) := by
    intro j hj v k
    unfold decodeVal
    by_cases e : j = l
    · subst e; simp only [if_true]; exact col v k _
    rw [if_neg e, if_neg e]
    by_cases hC : j ∈ G.C
    · rw [if_pos hC, if_pos hC, shift_right _ hC, add_zero]
    rw [if_neg hC, if_neg hC]
    have i1 := hin j ((mem_insert.1 hj).resolve_left e) hC e
    have i2 := sp.inbox j ▸ i1
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 i1
    obtain ⟨u', hu'⟩ := Option.isSome_iff_exists.1 i2
    simp only [hu, hu', Option.getD_some, Pi.add_apply, w.inbox l j u u' hu hu' v k]
    ring
  choose z hz using fun v k => exists_shiftRow hG (φ v k) (G.x l)
  have rowsN : (τ.L.s.proc κ l).rows = none ↔ (τ.R.l.s.proc κ l).rows = none := by
    rw [← Option.not_isSome_iff_eq_none, ← Option.not_isSome_iff_eq_none, sp.rows]
  have ex : (∃ rows : Fin G.V → Fin 4 → Row G, ∀ j ∈ insert l senders, ∀ v k,
        Locks.evalRow (rows v k) (G.x j) = decodeVal (τ.L.s.proc κ l) d l vals j v k) ↔
      ∃ rows : Fin G.V → Fin 4 → Row G, ∀ j ∈ insert l senders, ∀ v k,
        Locks.evalRow (rows v k) (G.x j) = decodeVal (τ.R.l.s.proc κ l) d l vals j v k := by
    constructor
    · rintro ⟨r, hr⟩
      exact ⟨fun v k => r v k - z v k, fun j hj v k => by rw [Locks.evalRow_sub, hr j hj, hz, val j hj]; ring⟩
    · rintro ⟨r, hr⟩
      exact ⟨fun v k => r v k + z v k, fun j hj v k => by rw [Locks.evalRow_add, hr j hj, hz, val j hj]⟩
  by_cases hc : l ∉ d.base ∧ (τ.L.s.proc κ l).rows = none ∧ 2 * G.f + 1 ≤ #(insert l senders) ∧
      ∃ rows : Fin G.V → Fin 4 → Row G, ∀ j ∈ insert l senders, ∀ v k,
        Locks.evalRow (rows v k) (G.x j) = decodeVal (τ.L.s.proc κ l) d l vals j v k
  swap
  · rw [if_neg fun c => hc ⟨c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.2⟩,
      if_neg fun c => hc ⟨c.2.1, rowsN.2 c.2.2.1, c.2.2.2.1, ex.2 c.2.2.2.2.2⟩]
    exact refuse
  rw [if_pos ⟨hh, hc.1, hc.2.1, hc.2.2.1, hin, hc.2.2.2⟩, if_pos ⟨h.link.same.holdsDeal.1 hh, hc.1, rowsN.1 hc.2.1,
    hc.2.2.1, fun j h1 h2 h3 => sp.inbox j ▸ hin j h1 h2 h3, ex.1 hc.2.2.2⟩]
  have fL := Classical.epsilon_spec hc.2.2.2
  have fR := Classical.epsilon_spec (ex.1 hc.2.2.2)
  generalize (Classical.epsilon fun rows : Fin G.V → Fin 4 → Row G => ∀ j ∈ insert l senders, ∀ v k,
    Locks.evalRow (rows v k) (G.x j) = decodeVal (τ.L.s.proc κ l) d l vals j v k) = rL at fL ⊢
  generalize (Classical.epsilon fun rows : Fin G.V → Fin 4 → Row G => ∀ j ∈ insert l senders, ∀ v k,
    Locks.evalRow (rows v k) (G.x j) = decodeVal (τ.R.l.s.proc κ l) d l vals j v k) = rR at fR ⊢
  have q : Quiet { τ.L.s.proc κ l with rows := some rL } (τ.L.s.proc κ l) := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine Both.pure (.inr ⟨rfl, h.putQuiet hG (hr (by simp [held])) ?_ q rfl rfl rfl rfl (fun l' v hl' => ?_) ?_⟩)
  · exact ⟨sp.deal, sp.plan, sp.keys, sp.table, sp.v1, sp.v3, sp.gotC, sp.gotH, sp.inbox, rfl⟩
  · rw [put_field Process.v1 (by rfl)]; exact h.link.votes.v1 l' v hl'
  · refine ⟨d, φ, ρ, w.put rfl q (w.inbox l) fun r r' e e' v k y => ?_⟩
    obtain rfl : rL = r := Option.some.inj e
    obtain rfl : rR = r' := Option.some.inj e'
    rw [← hz, ← Locks.evalRow_add]
    refine evalRow_eq_of_agree hG (insert l senders) (by have := hc.2.2.1; omega) _ _ (fun j hj => ?_) y
    rw [Locks.evalRow_add, fL j hj, fR j hj, hz, val j hj]

/-- **Decoding.** -/
theorem decodeStep (hG : G.Fit) (hs : SessionStep G) (senders : Finset (Party G)) (vals : Party G → Fin G.V → Fin 4 → G.F) :
    AskStep (.decode senders vals) := by
  intro a κ l σ hl h hb
  exact ready_session hs h hb fun σ' r1 r2 => both_act
    (decode_core hG.1 senders vals hl (r1.sync hG.1) (r2.sync κ) (synced_syncL κ _) (synced_syncL κ _))
end Freshet.Dealing.LazyViews

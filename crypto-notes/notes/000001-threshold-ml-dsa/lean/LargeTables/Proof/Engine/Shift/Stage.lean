import LargeTables.Proof.Engine.Shift.Sums
import LargeTables.Proof.Engine.Shift.Apart
import LargeTables.Proof.Engine.Tests.Lists

/-! Views of parties that have sent under one digest, and the cases of a message. -/
noncomputable section
namespace LargeTables.Engine
open Finset Function Classical Common LargeTables.Setting Program Tests
variable {G : Setting} {C C' : Finset G.H} {X : G.Profile} {z : Pub G} {τ : Log G} {rid : G.Dg} {Pr : G.Program}

theorem view_spec {k j p} (hp : z.past rid j = some p) (hk : k ≤ p.L.taken) :
    ∃ l q, z.past rid l = some q ∧ k ≤ q.L.taken ∧ z.view rid k = (q.L.seen, q.L.formCoins) := by
  have h : ∃ p : Past G, (∃ j, z.past rid j = some p) ∧ k ≤ p.L.taken := ⟨p, ⟨j, hp⟩, hk⟩
  obtain ⟨⟨l, a⟩, b⟩ := h.choose_spec
  exact ⟨l, _, a, b, dif_pos h⟩
theorem past_honest (F : Facts C X z τ) {j p} (hp : z.past rid j = some p) : j ∉ C := let ⟨_, _, _, _, ok, _⟩ := past_ok F hp; ok.honest
theorem seenAt_eq {j p} (hp : z.past rid j = some p) : z.seenAt rid j = p.L.seen := by simp [Pub.seenAt, hp]
theorem openedAt_eq {j p} (hp : z.past rid j = some p) : z.openedAt rid j = p.L.opened := by simp [Pub.openedAt, hp]
/-- Where all have sent under one digest, all hold one view. -/
theorem full_view (F : Facts C X z τ) {k i j l p q} (full : z.Full C rid k i) (hp : z.past rid j = some p) (hq : z.past rid l = some q)
    (hi : i ≤ pubs p.L.prog k) : k ≤ p.L.taken ∧ k ≤ q.L.taken ∧ q.digest i = p.digest i ∧ p.L.seen.take i = q.L.seen.take i := by
  obtain ⟨g, all⟩ := full
  obtain ⟨p', a, b, c⟩ := all j (past_honest F hp)
  obtain ⟨q', a', b', c'⟩ := all l (past_honest F hq)
  cases hp.symm.trans a; cases hq.symm.trans a'
  exact ⟨b, b', c'.trans c.symm, (same_view F hp hq b b' hi (F.one rid j l _ _ hp hq) (c'.trans c.symm)).1⟩
/-- All parties past the second echo hold one digest there. -/
theorem echoed (F : Facts C X z τ) (K : Kept C z τ) {j l p q} (hp : z.past rid j = some p) (hq : z.past rid l = some q) (hk : p.L.levels < p.L.taken) :
    q.digest (p.L.prog.height + 1) = p.digest (p.L.prog.height + 1) := by
  by_cases e : l = j
  · subst e; cases hp.symm.trans hq; rfl
  obtain ⟨n, a, -, h2, ok, r⟩ := past_ok F hp
  obtain ⟨m, hm⟩ : ∃ m, (z.said j n)[p.L.levels + 1]? = some m := ⟨_, List.getElem?_eq_getElem (by rw [ok.said]; omega)⟩
  obtain ⟨S, he⟩ := F.sends j n p a _ m h2 hm
  obtain ⟨run, B, -⟩ := F.peeks _ he j _ S rfl
  obtain ⟨q', hq', le, d⟩ := (K.tight _ he j _ run).1 (Nat.lt_succ_self _) l (past_honest F hq) e
  obtain ⟨q'', a', -, eq, -⟩ := B l q' hq'
  cases (show z.past rid l = some q'' from r ▸ a').symm.trans hq
  have one := F.one rid j l _ _ hp hq
  rw [upto_digest p (by show _ ≤ pubs _ (_ + 1 + _ + 1); rw [pubs_one]; rfl)] at d
  rw [eq, upto_digest q (by
    rw [← one]; exact (pubs_levels p.L.prog).ge.trans (pubs_mono _ le))] at d
  exact d
theorem view_coins (F : Facts C X z τ) (K : Kept C z τ) {j p} (hp : z.past rid j = some p) (hk : p.L.levels < p.L.taken) :
    (z.view rid (p.L.levels + 1)).2 = p.L.formCoins := by
  obtain ⟨l, q, hq, le, e⟩ := view_spec hp hk
  have one := F.one rid j l _ _ hp hq
  obtain ⟨_, _, -, -, ok, -⟩ := past_ok F hp
  obtain ⟨_, _, -, -, ok', -⟩ := past_ok F hq
  have a := ok.form hk
  have b := ok'.form (by unfold Live.levels at *; rw [← one]; omega)
  rw [← one, echoed F K hp hq hk, a] at b
  rw [e]; exact (Option.some.inj b).symm
theorem levelTerm_take {ρ} (j : G.H) (y : G.Pts) (v : G.Seen) {n i : ℕ} (hi : i < n) (m : Fin 14) : Pr.levelTerm j y (v.take n) i ρ m = Pr.levelTerm j y v i ρ m := by
  simp only [levelTerm, folded_take Pr ρ y v i hi]
theorem levelTerm_view {ρ} (j : G.H) (y : G.Pts) {v v' : G.Seen} {i : ℕ} (h : v.take (i + 1) = v'.take (i + 1)) (m : Fin 14) :
    Pr.levelTerm j y v i ρ m = Pr.levelTerm j y v' i ρ m := by rw [← levelTerm_take j y v i.lt_succ_self, h, levelTerm_take j y v' i.lt_succ_self]
theorem blindTerm_take {ρ} (hρ : ρ ∈ Pr.rings) (j : G.H) (y : G.Pts) (v : G.Seen) {n : ℕ} (hn : Pr.height < n) (o) :
    Pr.blindTerm j y (v.take n) o ρ = Pr.blindTerm j y v o ρ := by
  simp only [blindTerm, final, folded_take Pr ρ y v _ ((length_le_height hρ).trans_lt hn)]
theorem opened_view {p q : Past G} (one : p.L.prog = q.L.prog) (h : p.L.seen.take (p.L.prog.height + 2) = q.L.seen.take (p.L.prog.height + 2)) :
    p.L.opened = q.L.opened := by
  have := congrArg (·[p.L.prog.height + 1]?) h
  simp only [List.getElem?_take, Nat.lt_succ_self, if_true] at this
  simp only [Live.opened, ← one, this]

theorem padded_eval {ι : Type} {γ : ι → Type} [∀ i, AddCommGroup (γ i)] (j : G.H) (π : Sym2 G.H → (i : ι) → γ i) (i : ι) :
    padded j (π · i) = padded j π i := padded_map (Pi.evalAddMonoidHom γ i) j π
/-- The pads under a digest cancel the change of a sender. -/
theorem padded_spare {β : Type} [AddCommGroup β] {k i : ℕ} {g : G.Dg} {j l₁ : G.H} (a : G.H → β) (hj : j ∉ C) (h₁ : l₁ ∉ C) (sent : z.Sent rid k i g j)
    (h : (∀ l ∉ C, z.Sent rid k i g l) → j ≠ l₁ ∨ ∑ l ∈ Cᶜ, a l = 0) :
    padded j (solve C (spare C z rid k i g l₁) fun l => if z.Sent rid k i g l then a l else 0) = -a j := by
  unfold spare; split_ifs with c
  · rw [padded_solve (l₀ := c.choose) hj fun e => c.choose_spec.2 (by rw [← e]; exact sent), if_pos sent]
  · have all : ∀ l ∉ C, z.Sent rid k i g l := fun l hl => by_contra fun n => c ⟨l, hl, n⟩
    rcases h all with ne | zero
    · rw [padded_solve hj ne, if_pos sent]
    · rw [padded_solve_all h₁ hj ((sum_congr rfl fun l hl => if_pos (all l (mem_compl.1 hl))).trans zero), if_pos sent]
theorem padded_closer {β : Type} [AddCommGroup β] {k i : ℕ} {g : G.Dg} {l₁ : G.H} (a : G.H → β) (all : ∀ l ∉ C, z.Sent rid k i g l) :
    padded l₁ (solve C (spare C z rid k i g l₁) fun l => if z.Sent rid k i g l then a l else 0) = ∑ l ∈ Cᶜ.erase l₁, a l := by
  rw [spare, dif_neg fun ⟨l, hl, n⟩ => n (all l hl), padded_solve_self]
  exact sum_congr rfl fun l hl => if_pos (all l (mem_compl.1 (mem_of_mem_erase hl)))
theorem trail_le (F : Facts C X z τ) {j p} (hp : z.past rid j = some p) {k : ℕ} (hk : k ≤ p.L.taken) : pubs p.L.prog k ≤ p.trail.length := by
  obtain ⟨_, _, -, -, ok, -⟩ := past_ok F hp
  rw [ok.shape.2.2.1, ok.shape.2.1]; exact pubs_mono _ hk
theorem pubs_level (P : G.Program) {i : ℕ} (hi : i ≤ P.height) : pubs P (P.depth + 1 + i) = i + 1 := by unfold pubs; split_ifs <;> omega
theorem last_point {j p} (hp : z.past rid j = some p) (a : Bool) (t : G.Table) :
    (z.last rid Pr).points C C' a t j = (p.as C' a j).points ((z.last rid Pr).table C C' t) j := by
  simp only [Snap.points, Pub.last, hp, Option.map_some, Option.getD_some]

section Cases
variable {L : G.Live} (t : G.Table) (j : G.H)
theorem message_deal (h : L.taken = 0) : L.message t j = .deal (fun l => if l = j then 0 else t.mac 0 L.rid j l) (L.prog.list L.rid j (t.deal L.rid, L.priv)) := by
  simp only [Live.message]; rw [if_pos (by omega)]
theorem message_places (h : L.taken ≠ 0) (h' : L.taken + 1 ≤ L.prog.depth) : L.message t j =
    .places (if L.taken + 1 = 2 then fun l => if l = j then 0 else t.mac 1 L.rid j l else 0) (L.prog.veiled (L.drafts t j) (L.points t j) (L.taken + 1))
      (fun ρ v => ((L.prog.valued j (L.drafts t j) (L.points t j) (L.taken + 1) ρ v).map (· + padded j (t.pad L.rid · ρ v))).getD 0)
      (L.prog.lifted (L.drafts t j) (L.points t j) (L.taken + 1)) := by
  simp only [Live.message]; rw [if_neg (by omega), if_pos h']
theorem message_note (h : L.taken ≠ 0) (h' : L.taken = L.prog.depth) : L.message t j = .note L.note := by
  simp only [Live.message]; rw [if_neg (by omega), if_neg (by omega), if_pos h']
theorem message_level {i : ℕ} (h : L.taken = L.prog.depth + 1 + i) (hi : i < L.prog.height) : L.message t j = .level fun ρ m =>
    if h : i < G.top then ((L.prog.levelTerm j (L.points t j) L.seen i ρ m).map (· + padded j (t.level L.now · ⟨i, h⟩ ρ m))).getD 0 else 0 := by
  have e : L.levels = L.prog.depth + 1 + L.prog.height := rfl
  simp only [Live.message]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  simp only [show L.taken - L.prog.depth - 1 = i by omega]
theorem message_echo (h : L.taken = L.levels) : L.message t j = .echo fun l => if l = j then 0 else t.mac 2 L.now j l := by
  have e : L.levels = L.prog.depth + 1 + L.prog.height := rfl
  simp only [Live.message]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h]
theorem message_blind (h : L.taken = L.levels + 2) : L.message t j = .blind fun ρ =>
    if ρ ∈ L.prog.rings then L.prog.blindTerm j (L.points t j) L.seen L.opened ρ + padded j (t.blind L.now · ρ) else 0 := by
  have e : L.levels = L.prog.depth + 1 + L.prog.height := rfl
  simp only [Live.message]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h]
end Cases
section As
variable (p : Past G) (a : Bool) (j : G.H)
theorem as_taken : (p.as C' a j).taken = p.L.taken := by cases a <;> rfl
theorem as_seen : (p.as C' a j).seen = p.L.seen := by cases a <;> rfl
theorem as_note : (p.as C' a j).note = p.L.note := by cases a <;> rfl
theorem as_coins : (p.as C' a j).formCoins = p.L.formCoins := by cases a <;> rfl
theorem as_levels : (p.as C' a j).levels = p.L.levels := by cases a <;> rfl
theorem as_opened : (p.as C' a j).opened = p.L.opened := by cases a <;> rfl
theorem as_upto_priv (k : ℕ) : ((p.upto k).as C' a j).priv = (p.as C' a j).priv := by cases a <;> rfl
theorem as_upto_drafts (k : ℕ) (t : G.Table) : ((p.upto k).as C' a j).drafts t j = (p.as C' a j).drafts t j := by cases a <;> rfl
/-- The points after k replies are the last ones on the wires that stand by then. -/
theorem upto_stands (g : p.L.prog.Good) (k : ℕ) (hk : 1 ≤ k) (t : G.Table) : On (p.L.prog.Stands k) (((p.upto k).as C' a j).points t j) ((p.as C' a j).points t j) := by
  have key (d : G.Drafts) (y) : On (p.L.prog.Stands k) (p.L.prog.points j d y fun ρ x => if p.L.prog.slice x ≤ k then p.L.slices ρ x else 0)
      (p.L.prog.points j d y p.L.slices) := by
    intro ρ x hx
    cases x with
    | prog x =>
      have hx : p.L.prog.round x ≤ k := hx
      unfold Program.round at hx
      simp only [points]
      split <;> try rfl
      · rename_i ρ' l h e
        rw [e] at hx
        rw [if_pos (by simp only [Program.slice]; split_ifs <;> omega), if_pos (show p.L.prog.slice (.root l) ≤ k from hx)]
      · rw [if_pos]
        simp only [Program.slice]
        split <;> simp_all
    | _ => simp only [points, if_pos hx.2]
  cases a
  exacts [key _ _, key _ _]
end As

end LargeTables.Engine

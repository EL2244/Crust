import LargeTables.Proof.Engine.Move.Order
import LargeTables.Proof.Engine.Shift.Defs

/-! The party that completes Blind on a name. -/
noncomputable section
namespace LargeTables.Engine.Swap
open Finset Function Classical Common LargeTables.Setting Tests
variable {G : Setting} {C C' : Finset G.H} {X : G.Profile} {z : Pub G} {τ : Log G} {η : ℝ}

/-- The entry completes Blind on the name. -/
def Closes (C : Finset G.H) (τ : Log G) (rid : G.Dg) (j : G.H) : Prop := ∃ p S m, ⟨.send j p S, m⟩ ∈ τ ∧ p.L.rid = rid ∧ S.Completes C j p
theorem exists_honest (g : Given G C C' X η) : ∃ l, l ∉ C := by
  obtain ⟨l, hl⟩ := card_pos.1 (Nat.zero_lt_of_lt (honest_lt g)); exact ⟨l, mem_compl.1 hl⟩
theorem exists_closer (hF : StepFacts) (g : Given G C C' X η) (reach : Reach C C' X z τ) (good : z.Good) {rid j p} (hp : z.past rid j = some p)
    (full : z.Full C rid (p.L.levels + 2) (p.L.prog.height + 2)) : ∃ l, Closes C τ rid l := by
  suffices ∀ (P : G.Program), (∀ l q, z.past rid l = some q → q.L.prog = P) → z.Full C rid (P.depth + 1 + P.height + 2) (P.height + 2) → ∃ l, Closes C τ rid l from
    this _ (fun l q hq => (hF G C C' X η g z τ reach good.1).one rid l j q p hq hp) full
  clear full hp
  intro P
  induction reach with
  | start => obtain ⟨l, hl⟩ := exists_honest g; rintro - ⟨d, h⟩; simpa [Pub.Sent, Pub.past] using h l hl
  | @step s τ c r τ' w path ih =>
    rintro one ⟨d, h⟩
    have st := step_of_path path
    have g₀ := st.grows.good good
    have F := hF G C C' X η g _ _ w g₀.1
    have F' := hF G C C' X η g _ _ (.step c w path) good.1
    have mv := move w F F' good st
    have one' (l q) (hq : s.past rid l = some q) : q.L.prog = P := by
      obtain ⟨q', a, le⟩ := (mv.grows F).past rid l q hq
      rw [← one l q' a, le.prog]
    by_cases old : ∀ l ∉ C, s.Sent rid (P.depth + 1 + P.height + 2) (P.height + 2) d l
    · obtain ⟨l, p, S, m, a, b⟩ := ih g₀ one' ⟨d, old⟩
      exact ⟨l, p, S, m, mv.sub a, b⟩
    push Not at old
    obtain ⟨l, hl, no⟩ := old
    obtain ⟨q, hq, k, dq⟩ := h l hl
    have lv : q.L.levels = P.depth + 1 + P.height := by rw [Live.levels, one l q hq]
    rcases mv.back hq with zero | same | ⟨p, e, b, old, -, -, -, le, tk, -, -, snd⟩
    · omega
    · exact absurd ⟨q, same, k, dq⟩ no
    have tq : q.L.taken = P.depth + 1 + P.height + 2 := by
      by_contra ne
      refine no ⟨p, old, by omega, ?_⟩
      rw [← dq, le_digest le]
      rw [one' l p old]; exact (pubs_two P).ge.trans (pubs_mono P (by omega))
    obtain ⟨m, hm⟩ := snd (by omega)
    obtain ⟨-, -, -, -, -, rq⟩ := past_ok F' hq
    refine ⟨l, q, _, m, hm, rq, by omega, fun l' a _ => ?_⟩
    obtain ⟨q', hq', k', dq'⟩ := h l' a
    exact ⟨q', by rw [snap_runs F' hq]; exact hq', by omega, by rw [one l q hq, dq', dq]⟩
/-- An entry that completes Blind makes it full in the last state. -/
theorem full_of_completes (F : Facts C X z τ) {j p S m} (h : ⟨.send j p S, m⟩ ∈ τ) (c : S.Completes C j p) :
    z.Full C p.L.rid (p.L.levels + 2) (p.L.prog.height + 2) := by
  obtain ⟨own, B, -⟩ := F.peeks _ h j p S rfl
  obtain ⟨p₀, hp₀, -, e₀, -⟩ := B j p own
  have key (l q) (hq : S.runs l = some q) (k : p.L.levels + 2 ≤ q.L.taken) (d : q.digest (p.L.prog.height + 2) = p.digest (p.L.prog.height + 2)) :
      z.Sent p.L.rid (p.L.levels + 2) (p.L.prog.height + 2) (p.digest (p.L.prog.height + 2)) l := by
    obtain ⟨q', hq', le, e, -⟩ := B l q hq
    have one : q'.L.prog = p.L.prog := (F.one _ l j q' p₀ hq' hp₀).trans (by rw [e₀]; rfl)
    refine ⟨q', hq', k.trans le, ?_⟩
    rw [← d, e, upto_digest]
    rw [one]; exact (pubs_two _).ge.trans (pubs_mono _ k)
  refine ⟨p.digest (p.L.prog.height + 2), fun l hl => ?_⟩
  by_cases e : l = j
  · subst e; exact key l p own c.1.ge rfl
  · obtain ⟨q, hq, k, d⟩ := c.2 l hl e; exact key l q hq k d
variable (τ) in
/-- The party that completes Blind, or some honest party. -/
def closer (g : Given G C C' X η) (rid : G.Dg) : G.H := if h : ∃ l, Closes C τ rid l then h.choose else (exists_honest g).choose
theorem closer_honest (g : Given G C C' X η) (F : Facts C X z τ) (rid : G.Dg) : closer τ g rid ∉ C := by
  unfold closer; split_ifs with h
  · obtain ⟨p, S, m, a, -⟩ := h.choose_spec
    obtain ⟨own, B, -⟩ := F.peeks _ a _ p S rfl
    obtain ⟨p', hp', -⟩ := B _ p own
    obtain ⟨_, _, -, -, ok, -⟩ := past_ok F hp'
    exact ok.honest
  · exact (exists_honest g).choose_spec
theorem closer_eq (g : Given G C C' X η) (F : Facts C X z τ) (P : Move.Prior τ) {rid j} (h : Closes C τ rid j) : closer τ g rid = j := by
  rw [closer, dif_pos ⟨j, h⟩]
  obtain ⟨p, S, m, a, r, c⟩ := h
  obtain ⟨p', S', m', a', r', c'⟩ := Exists.choose_spec (⟨j, p, S, m, a, r, c⟩ : ∃ l, Closes C τ rid l)
  exact Move.completes_once F P a' a (r'.trans r.symm) c' c
theorem closer_closes (g : Given G C C' X η) {rid} (h : ∃ l, Closes C τ rid l) : Closes C τ rid (closer τ g rid) := by rw [closer, dif_pos h]; exact h.choose_spec
end LargeTables.Engine.Swap

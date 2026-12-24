import Whiteout.Witness.Settings
/-! # A run through the game, and what counts as a win after it -/
noncomputable section
namespace Whiteout.Witness
open Common Classical Finset

/-- One party, at the small budget. -/
def alone : Setting 1 := ⟨frugal, 1, 0, 270000, ∅⟩
def one : Class 1 := ⟨1, by decide⟩
/-- The session on the digest 0 for the commitment `d`. -/
def session (d : Seed) : Session 1 := ((0, one, 0), univ, fun _ => d)
/-- It leads the party through commit, reveal and response on the digest 0, and then forges on `μ` as `forger` does. -/
def runner (μ : Dig) (A : Mat) : Adversary 1 where
  next t _ log := match log with
    | [] => .commit 0 one
    | [(_, .digest d)] => .reveal 0 (session d)
    | [(_, .opening o), (_, .digest d)] => .respond 0 (session d) fun _ => o
    | _ => .hashH (μ, recomputed A (rule 1 A) t (0, 0, fun _ => false))
  out _ _ log := match log with
    | (_, .digest x) :: _ => (μ, x, 0, fun _ => false)
    | _ => (μ, 0, 0, fun _ => false)
/-- **Each move is answered, and an opening excuses its own digest alone.** On all tables and draws the party commits, opens and responds, its ledger holds the
challenge, and under the rule with one challenge the forgery counts exactly if its digest is another one. -/
def Runs : Prop := alone.Valid ∧ ∀ μ A E, ∀ x ∈ (play alone A (rule 1 A) E (runner μ A) 4).support,
  (∃ d o z, (.reveal 0 (session d), .opening o) ∈ x.log ∧ (.respond 0 (session d) fun _ => o, .response z) ∈ x.log ∧
    x.ledger 0 (session d) = .settled spread) ∧
  (Wins A (rule 1 A) E x.log ((runner μ A).out E.t (seen alone E) x.log) ↔ μ ≠ 0)

theorem room_alone (d) : alone.Room (fun _ => .none) (session d) := fun j => by
  simp only [Setting.charge, sum_const_zero, show (session d).cls.val = 1 from rfl, show #(session d).signers = 1 from rfl]
  decide +kernel
theorem runs : Runs := by
  refine ⟨⟨by simp [alone], by decide, by decide, by decide, by decide, by decide⟩, fun μ A E x hx => ?_⟩
  simp only [play, pure_bind] at hx
  obtain ⟨x₃, h₃, hx⟩ := (PMF.mem_support_bind_iff ..).1 hx
  obtain ⟨x₂, h₂, h₃⟩ := (PMF.mem_support_bind_iff ..).1 h₃
  obtain ⟨x₁, h₁, h₂⟩ := (PMF.mem_support_bind_iff ..).1 h₂
  have no : (0 : Fin 1) ∉ alone.corrupt := Finset.notMem_empty _
  simp only [runner, answer, if_neg no] at h₁
  obtain ⟨r, -, h₁⟩ := (PMF.mem_support_bind_iff ..).1 h₁
  obtain rfl := (PMF.mem_support_pure_iff ..).1 h₁
  generalize hd : E.G (0, one, alone.cut one (image A r)) = d at *
  have e (y) : put (fun (_ : Fin 1) (_ : Seed) => (none : Option (Class 1 × Pair))) 0 d y 0 ((session d).digests 0) = y := by simp [put, session]
  simp only [runner, answer, e] at h₂
  rw [if_pos ⟨rfl, no, mem_univ _, ⟨le_rfl, le_rfl⟩, room_alone d⟩] at h₂
  obtain rfl := (PMF.mem_support_pure_iff ..).1 h₂
  have e' (y) : put (fun (_ : Fin 1) (_ : Session 1) => (none : Option Pair)) 0 (session d) y 0 (session d) = y := by simp [put]
  simp only [runner, answer, e', picks] at h₃
  rw [if_pos fun j _ => by rw [Subsingleton.elim j 0]; exact hd] at h₃
  obtain rfl := (PMF.mem_support_pure_iff ..).1 h₃
  simp only [runner, answer] at hx
  obtain rfl := (PMF.mem_support_pure_iff ..).1 hx
  refine ⟨⟨d, _, _, .tail _ (.tail _ (.head _)), .tail _ (.head _), by simp [put]⟩, fun h c => h.2.2 0 (session d) _ (.tail _ (.tail _ (.head _))) c.symm,
    fun h => ⟨?_, rfl, fun i s o hm => ?_⟩⟩
  · show size (centred (0 : Vec 5 Fq)) < _
    rw [show centred (0 : Vec 5 Fq) = 0 from funext fun _ => ZMod.valMinAbs_zero _]
    exact lt_of_le_of_lt (Ladder.size_le_iff.2 fun _ => le_rfl) (by norm_num)
  · simp only [List.mem_cons, Prod.mk.injEq, reduceCtorEq, false_and, false_or, List.not_mem_nil, or_false, Query.reveal.injEq] at hm
    rw [hm.1.2]; exact h.symm
end Whiteout.Witness

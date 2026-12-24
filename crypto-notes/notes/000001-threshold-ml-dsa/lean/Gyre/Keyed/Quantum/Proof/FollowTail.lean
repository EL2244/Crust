import Gyre.Keyed.Quantum.Proof.FollowTestCore
import Gyre.Keyed.Quantum.Proof.FollowLate
/-! # Follows: what the simulator does after the test of its shadow -/
noncomputable section
namespace Gyre.Keyed.Typed.Lifted
open Common Gyre.Circuit Gyre.Engine Classical Finset Prog
open scoped BigOperators
variable {p : Setup} {π : Primitives}
variable (z : Seeds p.N π) (m : Mem p π) (x : Proc p π) (n : ℕ) (D : Finset (Party p)) (h : Party p → Option (Head p))
  (w : Party p → Option (Parcel π))

def testTail (y : Sent p π × Mem p π) : Outer p π (Sent p π × Mem p π) := do
  let (some x', some b) := (y.2.state.procs[n]?, x.batch) | pure y
  if x.halted ∨ x.seen.isSome then pure y
  else if x'.halted then (fun _ => y) <$> ideal (.test n ∅ (fun _ => none) (fun _ => none) 0)
  else if x'.seen.isSome then do
    let (k, _) ← run z m (each p.N fun i => do
      pure ((← ask (.half (x.out i) b.sid x.party i)) + (← ask (.half ((x'.keys i).getD 0) b.sid i x.party)) : Key))
    (fun _ => y) <$> ideal (.test n D (fun i => (h i).map head') (fun i => (w i).bind fun a => (x'.keys i).map (a, ·)) k)
  else pure y
variable {T : Table p π} {z m x n D h w} {ω : Late.Draws (kinds p π)} {enc : Use × Digest → Bytes} {mat : Rho → Vec 6 Fq → List Fq}
  {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {s : Late.State (kinds p π)} {y : Sent p π × Mem p π} {x' : Proc p π} {b : Batch p π}
theorem sim_test (hx : m.state.procs[n]? = some x) (t a) : sim T ω mat Γ H E (mimic z enc mat Γ H E (.test n D h w t a) m) s =
    walk (cut T s) z 0 True m (drive enc mat Γ H E z.public (.test n D h w t a) m.state) m.book [] >>= fun r =>
      sim T ω mat Γ H E (testTail z m x n D h w (r.1.1, { m with state := r.1.2, book := r.2.1 })) s := by
  unfold mimic; simp only [Move.proc, hx, LawfulMonad.bind_assoc, pure_bind]
  rw [shadowed_plain _ trivial _ _ _ []]; rfl
theorem tail_same (hy : y.2.state.procs[n]? = some x') (e : x'.halted = x.halted ∧ x'.seen = x.seen) :
    sim T ω mat Γ H E (testTail z m x n D h w y) s = pure (y, s) := by
  unfold testTail; rw [hy]
  cases x.batch with
  | none => rfl
  | some b =>
    dsimp only; rw [e.1, e.2]
    by_cases q : x.halted ∨ x.seen.isSome
    · rw [if_pos q]; rfl
    · rw [if_neg q, if_neg (not_or.1 q).1, if_neg (not_or.1 q).2]; rfl
theorem tail_halt {yL} (hy : y.2.state.procs[n]? = some x') (hb : x.batch = some b) (q : ¬ (x.halted ∨ x.seen.isSome)) (e : x'.halted)
    (hL : s.procs[n]? = some yL) (hB : yL.batch = some (b.sid, b.M)) (qL : ¬ (yL.halted ∨ yL.seen.isSome)) :
    ∃ lg, sim T ω mat Γ H E (testTail z m x n D h w y) s = pure (y, { s with procs := s.procs.set n { yL with halted := true }, log := lg }) := by
  obtain ⟨lg, e₁⟩ := lq_test (T := T) (mat := mat) Γ H E ω hL hB ∅ (fun _ => none) (fun _ => none) 0 s.log
  refine ⟨lg, ?_⟩
  unfold testTail; rw [hy, hb]; dsimp only
  rw [if_neg q, if_pos e, sim_map, sim_ideal, e₁, testL, if_neg qL, if_neg (by simp)]; rfl
theorem tail_seen {yL} (hy : y.2.state.procs[n]? = some x') (hb : x.batch = some b) (q : ¬ (x.halted ∨ x.seen.isSome)) (e : ¬ x'.halted)
    (e' : x'.seen.isSome) (o : x'.out = x.out ∧ x'.party = x.party) (hL : s.procs[n]? = some yL) (hB : yL.batch = some (b.sid, b.M)) :
    ∃ lg, sim T ω mat Γ H E (testTail z m x n D h w y) s = pure (y, { testL T mat ω.1 s n yL b.sid b.M D (fun i => (h i).map head')
      (fun i => (w i).bind fun a => (x'.keys i).map (a, ·)) (padKey (cut T s) z 0 True m x' b.sid) with log := lg }) := by
  obtain ⟨lg, e₁⟩ := lq_test (T := T) (mat := mat) Γ H E ω hL hB D (fun i => (h i).map head')
    (fun i => (w i).bind fun a => (x'.keys i).map (a, ·)) (padKey (cut T s) z 0 True m x' b.sid) s.log
  refine ⟨lg, ?_⟩
  unfold testTail; rw [hy, hb]; dsimp only
  have g : Gives (cut T s) z 0 True m m.book (each p.N fun i => do
      pure ((← ask (.half (x.out i) b.sid x.party i)) + (← ask (.half ((x'.keys i).getD 0) b.sid i x.party)) : Key))
      (padKey (cut T s) z 0 True m x' b.sid) (⋃ _ : Party p, ∅) := Gives.each fun i => by
    unfold padKey; rw [o.1, o.2]
    exact .next (.ask _) (.next (.ask _) (.done rfl (by simp)))
  rw [if_neg q, if_neg e, if_pos e', sim_gives T z ω mat Γ H E g]
  dsimp only
  rw [sim_map, sim_ideal, e₁]; rfl
end Gyre.Keyed.Typed.Lifted

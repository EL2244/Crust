import Shamir.Spec.RealSanity
import Faest.Proof.AvgEnum
/-! Two sweeps finish the set-up of the leaky protocol. -/
namespace Faest.Shamir.E2E.Sanity
open Rep3 (Output)
open List (finRange)
variable {n : Nat}

def deliver (N : Net n Output) (c : Fin n × Fin n) : Net n Output := N.act (fun _ => false) (fun _ _ _ => .stop) (.deliver c.1 c.2)

theorem mem_sweep {c : Fin n × Fin n} : c ∈ sweep n ↔ c.2 ≠ c.1 := by
  obtain ⟨i, j⟩ := c; simp [sweep]

theorem nodup_sweep : (sweep n).Nodup :=
  nodup_flatMap_of (List.nodup_finRange n)
    (fun _ => nodup_map_of_inj ((List.nodup_finRange n).filter _) fun _ _ h => (Prod.mk.inj h).2) (by simp only [List.mem_map]; grind)

theorem fold_deliver (p : Fin n → Option (Proc n Output)) (base : Fin n → Fin n → List Msg) (m : Fin n → Fin n → Msg)
    (next : ∀ (done : List (Fin n × Fin n)) i j, j ≠ i →
      ((Net.trace ⟨p, fun a b => base a b ++ if (a, b) ∈ done then [m a b] else []⟩ i).sent j)[(base i j).length]? = some (m i j))
    (l done : List (Fin n × Fin n)) (nd : (done ++ l).Nodup) (hl : ∀ c ∈ l, c.2 ≠ c.1) :
    l.foldl deliver ⟨p, fun a b => base a b ++ if (a, b) ∈ done then [m a b] else []⟩ =
      ⟨p, fun a b => base a b ++ if (a, b) ∈ done ++ l then [m a b] else []⟩ := by
  induction l generalizing done with
  | nil => simp
  | cons c l ih =>
    obtain ⟨i, j⟩ := c
    have new : (i, j) ∉ done := fun h => (List.nodup_append.1 nd).2.2 _ h _ (.head _) rfl
    have step : deliver ⟨p, fun a b => base a b ++ if (a, b) ∈ done then [m a b] else []⟩ (i, j) =
        ⟨p, fun a b => base a b ++ if (a, b) ∈ done ++ [(i, j)] then [m a b] else []⟩ := by
      simp only [deliver, Net.act, ite_eq_right new, List.append_nil, next done i j (hl _ (.head _)), Option.elim_some, Net.push]
      congr 1; funext a b
      by_cases e : a = i ∧ b = j
      · obtain ⟨rfl, rfl⟩ := e; simp [new]
      · rw [ite_eq_right e]; simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq, e, or_false]
    rw [List.foldl_cons, step, ih _ (by simpa using nd) fun c h => hl c (.tail _ h)]
    simp

theorem leaky_status (N : Net n Output) (input : Fin n → Input) (ids) (h0 : N.arrived = fun _ _ => [])
    (hp : ∀ i, ∃ expand fresh, N.proc i = some (leaky.start ids expand fresh i [] (input i))) (i) :
    (((sweep n ++ sweep n).foldl deliver N).trace i).status = .output ⟨input i 0, fun _ => []⟩ := by
  obtain ⟨expand, hp⟩ := Classical.axiomOfChoice hp
  obtain ⟨fresh, hp⟩ := Classical.axiomOfChoice hp
  obtain ⟨p, _⟩ := N
  obtain rfl : p = _ := funext hp
  dsimp only at h0
  subst h0
  let s (a b : Fin n) := strings ids (fresh a) a b
  have one := fold_deliver (fun i => some (leaky.start ids (expand i) (fresh i) i [] (input i))) (fun _ _ => []) s
    (fun done i j h => by simp [Net.trace, Protocol.start, Proc.run, h, s]) (sweep n) [] nodup_sweep fun _ => mem_sweep.1
  have two := fold_deliver (fun i => some (leaky.start ids (expand i) (fresh i) i [] (input i))) (fun a b => if b ≠ a then [s a b] else [])
    (fun _ _ => []) (fun done i j h => by
      have : ((finRange n).all fun a => !decide (a ≠ i) || !((if i ≠ a then [s a i] else []) ++
          if (a, i) ∈ done then [([] : Msg)] else []).isEmpty) = true := by
        simp only [List.all_eq_true]; intro a _; by_cases e : a = i <;> simp [e, Ne.symm]
      simp only [Net.trace, Protocol.start, Proc.run, Option.elim_some, this, ite_true]
      simp [h]) (sweep n) [] nodup_sweep fun _ => mem_sweep.1
  simp only [List.not_mem_nil, ite_false, List.append_nil, List.nil_append, mem_sweep] at one two
  rw [List.foldl_append, one, two]
  have a1 : ((finRange n).all fun a => !decide (a ≠ i) || !((if i ≠ a then [s a i] else []) ++ if i ≠ a then [([] : Msg)] else []).isEmpty) = true := by
    simp only [List.all_eq_true]; intro a _; by_cases e : a = i <;> simp [e, Ne.symm]
  simp only [Net.trace, Protocol.start, Proc.run, Option.elim_some, a1, ite_true]
  rw [ite_eq_left, ite_eq_left]
  · rfl
  all_goals (simp only [List.all_eq_true]; intro a _; by_cases e : a = i <;> simp [e, Ne.symm])

end Faest.Shamir.E2E.Sanity

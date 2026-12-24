import Refine.MoulinMajority.Attempts.Statement
/-! # What the counts of attempts and of starts read

The bounds would also hold if the counts read more than they say. A phase counts once, with the numbers in its request, and only starts count as starts. -/
noncomputable section
namespace Refine.MoulinMajority.Attempts
open _root_.MoulinMajority Refine.Moulin Classical Common

/-- Let honest parties of one committee begin phases on one task, each party once, with requests for at most a attempts. The count is then at most a. Each
further start of a phase adds at most the numbers in its request, and the counts of the parts of a record add up, in any order. A call other than a start does not count as one. For an attacker that keeps to the count, the chance is that of the
game of Refine.MoulinMajority.refines. -/
def Once : Prop := ∀ G : Setup, (∀ (w : Moulin.World G) task ρ a, (w.signed.map (·.1.party)).Nodup →
    (∀ e ∈ w.signed, e.1.task = task ∧ G.committee e.1.party = ρ ∧ (part e.2 1).length ≤ a + 1) → inPhases w ≤ a) ∧
  (∀ (w : Moulin.World G) e, inPhases { w with signed := e :: w.signed } ≤ inPhases w + ((part e.2 1).length - 1)) ∧
  (∀ (w : Moulin.World G) l l' l'', l''.Perm (l ++ l') → inPhases { w with signed := l'' } = inPhases { w with signed := l } + inPhases { w with signed := l' }) ∧
  (∀ x : Call G, isStart x → ∃ j task, x = .start j task) ∧
  ∀ (α : Type) (k : Kit G) r n win (A : Moulin.Adversary G α), (∀ X, ∀ e ∈ (play k X A).support, inPhases e.2 ≤ n) → within k r n win A = chance k r win A
theorem once : Once := fun G => by
  have le (e : Session G × Bytes) : led e ≤ (part e.2 1).length - 1 := by unfold led; split <;> simp
  refine ⟨fun w task ρ a => ?_, fun w e => by have := le e; simp only [inPhases, List.map_cons, List.sum_cons]; omega,
    fun w l l' l'' h => by simp only [inPhases, (h.map led).sum_eq, List.map_append, List.sum_append], fun x h => (by cases x <;> first | exact ⟨_, _, rfl⟩ | cases h),
    fun α k r n win A h => congrArg upper (funext fun d => PMF.toOuterMeasure_apply_eq_of_inter_support_eq _
      (Set.ext fun e => ⟨fun ⟨a, b⟩ => ⟨a.2, b⟩, fun ⟨a, b⟩ => ⟨⟨h _ e b, a⟩, b⟩⟩))⟩
  unfold inPhases
  induction w.signed with
  | nil => simp
  | cons e l ih =>
    intro nd all
    rw [List.map_cons, List.nodup_cons] at nd
    rw [List.map_cons, List.sum_cons]
    by_cases c : (World.holders e.1 \ G.corrupt).min = some e.1.party
    · have : (l.map led).sum = 0 := List.sum_eq_zero fun n hn => by
        obtain ⟨e', he', rfl⟩ := List.mem_map.1 hn
        have p := all e List.mem_cons_self; have q := all e' (List.mem_cons_of_mem _ he')
        refine if_neg fun c' => nd.1 (List.mem_map.2 ⟨e', he', ?_⟩)
        have : World.holders e'.1 = World.holders e.1 := by simp only [World.holders, p.1, p.2.1, q.1, q.2.1]
        exact Option.some.inj ((this ▸ c').symm.trans c)
      have := le e; have := (all e List.mem_cons_self).2.2
      omega
    · rw [show led e = 0 from if_neg c, zero_add]
      exact ih nd.2 fun e' he' => all e' (List.mem_cons_of_mem _ he')
end Refine.MoulinMajority.Attempts

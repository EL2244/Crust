import Proof.ManyKeys.View
/-! Runs of the verifier, and the shape of its plans. -/
open Sylvanite Classical Function
noncomputable section
namespace Upgrade.ManyKeys

/-- The program can return `a` when `f` answers, and each of its queries on the way meets `P`. -/
inductive Runs {Q α : Type} {R : Q → Type} (f : ∀ q, R q) (P : Q → Prop) : Comp Q R α → α → Prop
  | pure (a) : Runs f P (.pure a) a
  | query {q k a} : P q → Runs f P (k (f q)) a → Runs f P (.query q k) a
  | sample {β : Type} {p : PMF β} {k a} (b) : Runs f P (k b) a → Runs f P (.sample p k) a

namespace Runs
variable {Q α β : Type} {R : Q → Type} {f : ∀ q, R q} {P : Q → Prop}
theorem of_pure {a b : α} (h : Runs f P (Pure.pure a : Comp Q R α) b) : b = a := by cases h; rfl
theorem of_bind {c : Comp Q R α} {g : α → Comp Q R β} {b} (h : Runs f P (c >>= g) b) :
    ∃ a, Runs f P c a ∧ Runs f P (g a) b := by
  induction c with
  | pure a => exact ⟨a, .pure a, h⟩
  | query q k ih => cases h with | query p h => obtain ⟨a, x, y⟩ := ih _ h; exact ⟨a, .query p x, y⟩
  | sample p k ih => cases h with | sample b h => obtain ⟨a, x, y⟩ := ih _ h; exact ⟨a, .sample b x, y⟩
theorem of_ask {q a} (h : Runs f P (Comp.ask q) a) : P q ∧ a = f q := by
  cases h with | query p h => exact ⟨p, h.of_pure⟩
theorem of_each : ∀ {n} {g : Fin n → Comp Q R α} {x}, Runs f P (Scheme.each g) x → ∀ i, Runs f P (g i) (x i)
  | 0, _, _, _, i => i.elim0
  | _ + 1, g, x, h, i => by
    obtain ⟨a, ha, h⟩ := of_bind h
    obtain ⟨y, hy, h⟩ := of_bind h
    rw [h.of_pure]
    exact Fin.cases ha (of_each hy) i
theorem obind {c : OptionT (Comp Q R) α} {g : α → OptionT (Comp Q R) β} {b} (h : Runs f P (c >>= g).run (some b)) :
    ∃ a, Runs f P c.run (some a) ∧ Runs f P (g a).run (some b) := by
  obtain ⟨a, x, y⟩ := of_bind h
  cases a with
  | none => cases y.of_pure
  | some a => exact ⟨a, x, y⟩
theorem olift {c : Comp Q R α} {a} (h : Runs f P (OptionT.lift c).run (some a)) : Runs f P c a := by
  obtain ⟨b, x, y⟩ := of_bind h
  cases y.of_pure; exact x
theorem ofail {a : α} (h : Runs f P (failure : OptionT (Comp Q R) α).run (some a)) : False := by
  cases h
theorem opure {a b : α} (h : Runs f P (Pure.pure a : OptionT (Comp Q R) α).run (some b)) : b = a := by
  cases h; rfl
end Runs

namespace Key
open Scheme
variable {V : Type} {K : Key V}

theorem chain_spec (k c) (d j : Fin (K.len k + 1)) :
    pos (chain k c d j) = K.link k c j ∧ Fits (chain k c d j) ∧ (d ≤ j → Reads (K.link k c d) (chain k c d j)) := by
  unfold chain
  induction j using Fin.induction with
  | zero => exact ⟨rfl, trivial, fun h => by rw [Fin.le_zero_iff.1 h]; rfl⟩
  | succ i ih =>
    rw [Fin.induction_succ]
    split_ifs with h
    · exact ⟨h ▸ rfl, trivial, fun _ => rfl⟩
    · obtain ⟨a, b, e⟩ := K.next k c i
      refine ⟨K.out_eq a, fun j => ⟨ih.1.trans (e j).symm, ih.2.1⟩, fun l => ⟨⟨0, by omega⟩, ih.2.2 ?_⟩⟩
      exact Fin.le_castSucc_iff.2 (lt_of_le_of_ne l (Ne.symm h))

theorem climb_spec (l) (x : K.P) {r} (h : K.Climbs (pos x) l r) (f : Fits x) :
    pos (climb l x) = r ∧ Fits (climb l x) ∧ (∀ p, Reads p x → Reads p (climb l x)) ∧
      (∀ t, Calls t x → Calls t (climb l x)) ∧
      ∀ e ∈ l, Calls e.1 (climb l x) ∧ ∀ j ≠ e.2, Reads (K.ins e.1 j) (climb l x) := by
  induction l generalizing x with
  | nil => exact ⟨h, f, fun _ => id, fun _ => id, by simp⟩
  | cons e l ih =>
    obtain ⟨t, i⟩ := e
    obtain ⟨a, b, c, d, e⟩ := ih (.hash t fun j => if j = i then x else .given (K.ins t j)) h.2.2 fun j => by
      dsimp only
      split_ifs with k
      exacts [⟨k ▸ h.1.symm, f⟩, ⟨rfl, trivial⟩]
    refine ⟨a, b, fun p k => c p ⟨i, by simpa using k⟩, fun t' k => d t' (.inr ⟨i, by simpa using k⟩), fun e' he => ?_⟩
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨d _ (.inl rfl), fun j k => c _ ⟨j, by dsimp only at k ⊢; rw [ite_eq_right k]; rfl⟩⟩
    · exact e _ he

theorem plan_spec (k) (y : V) : pos (plan (S := K.toScheme) k y) = K.top k ∧ Fits (plan k y) ∧
    (∀ p ∈ order k y, Reads p (plan k y)) ∧ ((∀ t, Calls t (plan k y) → K.Own t) → K.Live k) := by
  obtain ⟨a, b, c, d, e⟩ := climb_spec (K.path k) (.hash (K.ends k) fun c => chain k c (K.digit k y c) (.last _))
    (K.climbs k) fun c => ⟨(chain_spec ..).1.trans (K.last k c).symm, (chain_spec ..).2.1⟩
  refine ⟨a, b, fun p hp => ?_, fun h => ⟨h _ (d _ (.inl rfl)), fun x hx => h _ (e x hx).1⟩⟩
  simp only [order, siblings, List.mem_append, List.mem_ofFn, List.mem_flatMap, List.mem_map, List.mem_filter] at hp
  rcases hp with ⟨c', rfl⟩ | ⟨x, hx, j, hj, rfl⟩
  · exact c _ ⟨c', (chain_spec ..).2.2 (Fin.le_last _)⟩
  · exact (e x hx).2 j (by simpa using hj.2)

namespace Cells
variable [Nonempty K.Draw] {ω : K.Cells}
theorem pub_link {k c j} (h : ω.Pub (K.link k c j)) : ∃ w, ω.found k = some w ∧ K.digit k w.2 c ≤ j := by
  generalize e : K.link k c j = p at h
  induction h generalizing j with
  | base h =>
    subst e
    rcases h with (h | ⟨i, h⟩) | ⟨k', w, c', h, e⟩
    · exact (h.1 ⟨_, _, _, rfl⟩).elim
    · exact ((K.reads _ _ (ω.draw i).2.1).2 h ⟨_, _, _, rfl⟩).elim
    · cases K.links e; exact ⟨w, h, le_rfl⟩
  | const h =>
    subst e
    induction j using Fin.cases with
    | zero => obtain ⟨a, e⟩ := K.start k c; rw [e] at h; cases h
    | succ j => rw [(K.next k c j).1] at h; cases h
  | hash h _ ih =>
    subst e
    induction j using Fin.cases with
    | zero => obtain ⟨a, e⟩ := K.start k c; rw [e] at h; cases h
    | succ j =>
      obtain ⟨a, b, e⟩ := K.next k c j
      rw [a] at h; cases h
      exact (ih ⟨0, by omega⟩ (e _).symm).imp fun w h => ⟨h.1, h.2.trans (Fin.castSucc_le_succ _)⟩
theorem pub_inner {p} (h : ω.Pub p) (n : ¬ K.IsLink p) :
    Follows (fun p => K.Node p ∨ ∃ j, p ∈ K.opens (ω.draw j)) p := by
  induction h with
  | base h => exact .base (h.resolve_right fun ⟨_, _, _, _, e⟩ => n ⟨_, _, _, e⟩)
  | const h => exact .const h
  | @hash p t h _ ih =>
    by_cases i : K.inner p
    exacts [.hash h fun j => ih j (K.apart j i h), .base (.inl ⟨n, i⟩)]
end Cells
end Key
end Upgrade.ManyKeys

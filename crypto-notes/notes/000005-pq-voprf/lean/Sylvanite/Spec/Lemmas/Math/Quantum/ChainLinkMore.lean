import Sylvanite.Spec.Math.Quantum.ChainLink
import Sylvanite.Spec.Lemmas.Eqns.Math.Oracle.Eager
/-!
When `Shows L L'` holds, each query run through `linkQ` returns the same answer as through `preQ` and keeps `Shows`;
so `out_linkQ` gives equal output laws.
-/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Nizk
open Privacy
open Sylvanite.Comp hiding pure
variable {St Msg Leaf X D Lk α : Type}

variable [Fintype X] [Nonempty X] [Fintype D] [Nonempty D] [Fintype Lk] [Nonempty Lk]
  [DecidableEq (Q St Msg Leaf D)] [DecidableEq (QL St Msg Leaf D Lk)]

theorem Shows.digest {L : NLog St Msg Leaf D X} {L' : NLog St (Lk × Msg) Leaf D (X × Lk)}
    (h : Shows L L') (q : HQ St Msg Leaf D) (k : Lk)
    (hk : ∀ i d m, q = .absorb i d m → ∃ x, streams L' (.chal i d) = some (x, k)) :
    Lift (fun o o' => o.1 = o'.1 ∧ Shows o.2 o'.2) 0
      (ro (unif _) (.inl q) L) (ro (unif _) (.inl (q.lift k)) L') := by
  have hq : hashes L q = hashes L' (q.lift k) := by
    rw [h.hash]
    cases q with
    | absorb i d m => obtain ⟨x, e⟩ := hk _ _ _ rfl; simp [Oracle.link, e, HQ.lift]
    | _ => rfl
  cases e : hashes L' (q.lift k) with
  | some o => rw [ro_of_some _ (hq.trans e), ro_of_some _ e]; exact .pure ⟨rfl, h⟩
  | none =>
    rw [ro_of_none _ (hq.trans e), ro_of_none _ e]
    refine .of_map (U D) _ _ fun o _ => ⟨rfl, fun q' => ?_, fun q' => ?_, fun i d m hn => ?_⟩
    · rw [streams_cons_inl, streams_cons_inl, h.xof]
    · rw [streams_cons_inl]
      have key : ∀ k', (∀ i d m, q' = .absorb i d m → ∃ x, streams L' (.chal i d) = some (x, k')) →
          hashes (⟨.inl q, o⟩ :: L) q' = hashes (⟨.inl (q.lift k), o⟩ :: L') (q'.lift k') := by
        intro k' hk'
        have hq' : hashes L q' = hashes L' (q'.lift k') := by
          rw [h.hash]
          cases q' with
          | absorb i d m => obtain ⟨x, e⟩ := hk' _ _ _ rfl; simp [Oracle.link, e, HQ.lift]
          | _ => rfl
        by_cases e' : q' = q
        · subst e'
          have : q'.lift k' = q'.lift k := by
            cases q' with
            | absorb i d m =>
              obtain ⟨x, e1⟩ := hk _ _ _ rfl
              obtain ⟨x', e2⟩ := hk' _ _ _ rfl
              cases e1.symm.trans e2; rfl
            | _ => rfl
          rw [this, hashes_cons_self, hashes_cons_self]
        · rw [hashes_cons_ne _ _ e', hashes_cons_ne _ _ (fun e'' => e' (by
            cases q <;> cases q' <;> simp_all [HQ.lift])), hq']
      cases q' with
      | absorb i d m =>
        cases e' : streams L' (.chal i d) with
        | some o' =>
          rw [key o'.2 (by rintro _ _ _ ⟨⟩; exact ⟨_, e'⟩)]
          simp [Oracle.link, e', HQ.lift]
        | none =>
          rw [hashes_cons_ne _ _ (by
            rintro rfl; obtain ⟨x, e1⟩ := hk _ _ _ rfl; cases e'.symm.trans e1), h.hash]
          simp [Oracle.link, e']
      | _ => exact key k (by simp)
    · rw [streams_cons_inl] at hn
      rw [hashes_cons_ne _ _ ?_, h.first _ _ _ hn]
      intro e'
      cases q with
      | absorb i' d' m' =>
        cases e'
        obtain ⟨x, e1⟩ := hk _ _ _ rfl
        cases hn.symm.trans e1
      | _ => cases e'

theorem Shows.step {L : NLog St Msg Leaf D X} {L' : NLog St (Lk × Msg) Leaf D (X × Lk)}
    (h : Shows L L') (q) : Lift (fun o o' => o.1 = o'.1 ∧ Shows o.2 o'.2) 0
      ((preQ q).run (ro (unif _)) L) ((linkQ q).run (ro (unif _)) L') := by
  have k : Lk := Classical.arbitrary _
  rcases q with (st | ⟨a, b⟩ | ⟨i, d, m⟩ | ⟨i, v⟩ | ⟨i, a, b⟩) | q
  · simp only [preQ, linkQ, Oracle.link, romOracle, run_ask]; exact h.digest (.init st) k (by simp)
  · simp only [preQ, linkQ, Oracle.link, romOracle, run_ask]; exact h.digest (.root a b) k (by simp)
  · have := (h.stream (.chal i d)).bind (δ := 0)
      (Ψ := fun (o : D × _) (o' : D × _) => o.1 = o'.1 ∧ Shows o.2 o'.2) fun o _ o' _ e => e.2.1.digest (.absorb i d m) o'.1.2 (by rintro _ _ _ ⟨⟩; exact ⟨_, e.2.2⟩)
    simp [preQ, linkQ, Oracle.link, romOracle] at this ⊢
    exact this
  · simp only [preQ, linkQ, Oracle.link, romOracle, run_ask]; exact h.digest (.leaf i v) k (by simp)
  · simp only [preQ, linkQ, Oracle.link, romOracle, run_ask]; exact h.digest (.node i a b) k (by simp)
  · have := Lift.map_right (v := fun o : (X × Lk) × _ => (o.1.1, o.2))
      (Φ := fun (o : X × _) o' => o.1 = o'.1 ∧ Shows o.2 o'.2) ((h.stream q).mono (fun _ _ e => ⟨e.1, e.2.1⟩) le_rfl)
    simpa [preQ, linkQ, Oracle.link, romOracle] using this

/-- From a linked table that shows `L`, reading through links gives every program the law that it has from `L`. -/
theorem out_linkQ (c : Comp (Q St Msg Leaf D) (Ans St Msg Leaf D X) α) {L}
    {L' : NLog St (Lk × Msg) Leaf D (X × Lk)} (h : Shows L L') :
    out (unif _) (c.subst linkQ) L' = out (unif _) c L := by
  rw [← out_preQ c, out, out, run_subst, run_subst]
  exact (run_fst_eq Shows (fun q _ _ h => h.step q) c h).symm

end Sylvanite.Nizk

import ExactSeeds.SlotRuns.Proof.SpeaksDefs
/-! The order after the act of sending. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof.Setup
open Classical Finset Function Common Engine Relation
open ExactSeeds.Proof (chalOf hintOf stepAt Reach Going Passed HasSent Has)
variable {X : Setup} {μ : X.G.Streams} {p : X.Pub} {pend : X.Pend} {st st₀ : X.St} {L : BoxLog X.G} {x : X.G.Log} {W : VaultLog X.G}
  {i j : X.G.H} {n a a' : ℕ} {u u' u₀ v : X.G.Sight} {y : X.G.Spot} {k : Check} {c : Rg}

/-- A run names at least one attempt. -/
theorem runs_nonempty (h : Reach X.Γ X.C X.cap (hintOf X.Γ X.H X.pk) X.topOf st) {z} (hz : (st.party j).runs[n]? = some z) :
    z.req.attempts ≠ [] := by
  induction h generalizing z with
  | start x => simp [Protocol.State.start] at hz
  | step r s _ ih =>
    rcases (s.move j).req_back hz with ⟨w, hw, e, -⟩ | ⟨q, m, -, -, rfl⟩
    · exact e ▸ ih hw
    · exact m.2.2.2.2.1
/-- A party has one run for a request. -/
theorem run_unique (h : Reach X.Γ X.C X.cap (hintOf X.Γ X.H X.pk) X.topOf st) {n' : ℕ} {z z'} (hz : (st.party j).runs[n]? = some z)
    (hz' : (st.party j).runs[n']? = some z') (e : z.req = z'.req) : n = n' :=
  let ⟨_, hb⟩ := List.exists_mem_of_ne_nil _ (runs_nonempty h hz)
  (h.runs j).once hz hz' hb (e ▸ hb)
/-- An entry of the public memory after a change of one entry. -/
theorem put_cases {m : X.Mem} {z z'} {n' : ℕ} (h : ((m.put i n z).runs j)[n']? = some z') :
    (j = i ∧ n' = n ∧ z' = z) ∨ (¬ (j = i ∧ n' = n) ∧ (m.runs j)[n']? = some z') := by
  simp only [Mem.put] at h
  by_cases e : j = i
  · subst e
    rw [update_self] at h
    by_cases e' : n = n'
    · subst e'
      rw [List.getElem?_set_self'] at h
      cases k : (m.runs j)[n]? with
      | none => simp [k] at h
      | some w => exact .inl ⟨rfl, rfl, by simpa [k, eq_comm] using h⟩
    · rw [List.getElem?_set_ne e'] at h
      exact .inr ⟨fun k => e' k.2.symm, h⟩
  · rw [update_of_ne e] at h
    exact .inr ⟨fun k => e k.1, h⟩
theorem Pub.Came.after (h : p.Came j u) : (p.after i n v st).Came j u :=
  fun w l s => ⟨.inl (h w l s).1, fun k => ((h w l s).2 k).after⟩

theorem Order.after (o : Order p (some (i, n, v))) (e : st = { p.st with errors := st.errors, seen := st.seen })
    (r : Reach X.Γ X.C X.cap (hintOf X.Γ X.H X.pk) X.topOf st) : Order (p.after i n v st) none := by
  obtain ⟨E, S, rfl⟩ : ∃ E S, st = { p.st with errors := E, seen := S } := ⟨_, _, e⟩
  obtain ⟨hi, lt, lv, ns, silent, came, newest, live, run, goes⟩ := o.pend i n v rfl
  have other {j n'} (k : ¬ (j = i ∧ n' = n)) (w) : some (i, n, v) ≠ some (j, n', w) := fun q => by
    cases q; exact k ⟨rfl, rfl⟩
  have fresh {j n' z w} (k : ¬ (j = i ∧ n' = n)) (hz : (p.st.party j).runs[n']? = some z) (l : p.Leads w) (q : w.req = z.req)
      (s : w.g = v.g ∧ j = i) : False := by
    obtain ⟨s, rfl⟩ := s
    obtain rfl := Leads.unique o.tidy l lv s
    exact k ⟨rfl, run_unique o.reach hz run q.symm⟩
  refine ⟨r, o.reqs, o.going, o.passed, o.known, ⟨o.tidy.calls, o.tidy.batches, o.tidy.offers⟩, fun j => ?_, fun j c => ?_, o.named,
    fun j n' h => ?_, fun j n' u h _ => ?_, fun j n' u h _ => ?_, fun _ _ _ h => (nomatch h), fun g j h => ?_,
    fun j u u' l l' s s' q => ?_, o.maced, o.tokens⟩
  · refine Eq.trans ?_ (o.length j)
    by_cases e : j = i
    · subst e; simp [Pub.after, Mem.put]
    · simp [Pub.after, Mem.put, update_of_ne e]
  · have e : j ≠ i := fun e => hi (e ▸ c)
    simpa [Pub.after, Mem.put, update_of_ne e] using o.corrupt j c
  · rcases put_cases h with ⟨rfl, rfl, k⟩ | ⟨-, k⟩
    · refine ⟨_, run, ?_⟩
      by_cases g : v.Goes X.t
      · simp [g] at k
      · simpa using fun q => g (goes.1 q)
    · exact o.shut j n' k
  · rcases put_cases h with ⟨-, -, k⟩ | ⟨k, h⟩
    · by_cases g : v.Goes X.t <;> simp [g] at k
    · obtain ⟨a, b, c, d⟩ := o.waits j n' u h (other k)
      exact ⟨a, b, c, fun w l q s => s.elim (d w l q) (fresh k a l q)⟩
  · rcases put_cases h with ⟨rfl, rfl, k⟩ | ⟨k, h⟩
    · by_cases g : v.Goes X.t
      · obtain rfl : u = v := by simpa [g] using k
        obtain rfl : live = true := goes.2 g
        refine ⟨run, lv, g, .inr ⟨rfl, rfl⟩, fun w l s q => s.elim (newest w l · q) fun s => ?_⟩
        rw [Leads.unique o.tidy l lv s.1]
      · simp [g] at k
    · obtain ⟨a, b, c, d, f⟩ := o.runs j n' u h (other k)
      exact ⟨a, b, c, .inl d, fun w l s q => s.elim (f w l · q) fun s => (fresh k a l q s).elim⟩
  · rcases h with h | ⟨rfl, rfl⟩
    · obtain ⟨u, a, b, c, d, f, g⟩ := o.said g j h
      exact ⟨u, a, b, c, d, f, g.after⟩
    · exact ⟨v, lv, rfl, hi, o.pending, ns, came.after⟩
  · rcases s with s | ⟨s, rfl⟩ <;> rcases s' with s' | ⟨s', e'⟩
    · exact o.line j u u' l l' s s' q
    · obtain rfl := Leads.unique o.tidy l' lv s'
      exact .inl (newest u l (e' ▸ s) q)
    · obtain rfl := Leads.unique o.tidy l lv s
      exact .inr (newest u' l' s' q.symm)
    · rw [Leads.unique o.tidy l lv s, Leads.unique o.tidy l' lv s']
      exact .inl .refl
/-- The order after the act, before the ideal engine is asked. -/
theorem Order.after' (o : Order p (some (i, n, v))) : Order (p.after i n v p.st) none := o.after rfl o.reach
end ExactSeeds.SlotRuns.Proof.Setup

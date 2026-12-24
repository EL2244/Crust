import ExactSeeds.Robust.Proof.Join.RulesAsks
/-! # The rules do not read the numbers of batches: runs, joins and the claims -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof
open Classical Finset Function Common Setup
open Engine (memory)
open Robust.Proof.Start (began settles_eq signs_after)
open Protocol (topsIn)
open Robust.Proof (put joinAt startAt replyAt replyAt_runs chalOf challenges_eq)

variable {Γ : Profile} {φ : ℕ → ℕ} {reqs : List (BatchReq Γ.N)} {i : Fin Γ.N} {p : Local Γ} {G : Engine Γ} {J : Setup Γ G}
  {ρ : Rule} {H : Bytes → Out} {cap : ℕ} {a : Rho × Mat} {s : Pair} {Q : Type} {R : Q → Type}
  {x : Robust.Ask Γ noRule} {st : Robust.State Γ (Held ρ)}

section Runs
variable (h : Minds φ reqs.length p (st.party i))
include h
theorem renamed_start (hs : Stands φ reqs st) {r : Request Γ} (hr : ∀ x ∈ r.attempts ++ r.gates, x.1 < reqs.length) :
    Renamed φ reqs i J H cap a s Q R (.start i r) p st := by
  have t := mayStart_iff h hs hr
  by_cases c : i ∉ G.corrupt ∧ MayStart (alone reqs p) i r
  · have c' : i ∉ G.corrupt ∧ MayStart st i (onRun φ r) := ⟨c.1, t.2 c.2⟩
    refine ⟨.done, startAt p r, .done, began st i (onRun φ r) (Quorum G.corrupt (put st i (startAt (st.party i) (onRun φ r))) (onRun φ r)),
      (rules_of (x := .start i r) (v := began (alone reqs p) i r (Quorum G.corrupt (put (alone reqs p) i (startAt p r)) r))
        ((if_pos c).trans (settles_eq (st := alone reqs p) a.2 s))).trans (by simp [began, alone]),
      (if_pos c').trans (settles_eq a.2 s),
      .inl ⟨rfl, rfl⟩, by simpa [began] using h.start hr, fun u hu => ⟨u, List.mem_append_left _ hu, rfl, fun _ => rfl⟩,
      fun _ c => update_of_ne c _ _, rfl, rfl, .inl rfl, fun m hm => ?_, fun _ => .inl⟩
    by_cases f : Quorum G.corrupt (put st i (startAt (st.party i) (onRun φ r))) (onRun φ r)
    · simp only [began, if_pos f, signs_after] at hm
      rcases hm with t | ⟨rfl, -⟩
      exacts [.inl t, .inr ⟨_, List.mem_append_right _ (List.mem_singleton_self _), rfl, c.1, f⟩]
    · exact .inl (by simpa only [began, if_neg f] using hm)
  · exact renamed_no h (if_neg c) (if_neg fun f => c ⟨f.1, t.1 f.2⟩)
theorem renamed_reply (m : ℕ) (y : Reply) : Renamed φ reqs i J H cap a s Q R (.reply i m y) p st := by
  have e' := h.run m
  rcases e : p.runs[m]? with _ | ⟨r, v, _ | _⟩ <;> rw [e] at e'
  case some.true =>
    have hu := List.mem_of_getElem? e
    generalize hc : chalOf H (a, image a.2 s) r (v ++ [y]).head? = c
    let k (b : ℕ) : Vec 6 ℤ := scale (c b).2 (low (image a.2 s))
    have h1 := h.reply m (r := r) (h.inside.2.2.1 ⟨r, v, true⟩ hu) k v y
    obtain ⟨live, runs⟩ := replyAt_runs p m r k v y
    have keep : KeepsRuns p (replyAt p m r k v y) := keeps_set (u' := ⟨r, v ++ [y], live⟩) e rfl rfl runs
    have e1 : ∃ z : Robust.State Γ (Held noRule), z.party i = replyAt p m r k v y ∧
        Solo (J := J) (H := H) (a := a) (s := s) (reqs := reqs) (p := p) (.reply i m y) = pure (.done, z) := by
      simp only [Solo, memory, alone, e, challenges_eq _ (fun _ => rfl), pure_bind, hc]
      split <;> exact ⟨_, by exact update_self i (replyAt p m r k v y) fun _ => p, rfl⟩
    obtain ⟨z, hz, e1⟩ := e1
    let z' := put st i (replyAt (st.party i) m (onRun φ r) k v y)
    by_cases rel : ∃ b, r.step k (v ++ [y]) = .release b
    · obtain ⟨b, ht⟩ := rel
      let pair := (r.msg, assemble a.2 (image a.2 s) (topsIn v b) (c b).1 (c b).2
        (modq (st.values.nonce ((onRun φ r).name b)) + scale (c b).2 (modq s.1)))
      refine ⟨.done, _, .done, { z' with given := if Sent G.corrupt z' (onRun φ r) [] then pair :: st.given else st.given },
        (rules_of e1).trans (by rw [hz]), ?_, .inl ⟨rfl, rfl⟩, by simpa [z', put] using h1, keep, fun _ c => update_of_ne c _ _, rfl, rfl,
        .inl rfl, fun _ => .inl, fun w hw => ?_⟩
      · simp only [onAsk, memory, e', Option.map_some, challenges_eq _ (fun _ => rfl), pure_bind, chalOf_onRun, hc]
        split
        · rename_i b' t
          obtain rfl : b = b' := Step.release.inj (ht.symm.trans ((step_onRun r k _).symm.trans t))
          rfl
        · rename_i t
          exact (t b ((step_onRun r k _).trans ht)).elim
      · dsimp only at hw
        split_ifs at hw with g
        · refine (List.mem_cons.1 hw).symm.imp_right fun w => ⟨⟨r, v ++ [y], live⟩, ?_, c, b, ?_, ht, g, w.trans ?_⟩
          · rw [runs]
            exact List.mem_set (List.getElem?_eq_some_iff.1 e).1 _
          · exact (challenges_eq _ (fun _ => rfl) _ _).trans (congrArg _ hc)
          · cases v with
            | nil => cases y <;> cases ht
            | cons w' v => cases w' <;> rfl
        · exact .inl hw
    · refine ⟨.done, _, .done, z', (rules_of e1).trans (by rw [hz]), ?_, .inl ⟨rfl, rfl⟩, by simpa [z', put] using h1, keep,
        fun _ c => update_of_ne c _ _, rfl, rfl, .inl rfl, fun _ => .inl, fun _ => .inl⟩
      simp only [onAsk, memory, e', Option.map_some, challenges_eq _ (fun _ => rfl), pure_bind, chalOf_onRun, hc]
      split
      · rename_i b t
        exact (rel ⟨b, (step_onRun r k _).symm.trans t⟩).elim
      · rfl
  all_goals exact renamed_no h (by simp only [Solo, memory, alone, e]) (by simp only [onAsk, memory, e', Option.map_some, Option.map_none])
end Runs

theorem rulesRenamed : RulesRenamed := fun Γ G J ρ H cap a s Q R φ reqs i x p st _ hx h hs go => by
  show Renamed φ reqs i J H cap a s Q R x p st
  cases x <;> try exact hx.elim
  · exact hx ▸ renamed_approve h _
  · obtain ⟨rfl, hb⟩ := hx
    exact renamed_verdict h hs hb _ fun e => go _ (e ▸ rfl)
  · obtain ⟨rfl, hr⟩ := hx
    exact renamed_start h hs hr
  · exact hx ▸ renamed_reply h _ _
  · obtain ⟨rfl, hl⟩ := hx
    exact renamed_audit h hl
  · exact hx ▸ renamed_closeRun h _
  · obtain ⟨rfl, hb⟩ := hx
    exact renamed_closeAttempt h hb
  · obtain ⟨rfl, hb⟩ := hx
    exact renamed_drop h _ hb
  · obtain rfl := hx
    exact renamed_restart h
theorem joinRenamed : JoinRenamed := fun Γ G J ρ H cap a s Q R φ reqs i r p st h hs hn => by
  obtain ⟨⟨T, hT, e⟩, hr⟩ := hs reqs.length r (by simp)
  have hB : (alone (reqs ++ [r]) p).batches[reqs.length]? = some ⟨r, true, false, false⟩ := by simp [alone]
  have t := mayJoin_iff h hs hn
  by_cases c : i ∉ G.corrupt ∧ MayJoin (alone (reqs ++ [r]) p) i reqs.length r
  · refine ⟨.done, joinAt p reqs.length r, .done, put st i (joinAt (st.party i) (φ reqs.length) T.req),
      (rules_of (o := .done) (v := put (alone (reqs ++ [r]) p) i (joinAt p reqs.length r)) ?_).trans (by simp [put]), ?_,
      .inl ⟨rfl, rfl, by simpa [put, e] using h.join hn hr, rfl, by simp [put]⟩⟩
    · simp only [Solo, memory, Robust.host, hB]
      exact if_pos c
    · simp only [memory, Robust.host, Option.mem_def.1 hT]
      exact if_pos ⟨c.1, e ▸ t.2 c.2⟩
  · refine ⟨.refused, p, .refused, st, rules_of (v := alone (reqs ++ [r]) p) ?_, ?_, .inr ⟨rfl, rfl, rfl⟩⟩
    · simp only [Solo, memory, Robust.host, hB]
      exact if_neg c
    · simp only [memory, Robust.host, Option.mem_def.1 hT]
      exact if_neg fun f => c ⟨f.1, t.1 (e ▸ f.2)⟩
end ExactSeeds.Robust.Join.Proof

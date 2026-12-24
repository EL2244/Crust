import ExactSeeds.SlotBatch.Proof.Joined.RulesAsks
/-! # The rules do not read the numbers of batches: runs, joins and the claims -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof
open Classical Finset Function Common Setup
open SlotRuns (Engine)
open SlotRuns.Engine (memory)
open SlotRuns.Proof.Start (began settles_eq signs_after)
open Protocol (Local Run State Started MayStart MayJoin challenges topsIn)
open ExactSeeds.Proof (put joinAt startAt approvedAt chalOf challenges_eq)

variable {Γ : Profile} {φ : ℕ → ℕ} {reqs : List (BatchReq Γ.N)} {i : Fin Γ.N} {p : Local Γ.N} {G : Engine Γ} {J : Setup Γ G}
  {ρ : Rule} {H : Bytes → Out} {C : Finset G.H} {cap : ℕ} {a : Rho × Mat} {s : Pair} {Q : Type} {R : Q → Type}
  {x : Protocol.Ask Γ.N noRule} {st : State Γ.N (Held ρ)}

theorem runs_act (p : Local Γ.N) (m : ℕ) (u : Run Γ.N) (t : Step) :
    (p.act Γ m u t).runs = p.runs.set m u ∨ (p.act Γ m u t).runs = p.runs.set m { u with live := false } := by
  unfold Local.act
  dsimp only
  split
  · exact .inl rfl
  · split_ifs <;> exact .inl rfl
  · split_ifs <;> exact .inl rfl
  · split_ifs <;> exact .inl rfl
  · exact .inr (List.set_set ..)
  · exact .inr (List.set_set ..)
  · exact .inl rfl
theorem started_put {τ : Type} {st : State Γ.N τ} {q : Local Γ.N} {P r} (k : KeepsRuns (st.party i) q) (f : Started Γ C st P r) :
    Started Γ C (put st i q) P r := fun j hj hc => by
  obtain ⟨u, hu, e⟩ := f j hj hc
  by_cases c : j = i
  · subst c
    obtain ⟨u', hu', e', -⟩ := k u hu
    exact ⟨u', by simpa [put] using hu', e'.trans e⟩
  · exact ⟨u, by simpa [put, update_of_ne c] using hu, e⟩
theorem renamed_began {q q' : Local Γ.N} {r r' : RunReq Γ.N} {f f' : Prop} (h : Minds φ reqs.length q q') (k : KeepsRuns p q)
    (e : Solo (J := J) (H := H) (C := C) (a := a) (s := s) (reqs := reqs) (p := p) x = pure (.done, began (alone reqs p) i q r f))
    (e' : memory (G := G) (Q := Q) (R := R) ρ C cap (fun z => pure (H z)) a s (onAsk φ x) st = pure (.done, began st i q' r' f'))
    (why : f' → ∃ y : RunReq Γ.N, y.msg = r'.msg ∧ y.S ⊆ y.O ∧ #y.S = Γ.approvers ∧
      Started Γ C (put st i q') (if Γ.fixed then y.S else y.O) y ∧ Tested Γ q y) : Renamed φ reqs i J H C cap a s Q R x p st := by
  refine ⟨_, q, _, _, (rules_of e).trans (by simp [began]), e', .inl ⟨rfl, rfl⟩, by simpa [began] using h, k,
    fun _ c => update_of_ne c _ _, rfl, rfl, .inl rfl, fun m hm => ?_, fun _ => .inl⟩
  by_cases c : f'
  · simp only [began, if_pos c, signs_after] at hm
    rcases hm with t | ⟨rfl, -⟩
    exacts [.inl t, .inr (why c)]
  · exact .inl (by simpa only [began, if_neg c] using hm)

variable (h : Minds φ reqs.length p (st.party i))
include h
theorem renamed_start (v : Γ.Valid) (hs : Holds φ reqs st) {r : RunReq Γ.N} (hr : ∀ x ∈ r.attempts ++ r.gates, x.1 < reqs.length) :
    Renamed φ reqs i J H C cap a s Q R (.start i r) p st := by
  have t := mayStart_iff h hs hr
  by_cases c : i ∉ C ∧ MayStart Γ (alone reqs p) i r
  · have c' : i ∉ C ∧ MayStart Γ st i (onRun φ r) := ⟨c.1, t.2 c.2⟩
    refine renamed_began (h.start Γ hr) (fun u hu => ⟨u, List.mem_append_left _ hu, rfl, fun _ => rfl, id⟩)
      ((if_pos c).trans (settles_eq a.2 s .rfl)) ((if_pos c').trans (settles_eq a.2 s .rfl)) fun f => ?_
    obtain ⟨-, -, -, h1, h2, -⟩ := c'
    split_ifs at f with g g'
    · obtain ⟨again, y, e, f⟩ := f
      have e' := e
      simp only [Prod.mk.injEq] at e
      exact ⟨y, e.1, by rwa [e.2.1, e.2.2], by rwa [e.2.2], by rwa [if_pos (v.approval g), e.2.2], fun _ =>
        ⟨_, List.mem_append_right _ (List.mem_singleton_self _), by simp [show r.again = true from again], e'.symm⟩⟩
    · exact ⟨_, rfl, h1, h2, by rwa [if_pos g'], fun k => absurd k g⟩
    · exact ⟨_, rfl, h1, h2, by rwa [if_neg g'], fun k => absurd k g⟩
  · exact renamed_no h (if_neg c) (if_neg fun f => c ⟨f.1, t.1 f.2⟩)
theorem renamed_approved (hp : ∀ u ∈ p.runs, u.req.S ⊆ u.req.O ∧ #u.req.S = Γ.approvers) (m : ℕ)
    (fix : ∀ u ∈ p.runs, u.sent = false → Γ.fixed = true) : Renamed φ reqs i J H C cap a s Q R (.approved i m) p st := by
  have e' := h.run m
  rcases e : p.runs[m]? with _ | ⟨r, _ | _, v, _ | _⟩ <;> rw [e] at e'
  case some.false.true =>
    have hu := List.mem_of_getElem? e
    refine renamed_began (r := r) (r' := onRun φ r) (f := Started Γ C (alone reqs p) r.S r)
      (f' := Started Γ C st r.S (onRun φ r))
      (h.approved m (r := r) (h.inside.2.2 _ hu) v) (keeps_set (u' := ⟨r, true, v, true⟩) e rfl rfl rfl) ?_ ?_ fun f => ⟨onRun φ r, rfl, (hp _ hu).1, (hp _ hu).2, by
        rw [if_pos (fix _ hu rfl)]; exact started_put (keeps_set (u' := ⟨onRun φ r, true, v, true⟩) e' rfl rfl rfl) f,
        fun _ => ⟨⟨r, true, v, true⟩, List.mem_set (List.getElem?_eq_some_iff.1 e).1 _, rfl, rfl⟩⟩
    · simp only [Solo, memory, alone, e]
      exact settles_eq (st := alone reqs p) (i := i) (p := approvedAt p m r v) a.2 s .rfl
    · simp only [onAsk, memory, e', Option.map_some]
      exact settles_eq a.2 s .rfl
  all_goals exact renamed_no h (by simp only [Solo, memory, alone, e]) (by simp only [onAsk, memory, e', Option.map_some, Option.map_none])
theorem renamed_reply (m : ℕ) (y : Reply) : Renamed φ reqs i J H C cap a s Q R (.reply i m y) p st := by
  have e' := h.run m
  rcases e : p.runs[m]? with _ | ⟨r, _ | _, v, _ | _⟩ <;> rw [e] at e'
  case some.true.true =>
    have hu := List.mem_of_getElem? e
    generalize hc : chalOf Γ H (a, image a.2 s) r (v ++ [y]).head? = c
    generalize ht : step Γ r (fun b => scale (c b).2 (low (image a.2 s))) (v ++ [y]) = t
    have h1 := h.act Γ m (u := ⟨r, true, v ++ [y], true⟩) (h.inside.2.2 ⟨r, true, v, true⟩ hu) t
    have k : KeepsRuns p (p.act Γ m ⟨r, true, v ++ [y], true⟩ t) :=
      (runs_act p m _ t).elim (keeps_set (u' := ⟨r, true, v ++ [y], true⟩) e rfl rfl ·)
        (keeps_set (u' := ⟨r, true, v ++ [y], false⟩) e rfl rfl ·)
    have e1 : ∃ z : State Γ.N (Held noRule), z.party i = p.act Γ m ⟨r, true, v ++ [y], true⟩ t ∧
        Solo (J := J) (H := H) (C := C) (a := a) (s := s) (reqs := reqs) (p := p) (.reply i m y) = pure (.done, z) := by
      simp only [Solo, memory, alone, e, challenges_eq Γ _ (fun _ => rfl), pure_bind, hc, ht]
      cases t <;> exact ⟨_, by simp, rfl⟩
    obtain ⟨z, hz, e1⟩ := e1
    by_cases rel : ∃ b, t = .release b
    · obtain ⟨b, rfl⟩ := rel
      let z' := put st i ((st.party i).act Γ m ⟨onRun φ r, true, v ++ [y], true⟩ (.release b))
      let pair := (r.msg, assemble a.2 (image a.2 s) (topsIn v b) (c b).1 (c b).2
        (modq (st.values.nonce ((onRun φ r).attempts.getD b default)) + scale (c b).2 (modq s.1)))
      refine ⟨.done, _, .done, { z' with given := if Started Γ C z' r.O (onRun φ r) then pair :: st.given else st.given },
        (rules_of e1).trans (by rw [hz]), ?_, .inl ⟨rfl, rfl⟩, by simpa [z', put] using h1, k, fun _ c => update_of_ne c _ _, rfl, rfl,
        .inl rfl, fun _ => .inl, fun w hw => ?_⟩
      · simp only [onAsk, memory, e', Option.map_some, challenges_eq Γ _ (fun _ => rfl), pure_bind, chalOf_onRun, step_onRun, hc, ht]
        rfl
      · dsimp only at hw
        split_ifs at hw with g
        · refine (List.mem_cons.1 hw).symm.imp_right fun w => ⟨⟨r, true, v ++ [y], false⟩, ?_, c, b, ?_, ht, g, w.trans ?_⟩
          · show _ ∈ (p.runs.set m _).set m _
            exact List.mem_set (by simpa using (List.getElem?_eq_some_iff.1 e).1) _
          · exact (challenges_eq Γ _ (fun _ => rfl) _ _).trans (congrArg _ hc)
          · clear w hw
            cases v with
            | nil => cases y <;> cases ht
            | cons w' v => cases w' <;> rfl
        · exact .inl hw
    · refine ⟨.done, _, .done, put st i ((st.party i).act Γ m ⟨onRun φ r, true, v ++ [y], true⟩ t),
        (rules_of e1).trans (by rw [hz]), ?_, .inl ⟨rfl, rfl⟩, by simpa [put] using h1, k, fun _ c => update_of_ne c _ _, rfl, rfl,
        .inl rfl, fun _ => .inl, fun _ => .inl⟩
      simp only [onAsk, memory, e', Option.map_some, challenges_eq Γ _ (fun _ => rfl), pure_bind, chalOf_onRun, step_onRun, hc, ht]
      cases t <;> first | rfl | exact (rel ⟨_, rfl⟩).elim
  all_goals exact renamed_no h (by simp only [Solo, memory, alone, e]) (by simp only [onAsk, memory, e', Option.map_some, Option.map_none])
omit h

theorem rulesRenamed : RulesRenamed := fun Γ G J ρ H C cap a s Q R φ reqs i x p st v hx h hs hp go => by
  show Renamed φ reqs i J H C cap a s Q R x p st
  cases x <;> try exact hx.elim
  · exact hx ▸ renamed_approve h _
  · obtain ⟨rfl, hb⟩ := hx
    exact renamed_verdict h hs hb _ fun e => go _ (e ▸ rfl)
  · obtain ⟨rfl, hr⟩ := hx
    exact renamed_start h v hs hr
  · exact hx ▸ renamed_approved h (fun u hu => ⟨(hp u hu).1, (hp u hu).2.1⟩) _ fun u hu e => v.approval ((hp u hu).2.2 e)
  · exact hx ▸ renamed_reply h _ _
  · exact hx ▸ renamed_closeRun h _
  · obtain ⟨rfl, hb⟩ := hx
    exact renamed_closeAttempt h hb
  · obtain ⟨rfl, hb⟩ := hx
    exact renamed_drop h _ hb
  · obtain rfl := hx
    exact renamed_restart h
theorem joinRenamed : JoinRenamed := fun Γ G J ρ H C cap a s Q R φ reqs i r p st h hs hn => by
  obtain ⟨⟨T, hT, e⟩, hr⟩ := hs reqs.length r (by simp)
  have hB : (alone (reqs ++ [r]) p).batches[reqs.length]? = some ⟨r, true, false, false⟩ := by simp [alone]
  have t := mayJoin_iff h hs hn
  by_cases c : i ∉ C ∧ MayJoin Γ (alone (reqs ++ [r]) p) i reqs.length r
  · refine ⟨.done, joinAt p reqs.length r, .done, put st i (joinAt (st.party i) (φ reqs.length) T.req),
      (rules_of (o := .done) (v := put (alone (reqs ++ [r]) p) i (joinAt p reqs.length r)) ?_).trans (by simp [put]), ?_,
      .inl ⟨rfl, rfl, by simpa [put, e] using h.join hn hr, rfl, by simp [put]⟩⟩
    · simp only [Solo, memory, Protocol.host, hB]
      exact if_pos c
    · simp only [memory, Protocol.host, Option.mem_def.1 hT]
      exact if_pos ⟨c.1, e ▸ t.2 c.2⟩
  · refine ⟨.refused, p, .refused, st, rules_of (v := alone (reqs ++ [r]) p) ?_, ?_, .inr ⟨rfl, rfl, rfl⟩⟩
    · simp only [Solo, memory, Protocol.host, hB]
      exact if_neg c
    · simp only [memory, Protocol.host, Option.mem_def.1 hT]
      exact if_neg fun f => c ⟨f.1, t.1 (e ▸ f.2)⟩
end ExactSeeds.SlotBatch.Joined.Proof

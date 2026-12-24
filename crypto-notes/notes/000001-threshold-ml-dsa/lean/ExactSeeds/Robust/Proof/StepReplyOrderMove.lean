import ExactSeeds.Robust.Proof.StepReplyDefs
/-! The order of acts after a party has moved or closed a task. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Setup.Taking
open Classical Finset Function Common Engine Relation
variable {X : Setup} {μ : X.G.Streams} {m : X.Mem} {st st' st₁ st₁' : X.St} {s : X.Party} {L : X.BoxLog} {T T' : X.Tb} {x : X.G.Log}
  {W : VaultLog X.G} {p : X.Pub} {pend : X.Pend} {u v : X.G.Sight} {e : X.G.Msg} {y : X.G.Dg × X.G.Coins} {i j : X.G.H} {n a g : ℕ}
  {k : Check} {r : Request X.Γ} {au : Bool}

theorem entered_mono (g' : Keeps st st₁) (h : Entered st j u) : Entered st₁ j u := by
  unfold Entered at h ⊢
  rcases k : u.key with r | l <;> rw [k] at h
  · exact HasSent.mono h g'
  · exact g'.audits h
theorem run_au (h : u.key = .inl r) : u.au = false := by
  rcases k : u.au with _ | _
  · rfl
  · obtain ⟨l, e⟩ := au_iff.1 k
    rw [h] at e; cases e
theorem au_congr (h : v.key = u.key) (q : u.au = true) : v.au = true := au_iff.2 (h ▸ au_iff.1 q)

/-- The task number `n` of party `i` of the kind `au` has moved or closed, and no other has changed. -/
theorem order_moved (o : Order p none) {R : Bool → X.G.H → List (Option X.G.Sight)} {E : X.G.H → List X.Shut}
    (reach : Reach X.C X.cap (hintOf X.H X.pk) X.topOf st₁) (keeps : Keeps p.st st₁) (batches : st₁.batches = p.st.batches)
    (count : ∀ j, (st₁.party j).runs.length = (p.st.party j).runs.length)
    (request : ∀ j, ∀ z ∈ (st₁.party j).runs, ∃ z' ∈ (p.st.party j).runs, z'.req = z.req)
    (stays : ∀ j (n' : ℕ), ¬ (au = false ∧ j = i ∧ n' = n) → (st₁.party j).runs[n']? = (p.st.party j).runs[n']?)
    (other : ∀ au' j (n' : ℕ), ¬ (au' = au ∧ j = i ∧ n' = n) → (R au' j)[n']? = (p.m.tasks au' j)[n']?)
    (len : ∀ au' j, (R au' j).length = (p.m.tasks au' j).length)
    (sub : ∀ z, (R au i)[n]? = some (some z) → (p.m.tasks au i)[n]? = some (some z) ∧ ∃ v, pend = some (i, n, v) ∧ v.au = au)
    (shut : au = false → (R au i)[n]? = some none → ∃ z, (st₁.party i).runs[n]? = some z ∧ z.live = false)
    (ended : ∀ j, ∀ z ∈ E j, ∃ u, X.InRun p.m p.T u ∧ X.Closes p.T u z ∧ p.said u.g j)
    (pe : ∀ i' n' v, pend = some (i', n', v) → (∃ u, (p.m.tasks v.au i')[n']? = some (some u) ∧ v.key = u.key) ∧
      i' ∈ v.O \ X.C ∧ Fit v ∧ p.Leads v ∧ v.step X.t ≠ .stop ∧ ¬ p.said v.g i' ∧ p.Came i' v ∧ p.Newest i' v ∧ Entered st₁ i' v ∧
      ∀ r, v.key = .inl r → ∃ live : Bool, (st₁.party i').runs[n']? = some ⟨r, v.view, live⟩ ∧ (live ↔ v.Goes X.t)) :
    Order { p with m := { p.m with tasks := R, ended := E }, st := st₁ } pend := by
  have old {au' j} {n' : ℕ} {z} (h : (R au' j)[n']? = some (some z)) : (p.m.tasks au' j)[n']? = some (some z) := by
    by_cases e : au' = au ∧ j = i ∧ n' = n
    · obtain ⟨rfl, rfl, rfl⟩ := e
      exact (sub z h).1
    · exact other au' j n' e ▸ h
  refine ⟨reach, ?_, fun b => ?_, fun b => ?_, fun h => ?_, o.shown, ⟨o.tidy.calls, o.tidy.batches, o.tidy.offers⟩,
    fun j => ((len false j).trans (o.length j)).trans (count j).symm, fun j z h => ?_, fun j n' h _ => ?_, fun au' j n' u h k => ?_,
    fun i' n' v e => ?_, fun g j h => ?_, o.line, ended, o.freed, o.seats, o.seated, o.tight, fun j n₁ n₂ u w h h' e => ?_, o.here⟩
  · change p.m.reqs = st₁.batches.map _
    rw [batches]; exact o.reqs
  · change p.m.digest b ≠ none ↔ ∃ B, st₁.batches[b]? = some B ∧ _
    rw [batches]; exact o.going b
  · change p.m.passed b ↔ ∃ B, st₁.batches[b]? = some B ∧ _
    rw [batches]; exact o.passed b
  · change _ ∧ ∀ b, ¬ ∃ B, st₁.batches[b]? = some B ∧ _
    rw [batches]; exact o.known h
  · obtain ⟨z', h', e⟩ := request j z h
    exact e ▸ o.named j z' h'
  · by_cases e : false = au ∧ j = i ∧ n' = n
    · obtain ⟨rfl, rfl, rfl⟩ := e
      exact shut rfl h
    · exact stays j n' (fun k => e ⟨k.1.symm, k.2⟩) ▸ o.shut j n' (other false j n' e ▸ h) fun _ => .inl nofun
  · have away : ¬ (au' = au ∧ j = i ∧ n' = n) := by
      rintro ⟨rfl, rfl, rfl⟩
      exact let ⟨v, e, e'⟩ := (sub u h).2; k v e e'
    obtain ⟨a, b, c, d, e, f, g⟩ := o.tasks au' j n' u (old h) nofun
    refine ⟨a, b, c, d, e, f, fun r q => ?_⟩
    exact (stays j n' fun k => away ⟨(b.symm.trans (run_au q)).trans k.1.symm, k.2⟩).trans (g r q)
  · obtain ⟨⟨u, q, -⟩, a, b, c⟩ := pe i' n' v e
    exact ⟨a, b, (len v.au i').symm ▸ (List.getElem?_eq_some_iff.1 q).1, c⟩
  · exact let ⟨u, a, b, c, d, e, f⟩ := o.said g j h; ⟨u, a, b, c, d, entered_mono keeps e, f⟩
  · rcases h' with h' | h'
    · exact o.apart j n₁ n₂ u w (old h) (.inl (old h')) e
    · obtain ⟨⟨u', q, k⟩, -⟩ := pe j n₁ w h'
      rw [au_congr e (o.tasks true j n₂ u (old h) nofun).2.1] at q
      exact o.apart j n₁ n₂ u u' (old h) (.inl q) (k.symm.trans e)

theorem steps_follows (h : X.Steps T u v) : X.Follows u v := let ⟨e, y, a, _, b⟩ := h; ⟨e, y, a, b⟩
theorem round_le (h : ReflTransGen (X.Steps T) u v) : u.round ≤ v.round := by
  induction h with
  | refl => rfl
  | tail _ s ih => rw [follows_round (steps_follows s)]; omega
/-- What holds of the view after the newest view of a task. -/
theorem pending (o : Order p none) (run : (p.m.tasks au i)[n]? = some (some u)) (stp : X.Steps p.T u v) (w : Cleared p u) :
    v.key = u.key ∧ v.au = au ∧ i ∈ v.O \ X.C ∧ Fit v ∧ p.Leads v ∧ ¬ p.said v.g i ∧ p.Came i v ∧ p.Newest i v := by
  obtain ⟨-, kind, ld, -, sd, nw, -⟩ := o.tasks au i n u run nofun
  obtain ⟨mem, fit, -⟩ := o.of_said ld sd
  obtain ⟨key, set, -, -, kind', -⟩ := after_key (path_after (.single stp))
  have lv : p.Leads v := Leads.path ld (.single stp)
  have rd := follows_round (steps_follows stp)
  refine ⟨key, kind'.trans kind, set ▸ mem, by unfold Fit at fit ⊢; rwa [set], lv, fun h => ?_, fun u' lu s' => ?_,
    fun u' lu su e => (nw u' lu su (e.trans key)).tail stp⟩
  · have := round_le (nw v lv h key)
    omega
  · rcases s' with s' | ⟨z, zs, g, -, -, e, -⟩
    · obtain rfl := Leads.parent o.tidy lu ld s' stp
      exact ⟨sd, w⟩
    · have : v.round = 0 := by rw [e]; rfl
      omega
theorem audit_step {l} (h : u.task = .audit l) : u.step X.t =
    match u.view with | [] => .levels 0 0 | [_] => .commit .first 0 0 | [_, _] => .reveal .first 0 0 | _ => .stop := by
  unfold Sight.step
  rw [h]
  rcases u.view with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> rfl
theorem audit_task (h : u.au = true) : ∃ l, u.task = .audit l := by
  obtain ⟨l, e⟩ := au_iff.1 h
  unfold Sight.key at e
  rcases k : u.task with _ | l' <;> rw [k] at e
  · cases e
  · exact ⟨l', rfl⟩
/-- An audit does not come to a stop before its reveal. -/
theorem audit_goes (h : u.au = true) (q : u.Goes X.t) (nr : ¬ u.Reveals X.t) (f : X.Follows u v) : v.step X.t ≠ .stop := by
  obtain ⟨l, k⟩ := audit_task h
  have k' : v.task = .audit l := (after_task (.single f)).trans k
  obtain ⟨e, y, -, rfl⟩ := f
  have one : u.view.length ≤ 1 := by
    have s := audit_step k
    rcases d : u.view with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> rw [d] at s
    · simp
    · simp
    · exact (nr ⟨_, _, _, s⟩).elim
    · exact (q.1 s).elim
  have more : (u.replies X.t e (X.ch u e)).length ≤ 1 := by
    unfold Sight.replies Sight.skips
    by_cases d : u.Ends X.t
    · rw [if_pos d, if_neg]
      · simp
      · rintro ⟨⟨a, g, s⟩, -⟩
        have vw : (u.took X.t e (X.ch u e)).view = u.view ++ [u.said X.t e] := if_pos d
        rw [audit_step (u := u.took X.t e (X.ch u e)) k, vw] at s
        rcases d' : u.view with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> rw [d'] at s <;> cases s
    · rw [if_neg d]
      split_ifs <;> simp
  have two : (X.next u e y).view.length ≤ 2 := by rw [next_view, List.length_append]; omega
  rw [audit_step k']
  rcases d : (X.next u e y).view with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> rw [d] at two
  · nofun
  · nofun
  · nofun
  · simp at two
theorem put_other {au' : Bool} {n' : ℕ} {z} (h : ¬ (au' = au ∧ j = i ∧ n' = n)) :
    ((m.put au i n z).tasks au' j)[n']? = (m.tasks au' j)[n']? := by
  change (update m.tasks au _ au' j)[n']? = _
  by_cases e : au' = au
  · subst e
    rw [update_self]
    by_cases e : j = i
    · subst e; rw [update_self]; exact List.getElem?_set_ne fun k => h ⟨rfl, rfl, k.symm⟩
    · rw [update_of_ne e]
  · rw [update_of_ne e]
theorem put_length (au' : Bool) (j) {z} : ((m.put au i n z).tasks au' j).length = (m.tasks au' j).length := by
  change (update m.tasks au _ au' j).length = _
  by_cases e : au' = au
  · subst e
    rw [update_self]
    by_cases e : j = i
    · subst e; rw [update_self]; exact List.length_set
    · rw [update_of_ne e]
  · rw [update_of_ne e]
theorem put_none (z) : ((m.put au i n none).tasks au i)[n]? ≠ some (some z) := by
  change (update m.tasks au _ au i)[n]? ≠ _
  rw [update_self, update_self, List.getElem?_set_self']
  cases (m.tasks au i)[n]? <;> simp
end ExactSeeds.Robust.Proof.Setup.Taking

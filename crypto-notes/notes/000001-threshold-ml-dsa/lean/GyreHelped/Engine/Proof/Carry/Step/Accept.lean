import GyreHelped.Engine.Proof.Carry.Step.AcceptFold
/-! # The step of a take

The game answers the take of a label from its state and from whether the holder has a key of the label's run, which is the same on
linked tables. The middle game answers alike, and at the first take of a label of the planted run it also names the holders' keys,
if it has not yet, and hands off the label's live attempts in order. The states stay beside each other (`stepAccept`). -/
noncomputable section
namespace GyreHelped.Engine
open Classical Finset Function Common

variable {p : Setup} {L : Layer.LockField}

section Accept
variable (H : Bytes → Out) (expandA : Rho → Mat) (sl : Key.Slots L) {n : ℕ}

/-- The states stay beside each other when the game's state changes only its nonces and takes, the planted run's lanes stay, and
the planted run has a take after the change exactly when it had one before. -/
theorem Beside.keepTakes {gp : ℕ} {x : Draws p L n} {s : State p L} {z : SimState p L} {u : Bare.State (Name p) L p.N}
    (hb : Beside expandA sl gp x s (z, u)) (ns : List (Fin p.N × Bool))
    (ts : List (Fin p.N × Label p × (ℕ → Fin p.M → Layer.Share L p.N)))
    (hl : ∀ r, s.born[gp]? = some r → State.lanes { s with nonces := ns, takes := ts } r = s.lanes r)
    (ht : ∀ r, s.born[gp]? = some r → ((∃ y ∈ ts, y.2.1.rid.run = r) ↔ ∃ y ∈ s.takes, y.2.1.rid.run = r)) :
    Beside expandA sl gp x { s with nonces := ns, takes := ts }
      ({ z with s := { s with nonces := ns, takes := ts }, gcache := fun _ => none }, u) := by
  refine ⟨rfl, rfl, hb.asked, hb.keyed, hb.named.trans (exists_congr fun r => and_congr_right fun hr => (ht r hr).symm),
    fun K r hK hr => ?_, ?_, fun a => ?_, hb.v3⟩
  · rw [hb.K K r hK hr]
    unfold namedK
    rw [heldKey_congr expandA sl x.1 (s := s) (s' := { s with nonces := ns, takes := ts }) rfl]
  · refine hb.count.trans ?_
    cases hr : s.born[gp]? with
    | none => simp only [hr, Option.map_none]
    | some r => simp only [hr, Option.map_some, hl r hr]
  · refine (hb.recs a).trans ?_
    cases hr : s.born[gp]? with
    | none => simp only [hr, Option.bind_none]
    | some r => simp only [hr, Option.bind_some, hl r hr]; rfl

/-- The middle game's answer to a take is the game's on the simulator's table, with no call and no draw, and the states stay beside
each other. -/
theorem mid_accept (gp : ℕ) (x : Draws p L n) (s : State p L) (w : MidState p L) (hb : Beside expandA sl gp x s w)
    (i : Fin p.N) (lab : Label p) (named : ℕ → Fin p.M → Layer.Share L p.N) (hR : ∀ y ∈ s.takes, y.2.1.req.groups.Nodup)
    (h1 : ∀ a j, (s.msg1 a j).isSome → (s.took a j).isSome) (h2 : ∀ a j, (s.e2 a j).isSome → (s.msg1 a j).isSome) :
    ∃ w', midHost H expandA sl gp x (.accept i lab named) w =
        pure ((acceptOut (holderKey expandA sl x.1 s i lab.rid.run).isSome s i lab named).1, w') ∧
      Beside expandA sl gp x (acceptOut (holderKey expandA sl x.1 s i lab.rid.run).isSome s i lab named).2 w' := by
  obtain ⟨⟨s₀, keyed, asked, gc⟩, u⟩ := w
  obtain rfl : s₀ = s := hb.sim
  simp only [midHost, midAnswer, simAnswer, simHost, accept_pure, serve_pure, map_pure, pure_bind]
  generalize (holderKey expandA sl x.1 s₀ i lab.rid.run).isSome = key
  rcases acceptOut_cases key s₀ i lab named with ⟨ns, e⟩ | ⟨hrules, ns, e⟩
  · rw [e, if_neg (by simp), serve_pure, map_pure]
    exact ⟨_, rfl, hb.keepTakes expandA sl ns s₀.takes (fun _ _ => rfl) fun _ _ => Iff.rfl⟩
  rw [e]
  by_cases hc : s₀.born[gp]? = some lab.rid.run ∧ ¬ ∃ y ∈ s₀.takes, y.2.1 = lab
  swap
  · rw [if_neg fun h => hc h.2, serve_pure, map_pure]
    have old : ∀ r, s₀.born[gp]? = some r → lab.rid.run = r → ∃ y ∈ s₀.takes, y.2.1 = lab := fun r hr e =>
      not_not.1 fun h => hc ⟨e ▸ hr, h⟩
    refine ⟨_, rfl, hb.keepTakes expandA sl ns _ (fun r hr => ?_) fun r hr => ⟨?_, ?_⟩⟩
    · rw [lanes_eq, lanes_eq, List.map_append]
      by_cases e : lab.rid.run = r
      · exact lanesFrom_old (List.mem_map.2 (old r hr e)) r
      · exact lanesFrom_other _ e
    · rintro ⟨y, hy, e⟩
      rcases List.mem_append.1 hy with hy | hy
      · exact ⟨y, hy, e⟩
      · obtain rfl := List.mem_singleton.1 hy
        obtain ⟨y', hy', e'⟩ := old r hr e
        exact ⟨y', hy', e' ▸ e⟩
    · exact fun ⟨y, hy, e⟩ => ⟨y, List.mem_append_left _ hy, e⟩
  obtain ⟨hr, hnew⟩ := hc
  have hnew' : lab ∉ s₀.takes.map (·.2.1) := fun h => hnew (List.mem_map.1 h)
  set s' : State p L := { s₀ with nonces := ns, takes := s₀.takes ++ [(i, lab, named)] } with hs'
  have hlanes : s'.lanes lab.rid.run = s₀.lanes lab.rid.run ++ lab.live := by
    rw [lanes_eq, lanes_eq, List.map_append]
    exact (lanesFrom_new hnew' _).trans (by rw [if_pos rfl])
  have hfilter : (s'.lanes lab.rid.run).filter (·.1 = lab) = lab.live := by
    rw [lanes_eq, List.map_append]
    exact lanesFrom_filter hnew'
  have hnodup : (s₀.lanes lab.rid.run ++ lab.live).Nodup := by
    rw [← hlanes, lanes_eq]
    refine lanesFrom_nodup (fun lab' hl => ?_) _
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hl
    rcases List.mem_append.1 hy with hy | hy
    · exact hR y hy
    · obtain rfl := List.mem_singleton.1 hy
      exact hrules.2.1
  have hfresh : ∀ a ∈ lab.live, a.1 = lab ∧ (s'.msg1 a = fun _ => none) ∧ s'.e2 a = fun _ => none := by
    intro a ha
    have m1 : ∀ j, ¬ (s₀.msg1 a j).isSome := fun j h => by
      have := h1 a j h
      unfold State.took at this
      rw [Option.isSome_map, List.find?_isSome] at this
      obtain ⟨y, hy, e⟩ := this
      exact hnew ⟨y, hy, (of_decide_eq_true e).2.trans (Label.mem_live ha)⟩
    exact ⟨Label.mem_live ha, funext fun j => Option.not_isSome_iff_eq_none.1 (m1 j),
      funext fun j => Option.not_isSome_iff_eq_none.1 fun h => m1 j (h2 a j h)⟩
  have hcount : u.count = min n (s₀.lanes lab.rid.run).length := by simpa only [hr, Option.map_some, Option.getD_some] using hb.count
  obtain rfl : asked = u.count := hb.asked
  have finish : ∀ u₁ : Bare.State (Name p) L p.N, u₁.K = some (namedK expandA sl x s' lab.rid.run) → u₁.count = u.count →
      u₁.nonces = u.nonces → RecsOf expandA x (namedK expandA sl x s' lab.rid.run) s' (s₀.lanes lab.rid.run) u₁ →
      ∃ u' : Bare.State (Name p) L p.N,
        (lab.live.foldlM (fun k a => if k < n then (fun _ => k + 1) <$> bare (p := p) (L := L) H expandA
            (.handoff a ((a.pub.map (·.2)).getD 0) lab.req.signers (fun _ => 0) 0) else pure k) u.count).serve
          (midCallOn H expandA x) u₁ = pure (u'.count, u') ∧
        Beside expandA sl gp x s' (⟨s', true, u'.count, fun _ => none⟩, u') := by
    intro u₁ k1 k2 k3 k4
    obtain ⟨u', e, g1, g2, g3, g4⟩ := serve_handoffs H expandA x _ s' lab hrules.2.2.1 lab.live _ u₁ k1 (k2.trans hcount) k4
      hnodup hfresh
    have hr' : s'.born[gp]? = some lab.rid.run := hr
    refine ⟨u', k2 ▸ e, rfl, rfl, rfl, by simp [g1], ?_, fun K r hK hb' => ?_, ?_, fun a => ?_, fun a rec j ha hj => ?_⟩
    · simp only [g1, Option.isSome_some, true_iff]
      exact ⟨_, hr', (i, lab, named), List.mem_append_right _ (.head _), rfl⟩
    · obtain rfl : lab.rid.run = r := Option.some.inj (hr'.symm.trans hb')
      exact (Option.some.inj (g1.symm.trans hK)).symm
    · simp only [hr', Option.map_some, Option.getD_some, hlanes, g2]
    · simp only [hr', Option.bind_some, hlanes, g1, Option.map_some]
      exact g3 a
    · obtain ⟨rec₀, q1, q2⟩ := g4 a rec j ha hj
      exact hb.v3 a rec₀ j (k3 ▸ q1) q2
  rw [if_pos ⟨rfl, hr, hnew⟩, hfilter]
  have hkeyed : keyed = u.K.isSome := hb.keyed
  cases hK : u.K with
  | some K =>
    have eK : K = namedK expandA sl x s' lab.rid.run := by
      rw [hb.K K _ hK hr]
      unfold namedK
      rw [heldKey_congr expandA sl x.1 (s := s₀) (s' := s') rfl]
    obtain ⟨u', e, hb'⟩ := finish u (eK ▸ hK) rfl rfl fun a => by
      have := hb.recs a
      simp only [hr, Option.bind_some, hK, Option.map_some, eK] at this
      exact this
    rw [if_pos (by simp [hkeyed, hK]), serve_seq, e]
    exact ⟨_, rfl, hb'⟩
  | none =>
    have hnil : s₀.lanes lab.rid.run = [] := List.eq_nil_iff_forall_not_mem.2 fun a ha => by
      obtain ⟨q1, q2, -⟩ := mem_lanesFrom.1 ha
      obtain ⟨y, hy, e⟩ := List.mem_map.1 q1
      have := hb.named.2 ⟨_, hr, y, hy, e ▸ q2⟩
      simp [hK] at this
    obtain ⟨u', e, hb'⟩ := finish { u with K := some (namedK expandA sl x s' lab.rid.run) } rfl rfl rfl fun a => by
      have := hb.recs a
      simp only [hr, Option.bind_some, hnil] at this
      rw [hnil]
      simpa using this
    rw [if_neg (by simp [hkeyed, hK]), serve_seq, bare, serve_call]
    simp only [midCall, partiesU, hK, pure_bind, serve_seq]
    refine ⟨_, ?_, hb'⟩
    exact congrArg (fun c => _ <$> (c >>= _)) e
end Accept

/-- **The take of a label** is a step. -/
theorem stepAccept : StepAccept := by
  intro p L sl H expandA gp n π ω₁ x hp hL mv hmv s w hs hl hb
  obtain ⟨i, lab, named, rfl⟩ : ∃ i lab named, mv = .accept i lab named := by
    cases mv <;> first | exact ⟨_, _, _, rfl⟩ | simp at hmv
  have basic := (reaches p L sl H expandA ω₁ hp).2 s hs
  have hkey : (holderKey expandA sl ω₁ s i lab.rid.run).isSome = (holderKey expandA sl x.1 s i lab.rid.run).isSome := by
    by_cases hr : π.born[gp]? = some lab.rid.run
    · simpa only [Option.isSome_map] using congrArg Option.isSome (hL.holders _ s i hr hs hl).1
    · exact holderKey_isSome_agree expandA sl (hL.agree _ hr) s i
  obtain ⟨w', e, hb'⟩ := mid_accept H expandA sl gp x s w hb i lab named
    (fun y hy => (basic.takes y.1 y.2.1 y.2.2 hy).2.1.2.1) (fun a j h => (basic.sent a j h).2) (e2_msg1 H expandA sl ω₁ s hs)
  rw [e, hostReal, answer, accept_pure, via_pure, hkey]
  exact .ret fun _ => ⟨rfl, hb'⟩
end GyreHelped.Engine

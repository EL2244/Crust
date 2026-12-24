import ExactSeeds.SlotBatch.Proof.Joined.WholeSingleCode
/-! # The parties that ask for labels run the code of the parties on tables, on any points -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Transfer.Key
open Classical Finset Function Common Setup
open SlotRuns (Engine)
open SlotRuns.Engine (front)
open SlotRuns.Proof.Hop (via_front sideVia)
open SeedEngine.Setting (Call)
open Keys.One (front_same front_cold rules_cold Blind map_two)
open WholeCounts (isAct isAct_cases hostOn_other)
open Whole.Single

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {H : Bytes → Out} {C : Finset G.H} {pk : Online.Key} {key : G.H → G.Wires}
  {k : G.Streams × (G.H → G.Wires)} {st : J.State} {hid : G.Streams} {Q : Type} {R : Q → Type}
  {lift : (y : J.E.Call ⊕ G.Hash) → Prog Q R (Two (Call.Ans J.E) Engine.Hash.Ans y)}
  {read : J.State → G.H → G.Sight → Prog Q R G.Streams} {g : (c : Q) → J.Code (R c)} {O : (l : Use G) → l.Ans}
theorem close_table (mix : Use.table O = hid.mix C k.1) (c : st.known ≠ none) (i : G.H) (u : G.Sight) :
    Close i u (got O st i u) (reads C hid (named k st) i) := by
  obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 c
  have : reads C hid (named k st) i = labelled (st.party i).books (Use.table O) := by
    simp only [reads, named, hz, mix]; rfl
  exact this ▸ close_got fun l _ => (congrFun (tableEquiv.left_inv O) l).symm
theorem hostOn_same (mix : Use.table O = hid.mix C k.1) (hl : ∀ c, onEngine isFix c = false → (lift c).via g = call c)
    (hr : ∀ i u, (read st i u).via g = pure (got O st i u)) {x : J.Calls} (n : ∀ t u k, x ≠ .inr (.fix t u k))
    (c : st.known ≠ none ∨ Empty' st) :
    hostOn call H C pk key (fun st i _ => pure (reads C hid st i)) x (named k st) = (fun r => (r.1, named k r.2)) <$>
      (hostOn lift H C pk key read x st).via g := by
  have ru (i x p) : ((rules (J := J) H C pk.1 (standIn pk.2) i (st.party i).mem.reqs x p).via lift).via g =
      (rules H C pk.1 (standIn pk.2) i (st.party i).mem.reqs x p).via call := by
    rw [via_via]
    exact via_quiet (o := fun _ => true) nofun (quiet_rules ..)
  have act {i} {z : G.Ask noRule} (m : (∃ r l, z = .start i r l) ∨ (∃ n y, z = .approved i n y) ∨ ∃ n e y, z = .reply i n e y) :
      front (Q₀ := Empty) (R₀ := fun _ => Unit) (·.elim) oracle (fun z => pure (H z)) pk
        (sideOn call H C pk key (fun st i _ => pure (reads C hid st i)) (named k st) i) (.inr z) ((st.party i).mem, (st.party i).mind) =
      (front (Q₀ := Empty) (R₀ := fun _ => Unit) (·.elim) (fun z => lift (.inr z)) (fun z => pure (H z)) pk
        (sideOn lift H C pk key read st i) (.inr z) ((st.party i).mem, (st.party i).mind)).via g := by
    rw [via_front]
    have e₁ : (fun z => (lift (.inr z)).via g) = oracle := funext fun z => hl _ rfl
    have e₂ : (fun y : Empty => (y.elim : Prog Q R Unit).via g) = (·.elim) := funext nofun
    simp only [e₁, e₂, via_pure]
    rcases c with c | c
    · refine front_same _ _ _ _ (fun x _ => funext fun p => (ru i x p).symm) ?_ ?_ ?_ ?_ m _
      all_goals simp only [sideOn, sideVia, via_map, hr, map_pure]
      · funext _ _ u p
        refine congrArg (fun f => pure (f, p)) (funext fun v => ?_)
        split_ifs with h
        exacts [((close_table mix c i u).out v (ne_of_mem_erase h.2)).symm, rfl]
      · funext _ _ u y p
        rw [sum_congr rfl fun l hl => (close_table mix c i u).into l (ne_of_mem_erase hl)]
      · funext _ _ u y p
        simp only [(close_table mix c i u).toward]
        rfl
      · funext _ _ u y p
        rw [(close_table mix c i u).message]
        rfl
    · have q : (st.party i).mem.reqs = [] := by simp [Party.mem, (c i).1]
      have cold (r p) : (rules (J := J) H C pk.1 (standIn pk.2) i (st.party i).mem.reqs (.start i r) p).via call = pure (.refused, p) := by
        rw [q, rules_cold]; rfl
      rw [front_cold (H := H) (i := i) (c i).2 (m.imp_left fun ⟨r, l, e⟩ => ⟨r, l, e, cold _ _⟩),
        front_cold (H := H) (i := i) (c i).2 (m.imp_left fun ⟨r, l, e⟩ => ⟨r, l, e, (ru i _ _).trans (cold _ _)⟩)]
  have fin {i} {z : G.Ask noRule} (m : (∃ r l, z = .start i r l) ∨ (∃ n y, z = .approved i n y) ∨ ∃ n e y, z = .reply i n e y) :
      (fun y => (Answer.of J y.1, (named k st).put i { st.party i with mind := y.2.2, sights := y.2.1.runs i })) <$>
        front (Q₀ := Empty) (R₀ := fun _ => Unit) (·.elim) oracle (fun z => pure (H z)) pk
          (sideOn call H C pk key (fun st i _ => pure (reads C hid st i)) (named k st) i) (.inr z) ((st.party i).mem, (st.party i).mind) =
      (fun r => (r.1, named k r.2)) <$> Prog.via g
        ((fun y => (Answer.of J y.1, st.put i { st.party i with mind := y.2.2, sights := y.2.1.runs i })) <$>
          front (Q₀ := Empty) (R₀ := fun _ => Unit) (·.elim) (fun z => lift (.inr z)) (fun z => pure (H z)) pk
            (sideOn lift H C pk key read st i) (.inr z) ((st.party i).mem, (st.party i).mind)) := by
    rw [via_map, map_two, ← act m]; rfl
  cases h : isAct x
  · have b : Blind x := by
      rcases x with _ | ask
      · trivial
      · cases ask <;> first | trivial | exact absurd rfl (n _ _ _) | cases h
    rw [hostOn_other h, hostOn_other h, via_via, via_quiet hl (host_noFix n st), via_self, via_self]
    exact host_blind rfl b
  obtain ⟨i, r, rfl⟩ | ⟨i, n, y, rfl⟩ | ⟨i, n, e, y, rfl⟩ := isAct_cases h
  · simp only [hostOn]
    show Option.elim (own (st.party i).books r) _ _ = _
    cases own (st.party i).books r with
    | none => rfl
    | some x =>
      show (if Admits (st.party i).books x r.plan then _ else _) = _
      simp only [Option.elim]
      split_ifs
      exacts [fin (.inl ⟨_, _, rfl⟩), rfl]
  · exact fin (.inr (.inl ⟨_, _, rfl⟩))
  · exact fin (.inr (.inr ⟨_, _, _, rfl⟩))
end ExactSeeds.SlotBatch.Joined.Proof.Transfer.Key

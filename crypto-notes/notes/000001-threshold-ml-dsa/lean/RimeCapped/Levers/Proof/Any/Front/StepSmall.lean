import RimeCapped.Levers.Proof.Any.Front.Rules
/-! # Any T of N: the moves that draw no secret -/
noncomputable section
namespace RimeCapped.Levers.Any.Middle
open Classical Finset Function Common Levers.Row
open scoped ENNReal
open RimeCapped.Any (nearest Tag Masked)
open Levers.Mid (idx top lowPads highPads Secret secret Hidden hidden)
variable {G : Sharing} {D : Draws G} {a : Rho × Mat} {key : Key G}

/-- A call of the adversary at a cell that is not sealed. -/
theorem matches_call {t : St G} {T' : Table D} {b Q N : ℕ} (hs : t.Shape) (z : Spot G) (hz : ∀ d, z ≠ sealed d) (hQ : b + 1 ≤ Q) (hN : t.count ≤ N) :
    Matches a b (b + 1) t T' (guess N + clash Q N) (fun s => (·, s) <$> (call z : Code D _)) ((fun r => (r.1, t, r.2)) <$> run (call z) T') := by
  refine matches_plain (fun ω => ind (Covered t ω z) + clash Q N) (fun ω T hT => Below.unless _ fun nk => ?_) (fun r hr => ?_) ?_
  · have o : Open (D := D) t ω (call z) 1 := ⟨Prog.Calls.call_one z, Prog.Calls.call_zero (by simpa using nk) 0⟩
    exact ((lockstep hT o hQ hN).map fun r r' h => ⟨h.1, rfl, h.2.1⟩).weaken (by simp)
  · obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; rfl
  · rw [mean_add_const]; gcongr; exact mean_covered hs hz hN
theorem step_hash (y : Bytes) : StepAt D a key (.hash y) := fun t T' b Q N s hQ hN F h1 hn =>
  (matches_call (a := a) (T' := T') s.shape (.inl y) (fun _ e => by cases e) hQ hN F h1 hn).trans
    (add_le_add le_rfl (by simp [cost, Move.isOracle, St.tested]))
theorem step_ask (c : Cell G) : StepAt D a key (.ask c) := fun t T' b Q N s hQ hN F h1 hn =>
  (matches_call (a := a) (T' := T') s.shape (cell c) (fun _ e => by cases e) hQ hN F h1 hn).trans
    (add_le_add le_rfl (by simp [cost, Move.isOracle, St.tested]))

/-- A move that is certain on both sides and leaves the tables as they are. -/
theorem matches_pure {α : Type} {t t' : St G} {T' : Table D} {b b' : ℕ} {e : ℝ≥0∞} {d : State G → Code D (α × State G)} (v : α) (hb : b ≤ b')
    (hc : t'.count = t.count) (hd : ∀ ω, d (t.real ω) = pure (v, t'.real ω)) (h : ∀ ω T, Tabs a b t ω T T' → Tabs a b t' ω T T') :
    Matches a b b' t T' e d (pure (v, t', T')) :=
  matches_plain (fun _ => 0) (fun ω T hT => hd ω ▸ Below.pure ⟨rfl, rfl, (h ω T hT).mono hb⟩)
    (fun r hr => by rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact hc) (by simp)
theorem step_deal (rest : Vec 6 Fq) : StepAt D a key (.deal rest) := by
  intro t T' b Q N s _ _
  by_cases c : t.key.isSome
  · have e : answer D a key (.deal rest) (t, T') = pure (none, t, T') := congrArg pure (if_pos c)
    rw [e]
    exact matches_pure _ le_self_add rfl (fun ω => congrArg pure (if_pos c)) fun _ _ h => h
  · have e : answer D a key (.deal rest) (t, T') = pure (some (image a.2 (nearest (key.piece G.C))),
      { t with key := some (image a.2 (nearest (key.piece G.C)) + rest) }, T') := congrArg pure (if_neg c)
    rw [e]
    refine matches_pure _ le_self_add rfl (fun ω => congrArg pure (if_neg c)) fun _ _ h =>
      ⟨h.toBase.of_eq ⟨rfl, rfl, rfl, rfl⟩ h.joined h.aims (fun mu hm => ?_) fun u hu _ => ?_, fun g hg => ⟨(h.guards g hg).opened, (h.guards g hg).revealed⟩,
        h.seals.frame ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
    · obtain ⟨_, -, v, hv, -⟩ := h.aimed mu hm
      simp [hv] at c
    · obtain ⟨g, hg⟩ := s.shape.named (St.mem_all hu)
      exact absurd (s.keyed (by simp [hg])) c
theorem step_name (gid : Dig) : StepAt D a key (.name gid) := by
  intro t T' b Q N s _ _
  by_cases c : t.key.isSome ∧ t.gid = none
  · have e : answer D a key (.name gid) (t, T') = pure ((), { t with gid := some gid }, T') :=
      congrArg (fun s => pure ((), s, T')) (if_pos c)
    rw [e]
    refine matches_pure _ le_self_add rfl (fun ω => congrArg (fun s => pure ((), s)) (if_pos c)) fun ω _ h => ?_
    have z : ∀ u, u ∉ t.all := fun u hu => by simpa [c.2] using s.shape.named hu
    have z' : ∀ u, u ∉ t.sessions := fun u hu => z u (St.mem_all hu)
    have k (y) : Covered { t with gid := some gid } ω y ↔ Covered t ω y :=
      or_congr_right ⟨fun ⟨u, hu, _⟩ => (z u hu).elim, fun ⟨u, hu, _⟩ => (z u hu).elim⟩
    exact ⟨⟨fun y n => h.same y (mt (k y).2 n), fun y n => h.blank y ((k y).1 n), fun u hu => (z u hu).elim, h.size, h.clean,
      fun _ _ u hu => (z' u hu).elim, fun _ _ u hu => (z' u hu).elim, fun _ _ vw J hJ => let ⟨u, hu, _⟩ := (s.joined vw J hJ).1; (z' u hu).elim,
      fun _ _ vw X hX => let ⟨u, hu, _⟩ := (s.aims vw X hX).1; (z' u hu).elim, h.unread, h.aimed, h.cm,
      ⟨h.shape.nodup, h.shape.lt, h.shape.length, fun _ => rfl, h.shape.dead⟩, h.begun, h.keyed⟩,
      fun _ _ => ⟨fun u hu => (z' u hu).elim, fun u hu => (z' u hu).elim⟩, h.seals.frame ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
  · have e : answer D a key (.name gid) (t, T') = pure ((), t, T') := congrArg (fun s => pure ((), s, T')) (if_neg c)
    rw [e]
    exact matches_pure _ le_self_add rfl (fun ω => congrArg (fun s => pure ((), s)) (if_neg c)) fun _ _ h => h
theorem step_expire (h : ℕ) : StepAt D a key (.expire h) := by
  intro t T' b Q N s _ _ F h1 hn
  have := matches_take (a := a) (T' := T') (e := 0) (β := Unit) s h 0 (fun _ _ _ => failure) (fun _ _ => pure (none, T'))
    (le_self_add : b ≤ b + cost (G := G) (.expire h)) (fun _ _ _ _ => rfl) (fun _ _ _ _ c => absurd rfl c)
    (fun r => F (((), r.1.2), r.2)) (fun _ => h1 _) (hn.comp fun r : Option Unit × State G => ((), r.2))
  have e1 : Direct.answer D a key (.expire h) = fun s => (fun r => ((), r.2)) <$> Direct.take (β := Unit) D s h fun _ _ => failure := rfl
  have e2 : answer D a key (.expire h) (t, T') = (fun r => ((), r.2)) <$> take (β := Unit) t T' h 0 fun _ _ => pure (none, T') := rfl
  rw [e1, e2, mean_map']
  simp only [run_map, mean_map]
  exact this.trans (by gcongr; exact zero_le)
end RimeCapped.Levers.Any.Middle

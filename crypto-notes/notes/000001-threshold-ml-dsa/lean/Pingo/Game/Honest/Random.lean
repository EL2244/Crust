import Pingo.Game.Honest.Run

/-! # Pingo, an honest run: the drawn radius, and random oracles -/
noncomputable section
namespace Pingo.Honest
open Classical Finset Function Common Common.Threshold

theorem refuses_proof : Refuses := fun Γ g bad z part L j n P a => by
  obtain ⟨K, e, h⟩ : ∃ K, prove part L j n P a = sample (Γ.draws.radius a.held) >>= K ∧ ∀ ϱ o z',
      Can (codeRel g bad (L.S j)) (K ϱ) z o z' → (o = none ↔ Failing z.tapes L j (part (L.team n.b)) n P a ϱ) := by
    refine ⟨_, rfl, fun ϱ o z' h => ?_⟩
    replace h := (gives_masksOf n j).seq.1 h
    rw [masks_seen] at h
    simp only [Squares.Secrets.entries] at h
    split_ifs at h with e
    · rw [Option.elim_some] at h
      split_ifs at h with e'
      · replace h := can_bind.1 ((gives_foldsOf n).seq.1 ((gives_oracles (.call _)).seq.1 h))
        obtain ⟨⟨t, s⟩, _, -, h⟩ := h
        rw [(can_pure.1 h).1]
        exact iff_of_false (by simp) fun f => f.elim (· e) (· e')
      · exact iff_of_true (can_pure.1 h).1 (.inr e')
    · exact iff_of_true (can_pure.1 h).1 (.inl e)
  rw [e]
  refine (PMF.map_bind ..).trans (congrArg _ (funext fun ϱ => eq_pure fun v m => ?_))
  obtain ⟨⟨o, z'⟩, m', rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  exact propext (h ϱ o z' (can_link (mem_fixed.1 m')))
theorem End.Opens.nonce {Γ : Family} {J : Job Γ} {e : End Γ} {x b k u a} (p : e.Opens J x b k u a) :
    ∑ i, JointTest.parts (a i).nonce = J.nonce b e.state k := sum_congr rfl fun i _ => by rw [p.kept i]; rfl
theorem unbroken_proof : Unbroken := fun Γ J C fit deals => by
  refine (ENNReal.toReal_eq_zero_iff _).2 (.inl (by_contra fun m => ?_))
  obtain ⟨_, h₀, m⟩ := (PMF.mem_support_bind_iff ..).1 ((PMF.mem_support_iff ..).2 m)
  obtain ⟨⟨_, T⟩, m, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  let g : Table Γ := fun z => (T z).getD (Folding.answers (unif Dig) (unif F) Other.law z).support_nonempty.some
  obtain ⟨r, _, c, c'⟩ := can_bind.1 (mem_fixed.1 (of_random (g := g) m fun z v e => by simp [g, e]))
  obtain ⟨⟨d, hd, dealt⟩, all⟩ := run_good fit (mem_fixed.2 c)
  have good d (hd : d ∈ Γ.deal.support) (e : (End.of g r d.1).Dealt d) : (End.of g r d.1).Good J r.1.1 := all _ e.2.1 fun n => by
    simp only [End.part, e.2.2.2, e.2.2.1]
    exact ⟨(deals d hd n).1, (deals d hd n).2 _⟩
  have ends d (hd : d ∈ Γ.deal.support) (e : (End.of g r d.1).Dealt d) t (ht : t ∈ r.1.1.tried) : ∃ x, (End.of g r d.1).Ends J x t.1 t.2 := by
    obtain ⟨x, hx⟩ := (good d hd e).2.1.resolve_left (List.ne_nil_of_mem ht)
    exact ⟨x, ((good d hd e).2.2 x hx).1 t ht⟩
  replace c' := (Gives.mapM (w := True) fun σ hσ => ?_).seq.1 c'
  · rcases (can_pure.1 c').1 ▸ trivial with e | ⟨t, ht, e⟩ | ⟨v, hv, e⟩ | ⟨d', hd', e₁, e₂, e₃, b, u, k, y, v, ht, e⟩
    · have pool := (good d hd dealt).1
      rw [e] at pool; exact pool
    · obtain ⟨x, h⟩ := ends d hd dealt t ht; rw [e] at h; exact h
    · obtain ⟨_, -, rfl⟩ := List.mem_map.1 hv; exact e trivial
    · obtain ⟨x, -, a, p, q⟩ := ends d' hd' ⟨rfl, e₁, e₂, e₃⟩ _ ht
      exact e (p.nonce ▸ q.toTies)
  · obtain ⟨⟨b, t⟩, ht, hσ⟩ := List.mem_filterMap.1 hσ
    obtain ⟨x, h⟩ := ends d hd dealt _ ht
    cases t with
    | answered u k c v => obtain ⟨-, a, -, q⟩ := h; exact .of_fixed (q.accepts σ hσ)
    | _ => cases hσ
end Pingo.Honest

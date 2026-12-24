import ExactSeeds.Robust.Proof.ProgressRoundsParts
/-! Progress: Release ends with a signature that Verify accepts, or a given pair fails Verify. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Progress
open Classical Finset Function Common Engine Setup Relation
open Shares (Rg)
variable {Y : Scene} {J : Turn Y} {m m' : Y.X.Mem} {w w' : Desk Y} {u u' v : Y.G.Sight} {e : Y.G.Msg} {y : Y.G.Dg × Y.G.Coins}
  {o o' : Y.G.H → Y.G.Answer Y.ρ} {h h' : Pledge Y} {x : Y.G.Test} {j : Y.G.H}
namespace Round
/-- A noted message of an honest member is the one that its store gives. -/
theorem honest_true (P : J.Paused m u w) (c : j ∉ Y.X.C) {z} (hz : z ∈ m.trail j) : z.msg = z.u.message Y.X.A Y.X.t j (w.held j) := by
  have e : w.m.trail j = m.trail j := (P.mirror j c).trail
  exact (P.base.good.trail j z (e ▸ hz)).2.2.2.2.1
theorem Given.apart {D r a σ} (g : Given r a w σ) (k : Apart D w w') : Given r a w' σ :=
  let ⟨w1, σ', e, g, d⟩ := g; ⟨w1, σ', k.values ▸ e, k.given g, d⟩
theorem release_ends (A : J.At m u o h w) (r : ¬ u.Reveals Y.X.t) {a} (s : u.step Y.X.t = .release a) {z : Fate × Y.G.Blame}
    (run : Runs (release Y.H Y.E Y.X.pk J.panel (m.note u o) u J.r.msg fun j => (sent u o j).map (·.1)) w z w') :
    Ends J (m.note u o) u.au w (some z, m.note u o, u) w' := by
  have P := A.paused
  obtain ⟨rfl, -, ec, sends⟩ := A.course.release A.named s
  obtain ⟨eO, fit, -, name, -⟩ := A.course.facts A.named
  have pair := A.given s
  let y (j : Y.G.H) : Option Y.G.Packet := (sent u o j).map (·.1)
  let sig (S : Finset Y.G.H) : Sig := assemble Y.X.A Y.X.t (u.seen 0).tops (u.seen 0).ct (u.seen 0).c fun i =>
    Y.G.slotsQ.decode S (fun j => (y j).getD 0 .long (.bare (.release i))) (u.seen 0).slot
  let Gives (S : Finset Y.G.H) := S ⊆ u.O ∧ #S = Y.Γ.f + 1 ∧ (∀ j ∈ S, y j ≠ none) ∧ Accepts Y.X J.r.msg (sig S)
  have noted {j} (hj : j ∈ u.O) (n : y j ≠ none) : ∃ z ∈ (m.note u o).trail j, z.u = u ∧ z.msg = (y j).getD 0 := by
    rcases q : sent u o j with _ | ⟨k, d⟩
    · exact (n (by simp only [y, q, Option.map_none])).elim
    · simpa only [y, q, Option.map_some, Option.getD_some] using noted_sent (m := m) hj (sent_some q)
  have honest {j} (hj : j ∈ u.O) (c : j ∉ Y.X.C) : y j ≠ none := by
    obtain ⟨k, d, -, q⟩ := honest_sent A r hj c
    simp only [y, q, Option.map_some, ne_eq, reduceCtorEq, not_false_eq_true]
  have right {S} (card : #S = Y.Γ.f + 1)
      (t : ∀ j ∈ S, ∀ i, (y j).getD 0 .long (.bare (.release i)) = u.message Y.X.A Y.X.t j (w.held j) .long (.bare (.release i))) :
      sig S = assemble Y.X.A Y.X.t (u.seen 0).tops (u.seen 0).ct (u.seen 0).c
        (modq (w.st.values.nonce (J.b, 0)) + scale (u.seen 0).c (modq Y.s.1)) := by
    simp only [sig]
    rw [release_true P A.pinned s card (k := fun j => (y j).getD 0) t]
  have fair {S} (sub : S ⊆ u.O \ Y.X.C) (j) (hj : j ∈ S) (i) :
      (y j).getD 0 .long (.bare (.release i)) = u.message Y.X.A Y.X.t j (w.held j) .long (.bare (.release i)) := by
    obtain ⟨hj, c⟩ := mem_sdiff.1 (sub hj)
    obtain ⟨z, hz, e, e'⟩ := noted hj (honest hj c)
    rw [← e', honest_true P c hz, e]
  have given {S} (g : Gives S) : Given J.r (J.b, 0) w (sig S) := by
    refine ⟨(u.seen 0).tops, _, ?_, pair, fun d => right g.2.1 (fair fun j hj => mem_sdiff.2 ⟨g.1 hj, disjoint_left.1 d (eO ▸ g.1 hj)⟩)⟩
    change _ = assemble _ _ _ (u.seen 0).ct (sampleInBall (Y.H (u.seen 0).ct)) (_ + scale (sampleInBall (Y.H (u.seen 0).ct)) _)
    rw [← ec]
  have spoilt {S} (sub : S ⊆ u.O) (card : #S = Y.Γ.f + 1) (all : ∀ j ∈ S, y j ≠ none) (no : ¬ Gives S)
      (t : ∀ j ∈ S, ∀ i, (y j).getD 0 .long (.bare (.release i)) = u.message Y.X.A Y.X.t j (w.held j) .long (.bare (.release i))) :
      Spoilt w := ⟨_, pair, fun acc => no ⟨sub, card, all, right card t ▸ acc⟩⟩
  change Runs (if Gives J.panel then pure (.signed (sig J.panel), ⟨∅, ∅⟩) else do
    let b ← accountsOf Y.H Y.E Y.X.pk (m.note u o) {j ∈ J.panel | y j ≠ none}
      ((m.note u o).items · fun v _ e => v = u ∧ ∃ e' ∈ e, u.Sends Y.X.pk.2 e')
    pure (if ∃ P, Gives P then .mended (sig (epsilon Gives)) else .failed, ⟨b.named, b.late ∪ {j ∈ J.panel | y j = none}⟩)) w z w' at run
  by_cases g : Gives J.panel
  · rw [if_pos g] at run
    obtain ⟨rfl, rfl⟩ := runs_pure.1 run
    exact ends_some (.refl _ _) P.rest (by simp) ⟨g.2.2.2, given g⟩
  rw [if_neg g] at run
  obtain ⟨b, w₁, r₁, r₂⟩ := runs_bind.1 run
  obtain ⟨rfl, rfl⟩ := runs_pure.1 r₂
  have sub : J.panel ⊆ u.O := eO ▸ J.sub
  obtain ⟨B, ap, bl, tr⟩ := accounts_spec P (fun _ v _ e => v = u ∧ ∃ e' ∈ e, u.Sends Y.X.t e') (fun j hj => by
    obtain ⟨z, hz, -⟩ := noted (sub (mem_filter.1 hj).1) (mem_filter.1 hj).2
    refine ⟨List.ne_nil_of_mem hz, ?_⟩
    rintro z - c i ⟨e, e', rfl, q⟩
    exact ⟨e ▸ name, show z.u.Sends _ e' from e ▸ q⟩) r₁
  have keep : Spoilt w → Spoilt w' := fun ⟨p, hp, n⟩ => ⟨p, ap.given hp, n⟩
  refine ends_some (ap.mono (empty_subset _)) (P.apart ap B).rest ?_ ?_
  · rw [← union_assoc]
    exact union_subset bl fun j hj => by_contra fun c => honest (sub (mem_filter.1 hj).1) c (mem_filter.1 hj).2
  split_ifs with ex
  · refine ⟨(epsilon_spec ex).2.2.2, Given.apart (given (epsilon_spec ex)) ap, (Classical.em _).symm.imp_right fun d => keep ?_⟩
    have out {j} (hj : j ∈ J.panel) : j ∉ b.named ∪ (b.late ∪ {j ∈ J.panel | y j = none}) := fun q => disjoint_left.1 d q (J.sub hj)
    have all (j) (hj : j ∈ J.panel) : y j ≠ none := fun q => out hj (mem_union_right _ (mem_union_right _ (mem_filter.2 ⟨hj, q⟩)))
    refine spoilt sub J.card all g fun j hj i => ?_
    obtain ⟨z, hz, e, e'⟩ := noted (sub hj) (all j hj)
    have := tr j (mem_filter.2 ⟨hj, all j hj⟩) (fun q => out hj (by rw [← union_assoc]; exact mem_union_left _ q)) z hz .long
      (some (.bare (.release i))) ⟨e, _, rfl, sends i⟩
    rw [← e', ← e]
    exact this
  · have big : Y.Γ.f + 1 ≤ #(u.O \ Y.X.C) := by
      have := le_card_sdiff Y.X.C u.O
      have := few Y.X
      have : 2 * Y.Γ.f + 1 ≤ #u.O := fit
      change #Y.X.C ≤ Y.Γ.f at *
      omega
    obtain ⟨S, hS, card⟩ := exists_subset_card_eq big
    have all (j) (hj : j ∈ S) : y j ≠ none := honest (mem_sdiff.1 (hS hj)).1 (mem_sdiff.1 (hS hj)).2
    exact keep (spoilt (hS.trans sdiff_subset) card all (fun q => ex ⟨S, q⟩) (fair hS))
end Round
end ExactSeeds.Robust.Proof.Progress

import SeedEngine.Proof.Game.MidPlainIdle
/-! The test of Join in the protocol, given the logged MACs. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

variable {m : Mid G} {Γ : Ghost G} {pend : Option (G.H × ℕ)} {i j : G.H} {n n' : ℕ} {h h' : Past G} {B : G.Record} {T : G.Track}

namespace Plain

theorem put_put {β : Type} (s : G.H → ℕ → β) (i : G.H) (n : ℕ) (a b : β) : put (put s i n a) i n b = put s i n b := by
  simp [put]

theorem sends_runs (N : G.Matching) (s : G.Sim) (c : G.Mirror) (L : G.Copy) (T : G.Track) :
    sends₀ X N { s with runs := put s.runs i n c } i n L T = sends₀ X N s i n L T := by
  unfold sends₀ sends
  simp only [put_put]
  rfl

/-- The sum of the MACs toward `i`. -/
def macSum (m : Mid G) (i : G.H) (h : Past G) (u : G.Table) : G.Mac := ∑ j ∈ h.P.targets.erase i, (tbl m u h.P).join h.rid j i

theorem macSum_eq (hs : Inv X M m Γ pend) (hh : Γ.hist i n = some h) (hT : m.1.tracks h.rid = some T)
    (ho : Others h.P.targets i T.macs) {u : G.Table} (hu : Matches X m Γ u) :
    macSum m i h u = ∑ j ∈ h.P.targets.erase i,
      if j ∈ G.corrupt then (m.1.table h.P).join h.rid j i else ((T.macs j).map (· i)).getD 0 := by
  obtain ⟨B, T', hB, hT', k⟩ := hs.run i n h hh
  obtain ⟨T'', hT'', kn⟩ := hs.name _ B hB
  rw [hT] at hT''; cases hT''
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 k.honest.2.1
  refine sum_congr rfl fun j hj => ?_
  by_cases hc : j ∈ G.corrupt
  · rw [if_pos hc, (tbl_known ht u).1, (tbl_known ht u).2]
    exact if_neg fun q => q j (Sym2.mem_mk_left _ _) hc
  · rw [if_neg hc]
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (ho j (by simp only [mem_erase, mem_sdiff] at hj ⊢; exact ⟨hj.1, hj.2, hc⟩))
    obtain ⟨n', h', hh', e⟩ := (kn.started j).1.1 ((kn.started j).2.1 (by rw [ha]; rfl))
    obtain ⟨B', T', hB', -, k'⟩ := hs.run j n' h' hh'
    rw [e, hB] at hB'; cases hB'
    have eP : h'.P = h.P := congrArg (·.prog) (k'.record.2.1.symm.trans k.record.2.1)
    have := (hu j n' h' hh').1 T a (e ▸ hT) ha
    rw [ha, Option.map_some, Option.getD_some, this, eP, e]
    exact (if_pos ⟨k.honest.2.2.1, (mem_erase.1 hj).1.symm⟩).symm

/-- A move of one MAC. -/
def nudge (u : G.Table) (rid : G.Dg) (l i : G.H) (δ : G.Mac) : G.Table :=
  { u with blind := 0, pad := 0, verdict := 0, join := fun r a b => if r = rid ∧ a = l ∧ b = i then δ else 0 }

theorem shifted_join (u d : G.Table) (h1 : d.blind = 0) (h2 : d.pad = 0) (h3 : d.verdict = 0) :
    shifted u d = { u with join := u.join + d.join } := by simp [shifted, h1, h2, h3]

theorem matches_join (hk : m.1.known.isSome) {rid : G.Dg} {l : G.H}
    (hl : ∀ n h, Γ.hist l n = some h → h.rid ≠ rid) {u : G.Table} (hu : Matches X m Γ u) (J : G.Dg → G.H → G.H → G.Mac)
    (hJ : ∀ r a b, ¬ (r = rid ∧ a = l) → J r a b = u.join r a b) : Matches X m Γ { u with join := J } := by
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 hk
  intro j n' k hk
  obtain ⟨k1, k2, k3⟩ := hu j n' k hk
  rw [(tbl_known ht _).1] at k1 k2 k3 ⊢
  refine ⟨fun T a e e' => (k1 T a e e').trans (funext fun w => ?_), k2, k3⟩
  have : J k.rid j w = u.join k.rid j w := hJ _ _ _ (by rintro ⟨e, rfl⟩; exact hl n' k hk e)
  simp only [Table.mix, glue, this]

/-- If an honest target has not started, the sum of the MACs is uniform. -/
theorem macSum_law (hs : Backed X M m Γ pend) (hh : Γ.hist i n = some h) (hT : m.1.tracks h.rid = some T)
    (ho : ¬ Others h.P.targets i T.macs) : (post X m Γ).map (macSum m i h) = unif G.Mac := by
  obtain ⟨B, T', hB, hT', k⟩ := hs.1.run i n h hh
  obtain ⟨T'', hT'', kn⟩ := hs.1.name _ B hB
  rw [hT] at hT''; cases hT''
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 k.honest.2.1
  simp only [Others, not_forall] at ho
  obtain ⟨l, hl, hn⟩ := ho
  simp only [mem_erase, mem_sdiff] at hl
  have free : ∀ n h', Γ.hist l n = some h' → h'.rid ≠ h.rid := fun n' h' a b =>
    hn ((kn.started l).2.2 ((kn.started l).1.2 ⟨n', h', a, b⟩))
  refine post_moves hs.2 _ (fun δ => nudge (t h.P) h.rid l i δ) (fun δ u hu => ⟨?_, ?_⟩) _ fun u _ => ?_
  · rw [shifted_join _ _ rfl rfl rfl]
    exact matches_join k.honest.2.1 free hu _ fun r a b e => by
      simp only [nudge, Pi.add_apply, if_neg (fun q : r = h.rid ∧ a = l ∧ b = i => e ⟨q.1, q.2.1⟩), add_zero]
  · rw [shifted_join _ _ (by simp [Game.back, nudge]) (by simp [Game.back, nudge]) (by simp [Game.back, nudge])]
    exact matches_join k.honest.2.1 free hu _ fun r a b e => by
      simp only [Game.back, nudge, Pi.add_apply, Pi.neg_apply, if_neg (fun q : r = h.rid ∧ a = l ∧ b = i => e ⟨q.1, q.2.1⟩), neg_zero,
        add_zero]
  · have : ∀ δ, macSum m i h (shifted u (nudge (t h.P) h.rid l i δ)) = macSum m i h u + δ := fun δ => by
      have q : Quiet (G := G) s(l, i) := fun j hj => by
        rcases Sym2.mem_iff.1 hj with rfl | rfl
        exacts [hl.2.2, k.honest.1]
      have e : δ = ∑ j ∈ h.P.targets.erase i, if j = l then δ else 0 := by
        rw [sum_ite_eq', if_pos (mem_erase.2 ⟨hl.1, hl.2.1⟩)]
      rw [macSum, macSum, (tbl_known ht _).1, (tbl_known ht _).1, e, ← sum_add_distrib, ← e]
      refine sum_congr rfl fun j _ => ?_
      by_cases hj : j = l
      · subst hj; simp [Table.mix, glue, shifted, nudge, q]
      · simp [Table.mix, glue, shifted, nudge, hj]
    simp only [this]
    exact unif_map_add _

theorem guess (hs : Backed X M m Γ pend) (hh : Γ.hist i n = some h) (hT : m.1.tracks h.rid = some T) {y : G.Mac}
    (hn : ¬ (Others h.P.targets i T.macs ∧ y = ∑ j ∈ h.P.targets.erase i,
      if j ∈ G.corrupt then (m.1.table h.P).join h.rid j i else ((T.macs j).map (· i)).getD 0)) :
    mean (post X m Γ) (fun u => ind (y = macSum m i h u)) ≤ 1 / Fintype.card G.Mac := by
  by_cases ho : Others h.P.targets i T.macs
  · refine le_trans (mean_mono _ fun u hu => ?_) ((mean_const _ 0).le.trans zero_le)
    rw [ind_neg fun e => hn ⟨ho, e.trans (macSum_eq hs.1 hh hT ho (post_matches hs.2 hu))⟩]
  · rw [← mean_map (post X m Γ) (macSum m i h) fun a => ind (y = a), macSum_law hs hh hT ho]
    simp only [mean, PMF.uniformOfFintype_apply]
    rw [tsum_eq_single y fun a ha => by rw [ind_neg (Ne.symm ha), mul_zero], ind_pos rfl, mul_one, one_div]

end Plain

end SeedEngine.Proof.Game

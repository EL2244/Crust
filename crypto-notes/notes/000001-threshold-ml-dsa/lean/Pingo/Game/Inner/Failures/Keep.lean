import Pingo.Game.Inner.Failures.Inv

/-! # Pingo: each allowed call of stage 8 keeps what holds of the secrets -/
noncomputable section
namespace Pingo.Game.Failures
open Classical Finset Function MeasureTheory
open Common Coin Relation JointTest JointTest.Proof Ledger
variable {Γ : Family} {C : Finset (Party Γ)} {l : Ledger Γ} {part : Parts Γ} {pid : Dig} {b k : Serial} {j : Place Γ} {s : St Γ}
  {key : KeyOnly.Public}

theorem keeps_leaf (i : Inv C part key.1.2 l s) (ok : l.Allows C s.tapes s.pick (.leaf pid b k j)) :
    Ends (fun r => Inv C part key.1.2 (⟨.leaf pid b k j, r.1⟩ :: l) r.2) (stage C key part 8 l (.leaf pid b k j) s) := by
  simp only [stage, Nat.reduceLT, if_true, if_false]
  have t : l.twist pid b k j = none := by_contra fun n => ok.1 (i.1.twist _ _ _ _ n).2
  refine Ends.map (Ends.sample fun u hu => i.keep ok (fun _ _ _ _ _ => ⟨fun _ => nofun, fun _ => nofun⟩)
    ⟨mem_shift hu, fun _ => rfl, fun w hw => ?_⟩)
  rw [Order.twist_cons (by simp), t] at hw; cases hw

theorem keeps_cells (i : Inv C part key.1.2 l s) {w}
    (ok : l.Allows C s.tapes s.pick (.cells pid b k j w)) :
    Ends (fun r => Inv C part key.1.2 (⟨.cells pid b k j w, r.1⟩ :: l) r.2) (stage C key part 8 l (.cells pid b k j w) s) := by
  obtain ⟨t, -, L, hL, hj, -, act, -⟩ := id ok
  have hL : l.layout pid = some L := hL
  simp only [stage, Nat.reduceLT, if_true, if_false, hL, Option.elim_some, St.commit]
  refine Ends.bind (P := fun s' => ∀ v, Inv C part key.1.2 (⟨.cells pid b k j w, v⟩ :: l) s') (Ends.sample fun s' hs v => ?_)
    fun s' h => Ends.map_all _ fun v => h v
  rcases e : s.late pid b k j with _ | a
  · rw [e, Option.elim_none] at hs
    obtain rfl : s' = s := (PMF.mem_support_pure_iff ..).1 hs
    exact i.same ok ⟨rfl, rfl, rfl⟩ fun _ _ _ _ a ha => ⟨fun _ h => (by cases h; rw [e] at ha; cases ha), fun _ => nofun⟩
  rw [e, Option.elim_some] at hs
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hs
  have g := i.2.2 _ _ _ _ _ e
  rw [g.fresh t] at hy
  refine i.keep ok (fun _ _ _ _ n => ⟨fun _ h => (by cases h; exact n rfl), fun _ => nofun⟩) ⟨g.u, fun n => ?_, fun w' hw => ?_⟩
  · rw [Order.twist_self] at n; cases n
  · rw [Order.twist_self] at hw; cases hw
    refine ⟨L, layout_stay ok hL, hj, act, y.1, y.2, hy, fun _ => rfl, fun c o hc => ?_⟩
    rw [Order.scored_cons (by simp), i.2.1.unscored t] at hc; cases hc

theorem keeps_score (i : Inv C part key.1.2 l s) {c} (ok : l.Allows C s.tapes s.pick (.score pid b k j c)) :
    Ends (fun r => Inv C part key.1.2 (⟨.score pid b k j c, r.1⟩ :: l) r.2) (stage C key part 8 l (.score pid b k j c) s) := by
  simp only [stage, Nat.reduceLT, if_true, if_false, scores]
  rcases e : s.late pid b k j with _ | a
  · simp only [Option.map_none, Option.bind_fun_none, Option.elim_none]
    exact i.same ok ⟨rfl, rfl, rfl⟩ fun _ _ _ _ a ha => ⟨fun _ => nofun, fun _ h => by cases h; rw [e] at ha; cases ha⟩
  have g := i.2.2 _ _ _ _ _ e
  obtain ⟨new, -, -, -, w, hw, -⟩ := id ok
  obtain ⟨L, hL, hj, act, y, h, m, held, -⟩ := g.twist w hw
  simp only [hL, Option.map_some, Option.bind_some, Option.elim_some, held new]
  refine (Ends.sample (P := fun y => y ∈ PMF.support _) fun _ h => h).bind fun z hz => ?_
  refine i.keep ok (fun _ _ _ _ n => ⟨fun _ => nofun, fun _ h => by cases h; exact n rfl⟩) ⟨g.u, fun n => ?_, fun w' hw' => ?_⟩
  · rw [twist_stay ok hw] at n; cases n
  · rw [twist_stay ok hw] at hw'; cases hw'
    refine ⟨L, layout_stay ok hL, hj, act, y, h, m, fun n => ?_, fun c' o hc => ?_⟩
    · rw [scored_hit, if_pos rfl] at n; cases n
    · rw [scored_hit, if_pos rfl] at hc; cases hc; exact ⟨rfl, hz⟩

theorem keeps (i : Inv C part key.1.2 l s) {x : Inner Γ} (ok : l.Allows C s.tapes s.pick x) :
    Ends (fun r => Inv C part key.1.2 (⟨x, r.1⟩ :: l) r.2) (stage C key part 8 l x s) := by
  by_cases h : ∃ pid b k j, x = .leaf pid b k j
  · obtain ⟨_, _, _, _, rfl⟩ := h; exact keeps_leaf i ok
  by_cases h' : ∃ pid b k j w, x = .cells pid b k j w
  · obtain ⟨_, _, _, _, _, rfl⟩ := h'; exact keeps_cells i ok
  by_cases h'' : ∃ pid b k j c, x = .score pid b k j c
  · obtain ⟨_, _, _, _, _, rfl⟩ := h''; exact keeps_score i ok
  simp only [not_exists] at h h' h''
  exact (stage_same h h' h'').mono fun r e => i.same ok e fun _ _ _ _ _ _ => ⟨h' _ _ _ _, h'' _ _ _ _⟩
end Pingo.Game.Failures

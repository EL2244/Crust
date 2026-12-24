import MoulinMajority.Adaptive.Witness.Carry
import MoulinMajority.Adaptive.Witness.RunsPhase
import MoulinMajority.Adaptive.Witness.Thief
/-! # Three parties make a key in the game with falls -/
noncomputable section
namespace MoulinMajority.Adaptive.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open MoulinMajority.Correct (Tables)
open MoulinMajority.Witness (trio PathN NoWave)
open MoulinMajority.Witness.Across (Shares key_run)
variable {G : Setup} {g : Tables}

abbrev three : Setup := ⟨3 * 1, 64, 1, 1, 1, 32, fun j => j.val / 3, fun j => j.val % 3 + 1, fun _ => 3, fun _ => .c32⟩
theorem three_fit : three.Fit := (tie_ok (G := three) (C := ∅)).2 (MoulinMajority.Witness.trio_ok 1)
theorem three_members : three.members 0 = univ := by decide
theorem three_f (ρ : ℕ) : three.f ρ = 1 := by simp [Setup.f]
theorem three_home (j : Party three) : three.committee j = 0 := by revert j; decide
theorem three_parties {t : Task three} (h : t.Ok) : t.parties = univ := eq_univ_of_card _ (le_antisymm (card_le_univ _) h.2.2.1)
theorem three_alone (S key ρ) : ¬ (Task.reshare S key ρ : Task three).Ok := fun h => by
  obtain ⟨i, hi⟩ := h.2.1
  obtain ⟨j, hj⟩ := h.2.2.2.2.2
  exact h.2.2.2.1 ((mem_filter.1 hj).2.symm.trans ((three_home j).trans ((three_home i).symm.trans (mem_filter.1 (h.1 hi)).2)))
theorem three_leader {F : Finset (Party three)} (hF : 0 ∉ F) {t : Task three} (h : t.Ok) {j : Party three} (hj : j ≠ 0) :
    ¬ @Task.IsLeader (Bad.of F) three t j := fun e => by
  simp only [Task.IsLeader, corrupt_at, three_parties h] at e
  exact hj (le_antisymm (min_le_of_eq (mem_sdiff.2 ⟨mem_univ 0, hF⟩) e) (Fin.zero_le _))
theorem move_opened {z : Stand G} {x : Move G} (hx : ∀ c ts m, x ≠ .online (.sign c ts m)) {r y}
    (h : (r, y) ∈ (fixed g (z.answer (.move x))).support) : y.opened = z.opened := by
  have key {β : Type} {p : X β} {f : β → x.Reply × Stand G} (hf : ∀ b, (f b).2.opened = z.opened)
      (h : (r, y) ∈ (fixed g (f <$> p)).support) : y.opened = z.opened := by
    rw [Up.fixed_map, PMF.mem_support_map_iff] at h
    obtain ⟨b, -, e⟩ := h
    exact (congrArg (·.2.opened) e).symm.trans (hf b)
  cases x with
  | online x => cases x <;> first | exact key (fun _ => rfl) h | exact absurd rfl (hx _ _ _)
  | _ => exact key (fun _ => rfl) h
theorem path_opened : ∀ {xs : List (Move G)} {z z' : Stand G}, (∀ x ∈ xs, ∀ c ts m, x ≠ .online (.sign c ts m)) → Path g z (xs.map .move) z' →
    z'.opened = z.opened
  | [], _, _, _, .nil _ => rfl
  | _ :: _, _, _, hx, .cons _ _ _ _ _ _ h h' =>
    (path_opened (fun x m => hx x (List.mem_cons_of_mem _ m)) h').trans (move_opened (hx _ List.mem_cons_self) h)
/-- A static path with no opening is a path of the game with falls. -/
theorem reach_three {xs} {z : MoulinMajority.Witness.Play (three.static ∅)} (h : PathN g MoulinMajority.Witness.Play.init xs z) :
    ∃ (ys : _) (y : Stand three), Path g .init ys y ∧ y.falls = [] ∧ static y = upGame (G := three) (C := ∅) (z.1, z.2.1) ∧ Calm y ∧ y.opened = [] := by
  obtain ⟨ys, y, a, b, c, d, e⟩ := path_of_still three_alone (calm_start []) (g := g) (still_of_path (G := three) (C := ∅) h.1)
  refine ⟨_, y, b, c, d, e, path_opened (fun x m c ts msg q => ?_) b⟩
  obtain ⟨x, m', rfl⟩ := List.mem_map.1 (a.subset m)
  rcases x with _ | _ | _ | _ | (_ | _ | _ | _) <;> cases q
  exact h.2 _ m' _ _ _ rfl
theorem holds_up {key s c} {x : MoulinMajority.State (three.static ∅)} (h : Shares g key s c x) {y : Stand three}
    (e : y.s.stored = (MoulinMajority.State.up (G := three) (C := ∅) x).stored) : Holds g y key.up s c := by
  refine ⟨h.finds, h.zero, fun j _ v => ?_⟩
  rw [three_f]
  refine Iff.trans ?_ (h.stored j v)
  rw [e, up_stored, List.mem_map]
  exact ⟨fun ⟨⟨_, _, _⟩, m, q⟩ => by cases (Prod.mk.inj q).1; cases (Prod.mk.inj (Prod.mk.inj q).2).2; exact key_up_inj.1 (Prod.mk.inj (Prod.mk.inj q).2).1 ▸ m,
    fun m => ⟨_, m, rfl⟩⟩
theorem key_three (g : Tables) (s : Pair) (rng : InRange s) (hb : bits Class.c32.row s = (true, true)) :
    ∃ (xs : _) (z : Stand three) (key : KeyInfo) (c : _), Path g .init xs z ∧ z.falls = [] ∧ Holds g z key s c ∧ key.committee = 0 ∧ Calm z ∧ z.opened = [] := by
  obtain ⟨xs, z, key, c, hp, h⟩ := key_run g s rng hb
  obtain ⟨ys, y, a, b, d, e, f⟩ := reach_three hp
  exact ⟨ys, y, key.up, c, a, b, holds_up h (congrArg (·.2.stored) d), h.home, e, f⟩
theorem may_three {z : Stand three} (h : z.falls = []) (j : Party three) : z.May j := by
  have e : z.fallen = ∅ := by rw [Stand.fallen, h]; rfl
  exact ⟨by simp [e], fun ρ => (card_le_card inter_subset_right).trans (by rw [e, three_f]; exact le_rfl)⟩

theorem shows_share : ShowsShare := ⟨shows_any, three, three_fit, rfl, fun g s rng hb => by
  obtain ⟨xs, z, key, c, hp, h0, hk, home, -⟩ := key_three g s rng hb
  have m : three.members key.committee = univ := home ▸ three_members
  exact ⟨xs, z, key, c, hp, h0, hk, m, fun j => ⟨_, _, answer_fall (may_three h0 j),
    ((shows_any _ z j).1 _ _).2 ((hk.2.2 j (m ▸ mem_univ _) _).2 rfl)⟩⟩⟩
theorem capped_three {z : Stand three} (h : z.falls = []) (c : Calm z) (o : z.opened = []) {j : Party three} (hj : j ≠ 0) : (z.without j).Capped :=
  capped_fall (fun a m => three_leader (by simp [Stand.fallen, h]) (c.prep a m).2 hj) (by simp [o]) c.capped
theorem one_fall_too_many : OneFallTooMany := ⟨thief_wins, three, three_fit, fun g s rng hb => by
  obtain ⟨xs, z, key, c, hp, h0, hk, home, calm, o⟩ := key_three g s rng hb
  have m : three.members key.committee = univ := home ▸ three_members
  obtain ⟨no, hno⟩ := List.getElem?_of_mem ((hk.2.2 0 (m ▸ mem_univ _) _).2 rfl)
  refine ⟨xs, z, key, c, [2, 1], no, hp, h0, hk, by decide, by rw [three_f]; rfl, m ▸ subset_univ _, ⟨_, hno, by simp, rfl⟩, ?_⟩
  refine capped_congr (z := afterAll z [2, 1]) (by simp only [Stand.fallen, afterAll_falls, h0, List.nil_append]) (afterAll_opened _ z).symm
    (afterAll_runs _ z).symm (capped_fall (z := z.without 2) (fun a ma => ?_) (by simp [Stand.without, o]) (capped_three h0 calm o (by decide)))
  obtain ⟨b, mb, e⟩ := List.mem_map.1 (without_runs z 2 ▸ List.mem_map_of_mem (f := fun a : PrepRun three => (a.party, a.transcript.task)) ma)
  exact three_leader (by simp [without_fallen, Stand.fallen, h0]) ((Prod.mk.inj e).2 ▸ (calm.prep b mb).2) (by decide)⟩
end MoulinMajority.Adaptive.Witness

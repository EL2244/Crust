-- Counterpart under static corruption: `MoulinMajority.Proof.Simulation.HandWell`.
import MoulinMajority.Adaptive.Static.Proof.Simulation.HandShift
import MoulinMajority.Adaptive.Static.Proof.Simulation.HandWhole
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive.Hand
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup} {g : Oracles} {ε : ℕ → Vals} {e : Vals} {w : World G} {s : State G} {ds : List (Due G)} {cs : List (Crowd G)}
  {C : Crowd G} {i : Party G} {d : Transcript G}

def shiftC (e : Vals) (C : Crowd G) : Crowd G := { C with E := fun j => C.E j + lump C.t j e }
theorem shiftC_zero (C : Crowd G) : shiftC 0 C = C := by simp [shiftC, lump_zero]
theorem shiftRun_zero {a : OnlineRun G} (h : ε a.own.1 = 0) : shiftRun ε a = a := by simp [shiftRun, h, lump_zero]
def Shut (s : State G) (C : Crowd G) : Prop := C.t matches .reshare .. ∧ ¬ Opened s C
theorem Shut.hand (h : Shut s C) : ∃ S key ρ, C.t = .reshare S key ρ := by
  have := h.1; revert this; cases C.t <;> simp
theorem Shut.plain (h : Shut s C) : ¬ C.t matches .batch .. := by obtain ⟨_, _, _, e⟩ := h.hand; simp [e]
theorem Shut.at_le (hG : G.Ok) (T : s.Tidy g cs) (h : C ∈ cs) (sh : Shut s C) (r : s.Reached C i d) : C.at d ≤ 1 := by
  by_contra n; exact sh.2 (opened_of hG T h sh.plain r (by omega))
theorem Shut.no_tag (hG : G.Ok) (T : s.Tidy g cs) (h : C ∈ cs) (sh : Shut s C) {τ : Tag G} (ht : τ ∈ s.tags) : ¬ C.Under τ.2.1 := by
  intro u
  obtain ⟨r, echo, -⟩ := tag_under T h ht u
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (sh.at_le hG T h r) with n | n
  · rw [n, echo_zero sh.plain] at echo; exact notMem_empty _ echo
  · exact sh.2 ⟨τ, ht, u, n⟩
theorem flow_hand0 {S key ρ} (ht : C.t = .reshare S key ρ) (hn : C.at d = 0) :
    C.flow g i d = (fun _ => none) <$> resharing C.t i key ρ C.no := by
  unfold Crowd.flow; dsimp only; rw [hn]; generalize C.t = t at ht; subst ht; rfl
theorem flow_hand1 {S key ρ} (ht : C.t = .reshare S key ρ) (hn : C.at d = 1) :
    C.flow g i d = (fun _ => none) <$> handCoin C.t i key ρ C.no (C.rep d 1).sum := by
  unfold Crowd.flow; dsimp only; rw [hn]; generalize C.t = t at ht; subst ht; rfl
theorem handSent_lump (t t' : Task G) (i j : Party G) (o : OutputShares) : (handSent t i).body (o + lump t' j e) = (handSent t i).body o := by
  simp only [handSent, handHeld, lump_ne t' j e o (x := .key) nofun, lump_ne t' j e o (x := .blind) nofun,
    lump_ne t' j e o (x := .keyMask) nofun, lump_ne t' j e o (x := .pad) nofun]
theorem two_of_report {key} (h : Ask.report key ∈ (C.flow g i d).asks g) : 2 ≤ C.at d := by
  have D := C.does g i d
  generalize (C.flow g i d).head g = p, (C.flow g i d).asks g = l at D h
  cases D with
  | key5 _ hn => omega
  | hand4 _ hn => omega
  | fail hl => exact absurd (hl _ h) (by simp)
  | _ => simp at h
theorem reached_same (r : s.Reached C i d) : (shiftS ε s).Reached C i d := ⟨r.1, r.2, r.3, r.4, r.5⟩
theorem fine_same {a : OnlineRun G} (F : s.Fine g C a) : (shiftS ε s).Fine g C a where
  under := F.under
  own := F.own
  wait k hk := ⟨reached_same (F.wait k hk).1, (F.wait k hk).2⟩
  kept p hp := by
    obtain ⟨r, n, wt, S, key, K, h1, h2, h3, h4, h5, h6⟩ := F.kept p hp
    refine ⟨reached_same r, n, wt, S, key, K, h1, h2, h3, h4, h5, fun b hb => ?_⟩
    obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hb
    exact h6 b' hb'
  spent := F.spent
  born h := let ⟨b, hb, x⟩ := F.born h; ⟨shiftRun ε b, List.mem_map_of_mem hb, x⟩
theorem fine_shut (hG : G.Ok) (T : s.Tidy g cs) (h : C ∈ cs) (sh : Shut s C) {a : OnlineRun G} (F : s.Fine g C a) :
    (shiftS ε s).Fine g (shiftC (ε a.own.1) C) (shiftRun ε a) where
  under := F.under
  own := by
    obtain ⟨u, hu⟩ := F.own
    exact ⟨u, by show a.own.2 + lump a.transcript.task _ _ = C.E a.party + lump C.t _ _ + _; rw [hu, F.under.1.t, add_right_comm]; rfl⟩
  wait k hk := by
    obtain ⟨r, f, hf, log, tag⟩ := F.wait k hk
    obtain ⟨S, key, ρ, ht⟩ := sh.hand
    have le := sh.at_le hG T h r
    refine ⟨⟨r.1, r.2, r.3, r.4, fun _ _ _ _ n => absurd (n.trans le) (by omega)⟩, f, ?_, ?_, tag⟩
    · refine (congrArg (PartySteps.head g) (?_ : (shiftC (ε a.own.1) C).flow g a.party a.transcript = C.flow g a.party a.transcript)).trans hf
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 le with n | n
      · exact (flow_hand0 (C := shiftC _ C) ht n).trans (flow_hand0 ht n).symm
      · exact (flow_hand1 (C := shiftC _ C) ht n).trans (flow_hand1 ht n).symm
    · refine log.trans ?_
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 le with n | n
      · rw [flow_hand0 ht n] at hf
        obtain rfl : handSent C.t a.party = f := (PartySteps.send.inj hf).1
        exact congrArg (fun b => some (_, b)) (handSent_lump ..).symm
      · have out : a.party ∉ a.transcript.task.parties := fun old => by
          obtain ⟨τ, hτ, -, e⟩ := tag (by rw [echo_of hf, n, echo_one sh.plain, ← r.under.t]; exact old)
          exact sh.no_tag hG T h hτ (e ▸ r.under)
        simp [shiftRun, lump, out]
  kept p hp := by
    obtain ⟨-, -, -, S, key, K, ht, -⟩ := F.kept p hp
    exact absurd (by simp [ht]) sh.plain
  spent := F.spent
  born h := let ⟨b, hb, x⟩ := F.born h; ⟨shiftRun ε b, List.mem_map_of_mem hb, x⟩
theorem tidy_shift (hG : G.Ok) (T : s.Tidy g cs) (hε : ∀ n C, cs[n]? = some C → ε n = 0 ∨ Shut s C) :
    (shiftS ε s).Tidy g (cs.mapIdx fun n C => shiftC (ε n) C) := by
  have get (n : ℕ) : (cs.mapIdx fun n C => shiftC (ε n) C)[n]? = cs[n]?.map (shiftC (ε n)) := List.getElem?_mapIdx ..
  have keep {n C} (h : cs[n]? = some C) (no : ¬ Shut s C) : ε n = 0 ∧ (cs.mapIdx fun n C => shiftC (ε n) C)[n]? = some C := by
    have z := (hε n C h).resolve_right no
    exact ⟨z, by rw [get, h, z, Option.map_some, shiftC_zero]⟩
  have mem {a : OnlineRun G} (ha : a ∈ s.runs) (z : ε a.own.1 = 0) : a ∈ (shiftS ε s).runs :=
    List.mem_map.2 ⟨a, ha, shiftRun_zero z⟩
  refine ⟨⟨?_, fun n C' h => ?_⟩, fun a ha => ?_, ?_, fun τ hτ => ?_, fun x hx => ?_, fun x hx => ?_, ?_⟩
  · have : (cs.mapIdx fun n C => shiftC (ε n) C).map (·.base.sid) = cs.map (·.base.sid) := List.ext_getElem? fun n => by
      rw [List.getElem?_map, List.getElem?_map, get]; cases cs[n]? <;> rfl
    rw [this]; exact T.crowds.1
  · rw [get] at h
    obtain ⟨C, hC, rfl⟩ := Option.map_eq_some_iff.1 h
    exact T.crowds.2 n C hC
  · obtain ⟨a, ha', rfl⟩ := List.mem_map.1 ha
    obtain ⟨C, hC, F⟩ := T.runs a ha'
    refine ⟨shiftC (ε a.own.1) C, (get _).trans (by rw [show cs[(shiftRun ε a).own.1]? = some C from hC]; rfl), ?_⟩
    rcases hε _ C hC with z | sh
    · rw [shiftRun_zero z, z, shiftC_zero]; exact fine_same F
    · exact fine_shut hG T (List.mem_of_getElem? hC) sh F
  · refine List.pairwise_map.2 (T.apart.imp fun {a b} h e e' C' hC => ?_)
    obtain ⟨C, hC', rfl⟩ := Option.map_eq_some_iff.1 ((get _).symm.trans hC)
    exact h e e' C hC'
  · obtain ⟨a, ha, C, hC, seat, had, r, rest⟩ := T.tags τ hτ
    obtain ⟨z, hC'⟩ := keep hC fun sh => sh.no_tag hG T (List.mem_of_getElem? hC) hτ r.under
    exact ⟨a, mem ha z, C, hC', seat, had, reached_same r, rest⟩
  · obtain ⟨a, ha, C, hC, d, share, seat, had, r, st, rest⟩ := T.recs x hx
    obtain ⟨z, hC'⟩ := keep hC fun sh => by
      have := sh.at_le hG T (List.mem_of_getElem? hC) r
      rcases store_of st with ⟨-, n, -⟩ | ⟨_, _, _, -, n, -⟩ <;> omega
    exact ⟨a, mem ha z, C, hC', d, share, seat, had, reached_same r, st, rest⟩
  · obtain ⟨C, hC, d, r, rep⟩ := T.reports x hx
    obtain ⟨-, hC'⟩ := keep (crowd_index T hC) fun sh => by
      have := sh.at_le hG T hC r; have := two_of_report rep; omega
    exact ⟨C, List.mem_of_getElem? hC', d, reached_same r, rep⟩
  · refine ⟨le_of_eq_of_le ?_ T.met.1, T.met.2⟩
    rw [shiftS, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun a _ => ?_)
    show spends _ (shiftRun ε a) = _
    unfold spends
    rw [get]
    show (cs[a.own.1]?.map _).elim _ _ = _
    cases cs[a.own.1]? <;> rfl

theorem fill_bump {t : Task G} (h : t matches .reshare .. ∨ e = 0) (j : Party G) (key : Vals) (out : OutputShares) :
    fill t j key (out + bump t j e) = fill t j key out + lump t j e := by
  rcases h with h | rfl
  · cases t with
    | reshare S k ρ =>
      funext x
      by_cases hj : j ∈ S <;> cases x <;> simp [fill, lump, bump, Task.parties, hj]
    | _ => simp at h
  · rw [bump_zero, lump_zero, add_zero, add_zero]
theorem crowdOf_shift (o : w.Owes ds) {n D} (h : ds[n]? = some D) (hε : D.base.afterCommit.task matches .reshare .. ∨ ε n = 0) :
    crowdOf (shiftW ε w) n D = shiftC (ε n) (crowdOf w n D) := by
  obtain ⟨y, hy, -, ty⟩ := owes_get o h
  simp only [crowdOf, shiftC, shiftW_of, shiftW_get, hy, Option.map_some, Option.elim, Crowd.mk.injEq, true_and, Pi.add_apply, ty]
  funext j
  rw [← add_assoc, show bump D.base.task j (ε n) = bump D.base.afterCommit.task j (ε n) by rw [bump, bump, Transcript.after_t, Task.after_home],
    fill_bump hε]
theorem crowds_shift (o : w.Owes ds) (hε : ∀ n C, (w.crowds ds)[n]? = some C → ε n = 0 ∨ Shut s C) :
    (shiftW ε w).crowds ds = (w.crowds ds).mapIdx fun n C => shiftC (ε n) C := List.ext_getElem? fun n => by
  rw [List.getElem?_mapIdx, crowds_get, crowds_get]
  rcases h : ds[n]? with _ | D
  · rfl
  · exact congrArg some (crowdOf_shift o h ((hε n _ (by rw [crowds_get, h]; rfl)).symm.imp (·.1) id))
theorem sane_shift (h : w.Sane Task.plan) : (shiftW ε w).Sane Task.plan where
  runs c a ha := let F := h.runs c a ha; ⟨F.1, F.2, F.3, F.4, F.5, F.6, F.7, F.8, F.9⟩
  count := h.count
  tables := h.tables
  tags := h.tags
  passed := by rw [shiftW_rids]; exact h.passed
  seen := h.seen
theorem owes_shift (o : w.Owes ds) : (shiftW ε w).Owes ds := by
  refine List.forall₂_iff_get.2 ⟨by simp [shiftW, o.length_eq], fun n h1 h2 => ?_⟩
  have h3 : n < w.committed.length := o.length_eq ▸ h1
  have x := (List.forall₂_iff_get.1 o).2 n h1 h3
  refine ⟨x.1.trans ?_, x.2.1, x.2.2, x.2.3, x.2.4, x.2.5⟩
  simp [shiftW]
theorem well_shift (hG : G.Ok) (W : Well w g s ds) (hε : ∀ n C, (w.crowds ds)[n]? = some C → ε n = 0 ∨ Shut s C) :
    Well (shiftW ε w) g (shiftS ε s) ds where
  sane := sane_shift W.sane
  owes := owes_shift W.owes
  tidy := crowds_shift W.owes hε ▸ tidy_shift hG W.tidy hε
  holds := W.holds
  keys := W.keys
  entered a ha := by obtain ⟨a, ha', rfl⟩ := List.mem_map.1 ha; exact W.entered a ha'
  fit C hC m := by
    rw [crowds_shift W.owes hε] at hC
    obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hC
    obtain ⟨C, hC', rfl⟩ := Option.map_eq_some_iff.1 (List.getElem?_mapIdx.symm.trans hn)
    rcases hε n C hC' with z | sh
    · rw [z, shiftC_zero] at m ⊢; exact W.fit C (List.mem_of_getElem? hC') m
    · obtain ⟨_, _, _, e⟩ := sh.hand
      exact absurd m (by rw [show (shiftC (ε n) C).t = C.t from rfl, e]; simp)
end MoulinMajority.Adaptive.Hand

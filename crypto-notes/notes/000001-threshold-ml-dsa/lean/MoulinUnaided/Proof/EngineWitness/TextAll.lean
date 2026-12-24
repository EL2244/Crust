import MoulinUnaided.Proof.Box.WitDuet
import MoulinUnaided.Proof.EngineWitness.Honest
import MoulinUnaided.Proof.EngineWitness.Past
import MoulinUnaided.Proof.EngineWitness.TextLive
import MoulinUnaided.Proof.Join.All
import MoulinUnaided.Proof.Placing.A5
open _root_.Common Moulin.Engine MoulinUnaided.Engine.Witness MoulinUnaided.Proof.Names
noncomputable section
namespace Moulin.Proof.Wit
open Classical Finset MoulinUnaided.Box MoulinUnaided.Layout MoulinUnaided.Join
open Moulin.Engine (Task Rules)
variable {G : MoulinUnaided.Box.Setup}

theorem placed (t : Engine.Task (eng G)) (ht : t.Ok) : (placing (kindOf t)).Ok (kindOf t) := MoulinUnaided.Proof.Placing.placingOk _ (by
  obtain ⟨_ | _ | _⟩ := t
  · trivial
  · obtain ⟨-, -, -, h⟩ := ht
    show 1 ≤ _ / 4 ∧ _ / 4 ≤ 8
    omega
  · trivial)
theorem sets : Sets := fun G α β last nb event hG => by
  have h := MoulinUnaided.Join.lawful G α last hG placed
  have h1 := (serves G).2.2.2 hG
  have h2 := layoutFits placing G.cls (placed (G := G)) nb
  obtain ⟨base, coins, takes, hU, e⟩ := MoulinUnaided.Join.lawful G β (fun b s => pure (decide (event b s))) hG placed
  exact ⟨h1, h2, h, h1, h2, _, _, _, hU, fun b w c => decide_eq_decide.1 (Prog.ret.inj (e b w.1 c))⟩
theorem through : Through := fun G α last nb t s rid hG ht hR hn hC hT => by
  obtain ⟨base, coins, takes, hU, -⟩ := MoulinUnaided.Join.lawful G α last hG placed
  obtain ⟨hP, hL⟩ := programs (eng G) (placing (kindOf t)) t (G.cls (homeOf t)).row ht (placed t ht)
  rw [show (kindOf t).last + 4 = (kindOf t).last - 3 + 7 by cases kindOf t <;> rfl]
  refine honest_runs.2.2.2.2.2.2.2 (eng G) _ 0 (after last).upper _ _ _ (rules G nb) t _ rid _
    ((serves G).2.2.2 hG) ht hn hC hU (layoutFits placing G.cls placed nb t ht) hP hL
    ⟨((), (s, []), fun _ => none), (PMF.mem_support_pure_iff _ _).2 rfl, ?_, ?_⟩ <;> by_contra h
  · let e : Entered G := ⟨t, [], fun _ => [], 0, 0⟩
    have h1 := (hU.fits rid e ((s, []), fun _ => none)).1 h
    have h2 : distM 0 ((after last).upper.enter rid e ((s, []), fun _ => none)) =
      (run (entered (s, []) rid e) fun _ => none).map fun r => (r.1.1, r.1.2, r.2) := law_step last _ _
    obtain ⟨r, hr⟩ := (run (entered (s, []) rid e) fun _ => none).support_nonempty
    have h3 := (PMF.mem_support_map_iff (fun r => (r.1.1, r.1.2, r.2)) _ _).2 ⟨r, hr, rfl⟩
    rw [← h2, h1] at h3
    replace h3 := (PMF.mem_support_pure_iff _ _).1 h3
    have h4 := entered_some rid e (s, []) _ hT r hr
    rw [show r.1.1 = none from congrArg Prod.fst h3] at h4
    cases h4
  · have h1 := hU.toss 0 0 ((s, []), fun _ => none)
    rw [if_neg h] at h1
    have h2 := (law_call last (.coin 0 0) ((s, []), fun _ => none)).trans (run_coin 0 0 (s, []) _)
    rw [if_pos (by exact hR)] at h2
    obtain ⟨r, hr⟩ := (distM 0 ((Coin.Prog.ask (Ask.coin 0 0) .ret).serve (after last).upper.answer
      ((s, []), fun _ => none))).support_nonempty
    have h3 : r = (none, (s, []), fun _ => none) := (PMF.mem_support_pure_iff _ _).1 ((congrArg (r ∈ PMF.support ·) h1).mp hr)
    rw [h2] at hr
    obtain ⟨g, -, e⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    cases congrArg Prod.fst (e.trans h3)
abbrev five : MoulinUnaided.Box.Setup := ⟨5, 1, 1, 1, 1, {2}, (·.val / 3), (·.val % 3 + 1), fun _ => 2, fun _ => .c32, 1⟩
theorem met : Met := by
  have on (ρ : ℕ) : five.on ρ = if ρ = 0 then {0, 1, 2} else if ρ = 1 then {3, 4} else ∅ := by
    ext j; fin_cases j <;> simp [MoulinUnaided.Box.Setup.on] <;> split_ifs <;> simp <;> omega
  have on' (ρ : ℕ) : (eng five).on ρ = five.on ρ := rfl
  have ok : five.Ok := ⟨by decide, fun ρ => ⟨fun a ha b hb h => ?_, le_rfl, by show 2 ≤ 32; norm_num, ?_, ?_⟩⟩
  · obtain ⟨no, hno⟩ : ∃ no, (recOf no).home = 0 :=
      let ⟨no, h⟩ := (exists_surjective_nat StoredShare).choose_spec ⟨0, 0, 0, fun _ => Classical.arbitrary _, 0, 0, 0⟩
      ⟨no, congrArg StoredShare.home h⟩
    let s : State five := { State.init with stored := [(0, recOf no), (1, recOf no)] }
    have hs : s.Takes {0, 1} (recOf no) := ⟨by rw [hno, on]; decide, by show 2 ≤ _; decide, fun j hj => by
      have := (mem_sdiff.1 hj).1
      simp only [mem_insert, mem_singleton] at this
      rcases this with rfl | rfl <;> simp [s]⟩
    refine ⟨five, ok, ⟨2, by decide⟩, one_pos, ?_⟩
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    refine ⟨⟨⟨.make 1⟩, .init, rfl, ⟨?_, trivial⟩, ?_, one_pos, fun _ => rfl⟩,
      ⟨⟨.batch {0, 1} 0 no 32⟩, s, rfl, ⟨nofun, ?_, ?_, by norm_num⟩, ?_, ⟨hno, one_pos, hs, ?_, by norm_num⟩, nofun⟩,
      ⟨⟨.hand {0, 1} 0 no 1⟩, s, rfl, ⟨?_, ?_, ?_, one_ne_zero⟩, ?_, ⟨hno, one_pos, hs, one_ne_zero, rfl⟩, nofun⟩⟩
    · rintro _ ⟨⟩; rw [on', on]; decide
    · show Disjoint (five.on 1 ∪ five.on 1) _; rw [on]; decide
    · rw [on', on]; decide
    · decide
    · show Disjoint ({0, 1} ∪ ∅) _; decide
    · decide
    · rintro _ ⟨⟩; rw [on', on]; decide
    · rw [on', on]; decide
    · decide
    · show Disjoint ({0, 1} ∪ five.on 1) _; rw [on]; decide
  · have := (mem_filter.1 ha).2; have := (mem_filter.1 hb).2; have : a.val < b.val := h
    have := a.2; have := b.2
    show a.val % 3 + 1 < b.val % 3 + 1
    simp only at *; omega
  · rw [on]; show _ < 2; split_ifs <;> decide
  · rw [on]; show _ ∨ 2 ≤ _; split_ifs <;> decide
open MoulinUnaided.Box.Wit in
theorem reached : Reached := fun c => by
  obtain ⟨x, s, key, rid, m, R, -⟩ := made c
  obtain ⟨no, hno⟩ := (exists_surjective_nat StoredShare).choose_spec key
  have sub : ({0, 1} : Finset (MoulinUnaided.Box.Party (duet c))) ⊆ (duet c).on 0 := by
    rw [on_zero]; exact (by decide : ({0, 1} : Finset (Fin 5)) ⊆ {0, 1, 2})
  have two : 2 ≤ #({0, 1} : Finset (MoulinUnaided.Box.Party (duet c))) := (by decide : 2 ≤ #({0, 1} : Finset (Fin 5)))
  have hs : s.Takes {0, 1} (recOf no) := by
    rw [show recOf no = key from hno]
    exact ⟨R.at0.2 ▸ sub, two, fun j hj => (R.recs _).2 ⟨sdiff_subset_sdiff sub subset_rfl hj, rfl⟩⟩
  have h0 : (recOf no).home = 0 := (congrArg StoredShare.home hno).trans R.at0.2
  refine ⟨_, _, s, key, _, m, no, hno, ?_⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨⟨⟨nofun, sub, two, by norm_num⟩, h0, R.early.idle.2.1.trans_lt one_pos, hs, few _, by norm_num⟩,
    ⟨by rintro _ ⟨⟩; exact (Wit.card_one (c := c)).ge, sub, two, one_ne_zero⟩, h0, R.early.idle.2.2.1.trans_lt one_pos, hs, one_ne_zero, rfl⟩
theorem pasts : Pasts := fun G t g hG ht => by
  obtain ⟨hP, hL⟩ := programs (eng G) (placing (kindOf t)) t (G.cls (homeOf t)).row ht (placed t ht)
  obtain ⟨a, u, out, rfl, h1, h2, h3, h4, h5, h6⟩ := past_of reaches g
    ((serves G).2.2.2 hG) ht (layoutFits placing G.cls placed 0 t ht) hP hL
  refine ⟨a, u, out, rfl, ⟨hG, placed _ ht, h1, h2, h4, h5⟩, h3, fun ρ hρ => ⟨_, ?_, rfl, fun _ _ => rfl⟩⟩
  rw [h6 (by rw [Option.mem_def.1 hρ]; rfl)]
  exact List.mem_singleton_self _
theorem witnesses : Witnesses := ⟨programs, sets, through, met, reached, pasts⟩
end Moulin.Proof.Wit

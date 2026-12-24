import MoulinHelped.Adaptive.Proof.SplitMemberBase
import MoulinHelped.Adaptive.Proof.SplitBaseGrown
import MoulinHelped.Adaptive.Proof.SplitBlind
/-! # A miss of a family shows in its members -/
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
open MoulinMajority
namespace MoulinHelped.Adaptive.Rift
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open MoulinHelped.Adaptive.Tags MoulinHelped.Adaptive.Hand
variable {G : Setup} {g : Oracles} {i : Kin G} {C : Crowd G} {d : Transcript G} {n : Noise G} {v : Vals} {k : ℕ} {j : Party G}

/-- A tester that has sent step k shows a miss, in a state that has grown from the member. -/
theorem broken_of {s' : State G} {x sm} (gr : Grows (i.at n).2.1 s') (test : Tests C) (hk : k ∈ [2, 4, 5]) {a : OnlineRun G} (ha : a ∈ s'.runs)
    (seat : a.party ∈ C.t.testers \ G.corrupt) (no : a.own.1 = C.no) (tk : a.transcript.task = C.t) (se : Sent a k C.keyNo x sm)
    (all : All (i.at n).2.1 C.no C.t (need k) C.keyNo x sm) (h : Some (i.at n).2.1 k C.t (i.pts C n) C.keyNo x sm) : Broken s' := by
  refine ⟨a, ha, tk ▸ seat, by rw [Testing, tk]; exact test, k, hk, _, x, sm, se, ?_, ?_⟩ <;> rw [no, tk]
  · intro j hj
    obtain ⟨b, hb, e1, e2, e3, y, hy, e4⟩ := all j hj
    obtain ⟨b', hb', f1, f2, f3, f4⟩ := gr.runs b hb
    exact ⟨b', hb', f1.trans e1, f2.trans e2, f3.trans e3, y, f4 hy, e4⟩
  · exact Some.mono rfl (fun j hj => (gr.points _ j (all.has j hj)).symm) subset_rfl (fun _ _ _ => BornAt.grows gr) h
variable (hG : G.Ok) (fine : Fine g i)
include hG fine
theorem rooty_shows (h : i.Rooty) : Broken (i.at n).2.1 := by
  obtain ⟨C, mem, test, -, j, d, re, past, root⟩ := h
  have good := fine.good
  obtain ⟨L, B, op⟩ := live_reached hG good mem test re past
  have all := all_at (n := n) hG good fine.logged mem test re (k := 2) (by decide) past
  obtain ⟨j', hj⟩ := card_pos.1 (Nat.zero_lt_of_lt (honest_testers hG (good.ok mem) test))
  obtain ⟨a, ha, rfl, no, tk, se⟩ := all j' hj
  refine broken_of (.refl _) test (by simp) ha hj no tk se all (some_truly hG good L B fine.logged fun v T => ?_)
  rw [misses_two hG good L B T, spin, if_neg op, add_zero]
  exact root
/-- After the draws of steps 3 and 4 the gap is the opened value plus its mask. -/
theorem gap_drawn (mem : C ∈ i.cs) (test : Tests C) (re : i.s.Reached C j d) (h : C.lag 4 < C.at d) :
    gapAt i C d n = C.y d + loc i.s C i.Γ n 3 := by
  have good := fine.good
  have p {k} (h1 : 1 ≤ k) (h4 : k ≤ 4) : C.lag k < C.at d := ((lag_bounds k).2 4 h4).trans_lt h
  have rep := rep_coin hG good.well.tidy mem test re (p (by decide) (by decide))
  obtain ⟨e0, e1, -⟩ := loc_three (Γ := i.Γ) (n := n) (good.sent mem hG test re (k := 3) (by decide) (p (by decide) (by decide)))
  have e3 := loc_four (Γ := i.Γ) (n := n) (good.sent mem hG test re (k := 4) (by decide) h)
  dsimp only at e3
  rw [e0, e1, first_congr rep, l_congr rep] at e3
  rw [e3]
  exact (x_eq (nth n C.keyNo 6) (nth n C.keyNo 7) C.r _ good.cut_first (mo := C.more) (cut_record _)
    fun k hk => (good.noted.zero C mem test).1 k (by simp at hk ⊢; omega)).symm
theorem fooled_shows (nb : ¬ i.Rooty) (mem : C ∈ i.cs) (test : Tests C) (h : Fooled i.s C) : Broken (i.at n).2.1 := by
  have good := fine.good
  obtain ⟨dr, fl⟩ := h
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 dr
  obtain ⟨-, -, j, d, re, st, -⟩ := good.drawn mem (by decide) hy
  have p {k} (h1 : 1 ≤ k) (h : k < 5) : C.lag k < C.at d := st.2 ▸ lag_lt h1 h
  have rep := rep_coin hG good.well.tidy mem test re (p (by decide) (by decide))
  rw [errs_congr rep, z_congr rep] at fl
  obtain ⟨L, B, op⟩ := live_reached hG good mem test re (p (by decide) (by decide))
  have fit := fit_of hG good mem test re nb (p (by decide) (by decide))
  obtain ⟨τ, hτ, at5⟩ := (fine.told C mem test 5 (by decide) dr).resolve_left nofun
  obtain ⟨b, hb, e, no, se⟩ := fine.logged.log C mem test τ hτ 5 (by decide) at5
  have r := rep_at hG good mem test re (p (by decide) (by decide)) hτ (by decide) at5
  rw [record_congr r, sums_congr r] at se
  obtain ⟨re', ec, -⟩ := tag_under good.well.tidy mem hτ at5.1
  rw [at5.2, Hand.echo_lag (good.ok mem) test (by decide)] at ec
  refine broken_of (a := i.up n b) (.refl _) test (by simp) (mem_at.2 ⟨b, hb, rfl⟩) (e ▸ mem_sdiff.2 ⟨ec, (mem_sdiff.1 re'.seat).2⟩) no
    (own_of good.well.tidy mem test hb no).1 se (all_at hG good fine.logged mem test re (k := 4) (by decide) (p (by decide) (by decide)))
    (some_truly hG good L B fine.logged fun v T => ?_)
  have z : loc i.s C i.Γ n 2 * gapAt i C d n + (element (C.sums d) 1 + element (C.totT .tagTest) 5 - element (notes i.s C.no) 5 -
      element (mend i.s C i.Γ (loc i.s C i.Γ n)) 5) = wide (C.z d) := by
    rw [gap_drawn hG fine mem test re (p (by decide) (by decide)), mend, if_pos dr, y_congr rep, element_row _ (by decide), Pi.single_eq_same,
      (((good.hid mem test).prod L.free fit) _ _).2, Crowd.z, entryTest, wide_narrow, (good.noted.zero C mem test).1 3 (by simp),
      good.notes_off mem (n := 3) (by simp)]
    ring
  rw [misses_last hG good L B T fit op]
  dsimp only
  rw [z]
  exact fl.imp (And.imp_right .inr) (And.imp_right .inr)
theorem met_shows {c b r p} (nb : ¬ i.Rooty) (hb : i.s.runs[c]? = some b) (hC : i.cs[b.own.1]? = some C) (test : Tests C)
    (st : AtStep C (b.took r).transcript k) (re : i.s.Reached C b.party (b.took r).transcript) (un : drew i.s C.no k = none)
    (tk : b.take i.s.tags (fun _ => False) r p = some (.inr (C.flow g b.party (b.took r).transcript))) (met : Met i.s C (b.took r).transcript k n) :
    Broken (nextOf g (i.at n).2.1 c r p).2 := by
  have good := fine.good
  have mem := List.mem_of_getElem? hC
  have hk : k = 4 ∨ k = 5 := met.imp And.left And.left
  have past {m} (h1 : 1 ≤ m) (h : m < k) : C.lag m < C.at (b.took r).transcript := st.2 ▸ lag_lt h1 h
  obtain ⟨L, B, op⟩ := live_reached hG good mem test re (past (by decide) (by omega))
  have fit := fit_of hG good mem test re nb (past (by decide) (by omega))
  obtain ⟨q, hd, -⟩ := flies_tag (g := g) (i := b.party) test (k := k) (mem_Icc.2 (by omega)) st.2
  have gr : Grows (i.at n).2.1 (nextOf g (i.at n).2.1 c r p).2 := ((grown G g).2 _).1 (.next c r p) _ (by
    rw [Tags.fixed_next]; exact (PMF.mem_support_pure_iff ..).2 rfl)
  have hb' : (i.at n).2.1.runs[c]? = some (i.up n b) := by rw [at_runs, List.getElem?_map, hb]; rfl
  have tk' : (i.up n b).take (i.at n).2.1.tags (fun _ => False) r p = _ := tk
  obtain ⟨a, ha, e1, e2, e3, se⟩ : ∃ a ∈ (nextOf g (i.at n).2.1 c r p).2.runs, a.party = b.party ∧ a.own.1 = b.own.1 ∧
      a.transcript.task = b.transcript.task ∧ Sent a k C.keyNo (C.record (b.took r).transcript) (C.sums (b.took r).transcript) := by
    simp only [Tags.nextOf, hb', tk', State.ends, hd, State.sends]
    refine ⟨_, List.mem_set (by rw [called_runs]; exact (List.getElem?_eq_some_iff.1 (put_get hb' _)).1) _, rfl, rfl, rfl, _, List.mem_cons_self, rfl⟩
  refine broken_of gr test (by simp; omega) ha (e1 ▸ mem_sdiff.2 ⟨(re.rows 2 (by decide) test (past (by decide) (by omega))).1, (mem_sdiff.1 re.seat).2⟩)
    (e2.trans (good.no_at hC).symm) (e3.trans re.under.t) se
    (all_at hG good fine.logged mem test re (by rcases hk with rfl | rfl <;> decide) (past (by unfold need; split_ifs <;> omega) (by unfold need; split_ifs <;> omega)))
    (some_truly hG good L B fine.logged fun v T => ?_)
  rcases hk with rfl | rfl
  · exact (misses_four hG good L B T fit op).2 met
  · rw [misses_five hG good L B T fit op un]
    exact ((met.resolve_left fun x => absurd x.1 (by decide)).2).imp (And.imp_right .inl) (And.imp_right .inl)
omit hG fine
theorem visible : Visible := fun _ _ i _ hG => ⟨fun fine h => by
    by_cases nb : i.Rooty
    · exact rooty_shows hG fine nb
    · obtain ⟨C, mem, test, -, fl⟩ := h.resolve_left nb
      exact fooled_shows hG fine nb mem test fl,
  fun _ _ _ _ _ _ fine un hb hC test st re dr tk met => met_shows hG fine (fun x => un (.inl x)) hb hC test st re dr tk met⟩
end MoulinHelped.Adaptive.Rift

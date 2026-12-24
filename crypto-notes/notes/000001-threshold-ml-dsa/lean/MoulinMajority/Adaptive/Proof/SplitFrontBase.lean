import MoulinMajority.Adaptive.Proof.SplitSteps
import MoulinMajority.Adaptive.Static.Proof.Simulation.FrontPass
/-! # What a move keeps of runs, streams and shares -/
open MoulinMajority.ResharingField MoulinMajority.Adaptive.ResharingField
noncomputable section
namespace MoulinMajority.Adaptive.Apart
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open MoulinMajority.Adaptive.Hand (nextOf RowsAt WholeAt)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {z : Stand G} {s s' : State G} {I : SessionId G} {j : Party G}

theorem hold_eq {d : Transcript G} (h : d.sid = some I) (j : Party G) : hold z I j = @World.holds (Bad.of z.fallen) G z.w d j := by
  unfold hold World.holds World.peerRun
  congr 2
  funext b
  rw [h]
  exact decide_eq_decide.2 ⟨fun x => ⟨x.1, by rw [x.2]; rfl, x.2⟩, fun x => ⟨x.1, x.2.2⟩⟩
theorem share_mono {t : Task G} (sub : s.stored ⊆ s'.stored) (h : (s.share t j).isSome) : (s'.share t j).isSome := by
  unfold State.share at h ⊢
  split at h <;> try exact h
  all_goals
    split_ifs at h ⊢
    · rw [Option.isSome_map, List.find?_isSome] at h ⊢
      exact h.imp fun _ x => ⟨sub x.1, x.2⟩
    · exact h

/-! ## Runs after the commit point -/
/-- Run b goes on from run a. -/
def From (a b : OnlineRun G) : Prop := b.party = a.party ∧ b.transcript.task = a.transcript.task ∧ a.transcript.past <:+ b.transcript.past
theorem From.refl (a : OnlineRun G) : From a a := ⟨rfl, rfl, List.suffix_refl _⟩
theorem ends_runs {c : ℕ} {a : OnlineRun G} {p} (ha : a ∈ s.runs) : ∀ b ∈ (s.ends g c a p).2.runs, ∃ a' ∈ s.runs, b.party = a'.party ∧ b.transcript = a'.transcript := by
  let _ := Bad.of (G := G) ∅
  have e := called_runs g s a p
  intro b hb
  unfold State.ends at hb
  rcases hp : p.head g with x | _ | ⟨f, k⟩ | _ <;> simp only [hp, State.sends, e] at hb
  · obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hb
    rw [List.getElem?_modify] at hn
    obtain ⟨a', ha', rfl⟩ := Option.map_eq_some_iff.1 hn
    exact ⟨a', List.mem_of_getElem? ha', by split_ifs <;> exact ⟨rfl, rfl⟩⟩
  · exact ⟨b, hb, rfl, rfl⟩
  · rcases List.mem_or_eq_of_mem_set hb with hb | rfl
    exacts [⟨b, hb, rfl, rfl⟩, ⟨a, ha, rfl, rfl⟩]
  · exact ⟨b, hb, rfl, rfl⟩
theorem next_runs [Bad] (c r p) : ∀ b ∈ (nextOf g s c r p).2.runs, ∃ a ∈ s.runs, From a b := by
  intro b hb
  unfold nextOf at hb
  rcases ha : s.runs[c]? with _ | a <;> simp only [ha] at hb
  · exact ⟨b, hb, .refl b⟩
  have set (x) (hx : x ∈ s.runs.set c (Hand.heard a r)) : ∃ a ∈ s.runs, From a x := by
    rcases List.mem_or_eq_of_mem_set hx with hx | rfl
    exacts [⟨x, hx, .refl x⟩, ⟨a, List.mem_of_getElem? ha, rfl, rfl, List.suffix_cons _ _⟩]
  rcases ht : a.take s.tags (fun _ => False) r p with _ | x | P <;> simp only [ht, Sum.elim_inl, Sum.elim_inr] at hb
  · exact ⟨b, hb, .refl b⟩
  · exact set b hb
  · obtain ⟨a', ha', e, e'⟩ := ends_runs (List.mem_set (List.getElem?_eq_some_iff.1 ha).1 _) b hb
    obtain ⟨a'', h, x⟩ := set a' ha'
    exact ⟨a'', h, e ▸ x.1, e' ▸ x.2⟩
theorem open_runs (c ts msg) : ∀ b ∈ (openOf g s c ts msg).2.runs, ∃ a ∈ s.runs, From a b := by
  intro b hb
  unfold openOf at hb
  rcases ha : s.runs[c]? with _ | a <;> simp only [ha] at hb
  · exact ⟨b, hb, .refl b⟩
  rcases hp : a.result with _ | _ | pool <;> simp only [hp] at hb
  · exact ⟨b, hb, .refl b⟩
  · exact ⟨b, hb, .refl b⟩
  split_ifs at hb
  swap
  · exact ⟨b, hb, .refl b⟩
  obtain ⟨a', ha', e, e'⟩ := ends_runs (List.mem_append_right _ (List.mem_singleton_self _)) b hb
  have : ∃ x ∈ s.runs, From x a' := by
    rcases List.mem_append.1 ha' with h | h
    · rcases List.mem_or_eq_of_mem_set h with h | rfl
      exacts [⟨a', h, .refl _⟩, ⟨a, List.mem_of_getElem? ha, .refl a⟩]
    · rw [List.mem_singleton.1 h]; exact ⟨a, List.mem_of_getElem? ha, rfl, rfl, List.suffix_cons _ _⟩
  obtain ⟨x, hx, y⟩ := this
  exact ⟨x, hx, e ▸ y.1, e' ▸ y.2⟩
theorem enter_runs (e : Entry G) (u : Vals) : ∀ b ∈ (enterOf g e s u).2.runs,
    (∃ a ∈ s.runs, From a b) ∨ b.party = e.party ∧ b.transcript = e.transcript := by
  intro b hb
  obtain ⟨a, ha, h, h'⟩ := ends_runs (List.mem_append_right _ (List.mem_singleton_self _)) b hb
  rcases List.mem_append.1 ha with x | x
  · exact .inl ⟨a, x, h, by rw [h'], by rw [h']⟩
  · rw [List.mem_singleton.1 x] at h h'; exact .inr ⟨h, h'⟩

/-! ## Runs before the commit point -/
section
variable [Bad] {w w' : World G} {a : PrepRun G} {κ : PrepResult G}
theorem kept_grows (hw : w.TidyF Task.plan) (gr : w.Grows w') (ha : a ∈ w.runs) (kept : a.result.isSome) : a ∈ w'.runs := by
  obtain ⟨c, hc, f⟩ := Fallen.fine_of_mem hw ha
  obtain ⟨b, hb, o⟩ := gr.runs c a hc
  exact o.2.2.2.2.2.2.2 (Fallen.idle_of_kept f kept) ▸ List.mem_of_getElem? hb
theorem holds_grows (hG : G.Ok) (hw : w.TidyF Task.plan) (hw' : w'.TidyF Task.plan) (gr : w.Grows w') (ha : a ∈ w.runs) (kept : a.result = some κ)
    (h0 : a.transcript.task.slots = 0) (hj : j ∈ a.transcript.task.honest) : w'.holds a.transcript j = w.holds a.transcript j := by
  obtain ⟨b, m⟩ := hw.locked hG ha kept hj
  obtain ⟨hb, hs, hr, e⟩ := mate_spec m.mate
  obtain ⟨c, hc, f⟩ := Fallen.fine_of_mem hw hb
  obtain ⟨b', hb', o⟩ := gr.runs c b hc
  have hne := Transcript.rid_isSome.1 hr
  have er := rid_of_suffix o.2.1 o.2.2.1 hne
  have two : 2 ≤ b.transcript.past.length := by have := m.long.1; have := m.past; omega
  have mate' : w'.peerRun a.transcript j = some b' := (mate_iff hw'.named).2 ⟨List.mem_of_getElem? hb', o.1.trans hs, er ▸ hr, er.trans e⟩
  obtain ⟨I, hI⟩ := Option.isSome_iff_exists.1 hr
  have mem : I ∈ w.tables.map (·.1) := by
    have hi := (f.mate hne).2
    simp only [World.index, hI, Option.bind_some, List.isSome_idxOf?, List.map_reverse, List.mem_reverse] at hi
    exact hi
  simp only [World.holds, mate', m.mate, Option.elim, World.own, er, hI, Option.bind_some, lookup_suffix gr.tables hw'.tables mem,
    (o.2.2.2.2.2.1 two).1 ((mate_task m.mate).symm ▸ h0), (o.2.2.2.2.2.1 two).2, o.2.2.2.2.1 hne, o.1]
end

/-! ## A reply that is taken -/
section
variable {c : ℕ} {r : Broadcast G} {p : Private G} {a : PrepRun G} {k : PreCommit G (PrepResult G)} {w : World G} {v : ℕ → Pair} {y : Response G × Stand G}
theorem landed_form (hy : y ∈ (landed g z w c a k).support) (ne : a.transcript.past ≠ []) : letI := Bad.of z.fallen
    y.2.falls = z.falls ∧ (∀ μ : Mode G Id, (∀ w a κ, μ.firstCommit w a κ = (0 : Party G → OutputShares)) → (w.settle μ c a k).2 = y.2.w) ∧
    ((∃ w' b, y.2 = { z with w := w' } ∧ w'.committed = w.committed ∧ w'.runs = w.runs.set c b ∧ b.party = a.party ∧ b.transcript = a.transcript) ∨
      ∃ κ I u, a.transcript.sid = some I ∧ let a' : PrepRun G := { a with result := some κ }; let w₁ : World G := { w with runs := w.runs.set c a' }
        y.2 = { z with w := passed w₁ I, s := (enterOf g ((passed w₁ I).entryAt I a' κ) z.s u).2 }) := by
  let _ := Bad.of z.fallen
  cases k with
  | send s k =>
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hy
    exact ⟨rfl, fun _ _ => rfl, .inl ⟨_, _, rfl, rfl, rfl, rfl, rfl⟩⟩
  | fail =>
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hy
    exact ⟨rfl, fun _ _ => rfl, .inl ⟨_, _, rfl, rfl, rfl, rfl, rfl⟩⟩
  | ask x _ => exact x.elim
  | done κ =>
    obtain ⟨I, hI⟩ := Option.isSome_iff_exists.1 (Transcript.rid_isSome.2 ne)
    simp only [landed, hI, Option.elim] at hy
    obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
    refine ⟨rfl, fun μ hμ => ?_, .inr ⟨κ, I, u, hI, rfl⟩⟩
    rw [settle_done, pass_eq (a := { a with result := some κ }) (I := I) (h := hI)]
    simp only [World.firstAt, passed, hμ]
    split_ifs <;> rfl
theorem reply_steps (ha : z.w.runs[c]? = some a) (hk : @World.hears (Bad.of z.fallen) G z.w c r (z.names c p) = some (.inr k))
    (hw : w ∈ (z.w.draw ⟨a.transcript.task, r :: a.transcript.past⟩).support) (hv : v ∈ (dithers a).support)
    (hy : y ∈ (landed g z w c (@heard (Bad.of z.fallen) G a r (z.names c p) v) k).support) : z.Steps y.2 := by
  let _ := Bad.of z.fallen
  obtain ⟨e, set, -⟩ := landed_form hy (List.cons_ne_nil _ _)
  obtain ⟨T, hT⟩ : ∃ T : Table G, ∀ μ : Mode G Id, μ.table z.w = T → z.w.drawn μ ⟨a.transcript.task, r :: a.transcript.past⟩ = w := by
    unfold World.draw at hw; unfold World.drawn
    rcases hI : (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid with _ | I <;> simp only [hI] at hw ⊢
    · exact ⟨0, fun _ _ => ((PMF.mem_support_pure_iff _ _).1 hw).symm⟩
    · split_ifs at hw ⊢
      · exact ⟨0, fun _ _ => ((PMF.mem_support_pure_iff _ _).1 hw).symm⟩
      · obtain ⟨T, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hw
        exact ⟨T, fun μ h => by rw [h]; rfl⟩
  refine ⟨e, ?_⟩
  have := World.StepF.reply (ρ := Task.plan) (w := z.w) (fixedMode T v false 0 .quiet) (r := r) (z.names_plain c p)
  rw [answer_reply _ _ _ ha hk, hT _ rfl] at this
  rw [← set (fixedMode T v false 0 .quiet) fun _ _ _ => rfl]
  convert this using 1
  show _ = ((if Draws a then v else a.own.2 : Id (ℕ → Pair)) >>= fun v' => w.settle (fixedMode T v false 0 .quiet) c (heard a r (z.names c p) v') k).2
  rw [show (if Draws a then v else a.own.2 : Id (ℕ → Pair)) = v by
    split_ifs with hd
    · rfl
    · rw [dithers, if_neg hd] at hv; exact ((PMF.mem_support_pure_iff _ _).1 hv).symm]
  rfl
end
end MoulinMajority.Adaptive.Apart

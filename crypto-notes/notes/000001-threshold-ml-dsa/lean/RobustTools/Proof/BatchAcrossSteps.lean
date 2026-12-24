import RobustTools.Proof.BatchAcrossLive
/-! The last step of a run, and all steps. -/
noncomputable section
namespace RobustTools.Proof.Batch
open Finset Function Classical Common
open SeedEngine (Setting parts residues lagrange)
open SeedEngine.Setting SeedEngine.Proof.Game Extra
open scoped ENNReal
variable {G : Setting} [G.Chosen]
variable {X : G.Profile} {M : G.Program → G.Matching} {m : Mid G} {Γ : Ghost G} {i j : G.H} {n : ℕ} {h : Past G} {B : G.Record}
  {T : G.Track} {P : G.Program} {rid : G.Dg}
variable {y₀ : G.Entry} {a : Aux G}

theorem shadow_finish (hc : m.1.runs i n = .live (copy h.L)) (k : ¬ a.spoiled h.rid ∧ a.good h.v) :
    shadow y₀ X M (.finish i n) m a = (mid X M true (.verdict i n (sums m.1 i (copy h.L))) m).map fun r => ((r.1, a), r.2) :=
  shadow_map (c := .finish i n) nofun (p := front₀ X M (.verdict i n (sums m.1 i (copy h.L))) m.1) (fun b _ => b) (by
    show (plusFront y₀ X M (.finish i n) (m.1, a)).via (fun d => (call (Sum.inl d) : Plays G _)) = _
    simp only [plusFront, hc]
    rw [if_pos (by exact k), via_map]; rfl)

theorem shadow_finish_void (hc : ∀ c, m.1.runs i n = .live c → ¬ (¬ a.spoiled c.view.rid ∧ a.good c.view)) :
    shadow y₀ X M (.finish i n) m a = .pure (((), a), m) :=
  shadow_pure (c := .finish i n) nofun (by
    show (plusFront y₀ X M (.finish i n) (m.1, a)).via (fun d => (call (Sum.inl d) : Plays G _)) = _
    rcases q : m.1.runs i n with _ | L | L | _
    case live => simp only [plusFront, q]; rw [if_neg (hc L q)]; rfl
    all_goals simp only [plusFront, q]; rfl)

theorem no_target (r : Robust P) (p : G.Place) : P.target p = none := by
  have := r.2.2.1 p
  unfold Program.target
  split
  · next e => exact absurd ⟨_, _, _, e⟩ this
  · rfl

theorem links_finish (sure : Sure X M) (hs : Backed X M m Γ none) (hk : Kept X m a) (hb : ¬ Bad X m.2) :
    Linked X M m Γ (fun u => leftOf y₀ X M (.finish i n) a (realOf m Γ u)) (shadow y₀ X M (.finish i n) m a) 0 := by
  by_cases hl : ∃ c, m.1.runs i n = .live c ∧ ¬ a.spoiled c.view.rid ∧ a.good c.view
  · obtain ⟨c, hl, k⟩ := hl
    obtain ⟨h, B, T, hh, hB, hT, hc', -⟩ := Reply.live hs.1 hl
    obtain rfl : c = copy h.L := by rw [hl] at hc'; cases hc'; rfl
    obtain ⟨hs, hm⟩ := hs
    obtain ⟨-, -, B', hB', len, told, zero⟩ := hk.good _ k.2
    obtain rfl : B = B' := Option.some.inj (hB.symm.trans hB')
    have run := hs.runAt hh hB hT
    have eP : B.req.prog = h.P := congrArg (·.prog) run.record.2.1
    rw [eP] at len told zero
    have full : Complete m i h := ⟨len, fun l hl => told l (mem_of_mem_erase hl)⟩
    have so : T.Sound (M h.P) h.P (m.1.table h.P) h.v (m.1.sums h.P T h.v) := by_contra fun ns => by
      obtain ⟨c, hc, t, nz⟩ := hs.caught sure.ok sure.profile hb hh full hB hT ns
      exact nz (zero c hc t)
    have got : ∀ p, h.P.target p = some i → (h.L.got p).isSome := fun p e => by
      rw [no_target (sure.robust _ _ run.name.1)] at e; cases e
    have pts : pointsF m.2.1.F = 0 := by
      funext l s c
      simp only [pointsF, hk.bare.1, Store.at]
      split <;> rfl
    have hp : Lets X M m i h T (sums m.1 i (copy h.L)) := ⟨len, got, full.2, so, fun c _ => by
      simp only [sums, show (copy h.L).view.rid = h.rid from rfl, hT, pts, Option.map_some, Option.getD_some, Pi.sub_apply]
      exact sub_eq_zero.2 (sub_add_cancel _ _)⟩
    have r : Ripe X M m Γ i n h B T := ⟨hs, hh, hl, full, hB, hT⟩
    rw [shadow_finish hl k, right_pass hs hh hl hB hT _ sure.ok sure.profile hp, PMF.pure_map]
    refine Linked.pure hm (r.inv_pass sure.ok sure.profile so) (matches_congr rfl rfl rfl (fun _ => rfl) (fun rid => ?_) rfl rfl rfl)
      fun u hu => ?_
    · by_cases e : rid = h.rid
      · rw [e, pass_record, hB]; rfl
      · exact congrArg _ (update_of_ne e _ _)
    · simp only [leftOf, plusReal, show (realOf m Γ u).1.runs i n = .live h.L from Plain.realRun_live hh hl]
      rw [if_pos (by exact k), left_live hh hl _ u, if_pos ⟨len, got, fun c _ => neg_add_cancel _⟩, r.result_eq sure.ok sure.profile so u,
        PMF.pure_map, PMF.pure_map]
      have := runs_over hh (passSim m i n h T) (passMid m i n h B T).2.1 (passGhost m Γ i h B T) (.passed _) rfl rfl rfl
      simp only [endedRun] at this
      rw [← this]
      rfl
  · refine links_read hs (c := .finish i n) (shadow_finish_void fun c q z => hl ⟨c, q, z⟩) fun u _ => ?_
    rcases q : (realOf m Γ u).1.runs i n with _ | L | L | _ | ⟨_, _⟩
    case live => simp only [plusReal, q]; exact if_neg fun z => hl ⟨_, (real_of hs.1 u i n).2 L q, z⟩
    all_goals simp only [plusReal, q]

theorem keeps_map {β γ : Type} {p : PMF (β × Mid G)} (k : Keeps X M p) (f : β → γ) : Keeps X M (p.map fun r => (f r.1, r.2)) := k.map f

theorem keepsP (sure : Sure X M) (hs : Inv X M m Γ none) (c : Plus G) : Keeps X M (shadow y₀ X M c m a) := by
  have base (d : G.Call) := keeps sure.ok sure.profile hs d
  have still {β : Type} (b : β) : Keeps X M (.pure (b, m)) := Keeps.pure fun _ => ⟨_, hs⟩
  cases c with
  | hash z => rw [shadow_hash]; exact keeps_map (base _) (·, a)
  | fix k => rw [shadow_fix]; exact keeps_map (base _) (·, a)
  | draw i => rw [shadow_draw]; exact keeps_map (base _) (·, a)
  | start i x priv =>
    rw [shadow_start]
    exact keeps_map (base (.start i x priv)) fun b =>
      (b.bind fun o => (X.parse x).map fun y => (m.2.1.F.count i, y, o.1), a)
  | result i n => rw [shadow_result]; exact keeps_map (base _) (·, a)
  | enter i n => exact keeps_enter sure hs
  | hear i n e => exact keeps_hear sure hs
  | probe i P v => rw [shadow_pure (c := .probe i P v) nofun rfl]; exact still _
  | finish i n =>
    by_cases hl : ∃ c, m.1.runs i n = .live c ∧ ¬ a.spoiled c.view.rid ∧ a.good c.view
    · obtain ⟨c, hl, k⟩ := hl
      obtain ⟨h, B, T, hh, hB, hT, hc', -⟩ := Reply.live hs hl
      obtain rfl : c = copy h.L := by rw [hl] at hc'; cases hc'; rfl
      rw [shadow_finish hl k]; exact keeps_map (base _) (·, a)
    · rw [shadow_finish_void fun c q z => hl ⟨c, q, z⟩]; exact still _
  | track P rid => rw [shadow_pure (c := .track P rid) nofun rfl]; exact still _
  | spoil P rid => rw [shadow]; split_ifs <;> exact still _
  | look => rw [shadow_pure (c := .look) nofun rfl]; exact still _
  | clash => rw [shadow_pure (c := .clash) nofun rfl]; exact still _

theorem linksP (sure : Sure X M) (hs : Backed X M m Γ none) (hk : Kept X m a) (hb : ¬ Bad X m.2) (c : Plus G) :
    Linked X M m Γ (fun u => leftOf y₀ X M c a (realOf m Γ u)) (shadow y₀ X M c m a) 0 := by
  have idle {d : G.Call} (hd : Idle d) := links_idle sure.ok sure.profile hs hd
  cases c with
  | hash z => exact links_base sure hs (c := .hash z) (d := .hash z) id (idle trivial) (fun _ => PMF.map_comp ..) (shadow_hash z)
  | fix k => exact links_base sure hs (c := .fix k) (d := .fix k) id (idle trivial) (fun _ => PMF.map_comp ..) (shadow_fix k)
  | draw i => exact links_base sure hs (c := .draw i) (d := .draw i) id (idle trivial) (fun _ => PMF.map_comp ..) (shadow_draw i)
  | start i x priv =>
    exact links_base sure hs (c := .start i x priv) (d := .start i x priv)
      (fun b => b.bind fun o => (X.parse x).map fun y => (m.2.1.F.count i, y, o.1)) (links_start sure.ok sure.profile hs x priv)
      (fun _ => PMF.map_comp ..) (shadow_start x priv)
  | result i n =>
    refine links_read hs (c := .result i n) (by rw [shadow_result, mid_result hs.1.pinned, PMF.pure_map]) fun u _ => ?_
    rw [plusReal]
    refine congrArg (fun b : Option G.Result => PMF.pure (b, realOf m Γ u, a)) ?_
    show (realRun m Γ i n).result = _
    cases e : Γ.hist i n with
    | none => simp only [realRun, e, (hs.1.idle i n e).1, (hs.1.idle i n e).2.1]; rfl
    | some h =>
      obtain ⟨B, T, -, -, k⟩ := hs.1.run i n h e
      have st := k.state
      cases q : m.1.runs i n with
      | unused => rw [q] at st; exact st.elim
      | joining c => rw [q] at st; simp only [realRun, q, e, st.2.2]; rfl
      | live c => rw [q] at st; simp only [realRun, q, e, st.2.2]; rfl
      | «over» => simp only [realRun, q, e]; split <;> simp only [Run.result, *]
  | enter i n => exact links_enter sure hs
  | hear i n e => exact links_hear sure hs
  | probe i P v => exact links_probe sure hs hk hb P v
  | finish i n => exact links_finish sure hs hk hb
  | track P rid => exact links_track sure hs P rid
  | spoil P rid => exact links_spoil sure hs P rid
  | look => exact links_read hs (c := .look) (shadow_pure (c := .look) nofun rfl) fun u _ => by rw [plusReal, mirrors_real hs.1]
  | clash =>
    refine links_read hs (c := .clash) (shadow_pure (c := .clash) nofun rfl) fun u _ => ?_
    rw [plusReal, eq_false (not_not.2 ⟨m, Γ, u, hs.1, rfl, rfl⟩)]

end RobustTools.Proof.Batch

-- Counterpart under static corruption: `MoulinHelped.Proof.Soundness.HelpWire`.
import MoulinHelped.Adaptive.Static.Proof.Soundness.HelpBlind
import MoulinHelped.Adaptive.Static.Proof.Soundness.HelpDone
import MoulinHelped.Adaptive.Static.Proof.Soundness.HelpLink
open Moulin.Engine MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Shared.Games Moulin.Proof
variable {G : Setup} {ρ : Task G → Plan}

theorem Stop.blind_own (hρ : Fitting ρ) {I : SessionId G} (hIt : I.1.Ok) (hk0 : I.1.slots = 0) (hn : I.1.receivers = ∅) {v : ℕ} (hv : v < 3)
    {shift : Vals →ₗ[Twin] Table G} (hsh : Stop.ShiftOk I.1 false shift) {a' : PrepRun G} (ht : a'.transcript.task = I.1)
    (hC : a'.party ∉ G.corrupt) (hK : ∀ j ∈ a'.transcript.task.parties \ G.corrupt, j ≠ a'.party → a'.own.1.named j = none) (T : Table G) (δ : Check.Kp) :
    Stop.Blind (ρ I.1) I.1 a'.party v ((Stop.soloCrew I.1 (ρ I.1) a').holds T a'.party)
      ((Stop.soloCrew I.1 (ρ I.1) a').holds (T + shift (Stop.spike (ρ I.1) v (δ, 0))) a'.party) := by
  set S := Stop.soloCrew I.1 (ρ I.1) a'
  set D := shift (Stop.spike (ρ I.1) v (δ, 0))
  have hD : ∀ u, u ≠ .point false → u ≠ .deal false → ∀ i j, D i j u = 0 := fun u h1 h2 i j => hsh.1 _ i j u h1 h2
  have hkeys := fun u (h1 : u ≠ .point false) (h2 : u ≠ .deal false) j => Stop.holds_keys_off S T D (hD u h1 h2) a'.party j
  have hsub : I.1.dealers.toFinset ⊆ I.1.parties := fun j hj =>
    Stop.mem_old_of_seats hn (b := false) (by simpa [Task.dealtTo] using hj)
  have hsub' : (I.1.dealtTo false).toFinset ⊆ I.1.parties := fun j hj => Stop.mem_old_of_seats hn (List.mem_toFinset.1 hj)
  have hK' : ∀ j ∈ I.1.parties \ G.corrupt, j ≠ a'.party → a'.own.1.named j = none := ht ▸ hK
  have key := hsh.2 S rfl (hρ I.1 hIt hk0) (Stop.keyed_solo hK' hsub hsub') T (Stop.spike (ρ I.1) v (δ, 0))
  refine ⟨fun j u h1 h2 => hkeys u h1 h2 j, hk0, rfl, rfl, fun b => ?_, ?_, fun n hn' => ?_, fun n => ?_⟩
  · cases b
    · exact (key.1 a'.party hC).1
    · funext j
      simp only [Plan.entry, PartyState.curve, (hkeys (.point true) (by decide) (by decide) _).1,
        (hkeys (.deal true) (by decide) (by decide) _).1]
  · exact Stop.points_congr_keys (fun j => (hkeys (.point true) (by decide) (by decide) j).1)
      (fun j => (hkeys (.point true) (by decide) (by decide) j).2) (fun j => (hkeys (.deal true) (by decide) (by decide) j).2) rfl
  · by_cases hs : a'.party ∈ I.1.dealtTo false
    · have hp : Plan.points I.1 (ρ I.1) a'.party (S.holds (T + D) a'.party) false =
          Plan.points I.1 (ρ I.1) a'.party (S.holds T a'.party) false +
            vanishing (I.1.land false) a'.party • MoulinMajority.cut (Plan.count I.1 (ρ I.1) false) (Stop.spike (ρ I.1) v (δ, 0)) :=
        (key.1 a'.party hC).2 hs
      rw [hp]
      simp only [Pi.add_apply, Prod.fst_add, Pi.smul_apply, smul_eq_mul, Prod.fst_mul, MoulinMajority.cut, Stop.spike, if_pos hv]
      split_ifs with h1 h2
      all_goals first
        | (simp; done)
        | (have hN : (narrow (δ, 0) (n - ((ρ I.1).signs + (ρ I.1).masks + 8 * v))).1 = 0 := by
             show nth _ _ = 0
             rw [nth, dif_neg (by omega)]
           simp [hN])
    · simp [Plan.points, hs]
  · by_cases hs : a'.party ∈ I.1.dealtTo false
    · have hp : Plan.points I.1 (ρ I.1) a'.party (S.holds (T + D) a'.party) false =
          Plan.points I.1 (ρ I.1) a'.party (S.holds T a'.party) false +
            vanishing (I.1.land false) a'.party • MoulinMajority.cut (Plan.count I.1 (ρ I.1) false) (Stop.spike (ρ I.1) v (δ, 0)) :=
        (key.1 a'.party hC).2 hs
      rw [hp]
      simp [MoulinMajority.cut, Stop.spike, if_pos hv]
    · simp [Plan.points, hs]

theorem Stop.take_head {a : PrepRun G} {tags : List (Tag G)} {apart : Party G → Prop} {r : Broadcast G} {p : Private G}
    {F : PreCommit G (PrepResult G)} (h : a.take tags apart r p = some (.inr F)) :
    ∃ k s b, a.wait = some k ∧ a.log.head? = some (s, b) ∧ F = k r (if s.spread then p.received false else r.list) := by
  simp only [Run.take] at h
  rcases hk : a.wait with _ | k
  · simp [hk] at h
  rcases hs : a.log.head? with _ | ⟨s, b⟩
  · simp [hk, hs] at h
  simp only [hk, hs] at h
  change some _ = some _ at h
  simp only [Option.some.injEq] at h
  refine ⟨k, s, b, rfl, rfl, ?_⟩
  generalize (if s.spread = true then p.received false else r.list) = l at h ⊢
  split_ifs at h with h0
  simp only [Option.elim] at h
  split at h <;> simp at h
  exact h.symm
theorem Stop.gots_cons (d : Transcript G) (r : Broadcast G) : (⟨d.task, r :: d.past⟩ : Transcript G).gots = d.gots ++ [(r, r.list)] := by
  simp [Transcript.gots]
theorem Stop.fly_stage {w : World G} (hw : w.Sane ρ) {c : ℕ} {a : PrepRun G} (hc : w.runs[c]? = some a)
    (hk1 : a.transcript.task.slots = 0) {apart : Party G → Prop} {r : Broadcast G} {p : Private G} {s : Outgoing G (PartyState G)}
    {k : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)} (ht : a.take w.tags apart r p = some (.inr (.send s k))) :
    ∃ σ, (ρ a.transcript.task).stage a.transcript.task (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).gots = some (.inl σ) ∧
      s = (ρ a.transcript.task).sentAt a.transcript.task a.party ((⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).gots.length + 1) σ := by
  obtain ⟨k0, s0, b0, hw0, hl0, hk⟩ := Stop.take_head ht
  have f := hw.runs c a hc
  obtain ⟨s1, hs1⟩ := f.wait k0 hw0
  obtain ⟨σ1, -, rfl⟩ := (member_fly hk1).1 ⟨k0, hs1⟩
  have hlast := PartySteps.getLast_sent hs1
  rw [← f.sent, List.getLast?_map, List.getLast?_reverse, hl0] at hlast
  simp only [Option.map_some, Option.some.injEq] at hlast
  rw [hlast, sentAt_spread] at hk
  simp only [Bool.false_eq_true, if_false] at hk
  have hafter : (steps ρ a).after (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).gots = .send s k := by
    rw [Stop.gots_cons, PartySteps.after_append_st, hs1]
    show (k0 r r.list).after [] = _
    rw [← hk]
    rfl
  exact (member_fly hk1).1 ⟨k, hafter⟩

theorem Stop.stageOk_of (hρ : Fitting ρ) {w : World G} (_hw : w.Sane ρ) {I : SessionId G} {v : ℕ} (hv : v < 3) {c : ℕ}
    {a : PrepRun G} (_hc : w.runs[c]? = some a) (hn : a.transcript.task.receivers = ∅) (hOk : a.transcript.task.Ok) (hk1 : a.transcript.task.slots = 0) {r : Broadcast G} {p : Private G}
    {f : PreCommit G (PrepResult G)} (ht : a.take w.tags (fun j => a.transcript.past.length = 2 ∧ w.KeysDiffer a j) r p = some (.inr f))
    (hI : I.1 = a.transcript.task) (hcome : ¬ Stop.Comes ρ w I v a r p) {σ : Stage G}
    (hσ : (ρ a.transcript.task).stage a.transcript.task (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).gots = some (.inl σ)) :
    Stop.StageOk (ρ a.transcript.task) a.transcript.task a.party v σ :=
  Stop.stageOk_link hρ hv hn hOk hk1 ht hI hcome hσ
theorem Stop.blindFly_help : Stop.BlindFly := by
  intro G ρ I v shift hG hρ hIt hk0 hv hsh hn w c r p a s k u δ hw hc hrid hdead hcome ht hK
  have hI : I.1 = a.transcript.task := Stop.task_of_rid (d := ⟨a.transcript.task, r :: a.transcript.past⟩) hrid
  have hOk : a.transcript.task.Ok := hI ▸ hIt
  have hC : a.party ∉ G.corrupt := (Finset.mem_sdiff.1 ((hw.1.runs c a hc).task).2).2
  obtain ⟨σ, hσ, rfl⟩ := Stop.fly_stage hw.1 hc (hI ▸ hk0) ht
  have hso := Stop.stageOk_of hρ hw.1 hv hc (hI ▸ hn) hOk (hI ▸ hk0) ht hI hcome hσ
  obtain ⟨T, hT⟩ := Option.isSome_iff_exists.1 hw.2.2.1
  have hTb := Stop.lookup_map_eq (shift (Stop.spike (ρ I.1) v (δ, 0))) w.tables hT
  have hr' : (MoulinHelped.Adaptive.heard a r p u).transcript.sid = some I := hrid
  rw [Stop.own_solo hr' hT I.1 (ρ I.1), Stop.own_solo (w := w.bump I (shift (Stop.spike (ρ I.1) v (δ, 0)))) hr' hTb I.1 (ρ I.1)]
  have hb := Stop.blind_own hρ hIt hk0 hn hv hsh (a' := MoulinHelped.Adaptive.heard a r p u) hI.symm hC hK T δ
  rw [hI] at hb ⊢
  exact Stop.sentAt_blind hv (hρ _ hOk hb.k0).sized hb _ σ hso
theorem Stop.replyBlindP_final (keeps : Keeps) : Stop.ReplyBlindP :=
  Stop.replyBlindP_help keeps Stop.blindFly_help Stop.blindDone_help
end MoulinHelped.Adaptive

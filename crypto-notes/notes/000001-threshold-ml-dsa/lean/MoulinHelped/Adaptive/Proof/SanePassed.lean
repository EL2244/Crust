import MoulinHelped.Adaptive.Proof.SaneRun
/-! # The peers of a run that has passed, as in the static game -/
open MoulinHelped.Adaptive.Packed
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
open MoulinMajority
namespace MoulinHelped.Adaptive.Fallen
open Classical Finset Shared.Games
variable {G : Setup} {ρ : Task G → Plan} {w : World G} {c : ℕ} {a : PrepRun G}

theorem lock_at (hw : w.TidyF ρ) (hc : w.runs[c]? = some a) (h0 : a.transcript.task.slots = 0) {κ : PrepResult G} (hk : a.result = some κ) :
    ∃ echo, a.log.length = a.transcript.past.length ∧ 3 ≤ a.transcript.past.length ∧
      (ρ a.transcript.task).stage a.transcript.task (a.transcript.upto (a.transcript.past.length - 1)).gots = some (.inl (.lock echo κ)) := by
  have f := hw.runs c a hc
  have hd := (f.kept κ).1 hk
  have hsl := PartySteps.length_sent_of_done hd
  have hlog : a.log.length = ((steps ρ a).sent a.transcript.gots).length := by rw [← f.sent]; simp
  rw [Transcript.length_gots] at hsl
  have hlen : a.log.length = a.transcript.past.length := by have := f.length; omega
  obtain ⟨n, echo, hn, hs⟩ := stage_done ((member_done h0).1 hd)
  rw [Transcript.length_gots] at hn
  have h2 := Plan.stage_lock_len hs
  rw [List.length_take, Transcript.length_gots] at h2
  have hnN : n = a.transcript.past.length - 1 := by
    by_contra hne
    obtain ⟨k, hk'⟩ : ∃ k, (steps ρ a).after (a.transcript.gots.take n) = .send ((ρ a.transcript.task).sentAt a.transcript.task a.party
        ((a.transcript.gots.take n).length + 1) (.lock echo κ)) k := (member_fly h0).2 ⟨_, hs, rfl⟩
    have hl := member_lock h0 hs hk'
    have hlt : n < a.transcript.gots.length := by rw [Transcript.length_gots]; omega
    have : (steps ρ a).after (a.transcript.gots.take (n + 1)) = .done κ := by
      rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some, PartySteps.after_append, hk', PartySteps.after_fly_cons,
        PartySteps.after_nil, hl]
    have h3 := PartySteps.length_sent_of_done this
    rw [PartySteps.sent_take, List.length_take, ← hlog, hlen, List.length_take, Transcript.length_gots] at h3
    omega
  subst hnN
  exact ⟨echo, hlen, by omega, by rw [Transcript.gots_upto]; exact hs⟩

theorem tagged_run (hw : w.TidyF ρ) (hc : w.runs[c]? = some a) {n : ℕ} {r : Broadcast G} {y} {j : Party G}
    (hr : a.transcript.past.reverse[n]? = some r) (hy : a.log.reverse[n]? = some y) (hj : j ∈ y.1.echo.erase a.party \ G.corrupt) :
    2 ≤ n ∧ ∃ (z : PrepRun G) (cz : ℕ), w.runs[cz]? = some z ∧ w.peerRun a.transcript j = some z ∧ z.party = j ∧ z.transcript.task = a.transcript.task ∧ z.transcript.upto n = a.transcript.upto n ∧
      ∃ y' ∈ z.log.reverse[n]?, y'.2.entry a.party = r.list j := by
  have f := hw.runs c a hc
  have hna : n < a.transcript.past.length := by simpa using (List.getElem?_eq_some_iff.1 hr).1
  have hn2 : 2 ≤ n := by
    by_contra hlt
    obtain ⟨-, k, hk⟩ := log_flight hw hc hy
    have hl : (a.transcript.upto n).gots.length = n := by rw [Transcript.gots_upto, List.length_take, Transcript.length_gots]; omega
    obtain ⟨s', k', hk', he⟩ := member_short (P := ρ a.transcript.task) (t := a.transcript.task) (i := a.party) (γ := (a.transcript.upto n).gots) (by omega)
    rw [(PartySteps.send.inj (hk.symm.trans hk')).1, he (by omega)] at hj
    simp at hj
  obtain ⟨-, t2⟩ := f.tested n r y hr hy
  obtain ⟨-, τ, hτ, e1, e2, e3⟩ := t2 j hj
  obtain ⟨z, hz, m, yy, hyy, hzs, rfl⟩ := (hw.tags τ).1 hτ
  simp only at e1 e2 e3
  obtain ⟨cz, hcz⟩ := List.mem_iff_getElem?.1 hz
  have hmn : m = n := by
    have e4 := congrArg (fun d : Transcript G => d.past.length) e2
    try dsimp only at e4
    rw [Transcript.length_upto (log_flight hw hcz hyy).1, Transcript.length_upto hna.le] at e4; exact e4
  subst hmn
  have hne : (a.transcript.upto m).past ≠ [] := by rw [← List.length_pos_iff, Transcript.length_upto hna.le]; omega
  have hne' : (z.transcript.upto m).past ≠ [] := e2 ▸ hne
  have hrid : z.transcript.sid = a.transcript.sid := by rw [← Transcript.upto_rid hne', e2, Transcript.upto_rid hne]
  have hp : a.transcript.past ≠ [] := by intro e; rw [e] at hna; simp at hna
  exact ⟨hn2, z, cz, hcz, (mate_iff hw.named).2 ⟨hz, e1, by rw [hrid]; exact Transcript.rid_isSome.2 hp, hrid⟩, e1,
    by have := congrArg Transcript.task e2; exact this, e2, yy, hyy, e3⟩
theorem passed_plain (hw : w.TidyF ρ) (ha : a ∈ w.runs) (h0 : a.transcript.task.slots = 0) {κ : PrepResult G} (hk : a.result = some κ) {j : Party G}
    (hj : j ∈ (a.transcript.task.parties ∪ a.transcript.task.receivers) \ G.corrupt) : ∃ b ∈ w.peerRun a.transcript j, b.Locked ∧ b.log.length = a.transcript.past.length ∧
      b.transcript.upto (a.transcript.past.length - 1) = a.transcript.upto (a.transcript.past.length - 1) ∧
      ∀ r l k s, (steps ρ b).after (b.transcript.upto (a.transcript.past.length - 1)).gots = .send s k → k r l = .done κ := by
  obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 ha
  have f := hw.runs c a hc
  obtain ⟨echo, hlen, h3, hst⟩ := lock_at hw hc h0 hk
  have hp : a.transcript.past ≠ [] := by intro e; rw [e] at h3; simp at h3
  obtain ⟨y, hy⟩ : ∃ y, a.log.reverse[a.transcript.past.length - 1]? = some y :=
    ⟨_, List.getElem?_eq_getElem (by simp; omega)⟩
  obtain ⟨σ, hσ, hyσ⟩ := fine_stage hw hc h0 hy
  rw [hst] at hσ; cases hσ
  have hecho : echo = a.transcript.task.parties ∪ a.transcript.task.receivers := stage_lock_echo f.task.1 hst
  have hystep : y.1.step = .commit := by rw [hyσ]; rfl
  have hyecho : y.1.echo = echo := by rw [hyσ]; rfl
  have hlock (b : PrepRun G) (hb : b.transcript.task = a.transcript.task) (hu : b.transcript.upto (a.transcript.past.length - 1) = a.transcript.upto (a.transcript.past.length - 1)) :
      ∀ r l k s, (steps ρ b).after (b.transcript.upto (a.transcript.past.length - 1)).gots = .send s k → k r l = .done κ := by
    intro r l k s h
    have hst' : (ρ b.transcript.task).stage b.transcript.task (b.transcript.upto (a.transcript.past.length - 1)).gots = some (.inl (.lock echo κ)) := by
      rw [hu, hb]; exact hst
    exact member_lock (hb ▸ h0) hst' h r l
  by_cases hja : j = a.party
  · subst hja
    exact ⟨a, (f.mate hp).1, ⟨y, List.mem_reverse.1 (List.mem_of_getElem? hy), by rw [hystep]⟩, hlen, rfl, hlock a rfl rfl⟩
  · obtain ⟨r, hr⟩ : ∃ r, a.transcript.past.reverse[a.transcript.past.length - 1]? = some r :=
      ⟨_, List.getElem?_eq_getElem (by simp; omega)⟩
    obtain ⟨-, z, cz, hcz, hm, -, hzt, e2, yy, hyy, -⟩ := tagged_run hw hc hr hy (j := j) (by
      rw [hyecho, hecho]
      exact Finset.mem_sdiff.2 ⟨Finset.mem_erase.2 ⟨hja, (Finset.mem_sdiff.1 hj).1⟩, (Finset.mem_sdiff.1 hj).2⟩)
    obtain ⟨σz, hσz, hyσz⟩ := fine_stage hw hcz (hzt ▸ h0) hyy
    rw [e2, hzt, hst] at hσz; cases hσz
    have hl : yy.1.step matches .commit := by rw [hyσz]; rfl
    refine ⟨z, hm, ⟨yy, List.mem_reverse.1 (List.mem_of_getElem? hyy), hl⟩, ?_, e2, hlock z hzt e2⟩
    rw [lock_last hw hcz hyy hl]; omega

theorem at_pass (hG : G.Ok) (hw : w.TidyF ρ) (ha : a ∈ w.runs) (h0 : a.transcript.task.slots ≠ 0) {κ : PrepResult G} (hk : a.result = some κ) :
    a.transcript.past.length = 18 ∧ a.party ∈ a.transcript.task.holders ∧ Goes a.transcript.task a.transcript.reply 17 ∧ κ = ended a.transcript.task a.transcript.reply ∧
    ∀ j ∈ a.transcript.task.parties \ G.corrupt, ∃ b ∈ w.peerRun a.transcript j, b.party = j ∧ b.transcript.task = a.transcript.task ∧ b.transcript.upto 17 = a.transcript.upto 17 ∧ 17 ≤ b.transcript.past.length ∧
      b.log.length = 18 ∧ ∀ n y, b.log.reverse[n]? = some y → y.1 = sentAt a.transcript.task a.transcript.reply j (n + 1) := by
  obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 ha
  have f := hw.runs c a hc
  obtain ⟨ge, go, kp, e⟩ := (done_iff hG f.task.1 h0).1 ((f.kept κ).1 hk)
  have lg : a.log.length = 18 := by
    have := congrArg List.length f.sent
    rw [steps, ((stages G a.transcript.task ⟨hG, f.task.1, h0⟩ (ρ a.transcript.task) a.party a.transcript rfl).2.1 ge go).2] at this
    simpa using this
  have len : a.transcript.past.length = 18 := by have := f.length; omega
  refine ⟨len, kp, go, e, fun j hj => ?_⟩
  obtain ⟨y, hy⟩ : ∃ y, a.log.reverse[17]? = some y := ⟨_, List.getElem?_eq_getElem (by simp; omega)⟩
  have all (b : PrepRun G) (cb : ℕ) (hb : w.runs[cb]? = some b) (bt : b.transcript.task = a.transcript.task) (bu : b.transcript.upto 17 = a.transcript.upto 17) :
      ∀ n y, b.log.reverse[n]? = some y → y.1 = sentAt a.transcript.task a.transcript.reply b.party (n + 1) := fun n y hy => by
    obtain ⟨lt, -, e⟩ := fine_sent hG hw hb (bt ▸ h0) hy
    rw [e, bt]
    exact sentAt_congr _ fun e he => by
      rw [← b.transcript.reply_upto_le (n := 17) (by omega) (by omega), bu, a.transcript.reply_upto_le (by omega) (by omega)]
  by_cases hja : j = a.party
  · subst hja
    exact ⟨a, (f.mate (List.ne_nil_of_length_pos (by omega))).1, rfl, rfl, rfl, by omega, lg, all a c hc rfl rfl⟩
  · obtain ⟨r, hr⟩ : ∃ r, a.transcript.past.reverse[17]? = some r := ⟨_, List.getElem?_eq_getElem (by simp; omega)⟩
    obtain ⟨-, z, cz, hcz, hm, zs, hzt, e2, yy, hyy, -⟩ := tagged_run hw hc hr hy (j := j) (by
      rw [all a c hc rfl rfl _ _ hy, Packed.sentAt_echo, if_pos (by omega), echo_holder kp]
      exact Finset.mem_sdiff.2 ⟨Finset.mem_erase.2 ⟨hja, (Finset.mem_sdiff.1 hj).1⟩, (Finset.mem_sdiff.1 hj).2⟩)
    refine ⟨z, hm, zs, hzt, e2, (log_flight hw hcz hyy).1, lock_last hw hcz hyy ?_, zs ▸ all z cz hcz hzt e2⟩
    rw [all z cz hcz hzt e2 _ _ hyy, sentAt_step, if_pos le_rfl]

theorem passed (hG : G.Ok) (hw : w.TidyF ρ) (ha : a ∈ w.runs) {κ : PrepResult G} (hk : a.result = some κ) {j : Party G}
    (hj : j ∈ (a.transcript.task.parties ∪ a.transcript.task.receivers) \ G.corrupt) :
    ∃ b ∈ w.peerRun a.transcript j, b.Locked ∧ b.log.length = a.transcript.past.length ∧
      b.transcript.upto (a.transcript.past.length - 1) = a.transcript.upto (a.transcript.past.length - 1) ∧ ∀ r l k s, (steps ρ b).after (b.transcript.upto
        (a.transcript.past.length - 1)).gots = .send s k → k r l = if j ∈ a.transcript.task.holders ∪ a.transcript.task.receivers then .done κ else .fail := by
  by_cases h0 : a.transcript.task.slots = 0
  · obtain ⟨b, hb, h1, h2, h3, h4⟩ := passed_plain hw ha h0 hk hj
    refine ⟨b, hb, h1, h2, h3, fun r l k s h => ?_⟩
    rw [if_pos (by rw [Task.holders_plain h0]; exact (Finset.mem_sdiff.1 hj).1), h4 r l k s h]
  obtain ⟨len, -, -, e, all⟩ := at_pass hG hw ha h0 hk
  rw [Task.new_packed h0, Finset.union_empty] at hj ⊢
  obtain ⟨b, hb, bs, bt, bu, bl, lg, fl⟩ := all j hj
  obtain ⟨cb, hcb⟩ := List.mem_iff_getElem?.1 (mate_spec hb).1
  obtain ⟨y, hy⟩ : ∃ y, b.log.reverse[17]? = some y := ⟨_, List.getElem?_eq_getElem (by simp; omega)⟩
  rw [len]
  refine ⟨b, hb, ⟨y, List.mem_reverse.1 (List.mem_of_getElem? hy), by rw [fl _ _ hy, sentAt_step, if_pos le_rfl]⟩, lg, bu,
    fun r l k s h => ?_⟩
  rw [lock_next hG (d := b.transcript.upto 17) (hw.runs cb b hcb).task.1 (by rwa [← bt] at h0) (Transcript.length_upto bl) h r l, bs, bu, e]
  refine if_congr Iff.rfl (congrArg _ (ended_congr ?_ ?_ ?_)) rfl <;> exact a.transcript.reply_upto_le (by omega) (by omega)

open Later
theorem fine_of_mem (h : w.TidyF ρ) (ha : a ∈ w.runs) : ∃ c, w.runs[c]? = some a ∧ w.FineF ρ c a :=
  let ⟨c, e⟩ := List.getElem?_of_mem ha; ⟨c, e, h.runs c a e⟩
theorem idle_of_kept (h : w.FineF ρ c a) (kept : a.result.isSome) : a.wait = none := by
  obtain ⟨κ, e⟩ := Option.isSome_iff_exists.1 kept
  rcases t : a.wait with _ | y
  · rfl
  · obtain ⟨s, e'⟩ := h.wait y t
    cases e'.symm.trans ((h.kept κ).1 e)
theorem kept_long (hG : G.Ok) (f : w.FineF ρ c a) {κ} (kept : a.result = some κ) :
    3 ≤ a.transcript.past.length ∧ (a.transcript.task.receivers = ∅ → 4 ≤ a.transcript.past.length) ∧ (a.transcript.task.slots ≠ 0 → 18 ≤ a.transcript.past.length) := by
  by_cases hk : a.transcript.task.slots = 0
  · have long := stage_length ((member_done hk).1 ((f.kept κ).1 kept))
    rw [gots_length] at long
    exact ⟨long.1, long.2, fun h => absurd hk h⟩
  · have := (packed_done ⟨hG, f.task.1, hk⟩ ((f.kept κ).1 kept)).1
    exact ⟨by omega, fun _ => by omega, fun _ => this⟩
theorem mate_of_passed (hG : G.Ok) (h : w.TidyF ρ) (ha : a ∈ w.runs) {κ} (kept : a.result = some κ) {j : Party G}
    (hj : j ∈ a.transcript.task.honest) : ∃ b, Mate ρ w a κ j b := by
  obtain ⟨b, hb, locked, log, upto, ends⟩ := passed hG h ha kept hj
  obtain ⟨c, -, f⟩ := fine_of_mem h ha
  refine ⟨b, hb, locked, log, upto, ends, kept_long hG f kept, ?_⟩
  have := congrArg (·.past.length) upto
  simp only [upto_length] at this
  omega
variable {b : PrepRun G} {j : Party G} {κ : PrepResult G}
theorem mate_near (m : Mate ρ w a κ j b) (h : w.TidyF ρ) (hk : a.transcript.task matches .keygen _) (hj : j ∉ G.corrupt) {i}
    (hi : i ∈ a.transcript.task.parties \ G.corrupt) (ne : i ≠ j) : ¬ w.KeysDiffer b i := by
  obtain ⟨mem, seat, -, -⟩ := mate_spec m.mate
  obtain ⟨c, hc, f⟩ := fine_of_mem h mem
  have both : a.transcript.task.slots = 0 ∧ a.transcript.task.receivers = ∅ := by
    generalize a.transcript.task = t at hk
    cases t <;> first | exact ⟨rfl, rfl⟩ | cases hk
  have hn := both.2
  have hk : b.transcript.task.slots = 0 := m.task ▸ both.1
  have four := m.long.2.1 hn; have past := m.past; have log := m.log
  obtain ⟨r, hr⟩ : ∃ r, b.transcript.past.reverse[2]? = some r := ⟨_, List.getElem?_eq_getElem (by rw [List.length_reverse]; omega)⟩
  obtain ⟨y, hy⟩ : ∃ y, b.log.reverse[2]? = some y := ⟨_, List.getElem?_eq_getElem (by rw [List.length_reverse]; omega)⟩
  obtain ⟨σ, st, e⟩ := fine_stage h hc hk hy
  have len : (b.transcript.upto 2).gots.length = 2 := by rw [gots_length, upto_length]; omega
  obtain ⟨g₀, g₁, eg⟩ := List.length_eq_two.1 len
  rw [eg, Plan.stage, if_pos (m.task ▸ hn), Plan.engineStage] at st
  cases st
  refine ((f.tested 2 r y hr hy).2 i ?_).1 rfl (seat ▸ hj)
  rw [e, Plan.sentAt, m.task, seat]
  exact mem_sdiff.2 ⟨mem_erase.2 ⟨ne, (mem_sdiff.1 hi).1⟩, (mem_sdiff.1 hi).2⟩
theorem mate_sent (m : Mate ρ w a κ j b) (hw : w.TidyF ρ) : b.log.reverse.map (·.1) =
    (((ρ a.transcript.task).party a.transcript.task j).sent a.transcript.gots).take a.transcript.past.length := by
  obtain ⟨mem, seat, -, -⟩ := mate_spec m.mate
  obtain ⟨c, -, f⟩ := fine_of_mem hw mem
  have long := m.long.1
  have n : a.transcript.past.length = a.transcript.past.length - 1 + 1 := by omega
  rw [n, ← PartySteps.sent_take, ← gots_upto, ← m.upto, gots_upto, PartySteps.sent_take, ← n, ← m.task, ← seat,
    show (ρ b.transcript.task).party b.transcript.task b.party = steps ρ b from rfl, ← f.sent, List.take_of_length_le]
  rw [List.length_map, List.length_reverse, m.log]
/-- A run of a party that has not fallen, in the session of a pass, is locked. -/
theorem mate_under (hG : G.Ok) (h : w.TidyF ρ) (ha : a ∈ w.runs) (kept : a.result = some κ) (hb : b ∈ w.runs) (hj : b.party ∉ G.corrupt)
    (s : b.transcript.sid.isSome) (e : b.transcript.sid = a.transcript.sid) : b.party ∈ a.transcript.task.honest ∧ Mate ρ w a κ b.party b := by
  obtain ⟨c, -, f⟩ := fine_of_mem h hb
  have hj : b.party ∈ a.transcript.task.honest := mem_sdiff.2 ⟨task_of_rid e s ▸ f.task.2, hj⟩
  obtain ⟨b', m⟩ := mate_of_passed hG h ha kept hj
  cases m.mate.symm.trans ((mate_iff h.named).2 ⟨hb, rfl, s, e⟩)
  exact ⟨hj, m⟩
end MoulinHelped.Adaptive.Fallen

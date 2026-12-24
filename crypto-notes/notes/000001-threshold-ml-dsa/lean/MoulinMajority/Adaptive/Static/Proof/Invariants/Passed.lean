-- Counterpart under static corruption: `MoulinMajority.Proof.Invariants.Passed`.
import MoulinMajority.Adaptive.Static.Proof.Invariants.ReplyLemmas
import MoulinMajority.Adaptive.Static.Proof.Invariants.Run
open MoulinMajority.Adaptive.Packed
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Shared.Games
variable {G : Setup} {ρ : Task G → Plan} {w : World G} {c : ℕ} {a : PrepRun G}
variable {O Q α : Type} {R : Q → Type}

theorem PartySteps.length_sent_of_done {p : PartySteps G O Q R α} {l : List (Got G)} {κ : α} (h : p.after l = .done κ) :
    (p.sent l).length ≤ l.length := by
  induction l generalizing p with
  | nil => rw [after_nil] at h; subst h; simp
  | cons g l ih => cases p <;> simp_all
theorem Plan.stage_lock_len {P : Plan} {t : Task G} {γ : List (Got G)} {e : Finset (Party G)} {κ : PrepResult G}
    (h : P.stage t γ = some (.inl (.lock e κ))) : 2 ≤ γ.length := by
  match γ, h with
  | _ :: _ :: _, _ => simp

theorem lock_at (hw : w.Tidy ρ) (hc : w.runs[c]? = some a) (h0 : a.transcript.task.slots = 0) {κ : PrepResult G} (hk : a.result = some κ) :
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

theorem tagged_run (hw : w.Tidy ρ) (hc : w.runs[c]? = some a) {n : ℕ} {r : Broadcast G} {y} {j : Party G}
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
theorem passed_plain (hw : w.Sane ρ) (ha : a ∈ w.runs) (h0 : a.transcript.task.slots = 0) {κ : PrepResult G} (hk : a.result = some κ) {j : Party G}
    (hj : j ∈ (a.transcript.task.parties ∪ a.transcript.task.receivers) \ G.corrupt) : ∃ b ∈ w.peerRun a.transcript j, b.Locked ∧ b.log.length = a.transcript.past.length ∧
      b.transcript.upto (a.transcript.past.length - 1) = a.transcript.upto (a.transcript.past.length - 1) ∧
      ∀ r l k s, (steps ρ b).after (b.transcript.upto (a.transcript.past.length - 1)).gots = .send s k → k r l = .done κ := by
  obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 ha
  have f := hw.runs c a hc
  obtain ⟨echo, hlen, h3, hst⟩ := lock_at hw.toTidy hc h0 hk
  have hp : a.transcript.past ≠ [] := by intro e; rw [e] at h3; simp at h3
  obtain ⟨y, hy⟩ : ∃ y, a.log.reverse[a.transcript.past.length - 1]? = some y :=
    ⟨_, List.getElem?_eq_getElem (by simp; omega)⟩
  obtain ⟨σ, hσ, hyσ⟩ := fine_stage hw.toTidy hc h0 hy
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
    obtain ⟨-, z, cz, hcz, hm, -, hzt, e2, yy, hyy, -⟩ := tagged_run hw.toTidy hc hr hy (j := j) (by
      rw [hyecho, hecho]
      exact Finset.mem_sdiff.2 ⟨Finset.mem_erase.2 ⟨hja, (Finset.mem_sdiff.1 hj).1⟩, (Finset.mem_sdiff.1 hj).2⟩)
    obtain ⟨σz, hσz, hyσz⟩ := fine_stage hw.toTidy hcz (hzt ▸ h0) hyy
    rw [e2, hzt, hst] at hσz; cases hσz
    have hl : yy.1.step matches .commit := by rw [hyσz]; rfl
    refine ⟨z, hm, ⟨yy, List.mem_reverse.1 (List.mem_of_getElem? hyy), hl⟩, ?_, e2, hlock z hzt e2⟩
    rw [lock_last hw.toTidy hcz hyy hl]; omega

theorem Packed.done_iff (hG : G.Ok) {d : Transcript G} (ht : d.task.Ok) (hk : d.task.slots ≠ 0) {P : Plan} {i : Party G} {κ : PrepResult G} :
    (P.party d.task i).after d.gots = .done κ ↔
      18 ≤ d.past.length ∧ Goes d.task d.reply 17 ∧ i ∈ d.task.signers ∧ κ = ended d.task d.reply := by
  obtain ⟨s1, s2, s3⟩ := stages G d.task ⟨hG, ht, hk⟩ P i d rfl
  refine ⟨fun h => ?_, fun ⟨h1, h2, h3, h4⟩ => by rw [(s2 h1 h2).1, if_pos h3, h4]⟩
  have go : Goes d.task d.reply (min d.past.length 17) := by
    by_contra e; cases (s3 e).symm.trans h
  have ge : 18 ≤ d.past.length := by
    by_contra e
    obtain ⟨k, e'⟩ := (s1 (by omega) (by rwa [min_eq_left (by omega)] at go)).1
    cases e'.symm.trans h
  rw [min_eq_right (by omega)] at go
  have := (s2 ge go).1.symm.trans h
  split at this
  · cases this; exact ⟨ge, go, ‹_›, rfl⟩
  · cases this
theorem Packed.at_pass (hG : G.Ok) (hw : w.Tidy ρ) (ha : a ∈ w.runs) (h0 : a.transcript.task.slots ≠ 0) {κ : PrepResult G} (hk : a.result = some κ) :
    a.transcript.past.length = 18 ∧ a.party ∈ a.transcript.task.signers ∧ Goes a.transcript.task a.transcript.reply 17 ∧ κ = ended a.transcript.task a.transcript.reply ∧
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
      rw [all a c hc rfl rfl _ _ hy, sentAt_echo, if_pos (by omega), echo_keeper kp]
      exact Finset.mem_sdiff.2 ⟨Finset.mem_erase.2 ⟨hja, (Finset.mem_sdiff.1 hj).1⟩, (Finset.mem_sdiff.1 hj).2⟩)
    refine ⟨z, hm, zs, hzt, e2, (log_flight hw hcz hyy).1, lock_last hw hcz hyy ?_, zs ▸ all z cz hcz hzt e2⟩
    rw [all z cz hcz hzt e2 _ _ hyy, sentAt_step, if_pos le_rfl]

theorem passed_proof : AllCommitted := by
  intro G ρ w hG hρ hw a ha κ hk j hj
  by_cases h0 : a.transcript.task.slots = 0
  · obtain ⟨b, hb, h1, h2, h3, h4⟩ := passed_plain hw ha h0 hk hj
    refine ⟨b, hb, h1, h2, h3, fun r l k s h => ?_⟩
    rw [if_pos (by rw [Task.keepers_plain h0]; exact (Finset.mem_sdiff.1 hj).1), h4 r l k s h]
  obtain ⟨len, -, -, e, all⟩ := at_pass hG hw.toTidy ha h0 hk
  rw [Task.new_packed h0, Finset.union_empty] at hj ⊢
  obtain ⟨b, hb, bs, bt, bu, bl, lg, fl⟩ := all j hj
  obtain ⟨cb, hcb⟩ := List.mem_iff_getElem?.1 (mate_spec hb).1
  obtain ⟨y, hy⟩ : ∃ y, b.log.reverse[17]? = some y := ⟨_, List.getElem?_eq_getElem (by simp; omega)⟩
  rw [len]
  refine ⟨b, hb, ⟨y, List.mem_reverse.1 (List.mem_of_getElem? hy), by rw [fl _ _ hy, sentAt_step, if_pos le_rfl]⟩, lg, bu,
    fun r l k s h => ?_⟩
  rw [lock_next hG (d := b.transcript.upto 17) (hw.runs cb b hcb).task.1 (by rwa [← bt] at h0) (Transcript.length_upto bl) h r l, bs, bu, e]
  refine if_congr Iff.rfl (congrArg _ (ended_congr ?_ ?_ ?_)) rfl <;> exact a.transcript.reply_upto_le (by omega) (by omega)

end MoulinMajority.Adaptive

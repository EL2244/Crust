import MoulinMajority.Live.PackedSign.Proof.Base
import MoulinMajority.Live.Proof.SignedOutcomes
/-! # The signers pass the commit point of a packed batch, in the middle game and in the protocol's game -/
open Common.Hop
noncomputable section
namespace MoulinMajority.Live.PackedSign
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Quantum
variable {G : Setup} {g : Oracles} {t : Task G} {m : CoordRuns G}
section
variable {z : St (Mid G g)}
theorem thru_stays (hG : G.Ok) (h : RoundLog G) (κ) : Stays g fun z => ∀ j ∈ t.afterCommit.parties \ G.corrupt, Thru t h κ j z.1 := fun x z hz r hr =>
  ⟨reached_steadyM x z hz.1 r hr, fun j hj => (hz.2 j hj).grows (grows_step hG (planned G hG) (midCore hG hz.1).1 hr)⟩
theorem door_pass (hG : G.Ok) (hb : t.Batch) (hk : t.slots ≠ 0) (hz : Reached z) {h : RoundLog G} {c} (tied : Tied t h c m z.1) {i κ} (hi : i ∈ t.signers)
    (done : (t.plan.party t i).after h.gots = .done κ) {I} (hI : (dOn t h []).sid = some I) :
    DoorL t.afterCommit I (dOn t.afterCommit (aft h) []) [] (fun z => ∀ j ∈ t.afterCommit.parties \ G.corrupt, Thru t h κ j z.1) h.last
      (fun j => move (.reply (c j) h.last.broadcast (h.last.priv j))) true false c m z := by
  have hρ := planned G hG
  have pok : Packed.Ok t := ⟨hG, hb.1, hk⟩
  have sane := (midCore hG hz).1
  obtain ⟨l, y, e⟩ := (List.eq_nil_or_concat' _).resolve_left tied.some
  obtain ⟨j₀, hj₀⟩ := honest_nonempty hG hb.1
  obtain ⟨-, -, -, -, -, short, -⟩ := Packed.Name.waits_run pok sane e (tied.runs j₀ hj₀)
  obtain ⟨len, -, -, doneAt⟩ := Packed.Name.lock_done pok e short hi done
  obtain ⟨d, hd⟩ : ∃ d : Transcript G, d = dOn t h [] := ⟨_, rfl⟩
  have hd' : d = ⟨t, y.2.broadcast :: (h.digest t).past⟩ := by simp [hd, dOn, RoundLog.digest, e]
  have echoed (j : Party G) (hj : j ∈ t.signers) : (Packed.sentAt t (h.digest t).reply j (l.length + 1)).echo = t.parties := by
    rw [Packed.sentAt_echo, if_pos (by omega), Packed.echo_keeper hj]
  have kept (j : Party G) (hj : j ∈ t.afterCommit.parties \ G.corrupt) : j ∈ t.signers := by rw [Task.after_old] at hj; exact (mem_sdiff.1 hj).1
  have sub (j : Party G) (hj : j ∈ t.afterCommit.parties \ G.corrupt) : j ∈ t.parties \ G.corrupt :=
    mem_sdiff.2 ⟨Task.keepers_subset _ (kept j hj), (mem_sdiff.1 hj).2⟩
  rw [(digest_gots (t := t) e).2.2.2, ← aft_eq hk, ← hd]
  rw [← hd] at hI
  refine (Gives.gather (fun _ z' => Reached z' ∧ TagsStand t h y c t.parties z'.1)
    (fun j m z => Waits t h (c j) j m z.1) (fun j x m z => ∀ b, x.1 = .sent b → At I d.afterCommit (some [b]) j x.2.2 m z ∧ Thru t h κ j z.1)
    (fun j hj m z₁ hI₁ hP => givesM_visit (Gives.move fun r hr => ?_))
    (fun m m' z₁ z' hf le hI₁ => have gr := free_grows hG hρ hf (midCore hG hI₁.1).1; ⟨⟨reached_steadyM.free hf hI₁.1, hI₁.2.grows gr⟩,
      fun j _ y h b e => ⟨(h b e).1.keep gr.passed (spares_freeM hf) le.2.1 (h b e).1.choose_spec.2.1, (h b e).2.grows gr⟩⟩)
    ⟨hz, echoed i hi ▸ Packed.Name.tied_ready pok sane e tied i⟩ fun j hj => tied.runs j (sub j hj)).mono fun y m' z' ⟨le, _, said, hd, hp⟩ =>
      ⟨le, fun all j hj => let ⟨b, e⟩ := all j hj; (hp j hj b (heard_sent hd hj e)).2, fun j hj => ⟨nofun, fun b e => (hp j hj b (heard_sent hd hj e)).1⟩⟩
  have s₁ := (midCore hG hI₁.1).1
  have z₂ := reached_steadyM _ _ hI₁.1 r hr
  have s₂ := (midCore hG z₂).1
  have gr := grows_step hG hρ s₁ hr
  have mv := moves_of hG hρ hr
  refine ⟨le_grown .., ⟨z₂, hI₁.2.grows gr⟩, fun b eb => ?_, fun j' hj' n => ⟨fun h => h.frame mv
    (fun r p e => n (tied_inj tied (sub j' hj') (sub j hj) (Move.reply.inj e).1.symm)) nofun (List.subset_append_left _ _), fun y h b e =>
      ⟨(h b e).1.keep gr.passed (spares_earlyM (x := .reply _ _ _) nofun hr fun _ => True) (List.subset_append_left _ _) trivial, (h b e).2.grows gr⟩⟩⟩
  obtain ⟨-, a, ha, sa, da, -, lg, -, rc⟩ := id hP
  rcases Packed.Name.hears_tied pok s₁ hb e ((tied.formed l.length y (by simp [e])).congr (by simp [e])) (fun hl0 => by simp [hl0] at len) (sub j hj) hP
    (by rw [echoed j (kept j hj)]; exact hI₁.2) with h' | ⟨i, hi, h'⟩
  swap
  · obtain ⟨μ', hy⟩ := mv
    cases eb.symm.trans (congrArg Prod.fst ((answer_reply_word _ μ' _ ha h').symm.trans hy)).symm
  rw [doneAt j (kept j hj)] at h'
  obtain ⟨a', b', κ', I', x⟩ := (mid_reply hr).resolve_left fun n => n.2 κ h'
  obtain rfl : a = a' := Option.some.inj (ha.symm.trans x.get)
  obtain rfl : κ = κ' := PartySteps.done.inj (Sum.inr.inj (Option.some.inj (h'.symm.trans x.hears)))
  obtain ⟨v, -, hb'⟩ := x.form
  have db : b'.transcript = d := by rw [hb', heard, da, hd']; rfl
  obtain rfl : I' = I := Option.some.inj (x.rid.symm.trans (db ▸ hI))
  have get : r.2.1.runs[c j]? = some b' := by rw [x.runs]; exact List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1
  have mem : I' ∈ r.2.1.committed.map (·.1) := (s₂.passed.2 I').2 ⟨b', List.mem_of_getElem? get, x.rid, by rw [hb']; rfl⟩
  obtain ⟨u, er⟩ := enter_evalM x.enter
  obtain ⟨a₁, h1, h2, h3, h4, h5⟩ := settle_run (g := g) (r.2.1.entryAt I' b' κ).flow (add_get z₁.2.1 ((r.2.1.entryAt I' b' κ).run z₁.2.1 u))
  have len' := (settle_frame (g := g) z₁.2.1.runs.length (r.2.1.entryAt I' b' κ).flow (z₁.2.1.add ((r.2.1.entryAt I' b' κ).run z₁.2.1 u))).2.1
  rw [← er] at h1 h5 len'
  refine ⟨⟨_, List.getElem?_idxOf mem, List.mem_append_right _ (List.Ico.mem.2 ⟨le_rfl, by simp [len', State.add]⟩), a₁, h1,
    h2.trans (by rw [← sa, hb']; rfl), congrArg Prod.fst h3, h4.trans (congrArg Transcript.afterCommit db), fun _ e => by cases e; exact h5 b eb⟩,
    c j, b', get, by rw [← sa, hb']; rfl, db.trans hd, by rw [hb']; rfl, by rw [hb'], by rw [← lg, hb']; rfl, ?_⟩
  rw [← rc, hb']
  show a.transcript.task.receives a.transcript.past.length _ _ = _
  rw [da, (digest_gots (t := t) e).2.1]
  exact Packed.Halt.hands_late hk (by omega) _ _
end
namespace Strict
variable {z : St (later G g)}
theorem thru_stays (hG : G.Ok) (h : RoundLog G) (κ) : Real.Stays g fun z => ∀ j ∈ t.afterCommit.parties \ G.corrupt, Thru t h κ j z.1 := fun x z hz r hr =>
  ⟨reached_steady x z hz.1 r hr, fun j hj => (hz.2 j hj).grows (grows_step hG (planned G hG) (glob hG (planned G hG) hz.1).sane hr)⟩
theorem door_pass (hG : G.Ok) (hb : t.Batch) (hk : t.slots ≠ 0) (hz : MoulinMajority.Reached g z) {h : RoundLog G} {c} (tied : Tied t h c m z.1) {i κ} (hi : i ∈ t.signers)
    (done : (t.plan.party t i).after h.gots = .done κ) {I} (hI : (dOn t h []).sid = some I) :
    Real.DoorL t.afterCommit I (dOn t.afterCommit (aft h) []) [] (fun z => ∀ j ∈ t.afterCommit.parties \ G.corrupt, Thru t h κ j z.1) h.last
      (fun j => move (.reply (c j) h.last.broadcast (h.last.priv j))) true false c m z := by
  have hρ := planned G hG
  have pok : Packed.Ok t := ⟨hG, hb.1, hk⟩
  have sane := (glob hG (planned G hG) hz).sane
  obtain ⟨l, y, e⟩ := (List.eq_nil_or_concat' _).resolve_left tied.some
  obtain ⟨j₀, hj₀⟩ := honest_nonempty hG hb.1
  obtain ⟨-, -, -, -, -, short, -⟩ := Packed.Name.waits_run pok sane e (tied.runs j₀ hj₀)
  obtain ⟨len, -, -, doneAt⟩ := Packed.Name.lock_done pok e short hi done
  obtain ⟨d, hd⟩ : ∃ d : Transcript G, d = dOn t h [] := ⟨_, rfl⟩
  have hd' : d = ⟨t, y.2.broadcast :: (h.digest t).past⟩ := by simp [hd, dOn, RoundLog.digest, e]
  have echoed (j : Party G) (hj : j ∈ t.signers) : (Packed.sentAt t (h.digest t).reply j (l.length + 1)).echo = t.parties := by
    rw [Packed.sentAt_echo, if_pos (by omega), Packed.echo_keeper hj]
  have kept (j : Party G) (hj : j ∈ t.afterCommit.parties \ G.corrupt) : j ∈ t.signers := by rw [Task.after_old] at hj; exact (mem_sdiff.1 hj).1
  have sub (j : Party G) (hj : j ∈ t.afterCommit.parties \ G.corrupt) : j ∈ t.parties \ G.corrupt :=
    mem_sdiff.2 ⟨Task.keepers_subset _ (kept j hj), (mem_sdiff.1 hj).2⟩
  rw [(digest_gots (t := t) e).2.2.2, ← aft_eq hk, ← hd]
  rw [← hd] at hI
  refine (Gives.gather (fun _ z' => MoulinMajority.Reached g z' ∧ TagsStand t h y c t.parties z'.1)
    (fun j m z => Waits t h (c j) j m z.1) (fun j x m z => ∀ b, x.1 = .sent b → Real.At I d.afterCommit (some [b]) j x.2.2 m z ∧ Thru t h κ j z.1)
    (fun j hj m z₁ hI₁ hP => Gives.visit_late (Gives.move fun r hr => ?_))
    (fun m m' z₁ z' hf le hI₁ => have gr := free_grows hG hρ hf (glob hG (planned G hG) hI₁.1).sane; ⟨⟨reached_steady.free hf hI₁.1, hI₁.2.grows gr⟩,
      fun j _ y h b e => ⟨(h b e).1.keep gr.passed (spares_free hf) le.2.1 (h b e).1.choose_spec.2.1, (h b e).2.grows gr⟩⟩)
    ⟨hz, echoed i hi ▸ Packed.Name.tied_ready pok sane e tied i⟩ fun j hj => tied.runs j (sub j hj)).mono fun y m' z' ⟨le, _, said, hd, hp⟩ =>
      ⟨le, fun all j hj => let ⟨b, e⟩ := all j hj; (hp j hj b (heard_sent hd hj e)).2, fun j hj => ⟨nofun, fun b e => (hp j hj b (heard_sent hd hj e)).1⟩⟩
  have s₁ := (glob hG (planned G hG) hI₁.1).sane
  have z₂ := reached_steady _ _ hI₁.1 r hr
  have s₂ := (glob hG (planned G hG) z₂).sane
  have gr := grows_step hG hρ s₁ hr
  have mv := moves_of hG hρ hr
  refine ⟨le_grown .., ⟨z₂, hI₁.2.grows gr⟩, fun b eb => ?_, fun j' hj' n => ⟨fun h => h.frame mv
    (fun r p e => n (tied_inj tied (sub j' hj') (sub j hj) (Move.reply.inj e).1.symm)) nofun (List.subset_append_left _ _), fun y h b e =>
      ⟨(h b e).1.keep gr.passed (spares_early (x := .reply _ _ _) nofun hr fun _ => True) (List.subset_append_left _ _) trivial, (h b e).2.grows gr⟩⟩⟩
  obtain ⟨-, a, ha, sa, da, -, lg, -, rc⟩ := id hP
  rcases Packed.Name.hears_tied pok s₁ hb e ((tied.formed l.length y (by simp [e])).congr (by simp [e])) (fun hl0 => by simp [hl0] at len) (sub j hj) hP
    (by rw [echoed j (kept j hj)]; exact hI₁.2) with h' | ⟨i, hi, h'⟩
  swap
  · obtain ⟨μ', hy⟩ := mv
    cases eb.symm.trans (congrArg Prod.fst ((answer_reply_word _ μ' _ ha h').symm.trans hy)).symm
  rw [doneAt j (kept j hj)] at h'
  obtain ⟨a', b', κ', I', x⟩ := (strict_reply hr).resolve_left fun n => n.2 κ h'
  obtain rfl : a = a' := Option.some.inj (ha.symm.trans x.get)
  obtain rfl : κ = κ' := PartySteps.done.inj (Sum.inr.inj (Option.some.inj (h'.symm.trans x.hears)))
  obtain ⟨v, -, hb'⟩ := x.form
  have db : b'.transcript = d := by rw [hb', heard, da, hd']; rfl
  obtain rfl : I' = I := Option.some.inj (x.rid.symm.trans (db ▸ hI))
  have get : r.2.1.runs[c j]? = some b' := by rw [x.runs]; exact List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1
  have mem : I' ∈ r.2.1.committed.map (·.1) := (s₂.passed.2 I').2 ⟨b', List.mem_of_getElem? get, x.rid, by rw [hb']; rfl⟩
  obtain ⟨u, -, er⟩ := enter_eval x.enter
  obtain ⟨a₁, h1, h2, h3, h4, h5⟩ := settle_run (g := g) (r.2.1.entryAt I' b' κ).flow (add_get z₁.2.1 ((r.2.1.entryAt I' b' κ).run z₁.2.1 u))
  have len' := (settle_frame (g := g) z₁.2.1.runs.length (r.2.1.entryAt I' b' κ).flow (z₁.2.1.add ((r.2.1.entryAt I' b' κ).run z₁.2.1 u))).2.1
  rw [← er] at h1 h5 len'
  refine ⟨⟨_, List.getElem?_idxOf mem, List.mem_append_right _ (List.Ico.mem.2 ⟨le_rfl, by simp [len', State.add]⟩), a₁, h1,
    h2.trans (by rw [← sa, hb']; rfl), congrArg Prod.fst h3, h4.trans (congrArg Transcript.afterCommit db), fun _ e => by cases e; exact h5 b eb⟩,
    c j, b', get, by rw [← sa, hb']; rfl, db.trans hd, by rw [hb']; rfl, by rw [hb'], by rw [← lg, hb']; rfl, ?_⟩
  rw [← rc, hb']
  show a.transcript.task.receives a.transcript.past.length _ _ = _
  rw [da, (digest_gots (t := t) e).2.1]
  exact Packed.Halt.hands_late hk (by omega) _ _
end Strict
end MoulinMajority.Live.PackedSign

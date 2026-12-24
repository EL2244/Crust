import MoulinMajority.Live.PackedSign.Proof.Signed
import MoulinMajority.Live.Proof.Link.Top
import MoulinMajority.Proof.Packed.UpAfter
/-! # The records of packed batches in the middle game -/
open Common.Hop MoulinMajority.Packed
noncomputable section
namespace MoulinMajority.Live.PackedSign
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Moulin.Engine (nth)
open Shared.Gauss.Tool Quantum
variable {G : Setup} {α : Type} {g : Oracles} {m : CoordRuns G} {z : St (Mid G g)} {t : Task G}

theorem word_congr {h h' : RoundLog G} (e : h'.rounds.take 6 = h.rounds.take 6) (A : Mat) : h'.word t A = h.word t A := by
  have at' (n) (hn : n < 6) : h'.rounds[n]? = h.rounds[n]? := by rw [← List.getElem?_take_of_lt hn, e, List.getElem?_take_of_lt hn]
  have rd : h'.read t = h.read t := by funext n b j s; simp only [RoundLog.read, at' 1 (by omega), at' 2 (by omega)]
  have rs : h'.roundingSum t = h.roundingSum t := by funext n; simp only [RoundLog.roundingSum, at' 2 (by omega)]
  simp only [RoundLog.word, rd, rs, at' 2 (by omega), at' 5 (by omega)]
variable (g t) in
def WordOk (key : KeyInfo) (h : RoundLog G) : Prop := ∀ y ∈ h.rounds[6]?, y.2.broadcast.word = h.word t (g (.a key.rho))
theorem early_word (hk : t.slots ≠ 0) (key : KeyInfo) (p : PreCommit G (PrepResult G)) : ∀ h c m (z : St (Mid G g)), WordOk g t key h →
    Gives (midMode g) (coordBeforeCommit t key p h h.last c) m z fun y _ _ => ∀ q ∈ y.getRight?, WordOk g t key q.2.1 := by
  induction p with
  | ask x => exact x.elim
  | done κ => exact fun h c m z hw => Gives.pure fun q hq => by cases hq; exact hw
  | fail => exact fun h c m z _ => Gives.map (gives_any.mono fun _ _ _ _ => nofun)
  | send f k ih =>
    intro h c m z hw
    rw [early_fly_eq]
    refine Gives.bind (gives_any.mono fun y m₁ z₁ _ => ite_gives (fun _ => Gives.pure nofun) fun _ =>
      Gives.bind (bound_rule fun h₁ e₁ => Gives.bind ?_))
    have word : Gives (midMode g) (h₁.further t key h.last (if h.rounds.length = 0 then fun j => (y.2.2 j).1 else c) (bodies y.2.1) h.rounds.length) m₁ z₁
        fun r _ _ => h.rounds.length = 6 → r.word = h₁.word t (g (.a key.rho)) := by
      by_cases e : h.rounds.length = 6
      · unfold RoundLog.further
        rw [if_pos ⟨hk, e⟩]
        exact Gives.map (givesM_oracles (Hop.noDraw_call _) fun _ => rfl)
      · exact gives_any.mono fun _ _ _ _ e' => absurd e' e
    refine word.mono fun r m₂ z₂ hr => ite_gives (fun _ => Gives.pure nofun) fun _ => ite_gives (fun _ => Gives.map (gives_any.mono fun _ _ _ _ => nofun)) fun _ => ?_
    generalize hv : h₁.reply t y.1 (bodies y.2.1) r h.rounds.length = v'
    have ef : (h₁.push (bodies y.2.1) v').rounds = h.rounds ++ [(bodies y.2.1, v')] := by rw [RoundLog.push, e₁]
    have := ih v'.broadcast v'.broadcast.list (h₁.push (bodies y.2.1) v') (if h.rounds.length = 0 then fun j => (y.2.2 j).1 else c) m₂ z₂ fun u hu => ?_
    · rwa [show (h₁.push (bodies y.2.1) v').last = v' by simp [RoundLog.last, ef]] at this
    rw [ef] at hu
    have lt := (List.getElem?_eq_some_iff.1 hu).1
    simp only [List.length_append, List.length_singleton] at lt
    rw [word_congr (h := h) (by rw [ef, List.take_append_of_le_length (by omega)])]
    by_cases e : h.rounds.length = 6
    · rw [List.getElem?_append_right (by omega), e] at hu
      cases hu
      rw [← hv, reply_r]
      exact (hr e).trans (word_congr (by rw [e₁]) _)
    · rw [List.getElem?_append_left (by omega)] at hu
      exact hw u hu

variable {w : World G} {s : State G} {ds : List (Due G)} {h : RoundLog G} {κ : PrepResult G} {I : SessionId G} {no : ℕ} {j : Party G}
theorem crowd_at (hG : G.Ok) (W : Well w g s ds) (hk : t.slots ≠ 0) (n18 : h.rounds.length = 18) (th : Thru t h κ j w) (hI : (dOn t h []).sid = some I) (hn : Numbered I no w) :
    ∃ D, ds[no]? = some D ∧ let C := Up.crowdOf w no D; (w.crowds ds)[no]? = some C ∧ C.t = t.afterCommit ∧ C.told = κ.revealed ∧
      C.len = (aft h).rounds.length ∧ ∀ l, C.Under (dOn t.afterCommit (aft h) l) ∧ C.at (dOn t.afterCommit (aft h) l) = l.length := by
  obtain ⟨c, a, ha, -, da, -, ka, -⟩ := th
  obtain ⟨no', D, x, hD, hp, en, len, up, -⟩ := enters_holds G w ds a κ I hG W.sane W.owes (List.mem_of_getElem? ha) ka (da ▸ hI)
  obtain rfl : no = no' := numbered_eq W.sane hn (by rw [Numbered, List.getElem?_map, hp]; rfl)
  have bt : D.base.task = t := by rw [← up, da]; rfl
  have l17 : D.base.past.length = 17 := by rw [da] at len; simp [dOn, n18] at len; omega
  obtain ⟨r, hr⟩ : ∃ r, dOn t h [] = ⟨D.base.task, r :: D.base.past⟩ := by
    obtain ⟨r, l, e⟩ := List.exists_cons_of_length_pos (show 0 < a.transcript.past.length by omega)
    refine ⟨r, ?_⟩
    have p : D.base.past = l := by
      have := congrArg Transcript.past up
      rw [Transcript.upto, len, Nat.add_sub_cancel_left, e] at this
      exact this.symm
    rw [← da, p, ← e, bt, ← show a.transcript.task = t by rw [da]; rfl]
  have step : dOn t.afterCommit (aft h) [] = ⟨t.afterCommit, r :: D.base.afterCommit.past⟩ := by
    rw [← aft_eq hk, hr, Transcript.after_cons (d := D.base) (fun _ => by omega), Transcript.after_t, bt]
  have ln : (Up.crowdOf w no D).len = (aft h).rounds.length := by
    have := congrArg (·.past.length) step
    simp only [dOn, List.nil_append, List.length_reverse, List.length_map, List.length_cons] at this
    exact this.symm
  refine ⟨D, hD, by rw [Up.crowds_get, hD]; rfl, by show D.base.afterCommit.task = _; rw [Transcript.after_t, bt], (congrArg Entry.revealed en).symm, ln, fun l =>
    ⟨⟨by simp [ln, dOn], ?_⟩, by simp [Crowd.at, ln, dOn]⟩⟩
  show Transcript.upto _ (D.base.afterCommit.past.length + 1 - 1) = D.base.afterCommit
  have e := congrArg Transcript.past step
  simp only [dOn, List.nil_append] at e
  simp only [Transcript.upto, dOn, e, List.length_append, List.length_cons]
  rw [show l.length + (D.base.afterCommit.past.length + 1) - (D.base.afterCommit.past.length + 1 - 1) = l.length + 1 by omega, List.drop_append, ← bt, ← Transcript.after_t, List.drop_eq_nil_of_le (by omega), Nat.add_sub_cancel_left]
  rfl
theorem snap_of (hG : G.Ok) {S key K} (ht : t = .batch S key K) (ok : t.Ok) (hk : t.slots ≠ 0) (n18 : h.rounds.length = 18) (hI : (dOn t h []).sid = some I)
    {l₀ : List (Broadcast G)} (three : l₀.length = 3) {l : List (RoundSeen G)} {m} {z : St (Mid G g)} {c : Party G → ℕ} (hz : Reached z)
    (th : ∀ j ∈ t.afterCommit.parties \ G.corrupt, Thru t h κ j z.1)
    (at' : ∀ j ∈ t.afterCommit.parties \ G.corrupt, At I (dAt (dOn t.afterCommit (aft h) l₀) l.dropLast) (some (logs l j)) j (c j) m z) :
    Snap t.afterCommit I key (dOn t.afterCommit (aft h) l₀) l z := fun un => by
  obtain ⟨ds, W, L⟩ := invM hG logged_carriedM hz un
  obtain ⟨j₀, hj₀⟩ := honest_nonempty hG (ok.after hG)
  obtain ⟨no, hn, -⟩ := at' j₀ hj₀
  obtain ⟨D, -, hC, ct, -, ln, un'⟩ := crowd_at hG W hk n18 (th j₀ hj₀) hI hn
  obtain ⟨K, ht, -⟩ := Task.after_batch ht
  generalize t.signers = S at ht
  clear th hI hk ok n18
  generalize t.afterCommit = t at *
  generalize aft h = h at *
  set C := Up.crowdOf z.1 no D
  refine ⟨no, C, hn, ?_, fun _ => ⟨ds, W, L, hC⟩⟩
  have one (j) (hj : j ∈ t.parties \ G.corrupt) : ∃ o : OutputShares, (∀ x, x ≠ .wideMask → o x = C.E j x) ∧ ∀ e sn, l[e]? = some sn → ∃ d f k,
      C.at d = 3 + e ∧ C.rep d 3 = C.rep (dOn t h l₀) 3 ∧ (C.flow g j d).head g = .send f k ∧ sn.messages j = f.body o := by
    obtain ⟨no', hn', -, a, ha, rfl, own, da, hl⟩ := at' j hj
    obtain ⟨wt, lg⟩ := hl _ rfl
    have hC' : (z.1.crowds ds)[a.own.1]? = some C := by rw [own, numbered_eq W.sane hn' hn]; exact hC
    obtain ⟨u, hu⟩ := (Correct.fine_of W.tidy (List.mem_of_getElem? ha) hC').own
    refine ⟨a.own.2, fun x hx => by rw [hu, Pi.add_apply, Pi.single_eq_of_ne hx, add_zero], fun e sn he => ?_⟩
    have lt := (List.getElem?_eq_some_iff.1 he).1
    have len : a.log.length = l.length := by simpa [logs] using congrArg List.length lg
    obtain ⟨y, hy⟩ : ∃ y, a.log[l.length - 1 - e]? = some y := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨-, k, h2, h3⟩ := L a (List.mem_of_getElem? ha) C hC' wt _ y hy
    have dl : a.transcript.past.length = l.length - 1 + 3 + h.rounds.length := by simp [da, dAt, dOn, three]; omega
    have dd : a.transcript = dOn t h ((l.dropLast.map (·.view.broadcast)).reverse ++ l₀) := by simp [da, dAt, dOn]
    have at₀ : C.at a.transcript = l.length - 1 + 3 := by rw [dd, (un' _).2]; simp [three]
    rw [show a.transcript.past.length - (l.length - 1 - e + 0) = C.len + (3 + e) by omega] at h2
    refine ⟨_, y.1, k, Crowd.at_upto (by omega), ?_, h2, ?_⟩
    · rw [Crowd.rep, Crowd.rep, Transcript.reply_upto _ (by omega), ← Transcript.reply_upto a.transcript (n := C.len + 3) (by omega)]
      congr 1
      rw [dd, ln]
      simp only [Transcript.upto, dOn, List.append_assoc]
      rw [List.drop_left' (by simp [three]; omega)]
    · have : (a.log.map (·.2))[l.length - 1 - e]? = some (sn.messages a.party) := by
        rw [lg, logs, List.getElem?_reverse (by simp; omega), List.getElem?_map]
        simp only [List.length_map]
        rw [show l.length - 1 - (l.length - 1 - e) = e by omega, he]; rfl
      rw [List.getElem?_map, hy] at this
      exact (Option.some.inj this).symm.trans h3
  choose! E hE hF using one
  have cb : C.t = .batch S key K := ct.trans ht
  refine ⟨fun sn hs j hj => ?_, fun sn hs => ⟨E, fun x hx => by rw [Crowd.tot, ct]; exact total_congr fun j hj => hE j hj x hx, fun j hj => ?_⟩⟩
  · obtain ⟨d, f, k, h1, h2, h3, h4⟩ := hF j hj 2 sn hs
    rw [h4, head_five cb h3 h1, Crowd.ts_congr h2, Crowd.w_congr g key h2, ct]
    exact if_pos (mem_sdiff.1 hj).1
  · obtain ⟨d, f, k, h1, h2, h3, h4⟩ := hF j hj 4 sn hs
    obtain ⟨st, e⟩ := (Correct.batch_head cb h3).2.2.2.1 h1
    rw [h4, e, Crowd.live_congr g key h2, Crowd.gv_congr g key h2, ct]
    exact if_pos (mem_sdiff.1 hj).1

variable (g) in
structure Passing (b : BatchRecord G) (key : KeyInfo) (i : Party G) (κ : PrepResult G) (I : SessionId G) : Prop where
  task : ∃ S K, b.task = .batch S key K
  ok : b.task.Ok ∧ b.task.slots ≠ 0 ∧ i ∈ b.task.afterCommit.parties
  told : κ.revealed = b.revealed
  rid : (dOn b.task b.rounds []).sid = some I
  word : WordOk g b.task key b.rounds
  load : b.opening.length = 3
  lock : b.rounds.rounds.length = 18 ∧ Goes b.task (dOn b.task b.rounds []).reply 17 ∧ κ = ended b.task (dOn b.task b.rounds []).reply
  made : Find.Made b.task b.rounds
def Pooled (g : Oracles) (b : BatchRecord G) (key : KeyInfo) (p : ReadyBatch) : Prop := p.key = key ∧ p.A = g (.a key.rho) ∧
  ∀ τ, p.image τ = none ∨ p.image τ = images b.task.afterCommit p.A (b.rounds.rounds[6]?.elim 0 (·.2.broadcast.word)) b.revealed τ
def Keeps (w : SessionRecord G) (m : CoordRuns G) (z : St (Mid G g)) : Prop := ∃ key i κ I, Passing g w.batch key i κ I ∧ Pooled g w.batch key w.ready ∧
  (∀ τ ∈ w.attempts, w.ready.image τ ≠ none) ∧ (∀ j ∈ w.batch.task.afterCommit.parties \ G.corrupt, Thru w.batch.task w.batch.rounds κ j z.1) ∧ (∃ no, Numbered I no z.1) ∧
  ∃ b full, Path g w.batch.task.afterCommit i (signing w.batch.task.afterCommit i w.ready w.attempts w.msg) w.seen b full ∧ (full = false → Snap w.batch.task.afterCommit I key (first w) w.seen.dropLast z) ∧
    (full = true → ∀ j ∈ w.batch.task.afterCommit.parties \ G.corrupt, ∃ c, At I (dAt (first w) w.seen.dropLast) (some (logs w.seen j)) j c m z)
theorem Keeps.carry (hG : G.Ok) (hz : Reached z) {w : SessionRecord G} (h : Keeps w m z) {p : Coordinator G α}
    (lv : ∀ I l j c, At I (dAt (first w) w.seen.dropLast) l j c m z → ∀ P, Leaves g c P p) : Gives (midMode g) p m z fun _ m' z' => Keeps w m' z' := by
  obtain ⟨key, i, κ, I, h1, h2, h3, h4, ⟨no, h5⟩, b, full, h6, h7, h8⟩ := h
  have a1 := (thru_stays hG _ κ).gives (p := p) (m := m) hz h4
  have a2 := (numbered_stays hG I no).gives (p := p) (m := m) hz h5
  have a3 : Gives (midMode g) p m z fun _ _ z' => full = false → Snap w.batch.task.afterCommit I key (first w) w.seen.dropLast z' :=
    gives_all fun e => (snap_stays hG _ _ _).gives hz (h7 e)
  have a4 : Gives (midMode g) p m z fun _ m' z' => full = true → ∀ j ∈ w.batch.task.afterCommit.parties \ G.corrupt,
      ∃ c, At I (dAt (first w) w.seen.dropLast) (some (logs w.seen j)) j c m' z' :=
    gives_all fun e => gives_all fun j => gives_all fun hj => let ⟨c, h⟩ := h8 e j hj
      (h.carry hG hz fun _ => lv _ _ _ _ h _).mono fun _ _ _ h => ⟨c, h⟩
  exact (((a1.and a2).and a3).and a4).mono fun _ _ _ h => ⟨key, i, κ, I, h1, h2, h3, h.1.1.1, ⟨no, h.1.1.2⟩, b, full, h6, h.1.2, h.2⟩
theorem waves_rule (hG : G.Ok) {br : BatchRecord G} {key i κ I} (pa : Passing g br key i κ I) (S) {c : Party G → ℕ} (n : ℕ) :
    ∀ {p signed m} {z : St (Mid G g)}, Reached z → Pooled g br key p → (∀ j ∈ br.task.afterCommit.parties \ G.corrupt, Thru br.task br.rounds κ j z.1) →
    (∀ j ∈ br.task.afterCommit.parties \ G.corrupt, At I (dOn br.task.afterCommit (aft br.rounds) br.late) none j (c j) m z) →
    Gives (midMode g) (forgetCommands (Recording.sessions br.task.afterCommit br i S c n p signed)) m z fun y m' z' => ∀ w ∈ y.2, Keeps w m' z' := by
  obtain ⟨S', K, ht⟩ := pa.task
  obtain ⟨j₀, hj₀⟩ := honest_nonempty hG (pa.ok.1.after hG)
  have two : br.late.length = 2 := by simp [BatchRecord.late, pa.load]
  induction n with
  | zero => exact fun _ _ _ _ => Gives.pure nofun
  | succ n ih =>
    intro p signed m z hz po th rest
    rw [dropWaves_succ]
    refine Gives.bind (Gives.hear fun a z₁ hf => ?_)
    have hz₁ := reached_steadyM.free hf hz
    have th₁ := ((thru_stays hG _ κ).free hf ⟨hz, th⟩).2
    have rest₁ (j) (hj : j ∈ br.task.afterCommit.parties \ G.corrupt) : At I (dOn br.task.afterCommit (aft br.rounds) br.late) none j (c j) m z₁ :=
      (rest j hj).keep (free_passed hG hz hf) (spares_freeM hf) (List.Subset.refl _) (rest j hj).choose_spec.2.1
    rcases e : a.request.filter _ with _ | ⟨ts, msg⟩
    · exact Gives.pure nofun
    have open' := (of_decide_eq_true (Option.filter_eq_some_iff.1 e).2).2.2
    have kept : Gives (midMode g) (forgetCommands (Recording.afterCommit br.task.afterCommit i S (signing br.task.afterCommit i p ts msg) {} (some (.sign ts msg))
        (fun j => Recording.move (.online (.sign (c j) ts msg))) true true c none)) m z₁ fun _ m' z' =>
        ∀ j ∈ br.task.afterCommit.parties \ G.corrupt, At I (dOn br.task.afterCommit (aft br.rounds) br.late) none j (c j) m' z' :=
      gives_all fun j => gives_all fun hj => (rest₁ j hj).carry hG hz₁ (R := fun _ => True) fun no m z h =>
        gives_of_map (Q := fun _ m' z' => m.Le m' ∧ Sits (c j) _ m' z'.2.1 ∧ True) (by
          rw [drop_late _ _ _ _ _ _ _ _ _ _ _ _ fun j => drop_wave' _ _ _]
          refine (Leaves.late i S _ _ _ true _ _ _ (fun j' _ m z h => ?_) nofun (.inr (signing_flies ..)) m z h).mono fun _ _ _ h => ⟨h.1, h.2.1, trivial⟩
          by_cases e : c j' = c j
          · rw [e]; exact givesM_after ⟨.refl _, (wave_run h).1, trivial⟩
          · exact Leaves.wave e m z h)
    refine Gives.bind ((((late_ruleL (d := dOn br.task.afterCommit (aft br.rounds) ({ request := (ts, msg) } :: br.late)) (pre := []) hG (thru_stays hG _ κ)
      (snap_stays hG key _) (fun l m z c _ hz th h => snap_of hG ht pa.ok.1 pa.ok.2.1 pa.lock.1 pa.rid (by simp [two]) hz th h) _ hz₁
      (by simp only [drop_wave']; exact door_waveL hG (thru_stays hG _ κ) hz₁ th₁ ts msg rest₁) (absurd rfl) (.inr (signing_flies ..))).and kept).both
      reached_steadyM hz₁ fun r m₂ z₂ hz₂ ⟨⟨_, h⟩, rest₂⟩ => ?_))
    rcases r with f | r
    · exact Gives.pure nofun
    obtain ⟨th₂, full, pt, h1, h2⟩ := h r rfl
    have k₂ : Keeps ⟨br, c, ts, msg, p, r.2.2⟩ m₂ z₂ := ⟨key, i, κ, I, pa, po, open', th₂, (rest₂ j₀ hj₀).imp fun _ h => h.1, r.1, full, pt,
      fun e => (h2 e).1, fun e j hj => ⟨_, h1 e j hj⟩⟩
    have po' : Pooled g br key { p with image := fun τ => if τ ∈ ts then none else p.image τ } :=
      ⟨po.1, po.2.1, fun τ => by dsimp only; split_ifs; exacts [.inl rfl, po.2.2 τ]⟩
    refine Gives.bind (p := askCorrupt {}) (((k₂.carry hG hz₂ fun _ _ _ _ _ _ => Leaves.hear _).and (Gives.hear (Q := fun _ m' z' => m' = m₂ ∧ Free (midMode g) m₂ z₂ z')
      fun _ _ hf => ⟨rfl, hf⟩)).mono ?_)
    rintro s _ z₃ ⟨k₃, rfl, hf⟩
    have hz₃ := reached_steadyM.free hf hz₂
    have rest₃ (j) (hj : j ∈ br.task.afterCommit.parties \ G.corrupt) : At I (dOn br.task.afterCommit (aft br.rounds) br.late) none j (c j) _ z₃ :=
      (rest₂ j hj).keep (free_passed hG hz₂ hf) (spares_freeM hf) (List.Subset.refl _) (rest₂ j hj).choose_spec.2.1
    refine Gives.bind (((ih hz₃ po' ((thru_stays hG _ κ).free hf ⟨hz₂, th₂⟩).2 rest₃).and (k₃.carry hG hz₃ fun I' l j x hx P =>
      leaves_of_map (drop_waves _ _ _ _ _ _ _ _ ▸ Leaves.waves i S (fun j' hj' e => ?_) n _ _))).mono fun q _ _ h => Gives.pure fun w hw =>
        (List.mem_cons.1 hw).elim (fun e => e ▸ h.2) (h.1 w))
    obtain ⟨_, -, -, a₁, h₁, -, -, d₁, -⟩ := rest₃ j' hj'
    obtain ⟨_, -, -, a₂, h₂, -, -, d₂, -⟩ := hx
    cases (e ▸ h₁).symm.trans h₂
    have := congrArg (·.past.length) (d₁.symm.trans d₂)
    simp [dOn, dAt, first] at this
    omega
def AllKept (l : List (SessionRecord G)) (m : CoordRuns G) (z : St (Mid G g)) : Prop :=
  ∀ w ∈ l, w.batch.task.slots ≠ 0 → Disjoint w.batch.task.rounders G.corrupt → Keeps w m z
theorem batch_rule (hG : G.Ok) (hz : Reached z) {S : List (Party G)} {i key K} (hi : i ∈ (Task.batch S.toFinset key K : Task G).signers) (n) :
    Gives (midMode g) (forgetCommands (Recording.batch S i key K n)) m z fun y m' z' => AllKept y.2 m' z' := by
  obtain ⟨t, ht⟩ : ∃ t : Task G, t = .batch S.toFinset key K := ⟨_, rfl⟩
  rw [← ht] at hi
  rw [Recording.batch, ← ht, drop_bind, drop_early]
  by_cases good : t.slots ≠ 0 ∧ Disjoint t.rounders G.corrupt
  swap
  · refine Gives.bind (gives_any.mono fun y _ _ _ => ?_)
    rcases y with y | ⟨κ, h, c⟩
    · exact Gives.pure nofun
    dsimp only
    rw [drop_bind]
    refine Gives.bind (gives_any.mono fun y _ _ _ => ?_)
    rcases y with y | ⟨_ | p, c, l⟩
    · exact Gives.pure nofun
    · exact Gives.pure nofun
    · exact (waves_task _ _ _ _ _ _ _ _ _).mono fun _ _ _ h w hw h1 h2 => absurd (by rw [h w hw] at h1 h2; exact ⟨h1, h2⟩) good
  obtain ⟨h0, hon⟩ := good
  have io : i ∈ t.afterCommit.parties := by rwa [Task.after_old]
  have ne : (t.parties \ G.corrupt).Nonempty := by
    obtain ⟨j, l, e⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem ((mem_sort (· ≤ ·)).2 (Task.keepers_subset _ hi)))
    exact ⟨j, mem_sdiff.2 ⟨(mem_sort (· ≤ ·)).1 (e ▸ List.mem_cons_self), disjoint_left.1 hon (by simp [Task.rounders, e])⟩⟩
  by_cases ok : t.Ok
  swap
  · refine Gives.bind ((early_bad hG ok ne key i).mono fun y _ _ h => ?_)
    rcases y with y | y
    · exact Gives.pure nofun
    · cases h
  have hb : t.Batch := ⟨ok, _, _, _, ht⟩
  refine Gives.bind (((earlyAll G _ (midMode g) t m z hG (planned G hG) hb (midCore hG hz).1 key i fun _ => hi).and
    (early_word h0 key _ {} 0 m z nofun)).both reached_steadyM hz fun y m₁ z₁ hz₁ ⟨⟨_, h⟩, wd⟩ => ?_)
  rcases y with y | ⟨κ, h', c⟩
  · exact Gives.pure nofun
  obtain ⟨I, hI⟩ : ∃ I, (dOn t h' []).sid = some I := by
    obtain ⟨y, l, e⟩ := List.exists_cons_of_ne_nil h.1.some
    simp [dOn, Transcript.sid, e]
  dsimp only
  rw [drop_bind, if_neg h0]
  refine Gives.bind ((late_ruleL (t := t.afterCommit) (I := I) (d := dOn t.afterCommit (aft h') []) (pre := []) (Φ := fun _ _ => True) hG (thru_stays (t := t) hG h' κ)
    (fun _ x z h r hr => ⟨reached_steadyM x z h.1 r hr, trivial⟩) (fun _ _ _ _ _ _ _ _ => trivial) _ hz₁
    (by simp only [drop_reply']; exact door_pass hG hb h0 hz₁ h.1 hi h.2 hI) (absurd rfl) (.inr (loading_flies ..))).both reached_steadyM hz₁
    fun y m₂ z₂ hz₂ ⟨_, h₂⟩ => ?_)
  rcases y with y | ⟨_ | p, c', l⟩
  · exact Gives.pure nofun
  · exact Gives.pure nofun
  obtain ⟨th, full, pt, -, h₃⟩ := h₂ _ rfl
  obtain ⟨l3, rfl, p1, p2, p3⟩ := path_load io pt
  exact (waves_rule (br := ⟨t, h', l, κ.revealed⟩) hG ⟨⟨_, _, ht⟩, ⟨ok, h0, io⟩, rfl, hI, wd _ rfl, l3, lock_facts hG ok h0 (midCore hG hz₁).1 h.1 hi h.2, h.1.formed⟩ _ n hz₂
    ⟨p1, p2, fun τ => .inr (congrFun p3 τ)⟩ th fun j hj => by simpa [dAt, dOn, BatchRecord.late] using (h₃ rfl).2 j hj).mono
    fun _ _ _ h w hw _ _ => h w hw
theorem life_rule (hG : G.Ok) (key : KeyInfo) (K n : ℕ) : ∀ {p : Selector G} {m} {z : St (Mid G g)}, Reached z →
    Gives (midMode g) (forgetCommands (firstBatches key K n p)) m z fun y m' z' => AllKept y.2 m' z' := by
  induction n with
  | zero => exact fun _ => Gives.pure nofun
  | succ n ih =>
    intro p m z hz
    rw [firstBatches, drop_bind, drop_hearS]
    refine Gives.bind (Gives.hear fun a z₁ hf => ?_)
    have hz₁ := reached_steadyM.free hf hz
    rcases e : p.pick key.committee a.search with ⟨p₁, _ | _ | ⟨i, W⟩⟩
    · exact Gives.pure nofun
    · exact Gives.pure nofun
    obtain ⟨pre, nd, pw, -⟩ := Bound.pick_prefix (show (p.pick key.committee a.search).2 = some (i :: W) from congrArg Prod.snd e)
    rw [e] at pre nd pw
    simp only [drop_bind, drop_pure]
    refine Gives.bind ((batch_rule hG hz₁ (by rw [Bound.widen_keepers _ key _ pre nd pw]; simp) _).both reached_steadyM hz₁ fun y m₂ z₂ hz₂ h₂ => Gives.bind ?_)
    refine ((ih hz₂).and (gives_all fun w => gives_all fun hw => gives_all fun h1 => gives_all fun h2 =>
      (h₂ w hw h1 h2).carry hG hz₂ fun _ _ _ _ _ _ => leaves_lifeT key K n _)).mono fun r _ _ h =>
        Gives.pure fun w hw => (List.mem_append.1 hw).elim (h.2 w) (h.1 w)
theorem beside_kept (hG : G.Ok) (B : MoulinMajority.Cheaters G) (n : ℕ) : ∀ r ∈ (lawWith (step Task.plan (midMode g)) (B.lift.withFirstBatches n ())
    (World.empty, GameState.init.2, false)).support, Reached r.2 ∧ ∃ m, AllKept r.1.2 m r.2 := by
  intro r hr
  rw [besideT_drop] at hr
  erw [lawWith_map] at hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  have start : Reached ((World.empty, GameState.init.2, false) : St (Mid G g)) := .refl
  have rule : Gives (midMode (G := G) g) (forgetCommands (do
      let a ← Recording.askCorrupt {} none; pure (a.key, ← firstBatches a.key (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) n (startFrom (G := G) a)))) {}
      (World.empty, GameState.init.2, false) fun y m' z' => Reached z' ∧ AllKept y.2.2 m' z' := by
    simp only [drop_bind, drop_hearS, drop_pure]
    refine Gives.bind (Gives.hear fun a z hf => Gives.bind ?_)
    have hz := reached_steadyM.free hf start
    exact (life_rule hG _ _ n hz).both reached_steadyM hz fun _ _ _ h h' => Gives.pure ⟨h, h'⟩
  exact (Wp.sound B rule B.first y hy).imp_right fun h => ⟨_, h⟩
end MoulinMajority.Live.PackedSign

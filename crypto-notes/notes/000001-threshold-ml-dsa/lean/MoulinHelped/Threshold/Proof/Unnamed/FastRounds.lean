import MoulinHelped.Threshold.Proof.Unnamed.FastPath
import MoulinHelped.Witness.Correct.Fast
/-! # The four rounds of a fast phase, by moves whose replies name no message -/
open Common Common.Hop Moulin MoulinHelped.Correct MoulinHelped.Witness
open MoulinMajority
noncomputable section
namespace MoulinHelped.Fast.Witness.Walks
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open MoulinHelped.Witness (hon CalmC HalfC numberedC own' L D rid₀ passedAfter enterAll keepB entryAt lq lateAt lateView lrun Dl LHalf batchQ PathN lateHeard runAt)
open MoulinHelped.Witness.More (Plain zeroSign)
open Moulin.Proof.Box (Ora X)
open MoulinHelped.Threshold (Unnamed Plays)
variable {G : Setup}

theorem plays_late (g : Oracles) (w : World G) {s s' : State G} {x y} (h : (y, s') ∈ (fixed g (State.answer realHooks x s)).support)
    (q : Unnamed (.online x)) : Plays g (w, s) → Plays g (w, s') :=
  plays_path g (path_one g (after_mem' g w s false x y s' h)) fun _ m => List.mem_singleton.1 m ▸ q
variable (g : Oracles) in
theorem signer_plays (hH : ∀ y, g (Ora.h y) = Chain.full) (w : World G) (s : State G) (c : ℕ) (a : OnlineRun G)
    (hc : s.runs[c]? = some a) (pool : ReadyBatch) (hk : a.result = some (some pool)) (msg : Bytes) (h0 : pool.image 0 ≠ none)
    (hmet : s.attemptsSpent + 1 ≤ G.maxAttempts) (hkeep : a.party ∈ a.transcript.task.signers) (hg : a.own.2 .macKeys = 0) (hp : a.own.2 .part = 0)
    (hnx : a.own.2 (.nonce 0) = 0) (rx : Vals) (hpad : ∀ v ∈ s.fast.pads, v.2 = 0) :
    ∃ s', (Plays g (w, s) → Plays g (w, s')) ∧ s'.tags = s.tags ∧ s'.stored = s.stored ∧
      s'.reports = s.reports ∧ s'.sessions = (pool.key.keyNo, dOf a msg, msg, muOf g pool msg) :: s.sessions ∧
      s'.attemptsSpent ≤ s.attemptsSpent + 1 ∧ s'.runs.length = s.runs.length + 1 ∧ (∀ i, i ≠ c → i < s.runs.length → s'.runs[i]? = s.runs[i]?) ∧
      (∀ m ∈ s.fast.marks, m ∈ s'.fast.marks) ∧ (a.party, dOf a msg) ∈ s'.fast.marks.map (·.1) ∧
      (∀ v ∈ s'.fast.pads, v.2 = 0) ∧ (∀ x ∈ s.fast.waits, x.1 ≠ s.runs.length → x ∈ s'.fast.waits) ∧ s.fast.pads ⊆ s'.fast.pads ∧
      ∃ e, s'.runs[s.runs.length]? = some e ∧ e.party = a.party ∧
        e.transcript = ⟨a.transcript.task, ({} : Broadcast G) :: { sum := rx } :: ({} : Broadcast G) :: (dOf a msg).past⟩ ∧
        e.log.length = 4 ∧ (a.party, e.transcript) ∈ s'.fast.marks.map (·.1) ∧ e.log.map (·.2.sum) = [0, 0, v3Of g a pool msg, 0] ∧
        e.log.map (·.1) = flightsOf a.transcript.task a.party pool rx ∧ e.own = a.own ∧ (∃ k, (s.runs.length, k) ∈ s'.fast.waits) ∧
        (∀ d ∈ [dOf a msg, ⟨a.transcript.task, {} :: (dOf a msg).past⟩, ⟨a.transcript.task, { sum := rx } :: {} :: (dOf a msg).past⟩, e.transcript], d ∈ s'.fast.pads.map (·.1)) ∧
        ∀ y ∈ e.log, y.2.sum = y.1.shown (y.1.body (additiveShares a.transcript.task a.party a.own.2)).sum := by
  have hlt : c < s.runs.length := by rcases List.getElem?_eq_some_iff.1 hc with ⟨h, -⟩; exact h
  set n := s.runs.length with hn
  set mu := muOf g pool msg
  set t := a.transcript.task
  set j := a.party
  have hts : [0] ≠ [] ∧ [0].Pairwise (· < ·) ∧ (∀ τ ∈ [0], pool.image τ ≠ none) ∧
      s.attemptsSpent + (if t.IsSpender j then [0].length else 0) ≤ G.maxAttempts ∧ j ∈ t.signers :=
    ⟨List.cons_ne_nil _ _, List.pairwise_singleton _ _, by simpa using h0, by split_ifs <;> simp <;> omega, hkeep⟩
  have sg : additiveShares t j a.own.2 .macKeys = 0 := shares_zero t j hg
  have sp : additiveShares t j a.own.2 .part = 0 := shares_zero t j hp
  have sn : additiveShares t j a.own.2 (.nonce 0) = 0 := shares_zero t j hnx
  set o := opened g s c a pool [0] msg with ho
  have hpo : ∀ v ∈ o.fast.pads, v.2 = 0 := by rw [opened_pads]; exact hpad
  set fW := sentW (G := G) pool.A [0] (pool.on [0])
  set b0 := shortRun a [0] msg
  set s1 := briefed o n b0 fW (afterW t j pool [0] mu) 0 with hs1
  have h1 := brief_open g s c a hc pool hk [0] msg 0 hts
  have ho_len : o.runs.length = n + 1 := by simp [o, opened, List.length_set, n]
  have hon : n < o.runs.length := by omega
  have f2 : formedAt o b0 fW 0 = 0 := formed_zero hpo b0 fW (sentW_zero _ _ _ _ fun τ hτ => by
    rw [List.mem_singleton.1 hτ]; exact sn)
  set b1 := { b0 with log := (fW, { sum := fW.shown (formedAt o b0 fW 0) }) :: b0.log }
  have hb1 : s1.runs[n]? = some b1 := briefed_at o n b0 fW _ 0 hon
  have hp1 : ∀ v ∈ s1.fast.pads, v.2 = 0 := briefed_pads hpo n b0 fW (afterW t j pool [0] mu) 0
  set r1 : Broadcast G := {}
  set r2 : Broadcast G := { sum := rx }
  set ch := chOf (pickAt g t.row pool.A mu (tildes pool [0] r1.sum))
  set live := [0].filter (ch · ≠ none)
  set fGv := sentGv t pool.maskedKey ch [0] live r1.sum
  set h2s := heard s1 n b1 r1
  set s2 := briefed h2s n (heardRun b1 r1) fGv (fun r' _ => shortAcc t j ch live r'.sum) 0
  have h2 := onward_gv g s1 n b1 hb1 t j pool [0] mu (briefed_waits ..) r1 0 hH ⟨0, List.mem_singleton_self _, by norm_num⟩
  have hn2 : n < h2s.runs.length := by simp [h2s, s1, ho_len]
  set b2 := { heardRun b1 r1 with log := (fGv, { sum := fGv.shown (formedAt h2s (heardRun b1 r1) fGv 0) }) :: (heardRun b1 r1).log }
  have hb2 : s2.runs[n]? = some b2 := briefed_at h2s n (heardRun b1 r1) fGv _ 0 hn2
  have hp1' : ∀ v ∈ h2s.fast.pads, v.2 = 0 := by rw [heard_pads]; exact hp1
  have f3 : formedAt h2s (heardRun b1 r1) fGv 0 = (fGv.body (additiveShares t j a.own.2)).sum := by
    have eo : (heardRun b1 r1).own = a.own := rfl
    have et : (heardRun b1 r1).transcript.task = t := rfl
    have es : (heardRun b1 r1).party = j := rfl
    rw [formedAt, eo, et, es, padsAt_zero hp1', Pi.zero_apply, add_zero, add_zero]
  have hp2 : ∀ v ∈ s2.fast.pads, v.2 = 0 := briefed_pads (s := h2s) hp1' n (heardRun b1 r1) fGv (fun r' _ => shortAcc t j ch live r'.sum) 0
  set fAcc := sentAcc t j ch live r2.sum
  set h3s := heard s2 n b2 r2
  set s3 := briefed h3s n (heardRun b2 r2) fAcc (fun r' _ => shortShut t j ch live r2.sum r'.sum) 0
  have h3 := onward_acc g s2 n b2 hb2 t j ch live (briefed_waits ..) r2 0
  have hn3 : n < h3s.runs.length := by simp [h3s, s2, h2s, s1, ho_len]
  have hp2' : ∀ v ∈ h3s.fast.pads, v.2 = 0 := by rw [heard_pads]; exact hp2
  have f4 : formedAt h3s (heardRun b2 r2) fAcc 0 = 0 := formed_zero hp2' _ fAcc (sentAcc_zero _ _ _ _ _ _ sg sp)
  set b3 := { heardRun b2 r2 with log := (fAcc, { sum := fAcc.shown (formedAt h3s (heardRun b2 r2) fAcc 0) }) :: (heardRun b2 r2).log }
  have hb3 : s3.runs[n]? = some b3 := briefed_at h3s n (heardRun b2 r2) fAcc _ 0 hn3
  have hp3 : ∀ v ∈ s3.fast.pads, v.2 = 0 := briefed_pads (s := h3s) hp2' n (heardRun b2 r2) fAcc (fun r' _ => shortShut t j ch live r2.sum r'.sum) 0
  set r3 : Broadcast G := {}
  have hT : ∀ k, ownAt t j live k → (r3.sum k).2 + ((heard s3 n b3 r3).last (heardRun b3 r3) k).2 = 0 := by
    intro k _
    have e : (heard s3 n b3 r3).last (heardRun b3 r3) = formedAt h3s (heardRun b2 r2) fAcc 0 := by
      simp [State.last, heard, heardRun, s3, briefed, b3]
    rw [e, f4]; rfl
  set fShut := sentShut t j ch live r2.sum r3.sum
  set h4s := heard s3 n b3 r3
  have hp3' : ∀ v ∈ h4s.fast.pads, v.2 = 0 := by rw [heard_pads]; exact hp3
  set s4 := briefed h4s n (heardRun b3 r3) fShut (fun _ _ => .fail) 0
  have h4 := onward_shut g s3 n b3 hb3 t j ch live r2.sum (briefed_waits ..) r3 0 hT
  have hn4 : n < h4s.runs.length := by simp [h4s, s3, h3s, s2, h2s, s1, ho_len]
  have hch : ∀ τ ∈ live, (ch τ).getD 0 = 0 := by
    intro τ hτ
    have hτ0 : τ = 0 := List.mem_singleton.1 (List.mem_of_mem_filter hτ)
    subst hτ0
    simp only [ch, chOf, pickAt, dif_pos (show 0 < 32 by norm_num), eval_each]
    cases tildes pool [0] r1.sum 0 with
    | none => rfl
    | some d => simp only [Option.elim, steer_const g hH, Option.map_some, Option.getD_some]
  have f5 : formedAt h4s (heardRun b3 r3) fShut 0 = 0 := formed_zero hp3' _ fShut (sentShut_zero _ _ _ _ _ _ _ sg sp
    (fun τ hτ => by rw [List.mem_singleton.1 (List.mem_of_mem_filter hτ)]; exact sn) hch)
  refine ⟨s4, plays_late g w h4 rfl ∘ plays_late g w h3 rfl ∘ plays_late g w h2 rfl ∘ plays_late g w h1 trivial, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, briefed_pads (s := h4s) hp3' n (heardRun b3 r3) fShut (fun _ _ => .fail) 0, ?_, ?_, ?_⟩
  · simp [s4, h4s, s3, h3s, s2, h2s, s1, o, opened]
  · simp [s4, h4s, s3, h3s, s2, h2s, s1, o, opened]
  · simp [s4, h4s, s3, h3s, s2, h2s, s1, o, opened]
  · simp [s4, h4s, s3, h3s, s2, h2s, s1, o, opened, dOf, b0]; rfl
  · simp only [s4, h4s, s3, h3s, s2, h2s, s1, o, opened, briefed_met, heard_met]; split_ifs <;> simp
  · simp [s4, h4s, s3, h3s, s2, h2s, s1, ho_len]
  · intro i hi hin
    have hin' : i ≠ n := by omega
    rw [briefed_ne _ _ _ _ _ _ hin', heard_ne _ _ _ _ hin', briefed_ne _ _ _ _ _ _ hin', heard_ne _ _ _ _ hin',
      briefed_ne _ _ _ _ _ _ hin', heard_ne _ _ _ _ hin', briefed_ne _ _ _ _ _ _ hin']
    show (s.runs.set c _ ++ [shortRun a [0] msg])[i]? = s.runs[i]?
    rw [List.getElem?_append_left (by simp only [List.length_set]; omega), List.getElem?_set_ne (Ne.symm hi)]
  · intro m hm
    simp [s4, h4s, s3, h3s, s2, h2s, s1, o, opened, hm]
  · exact List.mem_map.2 ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)), rfl⟩
  · intro x hx ne
    simp [s4, h4s, s3, h3s, s2, h2s, s1, o, opened, briefed, heard, hx, show ¬ x.1 = n from ne]
  · intro x hx
    simp [s4, h4s, s3, h3s, s2, h2s, s1, o, opened, briefed, heard, hx]
  · refine ⟨{ heardRun b3 r3 with log := (fShut, { sum := fShut.shown (formedAt h4s (heardRun b3 r3) fShut 0) }) :: (heardRun b3 r3).log },
      briefed_at h4s n (heardRun b3 r3) fShut _ 0 hn4, rfl, ?_, ?_, ?_, ?_, ?_, rfl, ⟨_, List.mem_cons_self⟩, ?_, ?_⟩
    · simp [heardRun, b3, b2, b1, b0, dOf, shortRun, r1, r2, r3, t]
    · simp [heardRun, b3, b2, b1, b0, shortRun]
    · exact List.mem_map.2 ⟨_, List.mem_cons_self, rfl⟩
    · show [fShut.shown (formedAt h4s (heardRun b3 r3) fShut 0), fAcc.shown (formedAt h3s (heardRun b2 r2) fAcc 0),
        fGv.shown (formedAt h2s (heardRun b1 r1) fGv 0), fW.shown (formedAt o b0 fW 0)] = _
      rw [f5, f4, f2, f3]
      simp [fShut, fAcc, fW, sentShut, sentAcc, sentW, briefSent]
      refine ⟨?_, ?_, rfl, ?_⟩ <;> funext k <;> simp [cut] <;> rfl
    · have e : ch = zeroPick := chOf_zero g hH _ _ _ _ _
      have e' : live = [0] := by simp [live, e, zeroPick]
      show [sentShut t j ch live rx 0, sentAcc t j ch live rx, sentGv t pool.maskedKey ch [0] live 0, fW] = _
      rw [e', e]; rfl
    · simp [s4, h4s, s3, h3s, s2, h2s, s1, briefed, heard, heardRun, b3, b2, b1, b0, dOf, shortRun, r1, r2, t]
    · intro y hy
      simp only [heardRun, b3, b2, b1, b0, shortRun, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact congrArg fShut.shown (by rw [formedAt, padsAt_zero hp3', Pi.zero_apply, add_zero, add_zero])
      · exact congrArg fAcc.shown (by rw [formedAt, padsAt_zero hp2', Pi.zero_apply, add_zero, add_zero])
      · exact congrArg fGv.shown f3
      · exact congrArg fW.shown (by rw [formedAt, padsAt_zero hpo, Pi.zero_apply, add_zero, add_zero])
variable (g : Oracles) in
theorem signers_play (hH : ∀ y, g (Ora.h y) = Chain.full) (key : KeyInfo) (A₀ : Mat) (D : Transcript G) (msg : Bytes)
    (c : Party G → ℕ) (a : Party G → OnlineRun G) (pool : Party G → ReadyBatch) (w : World G) (rx : Vals) :
    ∀ (l : List (Party G)) (s : State G), l.Nodup →
    (∀ j ∈ l, s.runs[c j]? = some (a j) ∧ (a j).party = j ∧ (a j).transcript = D ∧ (a j).result = some (some (pool j)) ∧
      (pool j).key = key ∧ (pool j).A = A₀ ∧ (pool j).image 0 ≠ none ∧ j ∈ D.task.signers ∧ (a j).own.2 .macKeys = 0 ∧
      (a j).own.2 .part = 0 ∧ (a j).own.2 (.nonce 0) = 0) →
    s.attemptsSpent + l.length ≤ G.maxAttempts → (∀ v ∈ s.fast.pads, v.2 = 0) →
    ∃ s', (Plays g (w, s) → Plays g (w, s')) ∧ s'.tags = s.tags ∧ s'.stored = s.stored ∧
      s'.reports = s.reports ∧
      s'.sessions = l.reverse.map (fun _ => (key.keyNo, firstDg D msg, msg, Hop.eval g (digest hash (key.pk A₀) msg))) ++
        s.sessions ∧
      s.runs.length ≤ s'.runs.length ∧ (∀ i < s.runs.length, (∀ j ∈ l, i ≠ c j) → s'.runs[i]? = s.runs[i]?) ∧
      (∀ m ∈ s.fast.marks, m ∈ s'.fast.marks) ∧ (∀ j ∈ l, (j, firstDg D msg) ∈ s'.fast.marks.map (·.1)) ∧
      (∀ v ∈ s'.fast.pads, v.2 = 0) ∧ (∀ x ∈ s.fast.waits, x.1 < s.runs.length → x ∈ s'.fast.waits) ∧ s.fast.pads ⊆ s'.fast.pads ∧
      ∀ j ∈ l, ∃ (n : ℕ) (e : OnlineRun G), s'.runs[n]? = some e ∧ e.party = j ∧
        e.transcript = ⟨D.task, ({} : Broadcast G) :: { sum := rx } :: ({} : Broadcast G) :: (firstDg D msg).past⟩ ∧
        e.log.length = 4 ∧ (j, e.transcript) ∈ s'.fast.marks.map (·.1) ∧ e.log.map (·.2.sum) = [0, 0, v3Of g (a j) (pool j) msg, 0] ∧
        e.log.map (·.1) = flightsOf D.task j (pool j) rx ∧ e.own = (a j).own ∧ (∃ k, (n, k) ∈ s'.fast.waits) ∧
        (∀ d ∈ [firstDg D msg, ⟨D.task, {} :: (firstDg D msg).past⟩, ⟨D.task, { sum := rx } :: {} :: (firstDg D msg).past⟩, e.transcript], d ∈ s'.fast.pads.map (·.1)) ∧
        ∀ y ∈ e.log, y.2.sum = y.1.shown (y.1.body (additiveShares D.task j (a j).own.2)).sum
  | [], s, _, _, _, hpad => ⟨s, id, rfl, rfl, rfl, by simp, le_rfl, fun _ _ _ => rfl, fun _ h => h,
      fun _ h => absurd h List.not_mem_nil, hpad, fun _ h _ => h, fun _ h => h, fun _ h => absurd h List.not_mem_nil⟩
  | j :: l, s, hnd, hl, hmet, hpad => by
    obtain ⟨hc, hseat, hdg, hk, hkey, hA, h0, hkeep, hg, hp, hnx⟩ := hl j List.mem_cons_self
    obtain ⟨s₁, hp1, htag, hrec, hrep, hwv, hmet1, hlen, hother, hmk, hmine, hpad1, hwt, hsub, e, he, hes, hed, hel, hem, hlog, hfl, hown, ⟨kw, hkw⟩, hds, hsh⟩ :=
      signer_plays g hH w s (c j) (a j) hc (pool j) hk msg h0 (by simp only [List.length_cons] at hmet; omega)
        (by rw [hdg]; rw [← hseat] at hkeep; exact hkeep) hg hp hnx rx hpad
    have hfirst : dOf (a j) msg = firstDg D msg := by simp [dOf, shortRun, firstDg, hdg]
    have hl₁ : ∀ j' ∈ l, s₁.runs[c j']? = some (a j') ∧ (a j').party = j' ∧ (a j').transcript = D ∧
        (a j').result = some (some (pool j')) ∧ (pool j').key = key ∧ (pool j').A = A₀ ∧ (pool j').image 0 ≠ none ∧
        j' ∈ D.task.signers ∧ (a j').own.2 .macKeys = 0 ∧ (a j').own.2 .part = 0 ∧ (a j').own.2 (.nonce 0) = 0 := by
      intro j' hj'
      obtain ⟨hc', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hl j' (List.mem_cons_of_mem _ hj')
      have hne : c j' ≠ c j := by
        intro h
        rw [h, hc] at hc'
        have ha : a j = a j' := Option.some.inj hc'
        have hjj : j' = j := by rw [← h1, ← ha, hseat]
        exact (List.nodup_cons.1 hnd).1 (hjj ▸ hj')
      have hlt : c j' < s.runs.length := by rcases List.getElem?_eq_some_iff.1 hc' with ⟨h, -⟩; exact h
      exact ⟨by rw [hother _ hne hlt, hc'], h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    obtain ⟨s', hp', htag', hrec', hrep', hwv', hlen', hother', hmk', hmine', hpad', hwt', hsub', hruns'⟩ :=
      signers_play hH key A₀ D msg c a pool w rx l s₁ (List.nodup_cons.1 hnd).2 hl₁
        (by simp only [List.length_cons] at hmet; omega) hpad1
    have hkeepn : ∀ j' ∈ l, s.runs.length ≠ c j' := by
      intro j' hj' h
      obtain ⟨hc', -⟩ := hl j' (List.mem_cons_of_mem _ hj')
      have : c j' < s.runs.length := by rcases List.getElem?_eq_some_iff.1 hc' with ⟨h, -⟩; exact h
      omega
    refine ⟨s', hp' ∘ hp1, htag'.trans htag, hrec'.trans hrec, hrep'.trans hrep, ?_,
      by omega, fun i hi hne => ?_, fun m hm => hmk' m (hmk m hm), fun j' hj' => ?_, hpad',
      fun x hx lt => hwt' x (hwt x hx lt.ne) (by omega), List.Subset.trans hsub hsub', fun j' hj' => ?_⟩
    · rw [hwv', hwv, hfirst]
      simp [muOf, hkey, hA]
    · rw [hother' i (by omega) fun j' hj' => hne j' (List.mem_cons_of_mem _ hj'), hother i (hne j List.mem_cons_self) hi]
    · rcases List.mem_cons.1 hj' with rfl | hj'
      · obtain ⟨m, hm, he⟩ := List.mem_map.1 hmine
        exact List.mem_map.2 ⟨m, hmk' m hm, by rw [he, hseat, hfirst]⟩
      · exact hmine' j' hj'
    · rcases List.mem_cons.1 hj' with rfl | hj'
      · refine ⟨s.runs.length, e, ?_, by rw [hes, hseat], by rw [hed, hfirst, hdg], hel, ?_, hlog, by rw [hfl, hdg, hseat], hown,
          ⟨kw, hwt' _ hkw (by omega)⟩, fun d hd => List.map_subset _ hsub' (hds d (by rwa [hfirst, hdg])), by rwa [hdg, hseat] at hsh⟩
        · have := hother' s.runs.length (by omega) hkeepn
          rwa [he] at this
        · obtain ⟨m, hm, hme⟩ := List.mem_map.1 hem
          exact List.mem_map.2 ⟨m, hmk' m hm, by rw [hme, hseat]⟩
      · exact hruns' j' hj'
end MoulinHelped.Fast.Witness.Walks

import MoulinHelped.Proof.Correct.Top
import MoulinHelped.Witness.Correct.Fast
import MoulinHelped.Witness.Fast.ReadyDuoC
import MoulinHelped.Witness.Spec.SumsOpen
import MoulinHelped.Witness.Fast.VerPlain
open Common Moulin MoulinMajority MoulinHelped.SumsOpen MoulinHelped.Witness
noncomputable section
namespace MoulinHelped.Fast.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open MoulinHelped.Witness (hon CalmC HalfC numberedC own' L D rid₀ passedAfter enterAll keepB entryAt lq lateAt lateView lrun Dl LHalf batchQ PathN lateHeard runAt)
open MoulinHelped.Witness.More (Plain zeroSign)
open Moulin.Proof.Box (Ora X)
open MoulinHelped.SumsOpen
variable {G : Setup}

theorem trace_after {g : Oracles} {w : World G} {s s' : State G} {x : OnlineMove G} {y : x.Reply}
    (h : (y, s') ∈ (fixed g (State.answer realHooks x s)).support) (l : List (Note G)) {u} (hu : notes s s' (.online x) y = u) :
    Trace g ((w, s), l) ((w, s'), u ++ l) := by
  have m := after_mem' g w s false x y s' h
  rw [show step Task.plan (at' Task.plan g) (.online x) (w, s, false) = _ from Correct.loose_step (.online x) (w, s)] at m
  obtain ⟨⟨r, w₁, s₁⟩, hr, e⟩ := (PMF.mem_support_map_iff ..).1 m
  cases e; exact .single ⟨.online x, _, hr, hu ▸ rfl⟩
theorem path_trace {g : Oracles} {z z' : Play G} {xs} (h : Witness.Path Task.plan g z xs z') (hz : z.2.2 = false) (l : List (Note G)) :
    ∃ u, Trace g ((z.1, z.2.1), l) ((z'.1, z'.2.1), u ++ l) := by
  induction h generalizing l with
  | nil z => exact ⟨[], .refl⟩
  | cons x z r y xs z' m _ ih =>
    obtain ⟨w, s, b⟩ := z
    cases hz
    obtain ⟨⟨r₁, w₁, s₁⟩, hr, e⟩ := (PMF.mem_support_map_iff ..).1 (Correct.loose_step (g := g) x (w, s) ▸ m :)
    cases e
    obtain ⟨u, hu⟩ := ih rfl (notes s s₁ x r₁ ++ l)
    exact ⟨u ++ notes s s₁ x r₁, List.append_assoc .. ▸ Relation.ReflTransGen.head ⟨x, r₁, hr, rfl⟩ hu⟩
theorem back_succ (a : OnlineRun G) (r y n) : back { heardRun a r with log := y :: (heardRun a r).log } (n + 1) = back a n := rfl
variable (g : Oracles) in
theorem keeper_notes (hH : ∀ y, g (Ora.h y) = Chain.full) (w : World G) (b : Bool) (s : State G) (c : ℕ) (a : OnlineRun G)
    (hc : s.runs[c]? = some a) (pool : ReadyBatch) (hk : a.result = some (some pool)) (msg : Bytes) (h0 : pool.image 0 ≠ none)
    (hmet : s.attemptsSpent + 1 ≤ G.maxAttempts) (hkeep : a.party ∈ a.transcript.task.signers) (hg : a.own.2 .macKeys = 0) (hp : a.own.2 .part = 0)
    (hnx : a.own.2 (.nonce 0) = 0) (rx : Vals) (hpad : ∀ v ∈ s.fast.pads, v.2 = 0) :
    ∃ xs s', Witness.Path Task.plan g (w, (s, b)) xs (w, (s', b)) ∧ s'.tags = s.tags ∧ s'.stored = s.stored ∧
      s'.reports = s.reports ∧ s'.sessions = (pool.key.keyNo, dOf a msg, msg, muOf g pool msg) :: s.sessions ∧
      s'.attemptsSpent ≤ s.attemptsSpent + 1 ∧ s'.runs.length = s.runs.length + 1 ∧ (∀ i, i ≠ c → i < s.runs.length → s'.runs[i]? = s.runs[i]?) ∧
      (∀ m ∈ s.fast.marks, m ∈ s'.fast.marks) ∧ (a.party, dOf a msg) ∈ s'.fast.marks.map (·.1) ∧
      (∀ v ∈ s'.fast.pads, v.2 = 0) ∧ (∀ x ∈ s.fast.waits, x.1 ≠ s.runs.length → x ∈ s'.fast.waits) ∧ s.fast.pads ⊆ s'.fast.pads ∧
      ∃ e, s'.runs[s.runs.length]? = some e ∧ e.party = a.party ∧
        e.transcript = ⟨a.transcript.task, ({} : Broadcast G) :: { sum := rx } :: ({} : Broadcast G) :: (dOf a msg).past⟩ ∧
        e.log.length = 4 ∧ (a.party, e.transcript) ∈ s'.fast.marks.map (·.1) ∧ e.log.map (·.2.sum) = [0, 0, v3Of g a pool msg, 0] ∧
        e.log.map (·.1) = flightsOf a.transcript.task a.party pool rx ∧ e.own = a.own ∧ (∃ k, (s.runs.length, k) ∈ s'.fast.waits) ∧
        (∀ d ∈ [dOf a msg, ⟨a.transcript.task, {} :: (dOf a msg).past⟩, ⟨a.transcript.task, { sum := rx } :: {} :: (dOf a msg).past⟩, e.transcript], d ∈ s'.fast.pads.map (·.1)) ∧
        ∃ e₁ e₂ e₃ e₄, ∀ l, Trace g ((w, s), l) ((w, s'),
          [⟨e, 0, 0, e₄⟩, ⟨back e 1, 0, 0, e₃⟩, ⟨back e 2, 0, v3Of g a pool msg, e₂⟩, ⟨back e 3, 0, 0, e₁⟩] ++ l) := by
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
    simp only [ch, chOf, pickAt, dif_pos (show 0 < 32 by norm_num), Hop.eval_each]
    cases tildes pool [0] r1.sum 0 with
    | none => rfl
    | some d => simp only [Option.elim, steer_const g hH, Option.map_some, Option.getD_some]
  have f5 : formedAt h4s (heardRun b3 r3) fShut 0 = 0 := formed_zero hp3' _ fShut (sentShut_zero _ _ _ _ _ _ _ sg sp
    (fun τ hτ => by rw [List.mem_singleton.1 (List.mem_of_mem_filter hτ)]; exact sn) hch)
  have msgs : [fShut.shown (formedAt h4s (heardRun b3 r3) fShut 0), fAcc.shown (formedAt h3s (heardRun b2 r2) fAcc 0),
      fGv.shown (formedAt h2s (heardRun b1 r1) fGv 0), fW.shown (formedAt o b0 fW 0)] = [0, 0, v3Of g a pool msg, 0] := by
    rw [f5, f4, f2, f3]
    simp [fShut, fAcc, fW, sentShut, sentAcc, sentW, briefSent]
    refine ⟨?_, ?_, rfl, ?_⟩ <;> funext k <;> simp [cut] <;> rfl
  refine ⟨_, s4, path_append g (path_one g (after_mem' g w s b _ _ s1 h1)) (path_append g
    (path_one g (after_mem' g w s1 b _ _ s2 h2)) (path_append g (path_one g (after_mem' g w s2 b _ _ s3 h3))
      (path_one g (after_mem' g w s3 b _ _ s4 h4)))), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, briefed_pads (s := h4s) hp3' n (heardRun b3 r3) fShut (fun _ _ => .fail) 0, ?_, ?_, ?_⟩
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
    · exact msgs
    · have e : ch = zeroPick := chOf_zero g hH _ _ _ _ _
      have e' : live = [0] := by simp [live, e, zeroPick]
      show [sentShut t j ch live rx 0, sentAcc t j ch live rx, sentGv t pool.maskedKey ch [0] live 0, fW] = _
      rw [e', e]; rfl
    · simp [s4, h4s, s3, h3s, s2, h2s, s1, briefed, heard, heardRun, b3, b2, b1, b0, dOf, shortRun, r1, r2, t]
    · simp only [List.cons.injEq, and_true] at msgs
      have hb4 := briefed_at h4s n (heardRun b3 r3) fShut (fun _ _ => .fail) 0 hn4
      have one {s₁ : State G} {u u' : OnlineRun G} {v v' : Vals} (h : s₁.runs[n]? = some u) (hu : u' = u) (hv : v = v') :
          noteAt s₁ n 0 (.sent { sum := v }) = [⟨u', 0, v', s₁.last u⟩] := by
        simp only [noteAt, h, hu, hv, Option.map_some, Option.toList_some]
      refine ⟨_, _, _, _, fun l => (((trace_after (w := w) h1 l (one hb1 ?_ msgs.2.2.2)).trans (trace_after h2 _ (one hb2 ?_ msgs.2.2.1))).trans
        (trace_after h3 _ (one hb3 ?_ msgs.2.1))).trans (trace_after h4 _ (one hb4 rfl msgs.1))⟩
      · exact (back_succ ..).trans ((back_succ ..).trans (back_succ ..))
      · exact (back_succ ..).trans (back_succ ..)
      · exact back_succ ..
/-- At a plain table with dithers 0 and streams 0 toward corrupt parties, the rounded sum and the mask are 0. -/
theorem public_beside {t : Task G} {T : Table G} {r N} {w : World G} (hC : ∀ j c, c ∈ G.corrupt → T j c = 0 ∧ T c j = 0) (hn : t.receivers = ∅) (hk : t.slots = 0)
    (hP : Plain T) (hw : w.Sane Task.plan) (hN : 3 ≤ N) (hj : ∀ j ∉ G.corrupt, runAt t T (fun _ => 0) r N j ∈ w.runs)
    (hT : w.tables.lookup (rid₀ t T (fun _ => 0) r) = some T) {d : Transcript G} (e : d = D t T (fun _ => 0) r N) (τ : ℕ) :
    Correct.roundedSum w d τ = 0 ∧ ∀ k, Correct.mask w d τ k = 0 := by
  subst e
  refine ⟨funext fun k => dy_zeroC hC hn hP hw hN hj hT rfl List.suffix_rfl _ hk, fun k => sum_eq_zero fun i _ => ?_⟩
  by_cases hi : i ∈ G.corrupt
  · cases h : w.peerRun (D t T (fun _ => 0) r N) i with
    | none => rfl
    | some a =>
      obtain ⟨ha, e, -⟩ := mate_spec h
      obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 ha
      exact absurd (e ▸ hi) (mem_sdiff.1 (hw.runs c a hc).task.2).2
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have ho : w.own (runAt t T (fun _ => 0) r (n + 1) i) = own' t T (fun _ => 0) i := by
    rw [← Witness.own_ge_twoC t T (fun _ => 0) r hC (n := n + 1) (by omega) i hk]
    simp only [World.own, Witness.ownT, Witness.runAt_dg, Witness.D_rid, Option.bind_some, hT, Option.getD_some]
  rw [More.mate_runAt hw hN (hj i hi) rfl List.suffix_rfl, Option.elim_some, ho, show (D t T (fun _ => 0) r (n + 1)).task = t from rfl, Plan.additiveShare,
    Plan.weightedMask, Plan.cx_plain hk, hP.kept, smul_zero, hP.pad]
  simp
attribute [local irreducible] pickOffset least
theorem signs_beside {G : Setup} (hD : Duo G) (room : 6 ≤ G.maxRuns ∧ 0 < G.maxKeys ∧ 0 < G.maxBatches ∧ 2 ≤ G.maxAttempts) (j₀ : Party G)
    (e₀ : j₀ ∉ G.corrupt ∧ G.point j₀ ∈ ({1, 2} : Finset ℕ))
    (hmk : (Task.keygen 0 : Task G).Ok) (hok' : ∀ key : KeyInfo, key.committee = 0 → (Task.batch (G.members 0) key sizeD : Task G).Ok)
    (j₁ i₀ : Party G) (hK : ∀ key : KeyInfo, (Task.batch (G.members 0) key sizeD : Task G).signers = {i₀, j₀}) (hC : G.corrupt = {i₀})
    (e₁ : j₁ ≠ i₀ ∧ j₁ ≠ j₀ ∧ i₀ ≠ j₀) : SumsOpen.Signs := by
  have hG := hD.1
  have on0 (j : Party G) : j ∈ G.members 0 := by rw [hD.2.2.1]; exact mem_univ j
  have hc3 : #(hon (Task.keygen 0 : Task G)) ≤ 3 := (card_le_univ _).trans (by rw [Fintype.card_fin, hD.2.1])
  have hneK : (hon (Task.keygen 0 : Task G)).Nonempty := ⟨j₀, mem_sdiff.2 ⟨on0 _, e₀.1⟩⟩
  set g := Chain.table
  have hH : ∀ y, g (Ora.h y) = Chain.full := fun _ => rfl
  obtain ⟨δ, hδ⟩ := exists_dith
  obtain ⟨T, hT⟩ := More.key_table hG (Task.keygen 0 : Task G) hmk rfl δ
  obtain ⟨n, key, w, s, ⟨xs, hp⟩, hk⟩ := key_reachedN hG (Task.keygen 0 : Task G) rfl hmk hneK (by omega) room.2.1 hδ hT
  obtain ⟨hst, ⟨u, hu⟩, hpass, hmet, hhome⟩ := start_of_keyed G g 0 _ T δ n key w s xs sizeD hG rfl room.2.2.1
    (by omega) hp hk
  have hneB : (hon (Task.batch (G.members 0) key sizeD : Task G)).Nonempty := hneK
  obtain ⟨ys, z₁, c, r, p, w', s', Dr, said, T', rr, N, x, hpN, hstep, hDt, hmet', hrecs, -, hword, ⟨pool, no, hno, hall⟩, ⟨hPl, hTC⟩, hN3, hruns, htab,
    hsuf, hx0, htold⟩ := batch_tied g hneB hG (hok' key hhome) rfl rfl hst (by rw [hhome]; exact hu) hpass
  set t : Task G := Task.batch (G.members 0) key sizeD with ht_def
  have hPall : PathN g Play.init (xs ++ ys ++ [.online (.next c r p)]) (w', (s', false)) :=
    PathN.append g (PathN.append g hp hpN)
      ⟨Path.single g hstep, fun x hx => by rw [List.mem_singleton.1 hx]; exact noWave_next _ _ _⟩
  have hinv0 : Approvals.Core.Inv ((Play.init : Play G).1, (Play.init : Play G).2.1) :=
    ⟨nofun, nofun, nofun, nofun, nofun, nofun, nofun, nofun, nofun⟩
  have hside : s'.fast = {} := side_pathN hG hPall hinv0 rfl
  have hwv0 : s'.sessions = [] := More.waves_pathN hG hPall hinv0
  have hmet0 : s'.attemptsSpent = 0 := hmet'.trans hmet
  have hhon : ∀ j ∉ G.corrupt, j ∈ hon t := fun j hj => mem_sdiff.2 ⟨on0 j, hj⟩
  have : Nonempty (OnlineRun G) := ⟨(hall j₀ (hhon _ e₀.1)).choose_spec.choose⟩
  choose! ci ai hci hseat hdg hkept hkey hA hi0 hg hnx hpt hnum hc0 hc1 using fun j (hj : j ∉ G.corrupt) => hall j (hhon j hj)
  replace hkey := hkey j₀; replace hA := hA j₀; replace hi0 := hi0 j₀
  have hkey := hkey e₀.1; have hA := hA e₀.1; have hi0 := hi0 e₀.1
  have okt := hok' key hhome
  have kp : t.signers = {i₀, j₀} := hK key
  have ci₀ : i₀ ∈ G.corrupt := hC ▸ mem_singleton_self _
  have n₁ : j₁ ∉ G.corrupt := by rw [hC]; simpa using e₁.1
  have sub := coreOf_subset t.parties t.f
  have nS {j} (hj : j ∈ coreOf t.parties t.f) : j ∉ G.corrupt := (mem_sdiff.1 (sub hj)).2
  let thr : OutputShares := MoulinMajority.through G.point (coreOf t.parties t.f) (fun j => (ai j).own.2) (G.point i₀)
  let E : Party G → OutputShares := fun j => if j ∈ G.corrupt then fun x => if x = .part ∨ x = .pad then 0 else thr x else (ai j).own.2
  have Eh {j} (hj : j ∉ G.corrupt) : E j = (ai j).own.2 := if_neg hj
  have Eb (x) (h : x ≠ .part ∧ x ≠ .pad) : E i₀ x = thr x := by simp only [E, if_pos ci₀, h.1, h.2, or_self, if_false]
  have Ep : E i₀ .part = 0 ∧ E i₀ .pad = 0 := by simp [E, ci₀]
  have tz (x) (h : ∀ j ∉ G.corrupt, (ai j).own.2 x = 0) : thr x = 0 := by
    simp only [thr, MoulinMajority.through, Finset.sum_apply, Pi.smul_apply]
    exact sum_eq_zero fun j hj => by rw [h j (nS hj), smul_zero]
  have Eg : E i₀ .macKeys = 0 := (Eb .macKeys ⟨nofun, nofun⟩).trans (tz _ hg)
  have En : E i₀ (.nonce 0) = 0 := (Eb (.nonce 0) ⟨nofun, nofun⟩).trans (tz _ hnx)
  have Ec (j) : (E j (.noise 0) 0).1 = ((2 ^ 41 : ℕ) : Fp) := by
    by_cases c : j ∈ G.corrupt
    · obtain rfl : j = i₀ := by simpa [hC] using c
      have one := congrArg Prod.fst (through_curve (x := G.point) (s := coreOf t.parties t.f) (V := Twin)
        ((old_injOn hG okt).mono fun j hj => (mem_sdiff.1 (sub hj)).1) (fun a _ => (point_le hG a).2)
        (f := 0) (by rw [coreOf_card (honest_more hG okt rfl)]; omega) (fun _ => 1) (G.point j))
      simp only [MoulinMajority.through, curve, zero_add, range_one, sum_singleton, pow_zero, smul_eq_mul, mul_one, Prod.fst_sum, Prod.fst_one] at one
      rw [Eb (.noise 0) ⟨nofun, nofun⟩]
      simp only [thr, MoulinMajority.through, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Prod.fst_sum, Prod.fst_mul]
      rw [sum_congr rfl fun i hi => by rw [hc0 i (nS hi)], ← sum_mul, one, one_mul]
    · rw [Eh c]; exact hc0 j c
  let fGv : Outgoing G OutputShares := sentGv t pool.maskedKey zeroPick [0] [0] 0
  set v3 : Party G → Vals := fun j => fGv.shown (fGv.body (additiveShares t j (E j))).sum with hv3
  set rx : Vals := ∑ j ∈ t.signers, v3 j with hrx
  obtain ⟨zs, s'', hpw, htag, hrec, hrep, hwv, -, -, hother, -, -, hpz, -, -, e, he, hes, hed, hel, -, hlog, hfl, hown, ⟨kw, hkw⟩, -, q₁, q₂, q₃, q₄, tr⟩ :=
    keeper_notes g hH w' false s' (ci j₀) (ai j₀) (hci j₀ e₀.1) pool (hkept j₀ e₀.1) [] hi0 (by omega)
      (by rw [hdg j₀ e₀.1, hseat j₀ e₀.1, hDt, kp]; simp) (hg j₀ e₀.1) (hpt j₀ e₀.1) (hnx j₀ e₀.1) rx (by rw [hside]; nofun)
  have hfirst : dOf (ai j₀) [] = firstDg Dr [] := by simp [dOf, shortRun, firstDg, hdg j₀ e₀.1]
  have l0 : [0].filter (zeroPick · ≠ none) = [0] := List.filter_cons_of_pos (by simp [zeroPick])
  have v30 : v3Of g (ai j₀) pool [] = v3 j₀ := by
    simp only [hv3, v3Of, chOf_zero g hH, hdg j₀ e₀.1, hDt, hseat j₀ e₀.1, Eh e₀.1, l0]; rfl
  obtain ⟨nl, tr₀⟩ := path_trace hPall.1 rfl []
  have stay (j) (hj : j ∉ G.corrupt) (ne : j ≠ j₀) : ai j ∈ s''.runs := by
    have hne : ci j ≠ ci j₀ := fun e => ne (by
      have h1 := hci j hj; rw [e, hci j₀ e₀.1] at h1; rw [← hseat j hj, ← Option.some.inj h1, hseat j₀ e₀.1])
    have hr := hother (ci j) hne (List.getElem?_eq_some_iff.1 (hci j hj)).1
    rw [hci j hj] at hr; exact List.mem_of_getElem? hr
  have hreach' : Witness.Reached g (w', (s', false)) := ⟨_, hPall.1⟩
  have hsane : w'.Sane Task.plan := More.sane_reached hG hreach'
  have hdt : (firstDg Dr []).task = t := hDt
  obtain ⟨κ, hκ, hκx⟩ := htold j₀ (hhon _ e₀.1)
  let a := runAt t T' (fun _ => 0) rr N j₀
  have adg : a.transcript = D t T' (fun _ => 0) rr N := runAt_dg ..
  obtain ⟨m, hm⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  have arid : a.transcript.sid = some (rid₀ t T' (fun _ => 0) rr) := by rw [adg, hm]; exact D_rid ..
  let b : Phase G := ⟨⟨no, key, firstDg Dr [], 0, κ.revealed, 0, {}, { sum := rx }, {}, fun _ => 0, v3, fun _ => 0, fun _ => 0, 0, 0, 0, 0⟩, 0, 0, 0, 0⟩
  obtain ⟨ca, hca⟩ := List.getElem?_of_mem (hruns j₀ (hhon _ e₀.1))
  have four : 4 ≤ N := by
    have := (Later.kept_long hG (hsane.runs ca a hca) hκ).2.1 (by rw [adg]; rfl)
    rwa [adg, D, List.length_reverse, L_length] at this
  have word : (b.phase.d.reply 4).word = 0 := by
    obtain ⟨l, e⟩ := hsuf.trans (List.suffix_cons ({ request := ([0], []), fast := true } : Broadcast G) _)
    have e' : b.phase.d.past = l ++ (L t T' (fun _ => 0) rr N).reverse := e.symm
    rw [Transcript.reply, e', List.reverse_append, List.reverse_reverse, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by rw [L_length]; omega), List.getElem?_eq_getElem (by rw [L_length]; omega), Option.getD_some]
    exact words_of hword _ _ _ _ (List.getElem_mem _)
  have img : b.phase.image 0 0 = 0 := funext fun k => by
    simp only [Correct.Phase.image, word, show b.phase.told 0 = some x from hκx, Option.getD_some, More.rounded_zero _ hx0, Pi.zero_apply,
      Prod.snd_zero, zero_add]
    simp [Common.image, Chain.app_zero, modq]
  have dig : b.phase.digits 0 0 = some (enc' 14 0) := by
    show some (enc' 14 fun k => ((0 : Vals) (1536 * 0 + k)).2 + b.phase.image 0 0 k) = _
    rw [img]; exact congrArg (some ∘ enc' 14) (funext fun k => add_zero _)
  have pk : Correct.picksAt g b.phase 0 = some ⟨least b.phase.d.task.row 0 (enc' 14 0) 0, take 48 Chain.full, 0⟩ := by
    simp only [Correct.picksAt, Ask.ans]
    rw [if_pos (by omega), show g (.a b.phase.key.rho) = (0 : Mat) from rfl, dig, Option.bind_some, Up.Table.pick]
    simp only [hH, Chain.ball_full, Chain.first_zero, Option.map_some]
  have tk : b.phase.taken (Correct.picksAt g b.phase) = [0] := by
    have l : b.phase.attempts.filter (Correct.picksAt g b.phase · ≠ none) = [0] := List.filter_cons_of_pos (by simp [pk])
    rw [Correct.Phase.taken, l]; exact List.filter_cons_of_pos (decide_eq_true rfl)
  have gv : (rx 0).1 = ((2 ^ 41 : ℕ) : Fp) := by
    have one := congrArg Prod.fst (sum_weightIn_deg (g := fun _ => (1 : Twin)) hG ((Task.keepers_old t).trans okt.1) (keepers_card hG okt rfl).2.1
      ⟨fun m => if m = 0 then 1 else 0, fun e => by simp [curve]⟩)
    simp only [smul_eq_mul, mul_one, Prod.fst_sum, Prod.fst_one] at one
    have hX := Ec
    generalize ((2 ^ 41 : ℕ) : Fp) = X at hX ⊢
    rw [hrx, Finset.sum_apply, Prod.fst_sum, ← one_mul X, ← one, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    have := gv_zero t pool.maskedKey 0 (additiveShares t j (E j))
    simp only [l0] at this
    rw [hv3]; dsimp only; rw [this, ← hX j, additiveShares, if_neg (show Output.noise 0 ≠ .part from nofun)]; rfl
  have H : b.Completed ([⟨e, 0, 0, q₄⟩, ⟨back e 1, 0, 0, q₃⟩, ⟨back e 2, 0, v3Of g (ai j₀) pool [], q₂⟩, ⟨back e 3, 0, 0, q₁⟩] ++ (nl ++ []))
      (w', s'') 0 (Correct.picksAt g b.phase) a E := by
    have only {i} (hi : i ∈ G.corrupt) : i = i₀ := by simpa [hC] using hi
    refine ⟨⟨⟨by rw [adg]; exact hdt, _, _, hdt⟩, ⟨j₀, ?_⟩, ⟨hruns j₀ (hhon _ e₀.1), by rw [arid]; rfl, by rw [arid]; exact hno, κ, hκ, rfl⟩,
      by rw [show b.phase.τ = 0 from rfl, img, Chain.app_zero]; exact (add_zero _).symm⟩,
      fun j hj => ?_, fun j hj => ?_, ⟨fun j hj x hx => ?_, ⟨ai j₁, stay j₁ n₁ e₁.2.1, hnum j₁ n₁, pool, hkept j₁ n₁, fun j hj => ?_⟩, ?_⟩,
      by simp [b], ⟨by simp [b], by show rx = _ + 0; rw [hdt, add_zero], by simp [b]⟩, ?_⟩
    · exact hrep ▸ reports_path (Path.append _ hpN.1 (Path.single g hstep)) _
        (hk.holds.2.1 j₀ (mem_sdiff.2 ⟨by rw [hhome]; exact on0 _, e₀.1⟩))
    · obtain rfl : j₀ = j := by
        have h := mem_sdiff.1 hj
        have h1 : j ∈ t.signers := hdt ▸ h.1
        rw [kp, mem_insert, mem_singleton] at h1
        exact (h1.resolve_left fun e => h.2 (e ▸ ci₀)).symm
      obtain ⟨y₄, y₃, y₂, y₁, lg⟩ : ∃ y₄ y₃ y₂ y₁, e.log = [y₄, y₃, y₂, y₁] := match e.log, hel with | [_, _, _, _], _ => ⟨_, _, _, _, rfl⟩
      rw [lg] at hfl
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true, flightsOf, hdg j₀ e₀.1, hDt, hseat j₀ e₀.1] at hfl
      have hub : b.coordinator E = 0 := funext fun x => by
        unfold Correct.FastPhase.coordinator; split_ifs
        · refine sum_eq_zero fun j _ => ?_
          by_cases c : j ∈ G.corrupt
          exacts [only c ▸ Ep.1, Eh c ▸ hpt j c]
        · rfl
      refine ⟨_, e, kw, he, hkw, hes.trans (hseat j₀ e₀.1), hown.trans (Prod.ext (hnum j₀ e₀.1) (Eh e₀.1).symm),
        by rw [hed, hfirst, hdg j₀ e₀.1]; rfl, y₁, y₂, y₃, y₄, q₁, q₂, q₃, q₄, lg, v30 ▸ List.sublist_append_left .., ?_, fun i hi => ?_⟩
      · simp only [List.map_cons, List.map_nil, hub, hfl.1, hfl.2.1, hfl.2.2.1, hfl.2.2.2, (lin_sentW (G := G) _ _ _).map_zero,
          (lin_sentGv _ _ _ _ _ _).map_zero, (lin_sentAcc _ _ _ _ _).map_zero]
        rw [sentShut_zero _ j₀ _ [0] rx 0 0 rfl rfl (fun _ _ => rfl) fun τ hτ => by rw [List.mem_singleton.1 hτ]; rfl]
      · obtain rfl := only (mem_inter.1 hi).2
        have sg := shares_zero t i Eg; have sp := shares_zero t i Ep.1; have sn := shares_zero t i En
        have one {P : ℕ → Prop} (h : P 0) : ∀ τ ∈ [0], P τ := fun τ hτ => List.mem_singleton.1 hτ ▸ h
        simp only [hfl.1, hfl.2.1, hfl.2.2.1, hfl.2.2.2, show b.d.task = t from hdt, show b.x₁ = 0 from rfl, show b.x₂ = 0 from rfl,
          show b.x₃ = 0 from rfl, show b.x₄ = 0 from rfl, Pi.zero_apply, add_zero, sentW_zero _ _ _ _ (one sn), sentAcc_zero _ _ _ _ _ _ sg sp,
          sentShut_zero t j₀ zeroPick [0] rx 0 _ sg sp (one sn) (one rfl)]
        refine ⟨?_, rfl, ?_, fun k => ⟨rfl, fun _ => rfl⟩⟩ <;> funext k <;> simp [b, sentW, sentShut, briefSent, cut] <;> rfl
    · have h := mem_sdiff.1 hj
      exact ⟨ai j, stay j h.2 fun e => (mem_sdiff.1 h.1).2 (hdt ▸ kp ▸ e ▸ by simp), hseat j h.2, Prod.ext (hnum j h.2) (Eh h.2).symm, pool, hkept j h.2⟩
    · obtain rfl := only (mem_inter.1 hj).2
      rw [Eb x (by rcases hx with rfl | rfl | ⟨τ, rfl | rfl | rfl⟩ <;> exact ⟨nofun, nofun⟩), show b.d.task = t from hdt]
      exact congrFun (sum_congr rfl fun i hi => by rw [Eh (nS hi)]; rfl) x
    · obtain rfl := only (mem_inter.1 hj).2
      simp only [depositShare, deposited_zero pool Eg, smul_zero, Ep.1, Ep.2, add_zero]
      funext k; simp [cut]; rfl
    · rw [sum_eq_zero fun j hj => by rw [only (mem_inter.1 hj).2]; exact Ep.2, eq_comm, neg_eq_zero]
      refine sum_eq_zero fun j hj => ?_
      have c := (mem_sdiff.1 hj).2
      have ho : w'.own (runAt t T' (fun _ => 0) rr N j) = own' t T' (fun _ => 0) j := by
        rw [← own_ge_twoC t T' (fun _ => 0) rr hTC (n := N) (by omega) j rfl, hm]
        simp only [World.own, ownT, runAt_dg, D_rid, Option.bind_some, htab, Option.getD_some]
      rw [More.mate_runAt hsane hN3 (hruns j (hhon j c)) (by rw [adg]; rfl) (by rw [adg]), Option.elim_some, ho, padOver,
        if_pos (mem_insert_self ..)]
      refine sum_eq_zero fun i hi => ?_
      have ci : i ∈ G.corrupt := (mem_inter.1 ((mem_insert.1 (mem_erase.1 hi).2).resolve_left (mem_erase.1 hi).1)).2
      simp only [own', ownOf, (hTC j i ci).1, (hTC j i ci).2, Pi.zero_apply, Witness.nth_zero', neg_zero, ite_self]
    · have ha : Admitted t.row ((2 ^ 41 : ℕ) : Fp) 0 := by
        have := Chain.accepts0 (G.params t.committee)
        rwa [Accepts, ZMod.val_zero, Nat.zero_div] at this
      have tot (k) : (secretOf t.parties t.f E (.noise 0) (1 + k)).1 = hotOf 0 k := by
        obtain ⟨h1, h2, h3⟩ := Correct.total_fst hG okt rfl E (.noise 0) (1 + k)
        rw [h1, sum_congr rfl fun j hj => by rw [Eh (mem_sdiff.1 (h3 hj)).2, hc1 j (mem_sdiff.1 (h3 hj)).2], ← sum_mul, h2, one_mul]
      show ∑ j ∈ range 120 with Admitted (firstDg Dr []).task.row (rx ((b.phase.taken _).idxOf 0)).1 j,
        (secretOf (firstDg Dr []).task.parties (firstDg Dr []).task.f _ (.noise 0) (1 + j)).1 = 1
      rw [tk, hdt, show [0].idxOf 0 = 0 from rfl, gv, sum_congr rfl fun j _ => tot j, sum_eq_single 0]
      · simp [hotOf]
      · intro j _ h; simp [hotOf, Ne.symm h]
      · intro h; exact absurd (mem_filter.2 ⟨by simp, ha⟩) h
  refine ⟨G, g, ((w', s''), _), b, hG, tr₀.trans (tr _), ⟨i₀, mem_inter.2 ⟨hdt ▸ kp ▸ mem_insert_self .., ci₀⟩⟩, ?_⟩
  rw [Correct.fails_eq, show b.phase.τ = 0 from rfl, pk, show g (.a b.phase.key.rho) = (0 : Mat) from rfl, dig]
  dsimp only
  have acc : Correct.Accepted g (b.phase.key.pk 0) b.phase.msg (Correct.assemble (b.phase.key.pk 0) (enc' 14 0)
      ⟨least b.phase.d.task.row 0 (enc' 14 0) 0, take 48 Chain.full, 0⟩ (b.phase.z (Correct.picksAt g b.phase)
        ⟨least b.phase.d.task.row 0 (enc' 14 0) 0, take 48 Chain.full, 0⟩)) :=
    More.accepted_zero _ _ _ _ fun k => by
      show (((∑ j ∈ (firstDg Dr []).task.signers, (0 : Vals) + 0 : Vals) _).1.val : Fq) + Correct.offset _ k + 0 = _
      simp
  rw [Up.fixed_bind, show fixed g _ = _ from acc, PMF.pure_bind, Up.fixed_pure]
  exact congrArg PMF.pure (decide_eq_true ⟨by rw [tk]; simp, a, _, H, not_not.2 ⟨trivial,
    More.public_zero rfl (public_beside hTC rfl rfl hPl hsane hN3 (fun j c => hruns j (hhon j c)) htab adg 0) fun k => by
      obtain ⟨h1, -, h3⟩ := Correct.total_fst hG okt rfl E (.nonce 0) k
      rw [Correct.Phase.x, show b.phase.d.task = t from hdt, show b.phase.τ = 0 from rfl, h1]
      exact sum_eq_zero fun j hj => by rw [Eh (mem_sdiff.1 (h3 hj)).2, hnx j (mem_sdiff.1 (h3 hj)).2]; exact mul_zero _⟩⟩)
theorem _root_.MoulinHelped.SumsOpen.signs : SumsOpen.Signs :=
  signs_beside duoC_duo (by decide) ⟨1, by decide⟩ (by decide) mkC_ok duoC_tb_ok ⟨2, by decide⟩ ⟨0, by decide⟩
    (fun key => by simp only [Task.signers, Task.parties, duoC_on0]; decide) rfl (by decide)
end MoulinHelped.Fast.Witness

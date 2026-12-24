import MoulinHelped.Witness.Fast.VerField
import MoulinHelped.Witness.Fast.VerWave
open Common.Hop MoulinMajority
noncomputable section
namespace MoulinHelped.Fast.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} (g : Oracles)

theorem heard_pads (s : State G) (c : ℕ) (a : OnlineRun G) (r : Broadcast G) : (heard s c a r).fast.pads = s.fast.pads := rfl
theorem opened_pads (s : State G) (c : ℕ) (a : OnlineRun G) (pool : ReadyBatch) (ts : List ℕ) (msg : Bytes) :
    (opened g s c a pool ts msg).fast.pads = s.fast.pads := rfl

def v3Of (a : OnlineRun G) (pool : ReadyBatch) (msg : Bytes) : Vals :=
  let ch := chOf (pickAt g a.transcript.task.row pool.A (muOf g pool msg) (tildes pool [0] ({} : Broadcast G).sum))
  let f := sentGv a.transcript.task pool.maskedKey ch [0] ([0].filter (ch · ≠ none)) ({} : Broadcast G).sum
  f.shown ((f.body (additiveShares a.transcript.task a.party a.own.2)).sum)

def zeroPick : ℕ → Option Shared.Gauss.Chal := fun τ => if τ = 0 then some 0 else none
attribute [local irreducible] pickOffset least in
theorem chOf_zero (hH : ∀ y, g (Ora.h y) = Chain.full) (r : Row) (A : Mat) (mu : Bytes) (p : ReadyBatch) (w : Vals) :
    chOf (pickAt g r A mu (tildes p [0] w)) = zeroPick := by
  funext τ
  by_cases h0 : τ = 0
  · subst h0
    obtain ⟨d, hd⟩ : ∃ d, tildes p [0] w 0 = some d := ⟨_, rfl⟩
    simp only [chOf, pickAt, zeroPick, dif_pos (show 0 < 32 by norm_num), eval_each, hd, Option.elim, steer_const g hH,
      Option.map_some, if_true]
  · have hd : tildes p [0] w τ = none := by
      simp only [tildes, Option.map_eq_none_iff, List.idxOf?_eq_none_iff, List.mem_singleton]; exact h0
    simp only [chOf, pickAt, zeroPick, if_neg h0]
    split_ifs
    · simp only [eval_each, hd, Option.elim, eval_pure, Option.map_none]
    · rfl
def flightsOf (t : Task G) (j : Party G) (pool : ReadyBatch) (rx : Vals) : List (Outgoing G OutputShares) :=
  [sentShut t j zeroPick [0] rx 0, sentAcc t j zeroPick [0] rx, sentGv t pool.maskedKey zeroPick [0] [0] 0, sentW pool.A [0] (pool.on [0])]

theorem keeper_waveV (hH : ∀ y, g (Ora.h y) = Chain.full) (w : World G) (b : Bool) (s : State G) (c : ℕ) (a : OnlineRun G)
    (hc : s.runs[c]? = some a) (pool : ReadyBatch) (hk : a.result = some (some pool)) (msg : Bytes) (h0 : pool.image 0 ≠ none)
    (hmet : s.attemptsSpent + 1 ≤ G.maxAttempts) (hkeep : a.party ∈ a.transcript.task.signers) (hg : a.own.2 .macKeys = 0) (hp : a.own.2 .part = 0)
    (hnx : a.own.2 (.nonce 0) = 0) (rx : Vals) (hpad : ∀ v ∈ s.fast.pads, v.2 = 0) :
    ∃ xs s', Witness.Path Task.plan g (w, (s, b)) xs (w, (s', b)) ∧ s'.tags = s.tags ∧ s'.stored = s.stored ∧
      s'.reports = s.reports ∧ s'.sessions = (pool.key.keyNo, dOf a msg, msg, muOf g pool msg) :: s.sessions ∧
      s'.attemptsSpent ≤ s.attemptsSpent + 1 ∧ s'.runs.length = s.runs.length + 1 ∧ (∀ i, i ≠ c → i < s.runs.length → s'.runs[i]? = s.runs[i]?) ∧
      (∀ m ∈ s.fast.marks, m ∈ s'.fast.marks) ∧ (a.party, dOf a msg) ∈ s'.fast.marks.map (·.1) ∧
      (∀ v ∈ s'.fast.pads, v.2 = 0) ∧
      ∃ e, s'.runs[s.runs.length]? = some e ∧ e.party = a.party ∧
        e.transcript = ⟨a.transcript.task, ({} : Broadcast G) :: { sum := rx } :: ({} : Broadcast G) :: (dOf a msg).past⟩ ∧
        e.log.length = 4 ∧ (a.party, e.transcript) ∈ s'.fast.marks.map (·.1) ∧ e.log.map (·.2.sum) = [0, 0, v3Of g a pool msg, 0] ∧
        e.log.map (·.1) = flightsOf a.transcript.task a.party pool rx ∧ e.own = a.own := by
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
  refine ⟨_, s4, path_append g (path_one g (after_mem' g w s b _ _ s1 h1)) (path_append g
    (path_one g (after_mem' g w s1 b _ _ s2 h2)) (path_append g (path_one g (after_mem' g w s2 b _ _ s3 h3))
      (path_one g (after_mem' g w s3 b _ _ s4 h4)))), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, briefed_pads (s := h4s) hp3' n (heardRun b3 r3) fShut (fun _ _ => .fail) 0, ?_⟩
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
  · refine ⟨{ heardRun b3 r3 with log := (fShut, { sum := fShut.shown (formedAt h4s (heardRun b3 r3) fShut 0) }) :: (heardRun b3 r3).log },
      briefed_at h4s n (heardRun b3 r3) fShut _ 0 hn4, rfl, ?_, ?_, ?_, ?_, ?_, rfl⟩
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
end MoulinHelped.Fast.Witness

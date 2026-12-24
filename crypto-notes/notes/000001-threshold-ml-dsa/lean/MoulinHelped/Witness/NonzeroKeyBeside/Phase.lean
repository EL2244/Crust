import MoulinHelped.Witness.NonzeroKeyFast.Phase
import MoulinHelped.Witness.SumsOpen
/-! # The four messages of an honest signer under a named vector, with their notes -/
open Shared.Gauss MoulinMajority MoulinHelped.Witness
noncomputable section
namespace MoulinHelped.Fast.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common MoulinHelped.SumsOpen
open Moulin.Proof.Box (Ora X)
variable {G : Setup} (g : Oracles)

attribute [local irreducible] pickOffset least
theorem onward_gvx (s : State G) (c : ℕ) (a : OnlineRun G) (hc : s.runs[c]? = some a) (t : Task G) (i : Party G) (pool : ReadyBatch)
    (mu : Bytes) (hk : s.fast.waits.lookup c = some (afterW t i pool [0] mu)) (r : Broadcast G) (x : Vals) {ch : ℕ → Option Chal}
    (hch : chOf (pickAt g t.row pool.A mu (tildes pool [0] r.sum)) = ch) (hl : [0].filter (ch · ≠ none) = [0]) :
    let f := sentGv t pool.maskedKey ch [0] [0] r.sum; let h := heard s c a r
    ((.sent { sum := f.shown (formedAt h (heardRun a r) f x) } : Response G),
      briefed h c (heardRun a r) f (fun r' _ => shortAcc t i ch [0] r'.sum) x) ∈ (fixed g (State.answer realHooks (.fastNext c r x) s)).support := by
  intro f h
  rw [onward_eq g s c a hc _ hk r x]
  show _ ∈ (fixed g (State.fastSettle realHooks c x (shortGv t i pool [0] mu r.sum) h)).support
  unfold shortGv
  rw [brief_picks g h c (heardRun a r) (heard_at s c a hc r)]
  subst hch
  have hl' : ([0].filter fun τ => (pickAt g t.row pool.A mu (tildes pool [0] r.sum) τ).map (·.c) ≠ none) = [0] := hl
  dsimp only
  rw [hl', if_pos (List.cons_ne_nil _ _)]
  exact brief_fly g h c (heardRun a r) (heard_at s c a hc r) f _ x trivial

/-- The message of the round f on the shares K under the named vector x. -/
def under (f : Outgoing G OutputShares) (K : OutputShares) (x : Vals) : Vals := f.shown ((f.body K).sum + x)
theorem signer_notes (pool : ReadyBatch) (msg : Bytes) {ch : ℕ → Option Chal} (rw' rx ry x : Vals) (w : World G) (b : Bool) (s : State G) (c : ℕ)
    (a : OnlineRun G) (hc : s.runs[c]? = some a)
    (hk : a.result = some (some pool)) (h0 : pool.image 0 ≠ none) (hmet : s.attemptsSpent + 1 ≤ G.maxAttempts) (hkeep : a.party ∈ a.transcript.task.signers)
    (hch : chOf (pickAt g a.transcript.task.row pool.A (muOf g pool msg) (tildes pool [0] rw')) = ch) (hl : [0].filter (ch · ≠ none) = [0])
    (hT : ∀ k, ownAt a.transcript.task a.party [0] k →
      (ry k).2 + (((sentAcc a.transcript.task a.party ch [0] rx).body (additiveShares a.transcript.task a.party a.own.2)).sum k + x k).2 = 0)
    (hpad : ∀ v ∈ s.fast.pads, v.2 = 0) : let t := a.transcript.task; let K := additiveShares t a.party a.own.2
    ∃ xs s', Witness.Path Task.plan g (w, (s, b)) xs (w, (s', b)) ∧ (∀ i, i ≠ c → i < s.runs.length → s'.runs[i]? = s.runs[i]?) ∧
      ∃ e, s'.runs[s.runs.length]? = some e ∧ e.party = a.party ∧
        e.transcript = ⟨t, { sum := ry } :: { sum := rx } :: { sum := rw' } :: (firstDg a.transcript msg).past⟩ ∧
        e.log.map (·.1) = flightsAt t a.party pool ch rw' rx ry ∧ e.own = a.own ∧ (∃ k, (s.runs.length, k) ∈ s'.fast.waits) ∧
        ∃ e₁ e₂ e₃ e₄, Note.Formed ⟨e, x, under (sentShut t a.party ch [0] rx ry) K x, e₄⟩ ∧ ∀ l, Trace g ((w, s), l) ((w, s'), [⟨e, x, under (sentShut t a.party ch [0] rx ry) K x, e₄⟩,
          ⟨back e 1, x, under (sentAcc t a.party ch [0] rx) K x, e₃⟩, ⟨back e 2, x, under (sentGv t pool.maskedKey ch [0] [0] rw') K x, e₂⟩,
          ⟨back e 3, x, under (sentW (G := G) pool.A [0] (pool.on [0])) K x, e₁⟩] ++ l) := by
  dsimp only
  have hlt : c < s.runs.length := by rcases List.getElem?_eq_some_iff.1 hc with ⟨h, -⟩; exact h
  set n := s.runs.length with hn
  set mu := muOf g pool msg
  set t := a.transcript.task
  set j := a.party
  have hts : [0] ≠ [] ∧ [0].Pairwise (· < ·) ∧ (∀ τ ∈ [0], pool.image τ ≠ none) ∧
      s.attemptsSpent + (if t.IsSpender j then [0].length else 0) ≤ G.maxAttempts ∧ j ∈ t.signers :=
    ⟨List.cons_ne_nil _ _, List.pairwise_singleton _ _, by simpa using h0, by split_ifs <;> simp <;> omega, hkeep⟩
  set o := opened g s c a pool [0] msg with ho
  have hpo : ∀ v ∈ o.fast.pads, v.2 = 0 := by rw [opened_pads]; exact hpad
  set fW := sentW (G := G) pool.A [0] (pool.on [0])
  set b0 := shortRun a [0] msg
  set s1 := briefed o n b0 fW (afterW t j pool [0] mu) x with hs1
  have h1 := brief_open g s c a hc pool hk [0] msg x hts
  have ho_len : o.runs.length = n + 1 := by simp [o, opened, List.length_set, n]
  have hon : n < o.runs.length := by omega
  set b1 := { b0 with log := (fW, { sum := fW.shown (formedAt o b0 fW x) }) :: b0.log }
  have hb1 : s1.runs[n]? = some b1 := briefed_at o n b0 fW _ x hon
  have hp1 : ∀ v ∈ s1.fast.pads, v.2 = 0 := briefed_pads hpo n b0 fW (afterW t j pool [0] mu) x
  set r1 : Broadcast G := { sum := rw' }
  set r2 : Broadcast G := { sum := rx }
  set r3 : Broadcast G := { sum := ry }
  set fGv := sentGv t pool.maskedKey ch [0] [0] r1.sum
  set h2s := heard s1 n b1 r1
  set s2 := briefed h2s n (heardRun b1 r1) fGv (fun r' _ => shortAcc t j ch [0] r'.sum) x
  have h2 := onward_gvx g s1 n b1 hb1 t j pool mu (briefed_waits ..) r1 x hch hl
  have hn2 : n < h2s.runs.length := by simp [h2s, s1, ho_len]
  set b2 := { heardRun b1 r1 with log := (fGv, { sum := fGv.shown (formedAt h2s (heardRun b1 r1) fGv x) }) :: (heardRun b1 r1).log }
  have hb2 : s2.runs[n]? = some b2 := briefed_at h2s n (heardRun b1 r1) fGv _ x hn2
  have hp1' : ∀ v ∈ h2s.fast.pads, v.2 = 0 := by rw [heard_pads]; exact hp1
  have hp2 : ∀ v ∈ s2.fast.pads, v.2 = 0 := briefed_pads (s := h2s) hp1' n (heardRun b1 r1) fGv (fun r' _ => shortAcc t j ch [0] r'.sum) x
  set fAcc := sentAcc t j ch [0] r2.sum
  set h3s := heard s2 n b2 r2
  set s3 := briefed h3s n (heardRun b2 r2) fAcc (fun r' _ => shortShut t j ch [0] r2.sum r'.sum) x
  have h3 := onward_acc g s2 n b2 hb2 t j ch [0] (briefed_waits ..) r2 x
  have hn3 : n < h3s.runs.length := by simp [h3s, s2, h2s, s1, ho_len]
  have hp2' : ∀ v ∈ h3s.fast.pads, v.2 = 0 := by rw [heard_pads]; exact hp2
  have f4 : formedAt h3s (heardRun b2 r2) fAcc x = (fAcc.body (additiveShares t j a.own.2)).sum + x := by
    rw [formedAt, padsAt_zero hp2', Pi.zero_apply, add_zero]; rfl
  set b3 := { heardRun b2 r2 with log := (fAcc, { sum := fAcc.shown (formedAt h3s (heardRun b2 r2) fAcc x) }) :: (heardRun b2 r2).log }
  have hb3 : s3.runs[n]? = some b3 := briefed_at h3s n (heardRun b2 r2) fAcc _ x hn3
  have hp3 : ∀ v ∈ s3.fast.pads, v.2 = 0 := briefed_pads (s := h3s) hp2' n (heardRun b2 r2) fAcc (fun r' _ => shortShut t j ch [0] r2.sum r'.sum) x
  have hT' : ∀ k, ownAt t j [0] k → (r3.sum k).2 + ((heard s3 n b3 r3).last (heardRun b3 r3) k).2 = 0 := by
    intro k hk
    have e : (heard s3 n b3 r3).last (heardRun b3 r3) = formedAt h3s (heardRun b2 r2) fAcc x := by
      simp [State.last, heard, heardRun, s3, briefed, b3]
    rw [e, f4]; exact hT k hk
  set fShut := sentShut t j ch [0] r2.sum r3.sum
  set h4s := heard s3 n b3 r3
  have hp3' : ∀ v ∈ h4s.fast.pads, v.2 = 0 := by rw [heard_pads]; exact hp3
  set s4 := briefed h4s n (heardRun b3 r3) fShut (fun _ _ => .fail) x
  have h4 := onward_shut g s3 n b3 hb3 t j ch [0] r2.sum (briefed_waits ..) r3 x hT'
  have hn4 : n < h4s.runs.length := by simp [h4s, s3, h3s, s2, h2s, s1, ho_len]
  refine ⟨_, s4, path_append g (path_one g (after_mem' g w s b _ _ s1 h1)) (path_append g
    (path_one g (after_mem' g w s1 b _ _ s2 h2)) (path_append g (path_one g (after_mem' g w s2 b _ _ s3 h3))
      (path_one g (after_mem' g w s3 b _ _ s4 h4)))), fun i hi hin => ?_,
    { heardRun b3 r3 with log := (fShut, { sum := fShut.shown (formedAt h4s (heardRun b3 r3) fShut x) }) :: (heardRun b3 r3).log },
      briefed_at h4s n (heardRun b3 r3) fShut _ x hn4, rfl, rfl, rfl, rfl, ⟨_, List.mem_cons_self⟩, ?_⟩
  · have hin' : i ≠ n := by omega
    rw [briefed_ne _ _ _ _ _ _ hin', heard_ne _ _ _ _ hin', briefed_ne _ _ _ _ _ _ hin', heard_ne _ _ _ _ hin',
      briefed_ne _ _ _ _ _ _ hin', heard_ne _ _ _ _ hin', briefed_ne _ _ _ _ _ _ hin']
    show (s.runs.set c _ ++ [shortRun a [0] msg])[i]? = s.runs[i]?
    rw [List.getElem?_append_left (by simp only [List.length_set]; omega), List.getElem?_set_ne (Ne.symm hi)]
  have hb4 := briefed_at h4s n (heardRun b3 r3) fShut (fun _ _ => .fail) x hn4
  have one {s₁ : State G} {u u' : OnlineRun G} {v v' : Vals} (h : s₁.runs[n]? = some u) (hu : u' = u) (hv : v = v') :
      noteAt s₁ n x (.sent { sum := v }) = [⟨u', x, v', s₁.last u⟩] := by
    simp only [noteAt, h, hu, hv, Option.map_some, Option.toList_some]
  refine ⟨_, _, _, _, ?_, fun l => (((trace_after (w := w) h1 l (one hb1 ?_ ?_)).trans (trace_after h2 _ (one hb2 ?_ ?_))).trans
    (trace_after h3 _ (one hb3 ?_ ?_))).trans (trace_after h4 _ (one hb4 rfl ?_))⟩
  · rintro _ ⟨⟩ k hk
    refine Eq.trans (congrArg (fun v : Vals => (ry k).2 + (v k).2) ?_) (hT' k hk)
    show (List.lookup _ (_ :: h4s.fast.marks)).getD 0 = _
    rw [List.lookup_cons, show (_ == _) = false from beq_false_of_ne fun e => List.cons_ne_self _ _ (congrArg (·.2.past) e).symm]
    rfl
  · exact (back_succ ..).trans ((back_succ ..).trans (back_succ ..))
  · exact congrArg fW.shown (by rw [formedAt, padsAt_zero hpo, Pi.zero_apply, add_zero]; rfl)
  · exact (back_succ ..).trans (back_succ ..)
  · exact congrArg fGv.shown (by rw [formedAt, padsAt_zero hp1', Pi.zero_apply, add_zero]; rfl)
  · exact back_succ ..
  · exact congrArg fAcc.shown f4
  · exact congrArg fShut.shown (by rw [formedAt, padsAt_zero hp3', Pi.zero_apply, add_zero]; rfl)
end MoulinHelped.Fast.Witness

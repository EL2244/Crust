import MoulinHelped.Proof.PostPlan
import MoulinHelped.Threshold.Converse
import MoulinHelped.Proof.Simulation.LinkPlan
import MoulinHelped.Witness.Fast.ShortSigns
import MoulinHelped.Witness.Fast.VerKeeper
open Shared.Gauss MoulinMajority MoulinHelped.Witness
noncomputable section
namespace MoulinHelped.Fast.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} (g : Oracles)

attribute [local irreducible] pickOffset least
theorem onward_gv' (s : State G) (c : ℕ) (a : OnlineRun G) (hc : s.runs[c]? = some a) (t : Task G) (i : Party G) (pool : ReadyBatch)
    (mu : Bytes) (hk : s.fast.waits.lookup c = some (afterW t i pool [0] mu)) (r : Broadcast G) {ch : ℕ → Option Chal}
    (hch : chOf (pickAt g t.row pool.A mu (tildes pool [0] r.sum)) = ch) (hl : [0].filter (ch · ≠ none) = [0]) :
    let f := sentGv t pool.maskedKey ch [0] [0] r.sum; let h := heard s c a r
    ((.sent { sum := f.shown (formedAt h (heardRun a r) f 0) } : Response G),
      briefed h c (heardRun a r) f (fun r' _ => shortAcc t i ch [0] r'.sum) 0) ∈ (fixed g (State.answer realHooks (.fastNext c r 0) s)).support := by
  intro f h
  rw [onward_eq g s c a hc _ hk r 0]
  show _ ∈ (fixed g (State.fastSettle realHooks c 0 (shortGv t i pool [0] mu r.sum) h)).support
  unfold shortGv
  rw [brief_picks g h c (heardRun a r) (heard_at s c a hc r)]
  subst hch
  have hl' : ([0].filter fun τ => (pickAt g t.row pool.A mu (tildes pool [0] r.sum) τ).map (·.c) ≠ none) = [0] := hl
  dsimp only
  rw [hl', if_pos (List.cons_ne_nil _ _)]
  exact brief_fly g h c (heardRun a r) (heard_at s c a hc r) f _ 0 trivial

def flightsAt (t : Task G) (j : Party G) (pool : ReadyBatch) (ch : ℕ → Option Chal) (w x y : Vals) : List (Outgoing G OutputShares) :=
  [sentShut t j ch [0] x y, sentAcc t j ch [0] x, sentGv t pool.maskedKey ch [0] [0] w, sentW pool.A [0] (pool.on [0])]
def SentAll (s : State G) (D : Transcript G) (j : Party G) (own : ℕ × OutputShares) (pool : ReadyBatch) (msg : Bytes) (ch : ℕ → Option Chal)
    (w x y : Vals) (n : ℕ) : Prop := ∃ e, s.runs[n]? = some e ∧ e.party = j ∧
  e.transcript = ⟨D.task, { sum := y } :: { sum := x } :: { sum := w } :: (firstDg D msg).past⟩ ∧ e.log.map (·.1) = flightsAt D.task j pool ch w x y ∧
  e.own = own ∧ (∃ k, (n, k) ∈ s.fast.waits) ∧
  (∀ d ∈ [firstDg D msg, ⟨D.task, { sum := w } :: (firstDg D msg).past⟩, ⟨D.task, { sum := x } :: { sum := w } :: (firstDg D msg).past⟩, e.transcript],
    d ∈ s.fast.pads.map (·.1)) ∧ ∀ z ∈ e.log, z.2.sum = z.1.shown (z.1.body (additiveShares D.task j own.2)).sum

variable (pool : ReadyBatch) (msg : Bytes) {ch : ℕ → Option Chal} (rw' rx ry : Vals)
theorem keeper_goes (w : World G) (b : Bool) (s : State G) (c : ℕ) (a : OnlineRun G) (hc : s.runs[c]? = some a)
    (hk : a.result = some (some pool)) (h0 : pool.image 0 ≠ none) (hmet : s.attemptsSpent + 1 ≤ G.maxAttempts) (hkeep : a.party ∈ a.transcript.task.signers)
    (hch : chOf (pickAt g a.transcript.task.row pool.A (muOf g pool msg) (tildes pool [0] rw')) = ch) (hl : [0].filter (ch · ≠ none) = [0])
    (hT : ∀ k, ownAt a.transcript.task a.party [0] k →
      (ry k).2 + (((sentAcc a.transcript.task a.party ch [0] rx).body (additiveShares a.transcript.task a.party a.own.2)).sum k).2 = 0)
    (hpad : ∀ v ∈ s.fast.pads, v.2 = 0) :
    ∃ xs s', (Witness.Path Task.plan g (w, (s, b)) xs (w, (s', b)) ∧ (∀ x ∈ xs, Threshold.Unnamed x) ∧ (∀ m ∈ s.fast.marks, m ∈ s'.fast.marks) ∧
      (a.party, firstDg a.transcript msg) ∈ s'.fast.marks.map (·.1)) ∧ s'.attemptsSpent ≤ s.attemptsSpent + 1 ∧ s'.runs.length = s.runs.length + 1 ∧
      (∀ i, i ≠ c → i < s.runs.length → s'.runs[i]? = s.runs[i]?) ∧ (∀ v ∈ s'.fast.pads, v.2 = 0) ∧
      (∀ x ∈ s.fast.waits, x.1 ≠ s.runs.length → x ∈ s'.fast.waits) ∧ s.fast.pads ⊆ s'.fast.pads ∧
      SentAll s' a.transcript a.party a.own pool msg ch rw' rx ry s.runs.length := by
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
  set s1 := briefed o n b0 fW (afterW t j pool [0] mu) 0 with hs1
  have h1 := brief_open g s c a hc pool hk [0] msg 0 hts
  have ho_len : o.runs.length = n + 1 := by simp [o, opened, List.length_set, n]
  have hon : n < o.runs.length := by omega
  set b1 := { b0 with log := (fW, { sum := fW.shown (formedAt o b0 fW 0) }) :: b0.log }
  have hb1 : s1.runs[n]? = some b1 := briefed_at o n b0 fW _ 0 hon
  have hp1 : ∀ v ∈ s1.fast.pads, v.2 = 0 := briefed_pads hpo n b0 fW (afterW t j pool [0] mu) 0
  set r1 : Broadcast G := { sum := rw' }
  set r2 : Broadcast G := { sum := rx }
  set r3 : Broadcast G := { sum := ry }
  set fGv := sentGv t pool.maskedKey ch [0] [0] r1.sum
  set h2s := heard s1 n b1 r1
  set s2 := briefed h2s n (heardRun b1 r1) fGv (fun r' _ => shortAcc t j ch [0] r'.sum) 0
  have h2 := onward_gv' g s1 n b1 hb1 t j pool mu (briefed_waits ..) r1 hch hl
  have hn2 : n < h2s.runs.length := by simp [h2s, s1, ho_len]
  set b2 := { heardRun b1 r1 with log := (fGv, { sum := fGv.shown (formedAt h2s (heardRun b1 r1) fGv 0) }) :: (heardRun b1 r1).log }
  have hb2 : s2.runs[n]? = some b2 := briefed_at h2s n (heardRun b1 r1) fGv _ 0 hn2
  have hp1' : ∀ v ∈ h2s.fast.pads, v.2 = 0 := by rw [heard_pads]; exact hp1
  have hp2 : ∀ v ∈ s2.fast.pads, v.2 = 0 := briefed_pads (s := h2s) hp1' n (heardRun b1 r1) fGv (fun r' _ => shortAcc t j ch [0] r'.sum) 0
  set fAcc := sentAcc t j ch [0] r2.sum
  set h3s := heard s2 n b2 r2
  set s3 := briefed h3s n (heardRun b2 r2) fAcc (fun r' _ => shortShut t j ch [0] r2.sum r'.sum) 0
  have h3 := onward_acc g s2 n b2 hb2 t j ch [0] (briefed_waits ..) r2 0
  have hn3 : n < h3s.runs.length := by simp [h3s, s2, h2s, s1, ho_len]
  have hp2' : ∀ v ∈ h3s.fast.pads, v.2 = 0 := by rw [heard_pads]; exact hp2
  have f4 : formedAt h3s (heardRun b2 r2) fAcc 0 = (fAcc.body (additiveShares t j a.own.2)).sum := by
    rw [formedAt, padsAt_zero hp2', Pi.zero_apply, add_zero, add_zero]; rfl
  set b3 := { heardRun b2 r2 with log := (fAcc, { sum := fAcc.shown (formedAt h3s (heardRun b2 r2) fAcc 0) }) :: (heardRun b2 r2).log }
  have hb3 : s3.runs[n]? = some b3 := briefed_at h3s n (heardRun b2 r2) fAcc _ 0 hn3
  have hp3 : ∀ v ∈ s3.fast.pads, v.2 = 0 := briefed_pads (s := h3s) hp2' n (heardRun b2 r2) fAcc (fun r' _ => shortShut t j ch [0] r2.sum r'.sum) 0
  have hT' : ∀ k, ownAt t j [0] k → (r3.sum k).2 + ((heard s3 n b3 r3).last (heardRun b3 r3) k).2 = 0 := by
    intro k hk
    have e : (heard s3 n b3 r3).last (heardRun b3 r3) = formedAt h3s (heardRun b2 r2) fAcc 0 := by
      simp [State.last, heard, heardRun, s3, briefed, b3]
    rw [e, f4]; exact hT k hk
  set fShut := sentShut t j ch [0] r2.sum r3.sum
  set h4s := heard s3 n b3 r3
  have hp3' : ∀ v ∈ h4s.fast.pads, v.2 = 0 := by rw [heard_pads]; exact hp3
  set s4 := briefed h4s n (heardRun b3 r3) fShut (fun _ _ => .fail) 0
  have h4 := onward_shut g s3 n b3 hb3 t j ch [0] r2.sum (briefed_waits ..) r3 0 hT'
  have hn4 : n < h4s.runs.length := by simp [h4s, s3, h3s, s2, h2s, s1, ho_len]
  refine ⟨_, s4, ⟨path_append g (path_one g (after_mem' g w s b _ _ s1 h1)) (path_append g
    (path_one g (after_mem' g w s1 b _ _ s2 h2)) (path_append g (path_one g (after_mem' g w s2 b _ _ s3 h3))
      (path_one g (after_mem' g w s3 b _ _ s4 h4)))), fun x m => ?_, fun m hm => ?_,
      List.mem_map.2 ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)), rfl⟩⟩, ?_, ?_, ?_, briefed_pads (s := h4s) hp3' n (heardRun b3 r3) fShut (fun _ _ => .fail) 0,
    ?_, ?_, ?_⟩
  · simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl
    exacts [trivial, rfl, rfl, rfl]
  · simp [s4, h4s, s3, h3s, s2, h2s, s1, o, opened, hm]
  · simp only [s4, h4s, s3, h3s, s2, h2s, s1, o, opened, briefed_met, heard_met]; split_ifs <;> simp
  · simp [s4, h4s, s3, h3s, s2, h2s, s1, ho_len]
  · intro i hi hin
    have hin' : i ≠ n := by omega
    rw [briefed_ne _ _ _ _ _ _ hin', heard_ne _ _ _ _ hin', briefed_ne _ _ _ _ _ _ hin', heard_ne _ _ _ _ hin',
      briefed_ne _ _ _ _ _ _ hin', heard_ne _ _ _ _ hin', briefed_ne _ _ _ _ _ _ hin']
    show (s.runs.set c _ ++ [shortRun a [0] msg])[i]? = s.runs[i]?
    rw [List.getElem?_append_left (by simp only [List.length_set]; omega), List.getElem?_set_ne (Ne.symm hi)]
  · intro x hx ne
    simp [s4, h4s, s3, h3s, s2, h2s, s1, o, opened, briefed, heard, hx, show ¬ x.1 = n from ne]
  · intro x hx
    simp [s4, h4s, s3, h3s, s2, h2s, s1, o, opened, briefed, heard, hx]
  · refine ⟨{ heardRun b3 r3 with log := (fShut, { sum := fShut.shown (formedAt h4s (heardRun b3 r3) fShut 0) }) :: (heardRun b3 r3).log },
      briefed_at h4s n (heardRun b3 r3) fShut _ 0 hn4, rfl, rfl, rfl, rfl, ⟨_, List.mem_cons_self⟩, ?_, ?_⟩
    · simp [s4, h4s, s3, h3s, s2, h2s, s1, briefed, heard, heardRun, b3, b2, b1, b0, firstDg, shortRun, r1, r2, t]
    · intro y hy
      simp only [heardRun, b3, b2, b1, b0, shortRun, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact congrArg fShut.shown (by rw [formedAt, padsAt_zero hp3', Pi.zero_apply, add_zero, add_zero])
      · exact congrArg fAcc.shown f4
      · exact congrArg fGv.shown (by rw [formedAt, padsAt_zero hp1', Pi.zero_apply, add_zero, add_zero])
      · exact congrArg fW.shown (by rw [formedAt, padsAt_zero hpo, Pi.zero_apply, add_zero, add_zero])

theorem keepers_go (D : Transcript G) (c : Party G → ℕ) (a : Party G → OnlineRun G) (w : World G) (b : Bool) (h0 : pool.image 0 ≠ none)
    (hch : chOf (pickAt g D.task.row pool.A (muOf g pool msg) (tildes pool [0] rw')) = ch) (hl₀ : [0].filter (ch · ≠ none) = [0]) :
    ∀ (l : List (Party G)) (s : State G), l.Nodup →
    (∀ j ∈ l, s.runs[c j]? = some (a j) ∧ (a j).party = j ∧ (a j).transcript = D ∧ (a j).result = some (some pool) ∧ j ∈ D.task.signers ∧
      ∀ k, ownAt D.task j [0] k → (ry k).2 + (((sentAcc D.task j ch [0] rx).body (additiveShares D.task j (a j).own.2)).sum k).2 = 0) →
    s.attemptsSpent + l.length ≤ G.maxAttempts → (∀ v ∈ s.fast.pads, v.2 = 0) →
    ∃ xs s', (Witness.Path Task.plan g (w, (s, b)) xs (w, (s', b)) ∧ (∀ x ∈ xs, Threshold.Unnamed x) ∧ (∀ m ∈ s.fast.marks, m ∈ s'.fast.marks) ∧
      ∀ j ∈ l, (j, firstDg D msg) ∈ s'.fast.marks.map (·.1)) ∧
      (∀ i < s.runs.length, (∀ j ∈ l, i ≠ c j) → s'.runs[i]? = s.runs[i]?) ∧ (∀ v ∈ s'.fast.pads, v.2 = 0) ∧
      (∀ x ∈ s.fast.waits, x.1 < s.runs.length → x ∈ s'.fast.waits) ∧ s.fast.pads ⊆ s'.fast.pads ∧
      ∀ j ∈ l, ∃ n, SentAll s' D j (a j).own pool msg ch rw' rx ry n
  | [], s, _, _, _, hpad => ⟨[], s, ⟨.nil _, nofun, fun _ h => h, nofun⟩, fun _ _ _ => rfl, hpad, fun _ h _ => h, fun _ h => h, fun _ h => absurd h List.not_mem_nil⟩
  | j :: l, s, hnd, hl, hmet, hpad => by
    obtain ⟨hc, hseat, hdg, hk, hkeep, hT⟩ := hl j List.mem_cons_self
    obtain ⟨xs, s₁, ⟨hp1, u1, m1, mk⟩, hmet1, hlen, hother, hpad1, hwt, hsub, hs⟩ := keeper_goes g pool msg rw' rx ry w b s (c j) (a j) hc hk h0
      (by simp only [List.length_cons] at hmet; omega) (by rwa [hdg, hseat]) (by rwa [hdg]) hl₀ (by rwa [hdg, hseat]) hpad
    rw [hdg, hseat] at hs mk
    have lt (i) (hi : i ∈ l) : c i < s.runs.length := (List.getElem?_eq_some_iff.1 (hl i (List.mem_cons_of_mem _ hi)).1).1
    obtain ⟨ys, s', ⟨hp', u', m', mk'⟩, hother', hpad', hwt', hsub', hruns'⟩ := keepers_go D c a w b h0 hch hl₀ l s₁ (List.nodup_cons.1 hnd).2
      (fun i hi => by
        obtain ⟨hc', h'⟩ := hl i (List.mem_cons_of_mem _ hi)
        refine ⟨(hother _ (fun h => ?_) (lt i hi)).trans hc', h'⟩
        rw [h, hc] at hc'
        exact (List.nodup_cons.1 hnd).1 ((show i = j by rw [← h'.1, ← Option.some.inj hc', hseat]) ▸ hi))
      (by simp only [List.length_cons] at hmet; omega) hpad1
    refine ⟨xs ++ ys, s', ⟨path_append g hp1 hp', fun x m => (List.mem_append.1 m).elim (u1 x) (u' x), fun m h => m' m (m1 m h), fun i hi =>
      (List.mem_cons.1 hi).elim (fun e => e ▸ let ⟨y, my, ey⟩ := List.mem_map.1 mk; List.mem_map.2 ⟨y, m' y my, ey⟩) (mk' i)⟩, fun i hi hne => ?_, hpad', fun x hx lt => hwt' x (hwt x hx lt.ne) (by omega),
      List.Subset.trans hsub hsub', fun i hi => ?_⟩
    · rw [hother' i (by omega) fun j' hj' => hne j' (List.mem_cons_of_mem _ hj'), hother i (hne j List.mem_cons_self) hi]
    · rcases List.mem_cons.1 hi with rfl | hi
      · obtain ⟨e, he, h1, h2, h3, h4, ⟨kw, hkw⟩, hds, hsh⟩ := hs
        exact ⟨s.runs.length, e, (hother' _ (by omega) fun j' hj' => (lt j' hj').ne').trans he, h1, h2, h3, h4,
          ⟨kw, hwt' _ hkw (by omega)⟩, fun d hd => List.map_subset _ hsub' (hds d hd), hsh⟩
      · exact hruns' i hi
end MoulinHelped.Fast.Witness

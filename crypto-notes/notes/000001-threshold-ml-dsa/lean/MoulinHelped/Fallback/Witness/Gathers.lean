import MoulinHelped.Fallback.Coordinator
import MoulinHelped.Fallback.Witness.Batch
import MoulinHelped.Witness.Fast.ShortKeeper
/-! One round of a short phase at the honest parties, and the coordinator's walk through four rounds. -/
open Common.Hop MoulinMajority
noncomputable section
namespace MoulinHelped.Witness.Beside
open Classical Finset Function MoulinHelped MoulinHelped.Witness MoulinHelped.Witness.More MoulinHelped.Fast.Witness
open Shared.Games Moulin.Proof _root_.Common
open Moulin.Proof.Box (Ora X)
open MoulinHelped.Packed.CoordinatorWitness.Run (walk_afterH)
variable {G : Setup} {g : Oracles}

theorem walk_mem {x : OnlineMove G} {w : World G} {s s' : State G} {y : x.Reply} (h : (y, s') ∈ (fixed g (State.answer realHooks x s)).support) :
    Moulin.Base.Four.Wit.Walk.Walk g (host (μR (G := G)) (.online x) (w, s)) (y, (w, s')) := (step_walk g (after_mem' g w s false x y s' h) rfl).2
theorem goes_unmap {α β : Type} {B : Cheaters G} {p : Coordinator G α} {f : α → β} {m s b m' s'} (h : Goes g B (f <$> p) m s b m' s') :
    ∃ a, Goes g B p m s a m' s' ∧ f a = b := by
  have h' : Moulin.Base.Four.Wit.Walk.Walk g ((p.run m >>= fun r => pure (f r.1, r.2)).serve (Law.nest (hubH B) (host (μR (G := G)))) s) ((b, m'), s') := h
  rw [Moulin.Engine.Bridge.fserve_bind] at h'
  obtain ⟨⟨⟨a, m₁⟩, s₁⟩, u, v⟩ := h'.split
  cases v
  exact ⟨a, u, rfl⟩
/-- The pads on streams that are 0. -/
def padZero (d : Transcript G) (j : Party G) : Vals := padOver j (d.task.signers \ G.corrupt) (fun i => ((0 : Table G) j i, (0 : Table G) i j)) .online
def PadsZero (s : State G) : Prop := ∀ d, padsAt s d = padZero d
theorem PadsZero.briefed {s : State G} (h : PadsZero s) (c a f k x) : PadsZero (briefed s c a f k x) := fun d => by
  have := h d
  simp only [padsAt, Fast.Witness.briefed, List.lookup_cons] at this ⊢
  by_cases e : d = a.transcript
  · subst e; simpa using this
  · rw [show (d == a.transcript) = false by simpa using e]; exact this
/-- What a signer forms in a round on the transcript d. -/
def formed (d : Transcript G) (j : Party G) (o : OutputShares) (f : Outgoing G OutputShares) (x : Vals) : Vals :=
  (f.body (additiveShares d.task j o)).sum + padZero d j + x
/-- The run a after it has sent its message of the round f, formed as y. -/
def sentRun (a : OnlineRun G) (f : Outgoing G OutputShares) (y : Vals) : OnlineRun G := { a with log := (f, { sum := f.shown y }) :: a.log }
/-- Run number c is a, waits with k, and keeps y as its last formed message. -/
def Holds3 (s : State G) (c : ℕ) (a : OnlineRun G) (k : Broadcast G → (Party G → Vals) → PostCommit G Unit) (y : Vals) : Prop :=
  s.runs[c]? = some a ∧ s.fast.waits.lookup c = some k ∧ s.fast.marks.lookup (a.party, a.transcript) = some y
theorem lookup_filter {β : Type} {c c' : ℕ} (h : c ≠ c') : ∀ l : List (ℕ × β), (l.filter (·.1 ≠ c')).lookup c = l.lookup c
  | [] => rfl
  | (a, b) :: l => by
    by_cases e : a = c'
    · subst e; rw [List.filter_cons_of_neg (by simp), List.lookup_cons, show (c == a) = false by simpa using h, lookup_filter h l]
    · rw [List.filter_cons_of_pos (by simpa using e), List.lookup_cons, List.lookup_cons, lookup_filter h l]
theorem holds_new {s : State G} (z : PadsZero s) {c a} (hc : s.runs[c]? = some a) (f k x) :
    Holds3 (briefed s c a f k x) c (sentRun a f (formed a.transcript a.party a.own.2 f x)) k (formed a.transcript a.party a.own.2 f x) := by
  have e : formedAt s a f x = formed a.transcript a.party a.own.2 f x := by rw [formedAt, z]; rfl
  refine ⟨?_, by simp [briefed], by simp [briefed, sentRun, e]⟩
  simp only [briefed, e, List.getElem?_set_self (List.getElem?_eq_some_iff.1 hc).1, sentRun]
theorem Holds3.briefed {s : State G} {c a k y} (h : Holds3 s c a k y) {c' a'} (n : c ≠ c') (m : a.party ≠ a'.party) (f k' x) :
    Holds3 (briefed s c' a' f k' x) c a k y := by
  refine ⟨(List.getElem?_set_ne n.symm).trans h.1, ?_, ?_⟩
  · simp only [Fast.Witness.briefed, List.lookup_cons, show (c == c') = false by simpa using n]; exact h.2.1
  · simp only [Fast.Witness.briefed, List.lookup_cons, show ((a.party, a.transcript) == (a'.party, a'.transcript)) = false by simp [m]]; exact h.2.2
theorem Holds3.heard {s : State G} {c a k y} (h : Holds3 s c a k y) {c'} (n : c ≠ c') (a' r) : Holds3 (Fast.Witness.heard s c' a' r) c a k y :=
  ⟨(List.getElem?_set_ne n.symm).trans h.1, (lookup_filter n _).trans h.2.1, h.2.2⟩
theorem Holds3.last {s : State G} {c a k y} (h : Holds3 s c a k y) (r) : (Fast.Witness.heard s c a r).last (heardRun a r) = y :=
  congrArg (·.getD 0) h.2.2

variable (t : Task G) (xs : List (Move G)) (A : ℕ → CorruptReply G) (e : ℕ) (hA : (A (e + 1)).mute = ∅)
include hA
theorem gather_short {c : Party G → ℕ} (inj : Set.InjOn c (hon t)) {R : Party G → OnlineRun G} {p : Party G → ReadyBatch} (ts : List ℕ) (msg : Bytes)
    (x : Party G → Vals) (w₀ : World G) (s : State G) (z : PadsZero s) {t' : Task G} (sig : ∀ j ∈ hon t, j ∈ t'.signers)
    (met : s.attemptsSpent + G.n * ts.length ≤ G.maxAttempts) (hts : ts ≠ [] ∧ ts.Pairwise (· < ·)) (img : ∀ j ∈ hon t, ∀ τ ∈ ts, (p j).image τ ≠ none)
    (runs : ∀ j ∈ hon t, s.runs[c j]? = some (R j) ∧ (R j).party = j ∧ (R j).transcript.task = t' ∧ (R j).result = some (some (p j))) (v : View G) (m : CoordRuns G) :
    let f (j) := sentW (G := G) (p j).A ts ((p j).on ts); let y (j) := formed (shortRun (R j) ts msg).transcript j (R j).own.2 (f j) (x j)
    ∃ w at' m' s', Goes g (listed xs A) (gather t v true fun j => move (.online (.fastSign (c j) ts msg (x j)))) m ((e + 1 : ℕ), (w₀, s))
      (A (e + 1), w, at') m' ((e + 2 : ℕ), (w₀, s')) ∧ (∀ j ∈ G.corrupt, w j = (A (e + 1)).said j) ∧ (∀ j ∉ hon t, j ∉ G.corrupt → w j = .quiet) ∧ PadsZero s' ∧ s'.reports = s.reports ∧
      s'.attemptsSpent ≤ s.attemptsSpent + G.n * ts.length ∧ (∀ n < s.runs.length, (∀ j ∈ hon t, n ≠ c j) → s'.runs[n]? = s.runs[n]?) ∧
      ∀ j ∈ hon t, w j = .sent { sum := (f j).shown (y j) } ∧ (at' j).2 = More.slot t s.runs.length j ∧
        Holds3 s' (More.slot t s.runs.length j) (sentRun (shortRun (R j) ts msg) (f j) (y j)) (afterW t' j (p j) ts (muOf g (p j) msg)) (y j) ∧
        s'.runs[c j]? = some { R j with result := some (some { p j with image := fun τ => if τ ∈ ts then none else (p j).image τ }) } := by
  intro f y
  have lt (i) (hi : i ∈ hon t) : c i < s.runs.length := (List.getElem?_eq_some_iff.1 (runs i hi).1).1
  obtain ⟨w, a, m', ⟨w', s'⟩, hg, hC, hQ, hO, rfl, h1, h2, h3, -, h4, -, h5⟩ := Goes.gather2 (g := g) xs A e hA t v true
    (fun j => move (.online (.fastSign (c j) ts msg (x j))))
    (fun i u => u.1 = w₀ ∧ PadsZero u.2 ∧ u.2.reports = s.reports ∧ u.2.attemptsSpent ≤ s.attemptsSpent + i * ts.length ∧
      u.2.runs.length = s.runs.length + #(More.below t i) ∧ (∀ n < s.runs.length, (∀ j ∈ hon t, n ≠ c j) → u.2.runs[n]? = s.runs[n]?) ∧
      (∀ j ∈ hon t, j ∉ More.below t i → u.2.runs[c j]? = some (R j)) ∧ ∀ j ∈ More.below t i,
        Holds3 u.2 (More.slot t s.runs.length j) (sentRun (shortRun (R j) ts msg) (f j) (y j)) (afterW t' j (p j) ts (muOf g (p j) msg)) (y j) ∧
        u.2.runs[c j]? = some { R j with result := some (some { p j with image := fun τ => if τ ∈ ts then none else (p j).image τ }) })
    (fun j r n => r = .sent { sum := (f j).shown (y j) } ∧ n.2 = More.slot t s.runs.length j)
    (fun j hj ⟨w, s'⟩ ⟨h1, hz, hrep, hmet, len, oth, old, new⟩ => by
      obtain ⟨-, x1, x2, x4⟩ := runs j hj
      have hx := old j hj (not_below t j)
      dsimp only at hz hrep hmet len oth old new hx
      have go := brief_open g s' (c j) (R j) hx (p j) x4 ts msg (x j) ⟨hts.1, hts.2, img j hj, by
        have : (j.val + 1) * ts.length ≤ G.n * ts.length := Nat.mul_le_mul_right _ j.2
        split_ifs <;> nlinarith, by rw [x1, x2]; exact sig j hj⟩
      have oz : PadsZero (Fast.Witness.opened g s' (c j) (R j) (p j) ts msg) := hz
      have o0 : (Fast.Witness.opened g s' (c j) (R j) (p j) ts msg).runs[s'.runs.length]? = some (shortRun (R j) ts msg) := by simp [Fast.Witness.opened]
      have ef : formedAt (Fast.Witness.opened g s' (c j) (R j) (p j) ts msg) (shortRun (R j) ts msg) (f j) (x j) = y j := by rw [formedAt, oz, show (shortRun (R j) ts msg).party = j from x1]; rfl
      have hn := holds_new oz o0 (f j) (afterW t' j (p j) ts (muOf g (p j) msg)) (x j)
      rw [show formed _ (shortRun (R j) ts msg).party (shortRun (R j) ts msg).own.2 (f j) (x j) = y j by rw [show (shortRun (R j) ts msg).party = j from x1]; rfl] at hn
      dsimp only at go
      rw [x1, x2, ef] at go
      have cl := lt j hj
      refine ⟨_, (w, _), fun m σ => Goes.move _ m σ (walk_mem go), ⟨rfl, len⟩, h1, oz.briefed _ _ _ _ _, hrep, ?_, ?_, fun n hn u => ?_, fun i hi u => ?_, fun i hi => ?_⟩
      · show s'.attemptsSpent + _ ≤ _; split_ifs <;> nlinarith
      · rw [below_in t hj, card_insert_of_notMem (not_below t j), ← add_assoc, ← len]; simp [briefed, Fast.Witness.opened]
      · simp only [briefed, Fast.Witness.opened]
        rw [List.getElem?_set_ne (by omega), List.getElem?_append_left (by simp; omega), List.getElem?_set_ne (u j hj).symm]
        exact oth n hn u
      · rw [below_in t hj, mem_insert, not_or] at u
        have := lt i hi
        simp only [briefed, Fast.Witness.opened]
        rw [List.getElem?_set_ne (by omega), List.getElem?_append_left (by simp; omega), List.getElem?_set_ne fun e => u.1 (inj hi hj e.symm)]
        exact old i hi u.2
      · rcases mem_insert.1 (below_in t hj ▸ hi) with rfl | hi
        · refine ⟨len ▸ hn, ?_⟩
          simp only [briefed, Fast.Witness.opened]
          rw [List.getElem?_set_ne (by omega), List.getElem?_append_left (by simp; omega), List.getElem?_set_self (by omega)]
        · obtain ⟨u, v⟩ := new i hi
          have hi' : i ∈ hon t := (mem_filter.1 hi).1
          have ne : i ≠ j := fun e => not_below t j (e ▸ hi)
          have l1 := (List.getElem?_eq_some_iff.1 u.1).1
          have l2 := lt i hi'
          have l3 : s.runs.length ≤ More.slot t s.runs.length i := Nat.le_add_right ..
          refine ⟨Holds3.briefed (s := Fast.Witness.opened g s' (c j) (R j) (p j) ts msg) (c' := s'.runs.length) (a' := shortRun (R j) ts msg) ⟨?_, u.2⟩ l1.ne
            (by simp only [sentRun, shortRun, x1, (runs i hi').2.1]; exact ne) _ _ _, ?_⟩
          · simp only [Fast.Witness.opened]
            rw [List.getElem?_append_left (by simp; omega), List.getElem?_set_ne (by omega)]; exact u.1
          · simp only [briefed, Fast.Witness.opened]
            rw [List.getElem?_set_ne (by omega), List.getElem?_append_left (by simp; omega), List.getElem?_set_ne fun e => ne (inj hi' hj e.symm)]
            exact v)
    (fun j hj u ⟨a, b, c', d, e', o', f', g'⟩ => ⟨a, b, c', d.trans (by nlinarith), by rwa [below_out _ hj], o', by rwa [below_out _ hj], by rwa [below_out _ hj]⟩) m (w₀, s)
    ⟨rfl, z, rfl, by simp, by simp [below_zero], fun _ _ _ => rfl, fun j hj _ => (runs j hj).1, by simp [below_zero]⟩
  rw [below_all] at h5
  exact ⟨w, a, m', s', hg, hC, hO, h1, h2, h3, h4, fun j hj => ⟨(hQ j hj).1, (hQ j hj).2, h5 j hj⟩⟩
theorem gather_onward {b c : Party G → ℕ} (inj : Set.InjOn b (hon t)) (hc : ∀ j ∈ hon t, c j = b j) {a : Party G → OnlineRun G}
    {k k' : Party G → Broadcast G → (Party G → Vals) → PostCommit G Unit} {y : Party G → Vals} {f : Party G → Outgoing G OutputShares} (r : Broadcast G)
    (x : Party G → Vals) (w₀ : World G) (s : State G) (z : PadsZero s) (runs : ∀ j ∈ hon t, (a j).party = j ∧ Holds3 s (b j) (a j) (k j) (y j))
    (step : ∀ j ∈ hon t, ∀ s', Holds3 s' (b j) (a j) (k j) (y j) → ((.sent { sum := (f j).shown (formedAt (Fast.Witness.heard s' (b j) (a j) r) (heardRun (a j) r) (f j) (x j)) } : Response G),
      briefed (Fast.Witness.heard s' (b j) (a j) r) (b j) (heardRun (a j) r) (f j) (k' j) (x j)) ∈ (fixed g (State.answer realHooks (.fastNext (b j) r (x j)) s')).support)
    (v : View G) (m : CoordRuns G) : let y' (j) := formed (heardRun (a j) r).transcript j (a j).own.2 (f j) (x j)
    ∃ w at' m' s', Goes g (listed xs A) (gather t v false fun j => move (.online (.fastNext (c j) r (x j)))) m ((e + 1 : ℕ), (w₀, s))
      (A (e + 1), w, at') m' ((e + 2 : ℕ), (w₀, s')) ∧ (∀ j ∈ G.corrupt, w j = (A (e + 1)).said j) ∧ (∀ j ∉ hon t, j ∉ G.corrupt → w j = .quiet) ∧ PadsZero s' ∧ s'.reports = s.reports ∧
      s'.attemptsSpent = s.attemptsSpent ∧ (∀ n, (∀ j ∈ hon t, n ≠ b j) → s'.runs[n]? = s.runs[n]?) ∧
      ∀ j ∈ hon t, w j = .sent { sum := (f j).shown (y' j) } ∧ Holds3 s' (b j) (sentRun (heardRun (a j) r) (f j) (y' j)) (k' j) (y' j) := by
  intro y'
  obtain ⟨w, at', m', ⟨w', s'⟩, hg, hC, hQ, hO, rfl, h1, h2, h3, h4, -, h5⟩ := Goes.gather2 (g := g) xs A e hA t v false
    (fun j => move (.online (.fastNext (c j) r (x j))))
    (fun i u => u.1 = w₀ ∧ PadsZero u.2 ∧ u.2.reports = s.reports ∧ u.2.attemptsSpent = s.attemptsSpent ∧ (∀ n, (∀ j ∈ hon t, n ≠ b j) → u.2.runs[n]? = s.runs[n]?) ∧
      (∀ j ∈ hon t, j ∉ More.below t i → Holds3 u.2 (b j) (a j) (k j) (y j)) ∧
      ∀ j ∈ More.below t i, Holds3 u.2 (b j) (sentRun (heardRun (a j) r) (f j) (y' j)) (k' j) (y' j))
    (fun j u _ => u = .sent { sum := (f j).shown (y' j) })
    (fun j hj ⟨w, s'⟩ ⟨h1, hz, hrep, hmet, oth, old, new⟩ => by
      have hx := old j hj (not_below t j)
      dsimp only at hz hrep hmet oth old new hx
      have go := step j hj s' hx
      have oz : PadsZero (Fast.Witness.heard s' (b j) (a j) r) := hz
      have x1 := (runs j hj).1
      have ef : formedAt (Fast.Witness.heard s' (b j) (a j) r) (heardRun (a j) r) (f j) (x j) = y' j := by rw [formedAt, oz, show (heardRun (a j) r).party = j from x1]; rfl
      have hn := holds_new oz (heard_at s' (b j) (a j) hx.1 r) (f j) (k' j) (x j)
      rw [show formed _ (heardRun (a j) r).party (heardRun (a j) r).own.2 (f j) (x j) = y' j by rw [show (heardRun (a j) r).party = j from x1]; rfl] at hn
      rw [ef] at go
      refine ⟨_, (w, briefed (Fast.Witness.heard s' (b j) (a j) r) (b j) (heardRun (a j) r) (f j) (k' j) (x j)), fun m σ => Goes.move _ m σ (by rw [hc j hj]; exact walk_mem go), rfl, h1, oz.briefed _ _ _ _ _, hrep, hmet, fun n u => ?_, fun i hi u => ?_, fun i hi => ?_⟩
      · simp only [briefed, Fast.Witness.heard]
        rw [List.getElem?_set_ne (u j hj).symm, List.getElem?_set_ne (u j hj).symm]; exact oth n u
      · rw [below_in t hj, mem_insert, not_or] at u
        have n : b i ≠ b j := fun e => u.1 (inj hi hj e)
        exact ((old i hi u.2).heard n _ _).briefed n (by simp only [heardRun, x1, (runs i hi).1]; exact u.1) _ _ _
      · rcases mem_insert.1 (below_in t hj ▸ hi) with rfl | hi
        · exact hn
        · have hi' : i ∈ hon t := (mem_filter.1 hi).1
          have ne : i ≠ j := fun e => not_below t j (e ▸ hi)
          have n : b i ≠ b j := fun e => ne (inj hi' hj e)
          exact ((new i hi).heard n _ _).briefed n (by simp only [sentRun, heardRun, x1, (runs i hi').1]; exact ne) _ _ _)
    (fun j hj u ⟨a, b, c', d, e', f', g'⟩ => ⟨a, b, c', d, e', by rwa [below_out _ hj], by rwa [below_out _ hj]⟩) m (w₀, s)
    ⟨rfl, z, rfl, rfl, fun _ _ => rfl, fun j hj _ => (runs j hj).2, by simp [below_zero]⟩
  rw [below_all] at h5
  exact ⟨w, at', m', s', hg, hC, hO, h1, h2, h3, h4, fun j hj => ⟨hQ j hj, h5 j hj⟩⟩
omit hA
theorem offsets_at (r A mu wt) : (Ask.offsets r A mu wt).at g = pickAt g r A mu wt := by
  funext τ; simp only [Ask.at, Ask.code, eval_map, pickAt]
variable {B : Cheaters G} (i : Party G) (S : Finset (Party G)) (held : OutputShares)
theorem four_ask {z k v x new c m σ y m' σ'} (h : Goes g B (Fallback.seenFourRounds (β := Unit) t i S held (k (Ask.at g z)) v x new c) m σ y m' σ') :
    Goes g B (Fallback.seenFourRounds t i S held (.ask z k) v x new c) m σ y m' σ' := by
  rw [Fallback.seenFourRounds]
  exact (goes_oracles (walk_of (by rw [fixed_serve]; exact (PMF.mem_support_pure_iff _ _).2 rfl)) _ _).bind h
/-- Each party of u has sent a message, and ms holds the sums of all responses. -/
def Heard (u : Task G) (w : Party G → Response G) (ms : Party G → Vals) : Prop := (∀ j ∈ u.parties, ∃ b, w j = .sent b) ∧ ∀ j, (w j).body.sum = ms j
theorem heard_of {u : Task G} {w ms} (hC : ∀ j ∈ G.corrupt, w j = .sent { sum := ms j }) (hH : ∀ j ∈ hon u, w j = .sent { sum := ms j })
    (hO : ∀ j ∉ hon u, j ∉ G.corrupt → w j = .quiet) (z : ∀ j ∉ hon u, j ∉ G.corrupt → ms j = 0) : Heard u w ms := by
  refine ⟨fun j hj => (mem_union.1 (hon_union u hj)).elim (fun h => ⟨_, hH j h⟩) fun h => ⟨_, hC j h⟩, fun j => ?_⟩
  by_cases c : j ∈ G.corrupt
  · rw [hC j c]; rfl
  by_cases h : j ∈ hon u
  · rw [hH j h]; rfl
  · rw [hO j h c, z j h c]; rfl
theorem four_mid {f k v x new c' m σ a w ms at' m₁ σ₁ r l m₂ σ₂}
    (hg : Goes g B (gather (t.among t.signers) v new x) m σ (a, w, at') m₁ σ₁) (hw : Heard (t.among t.signers) w ms)
    (hs : ∀ y, f.step ≠ .release y) (hr : r = { sum := ∑ j ∈ t.signers, ms j + (f.body held).sum })
    (next : Goes g B (Fallback.seenFourRounds (β := Unit) t i S held (k r 0) { broadcast := r } (fun j => move (.online (.fastNext
      ((if new then fun j => (at' j).2 else c') j) r (Fallback.sharedPad t a j)))) false (if new then fun j => (at' j).2 else c')) m₁ σ₁ (none, l) m₂ σ₂) :
    Goes g B (Fallback.seenFourRounds t i S held (.send f k) v x new c') m σ (none, (ms, r, (f.body held).sum) :: l) m₂ σ₂ := by
  subst hr
  obtain rfl : ms = fun j => (w j).body.sum := funext fun j => (hw.2 j).symm
  rw [Fallback.seenFourRounds]
  refine hg.bind (Goes.neg (taken_sent _ hw.1 _ (fun _ => rfl) S) (Goes.neg ?_ (next.bind (Goes.pure _ _ _))))
  split
  · exact (hs _ ‹_›).elim
  · exact Bool.false_ne_true
theorem four_last {f k v x new c' m σ a w ms at' m₁ σ₁ y}
    (hg : Goes g B (gather (t.among t.signers) v new x) m σ (a, w, at') m₁ σ₁) (hw : Heard (t.among t.signers) w ms) (hs : f.step = .release y) :
    Goes g B (Fallback.seenFourRounds (β := Unit) t i S held (.send f k) v x new c') m σ (none, [(ms, {}, (f.body held).sum)]) m₁ σ₁ := by
  obtain rfl : ms = fun j => (w j).body.sum := funext fun j => (hw.2 j).symm
  rw [Fallback.seenFourRounds]
  refine hg.bind (Goes.neg (taken_sent _ hw.1 _ (fun _ => rfl) S) ?_)
  rw [hs, if_pos (by rfl)]
  exact Goes.pure _ _ _
theorem four_walk {p : ReadyBatch} {ts : List ℕ} {msg mu : Bytes} {pk : ℕ → Option Pick} {x c m σ a₁ a₂ a₃ a₄ w₁ w₂ w₃ w₄ at₁ at₂ at₃ at₄ n₁ n₂ n₃ n₄ σ₁ σ₂ σ₃ σ₄}
    {m₁ m₂ m₃ m₄ : Party G → Vals} {r₁ r₂ r₃ : Broadcast G} (hmu : muOf g p msg = mu) (hpk : pickAt g t.row p.A mu (tildes p ts r₁.sum) = pk)
    (hl : ts.filter (chOf pk · ≠ none) ≠ [])
    (h₁ : r₁ = { sum := ∑ j ∈ t.signers, m₁ j + ((sentW (G := G) p.A ts (p.on ts)).body held).sum })
    (h₂ : r₂ = { sum := ∑ j ∈ t.signers, m₂ j + ((sentGv t p.maskedKey (chOf pk) ts (ts.filter (chOf pk · ≠ none)) r₁.sum).body held).sum })
    (h₃ : r₃ = { sum := ∑ j ∈ t.signers, m₃ j + ((sentAcc t i (chOf pk) (ts.filter (chOf pk · ≠ none)) r₂.sum).body held).sum })
    (g₁ : Goes g B (gather (t.among t.signers) {} true x) m σ (a₁, w₁, at₁) n₁ σ₁) (e₁ : Heard (t.among t.signers) w₁ m₁)
    (g₂ : Goes g B (gather (t.among t.signers) { broadcast := r₁ } false fun j => move (.online (.fastNext (at₁ j).2 r₁ (Fallback.sharedPad t a₁ j)))) n₁ σ₁
      (a₂, w₂, at₂) n₂ σ₂) (e₂ : Heard (t.among t.signers) w₂ m₂)
    (g₃ : Goes g B (gather (t.among t.signers) { broadcast := r₂ } false fun j => move (.online (.fastNext (at₁ j).2 r₂ (Fallback.sharedPad t a₂ j)))) n₂ σ₂
      (a₃, w₃, at₃) n₃ σ₃) (e₃ : Heard (t.among t.signers) w₃ m₃)
    (g₄ : Goes g B (gather (t.among t.signers) { broadcast := r₃ } false fun j => move (.online (.fastNext (at₁ j).2 r₃ (Fallback.sharedPad t a₃ j)))) n₃ σ₃
      (a₄, w₄, at₄) n₄ σ₄) (e₄ : Heard (t.among t.signers) w₄ m₄) :
    Goes g B (Fallback.seenFourRounds t i S held (fastSigning t i p ts msg) {} x true c) m σ
      (none, [(m₁, r₁, ((sentW (G := G) p.A ts (p.on ts)).body held).sum),
        (m₂, r₂, ((sentGv t p.maskedKey (chOf pk) ts (ts.filter (chOf pk · ≠ none)) r₁.sum).body held).sum),
        (m₃, r₃, ((sentAcc t i (chOf pk) (ts.filter (chOf pk · ≠ none)) r₂.sum).body held).sum),
        (m₄, {}, ((sentShut t i (chOf pk) (ts.filter (chOf pk · ≠ none)) r₂.sum r₃.sum).body held).sum)]) n₄ σ₄ := by
  rw [short_eq]
  refine four_ask t i S held ?_
  rw [show Ask.at g (.spend p.key p.A msg) = muOf g p msg from rfl, hmu]
  refine four_mid t i S held g₁ e₁ nofun h₁ ?_
  unfold shortGv
  refine four_ask t i S held ?_
  rw [offsets_at, hpk]
  dsimp only
  rw [if_pos (by exact hl)]
  exact four_mid t i S held (f := sentGv t p.maskedKey (chOf pk) ts (ts.filter (chOf pk · ≠ none)) r₁.sum)
    (k := fun r _ => shortAcc t i (chOf pk) (ts.filter (chOf pk · ≠ none)) r.sum) g₂ e₂ nofun h₂
    (four_mid t i S held (f := sentAcc t i (chOf pk) (ts.filter (chOf pk · ≠ none)) r₂.sum)
      (k := fun r _ => shortShut t i (chOf pk) (ts.filter (chOf pk · ≠ none)) r₂.sum r.sum) g₃ e₃ nofun h₃ (four_last t i S held g₄ e₄ rfl))
end MoulinHelped.Witness.Beside

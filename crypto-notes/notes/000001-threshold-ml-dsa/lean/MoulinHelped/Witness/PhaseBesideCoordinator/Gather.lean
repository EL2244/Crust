import MoulinHelped.Witness.PhaseBesideCoordinator.Step
import MoulinHelped.Witness.Runs.SignsAll
open Common.Hop MoulinMajority
noncomputable section
namespace MoulinHelped.Witness.Beside
open Classical Finset Function MoulinHelped MoulinHelped.Witness MoulinHelped.Witness.More Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Moulin.Base.Four.Wit.Walk (Walk)
open MoulinHelped.Packed.CoordinatorWitness.Run (walk_afterH)
variable {G : Setup} {g : Oracles} (xs : List (Move G)) (A : ℕ → CorruptReply G) (e : ℕ) (hA : (A (e + 1)).mute = ∅)

theorem enter_says (x : Entry G) (key : KeyInfo) (K : Size) (he : x.transcript.task = .batch univ key K) (s : State G) {f k}
    (hf : batchQ (.batch univ key K) key x.transcript x.revealed x.party = .send f k) : let o := update x.out .key (cut (2944, 1280) ((s.share (.batch univ key K) x.party).getD 0))
    (Response.sent (f.body o), enteredBatch univ key K x o s) ∈ (fixed g (State.enter realHooks x s)).support := by
  obtain ⟨seat, ⟨t, past⟩, no, of, told, out⟩ := x
  simp only at he; subst he
  simp only [State.enter]
  rw [fixed_bind, fixed_pure, PMF.pure_bind]
  have hq : (some <$> openMaskedKey (.batch univ key K) seat key (Transcript.reply ⟨.batch univ key K, past⟩ 4).word told : PostCommit G (Option ReadyBatch)) = .send f k := hf
  dsimp only
  rw [hq, late_fly g _ _ ⟨seat, ⟨.batch univ key K, past⟩, (no, update out .key (cut (2944, 1280) ((s.share (.batch univ key K) seat).getD 0))), [], none, none⟩ (by simp) f k]
  refine (PMF.mem_support_pure_iff _ _).2 ?_
  simp only at hf
  simp [Run.send, enteredBatch, batchRun0, batchTags, hf, settleRun, List.set_append_right]
def Added (s₀ : State G) (R : Party G → OnlineRun G) (τ : Party G → Tag G) (k : ℕ) (s : State G) : Prop := s.runs.length = s₀.runs.length + k ∧
  ∀ j : Party G, j.val < k → s.runs[s₀.runs.length + j]? = some (R j) ∧ τ j ∈ s.tags
theorem Added.step {s₀ s s' : State G} {R τ} {j : Party G} (h : Added s₀ R τ j s) (len : s'.runs.length = s.runs.length + 1)
    (old : ∀ c, s₀.runs.length ≤ c → c < s.runs.length → s'.runs[c]? = s.runs[c]?) (new : s'.runs[s.runs.length]? = some (R j)) (tags : s.tags ⊆ s'.tags)
    (tag : τ j ∈ s'.tags) : Added s₀ R τ (j + 1) s' := by
  refine ⟨by rw [len, h.1]; rfl, fun i hi => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hi with u | u
  · exact ⟨(old _ (by omega) (by rw [h.1]; omega)).trans (h.2 i u).1, tags (h.2 i u).2⟩
  · obtain rfl : i = j := Fin.ext u
    exact ⟨h.1 ▸ new, tag⟩
theorem Added.half {t : Task G} {own no D₀ q₀} {s₀ s : State G} {f : Party G → Outgoing G OutputShares}
    {k : Party G → Broadcast G → (Party G → Vals) → PostCommit G (Option ReadyBatch)} (hq : ∀ j, q₀ j = .send (f j) (k j))
    (h : Added s₀ (fun j => settleRun ⟨j, D₀, (no j, own j), [], none, none⟩ (q₀ j)) (fun j => (j, D₀, ((f j).body (own j)).entry)) G.n s) :
    LHalfW g t univ own no D₀ q₀ (fun j => s₀.runs.length + j) 0 ∅ s := by
  have q0 (j) : lateAtW g t univ own q₀ 0 j = ([], q₀ j) := by rw [lateAtW, hq]; rfl
  refine ⟨fun j _ => ?_, fun i _ m hm f' k' hf _ => ?_, fun i _ m hm key sh u => ?_, fun i _ m hm key u => ?_⟩
  · rw [if_neg (notMem_empty j), (h.2 j j.2).1, lrunW, lqW, q0]
  all_goals obtain rfl : m = 0 := by simpa using hm
  · rw [lqW, q0, hq] at hf; cases hf; exact (h.2 i i.2).2
  all_goals rw [q0] at u; cases u
include hA
theorem gather_enter (hC : G.corrupt = ∅) {key : KeyInfo} {K : Size} (hK : K.slots = 0) {T δ r} (hδ : ∀ r : Row, δ r ∈ (Moulin.Engine.nth <$> each 64 fun _ => dither r).support)
    {c c' : Party G → ℕ} (hc : ∀ j ∈ hon (.batch univ key K), c' j = c j) {n : ℕ} (hn : 1 ≤ n) (hcalm : CalmC (.batch univ key K) T δ r (n + 1))
    {κ : PrepResult G} (hd : ∀ j, after (.batch univ key K) j (L (.batch univ key K) T δ r (n + 1)) = .done κ) {w₀ : World G}
    (hw : HalfC (.batch univ key K) T δ r c n ∅ w₀) (s : State G) {v : View G}
    (hv : v.broadcast = (V (.batch univ key K) T δ r n).broadcast ∧ v.priv = (V (.batch univ key K) T δ r n).priv) (m : CoordRuns G) (one : 0 < G.n) :
    let t : Task G := .batch univ key K; let own := keepB T δ r univ key K w₀.committed n (fun _ => κ) s
    let q₀ := fun j => batchQ t key (D t T δ r (n + 1)) κ.revealed j
    ∃ w at' m' w' s', Goes g (listed xs A) (gather t v false fun j => move (.reply (c' j) v.broadcast (v.priv j))) m ((e + 1 : ℕ), (w₀, s))
      (A (e + 1), w, at') m' ((e + 2 : ℕ), (w', s')) ∧ (∀ j, Says g t univ own q₀ 0 j (w j) ∧ (at' j).2 = s.runs.length + j) ∧
      HalfC t T δ r c n univ w' ∧ w'.committed = passedAfter w₀.committed (rid₀ t T δ r) ∧ s'.reports = s.reports ∧ s'.attemptsSpent = s.attemptsSpent ∧
      LHalfW g t univ own (fun j => (entryAt t T δ r w₀.committed n j κ).runNo) (D t T δ r (n + 1)) q₀ (fun j => s.runs.length + j) 0 ∅ s' := by
  intro t own q₀
  have all : hon t = univ := by simp [hon, t, Task.parties, hC]
  choose f k hq he using fun j => batchQ_fly t key (D t T δ r (n + 1)) κ.revealed j
  have dg (P j) : (entryAt t T δ r P n j κ).transcript = D t T δ r (n + 1) := Transcript.after_plain (d := D t T δ r (n + 1)) hK
  obtain ⟨w, a, m', ⟨w', s'⟩, hg, -, hQ, -, h1, h2, h3, h4, h5, h6⟩ := Goes.gather2 (g := g) xs A e hA t v false
    (fun j => move (.reply (c' j) v.broadcast (v.priv j)))
    (fun i z => HalfC t T δ r c n (More.below t i) z.1 ∧ z.1.committed = (if i = 0 then w₀.committed else passedAfter w₀.committed (rid₀ t T δ r)) ∧
      z.2.stored = s.stored ∧ z.2.reports = s.reports ∧ z.2.attemptsSpent = s.attemptsSpent ∧ Added s (fun j => settleRun ⟨j, D t T δ r (n + 1),
        ((entryAt t T δ r w₀.committed n j κ).runNo, own j), [], none, none⟩ (q₀ j)) (fun j => (j, D t T δ r (n + 1), ((f j).body (own j)).entry)) i z.2)
    (fun j y c => y = .sent ((f j).body (own j)) ∧ c.2 = s.runs.length + j)
    (fun j hj ⟨w, s'⟩ ⟨hw₁, hpa, hrec, hrep, hmet, had⟩ => by
      have en : entryAt t T δ r w.committed n j κ = entryAt t T δ r w₀.committed n j κ := by
        rw [show w.committed = _ from hpa]; split_ifs; exacts [rfl, entryAt_idem ..]
      have hy := enter_says (g := g) (entryAt t T δ r w₀.committed n j κ) key K (by rw [dg]; rfl) s' (f := f j) (k := k j) (by rw [dg]; exact hq j)
      have ow : update (entryAt t T δ r w₀.committed n j κ).out .key (cut (2944, 1280) ((s'.share t (entryAt t T δ r w₀.committed n j κ).party).getD 0)) = own j := by
        simp only [own, keepB, State.share, t, show s'.stored = s.stored from hrec]; rfl
      dsimp only at hy
      rw [ow] at hy
      obtain ⟨w', hst, hw', -, hp, -⟩ := step_passC g t T δ r (s', false) c (half_inj t T δ r hw) (Nat.lt_succ_self n) hcalm hw₁
        hj (not_below t j) (fun h => absurd h (by omega)) (hd j)
        (.sent ((f j).body (own j)), enteredBatch univ key K (entryAt t T δ r w₀.committed n j κ) (own j) s') (by rw [show (w, s').1.committed = w.committed from rfl, en]; exact hy)
      refine ⟨_, (w', enteredBatch univ key K (entryAt t T δ r w₀.committed n j κ) (own j) s'), fun m σ => Goes.move _ m σ ?_, ⟨rfl, had.1⟩, by rwa [below_in t hj], ?_, hrec, hrep, hmet,
        had.step (by simp [enteredBatch]) (fun c _ u => List.getElem?_append_left u) ?_ (fun x u => ?_) ?_⟩
      · rw [hc j hj, hv.1, hv.2]; exact walk_of_mem g T δ hδ hst
      · rw [if_neg (Nat.succ_ne_zero _), hp, show w.committed = _ from hpa]; split_ifs; exacts [rfl, passedAfter_idem ..]
      · simp only [enteredBatch, batchRun0, dg]; exact List.getElem?_concat_length
      · simp only [enteredBatch, batchTags]; split; split_ifs; exacts [List.mem_cons_of_mem _ u, u, u]
      · have : batchQ t key (D t T δ r (n + 1)) κ.revealed j = _ := hq j
        simp only [enteredBatch, batchTags, dg, entryAt_fields, t] at this ⊢
        simp only [this, he j]; split_ifs with u; exacts [List.mem_cons_self, (u (mem_univ j)).elim])
    (fun j hj => (hj (all ▸ mem_univ j)).elim) m (w₀, s) ⟨by rwa [below_zero], rfl, rfl, rfl, rfl, rfl, by simp⟩
  rw [below_all, all] at h1
  refine ⟨w, a, m', w', s', hg, fun j => ⟨⟨fun f' k' u => ?_, fun b u => ?_⟩, (hQ j (all ▸ mem_univ j)).2⟩, h1, h2.trans (if_neg one.ne'), h4, h5,
    Added.half hq h6⟩ <;> simp only [lqW, lateAtW, q₀, hq j, servedW] at u <;> cases u
  exact (hQ j (all ▸ mem_univ j)).1
omit hA in
theorem wave_says (s : State G) (c : ℕ) (a : OnlineRun G) (hc : s.runs[c]? = some a) (pool : ReadyBatch) (hk : a.result = some (some pool)) (ts : List ℕ) (msg : Bytes)
    (hts : ts ≠ [] ∧ ts.Pairwise (· < ·) ∧ (∀ τ ∈ ts, pool.image τ ≠ none) ∧ s.attemptsSpent + (if a.transcript.task.IsSpender a.party then ts.length else 0) ≤ G.maxAttempts)
    {y s'} (h : fixed g (State.answer realHooks (.sign c ts msg) s) = PMF.pure (y, s')) {f k} (hf : waveQ a.transcript.task a.party pool ts msg (muAt g pool msg) = .send f k) :
    y = .sent (f.body a.own.2) := by
  obtain ⟨k₀, hq, -⟩ := signing_start a.transcript.task a.party pool ts msg
  have hlt := (List.getElem?_eq_some_iff.1 hc).1
  unfold waveQ at hf; rw [hq] at hf
  simp only [State.answer, hc, hk] at h
  rw [if_pos hts, hq, late_ask g _ s.runs.length ⟨a.party, ⟨a.transcript.task, { request := (ts, msg) } :: a.transcript.past⟩, a.own, [], none, none⟩ (by simp),
    serve_spend, PMF.pure_bind] at h
  dsimp only at h hf
  rw [show Hop.eval g (digest hash (pool.key.pk pool.A) msg) = muAt g pool msg from rfl, hf,
    late_fly g _ s.runs.length ⟨a.party, ⟨a.transcript.task, { request := (ts, msg) } :: a.transcript.past⟩, a.own, [], none, none⟩ (by simp)] at h
  exact (congrArg Prod.fst (pure_inj h)).symm
theorem gather_open (hC : G.corrupt = ∅) {t : Task G} (hold : t.parties = univ) {D₀ : Transcript G} (hD : D₀.task = t) {no own} {p : Party G → ReadyBatch} {c : Party G → ℕ}
    (inj : Injective c) (msg : Bytes) (w₀ : World G) (s : State G) (met : s.attemptsSpent + G.n ≤ G.maxAttempts) (img : ∀ j, (p j).image 0 ≠ none)
    (runs : ∀ j, ∃ a ∈ s.runs[c j]?, a.party = j ∧ a.transcript = D₀ ∧ a.own = (no j, own j) ∧ a.result = some (some (p j))) (v : View G) (m : CoordRuns G) :
    let q₀ := fun j => waveQ t j (p j) [0] msg (muAt g (p j) msg)
    ∃ w at' m' s', Goes g (listed xs A) (gather t v true fun j => move (.online (.sign (c j) [0] msg))) m ((e + 1 : ℕ), (w₀, s))
      (A (e + 1), w, at') m' ((e + 2 : ℕ), (w₀, s')) ∧ (∀ j, Says g t univ own q₀ 0 j (w j) ∧ (at' j).2 = s.runs.length + j) ∧
      s'.reports = s.reports ∧ LHalfW g t univ own no (waveDg D₀ [0] msg) q₀ (fun j => s.runs.length + j) 0 ∅ s' := by
  intro q₀
  subst hD
  have all : hon D₀.task = univ := by simp [hon, hold, hC]
  have fl (j) : ∃ f k, q₀ j = .send f k ∧ ∀ o, (f.body o).entry = 0 := by
    obtain ⟨k, hq, hk⟩ := signing_start D₀.task j (p j) [0] msg
    obtain ⟨f, k', hf, -, hen⟩ := hk (muAt g (p j) msg)
    exact ⟨f, k', by simp only [q₀, waveQ, hq]; exact hf, hen⟩
  choose f k hq he using fl
  obtain ⟨w, a, m', ⟨w', s'⟩, hg, -, hQ, -, rfl, h2, -, -, h5⟩ := Goes.gather2 (g := g) xs A e hA D₀.task v true
    (fun j => move (.online (.sign (c j) [0] msg)))
    (fun i z => z.1 = w₀ ∧ z.2.reports = s.reports ∧ z.2.attemptsSpent ≤ s.attemptsSpent + i ∧ (∀ j : Party G, i ≤ j.val → z.2.runs[c j]? = s.runs[c j]?) ∧
      Added s (fun j => settleRun ⟨j, waveDg D₀ [0] msg, (no j, own j), [], none, none⟩ (q₀ j))
        (fun j => (j, waveDg D₀ [0] msg, ((f j).body (own j)).entry)) i z.2)
    (fun j y c => y = .sent ((f j).body (own j)) ∧ c.2 = s.runs.length + j)
    (fun j hj ⟨w, s'⟩ ⟨h1, hrep, hmet, hold', had⟩ => by
      obtain ⟨x, hx, x1, x2, x3, x4⟩ := runs j
      have hx' : s'.runs[c j]? = some x := (hold' j le_rfl).trans hx
      have hts : [0] ≠ [] ∧ [0].Pairwise (· < ·) ∧ (∀ τ ∈ [0], (p j).image τ ≠ none) ∧
          s'.attemptsSpent + (if x.transcript.task.IsSpender x.party then [0].length else 0) ≤ G.maxAttempts := ⟨by simp, by simp, by simpa using img j, by
        have : j.val < G.n := j.2
        dsimp only at hmet; split_ifs <;> simp <;> omega⟩
      obtain ⟨y, s₂, hfix, len, tg, -, -, rp, -, tag, mt, oth, new⟩ := wave_step g s' (c j) x hx' (p j) x4 [0] msg hts
      have sy := wave_says s' (c j) x hx' (p j) x4 [0] msg hts hfix (f := f j) (k := k j) (by rw [x1, x2]; exact hq j)
      have lt (i) : c i < s.runs.length := let ⟨_, u, _⟩ := runs i; (List.getElem?_eq_some_iff.1 u).1
      refine ⟨y, (w, s₂), fun m σ => Goes.move _ m σ (walk_afterH g _ w s' s₂ y hfix), ⟨by rw [sy, x3], had.1⟩, h1, rp.trans hrep, ?_, fun i hi => ?_,
        had.step len (fun c' u v => oth c' (by have := lt j; omega) v) ?_ tg ?_⟩
      · dsimp only at hmet ⊢; rw [mt]; split_ifs <;> simp <;> omega
      · exact (oth _ (inj.ne fun e => by subst e; omega) (by have := lt i; have := had.1; dsimp only at this; omega)).trans (hold' i (by omega))
      · rw [new, waveRun, x1, x2, x3]; rfl
      · have := tag (by rw [x1, x2, hold]; exact mem_univ _)
        rw [x1, x2] at this; rw [he j (own j)]; exact this)
    (fun j hj => (hj (all ▸ mem_univ j)).elim) m (w₀, s) ⟨rfl, rfl, le_rfl, fun _ _ => rfl, rfl, by simp⟩
  refine ⟨w, a, m', s', hg, fun j => ⟨⟨fun f' k' u => ?_, fun b u => ?_⟩, (hQ j (all ▸ mem_univ j)).2⟩, h2, Added.half hq h5⟩ <;>
    simp only [lqW, lateAtW, hq j, servedW] at u <;> cases u
  exact (hQ j (all ▸ mem_univ j)).1
theorem gather_capped (hC : G.corrupt = ∅) {t : Task G} (hold : t.parties = univ) {i : Party G} (lead : t.IsLeader i) (w₀ : World G) (s : State G)
    (cap : ∃ a ∈ w₀.runs, a.transcript.task = t ∧ a.party = i) (one : t.cap.2 = 1) (v : View G) (m : CoordRuns G) :
    ∃ w at' m' w', Goes g (listed xs A) (gather t v true fun j => move (.start j t)) m ((e + 1 : ℕ), (w₀, s))
      (A (e + 1), w, at') m' ((e + 2 : ℕ), (w', s)) ∧ (∀ j, w j = .quiet ∨ w j = .sent {}) ∧ w i = .quiet ∧ w₀.runs ⊆ w'.runs ∧ w'.committed = w₀.committed ∧
      w'.tables = w₀.tables := by
  have all : hon t = univ := by simp [hon, hold, hC]
  obtain ⟨w, a, m', ⟨w', s'⟩, hg, -, hQ, -, rfl, h2, h3⟩ := Goes.gather2 (g := g) xs A e hA t v true (fun j => move (.start j t))
    (fun _ z => z.2 = s ∧ w₀.runs ⊆ z.1.runs ∧ z.1.committed = w₀.committed ∧ z.1.tables = w₀.tables) (fun j y _ => (y = .quiet ∨ y = .sent {}) ∧ (j = i → y = .quiet))
    (fun j hj ⟨w, s'⟩ ⟨h1, h2, h3⟩ => by
      let y : Response G × World G := if w.Starts j t (s'.share t j).isSome then (Response.sent {}, w.begun Task.plan j t) else (.quiet, w)
      refine ⟨y.1, (y.2, s'), fun m σ => Goes.move _ m σ (Walk.map (fun r : (Response G × World G) × State G => (r.1.1, r.1.2, r.2)) (a := (y, s')) ?_),
        ⟨?_, fun e => ?_⟩, h1, ?_, ?_⟩
      · rw [answer_start]; exact .ret _
      · simp only [y]; split_ifs; exacts [.inr rfl, .inl rfl]
      · subst e
        obtain ⟨a, ma, a1, a2⟩ := cap
        refine congrArg Prod.fst (if_neg fun st => ?_)
        have := st.2.2.2.2 lead
        rw [one, Nat.lt_one_iff, List.countP_eq_zero] at this
        exact this a (h2 ma) (by simp [a1, a2, lead])
      · simp only [y]; split_ifs; exacts [fun _ u => List.mem_append_left _ (h2 u), h2]
      · simp only [y]; split_ifs <;> exact h3)
    (fun j hj => (hj (all ▸ mem_univ j)).elim) m (w₀, s) ⟨rfl, fun _ => id, rfl, rfl⟩
  exact ⟨w, a, m', w', hg, fun j => (hQ j (all ▸ mem_univ j)).1, (hQ i (all ▸ mem_univ i)).2 rfl, h2, h3⟩
end MoulinHelped.Witness.Beside

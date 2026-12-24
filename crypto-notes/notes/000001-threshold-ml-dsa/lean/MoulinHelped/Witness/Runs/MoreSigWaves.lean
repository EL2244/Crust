import MoulinHelped.Proof.Approvals.CoreAll
import MoulinHelped.Witness.Runs.LiarsHost2
import MoulinHelped.Witness.Runs.RestFitsLate
import MoulinHelped.Witness.Runs.SignsAll
import MoulinHelped.Witness.Runs.WaveRounds
open Common.Hop MoulinHelped.Approvals MoulinHelped.Approvals.Core
noncomputable section
namespace MoulinHelped.Witness.More
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common MoulinHelped.Approvals.Core MoulinHelped.Linking.Mch
variable {G : Setup} {g : Oracles}

theorem does_of_step {x : Move G} {z y : Play G} {r : x.Reply}
    (h : (r, y) ∈ (step Task.plan (at' Task.plan g) x z).support) : Does g x (z.1, z.2.1) r (y.1, y.2.1) := by
  obtain ⟨w, s, b⟩ := z
  simp only [step] at h
  rw [show at' Task.plan g = μL g from rfl, ← answer_φ g x w] at h
  have hy : (r, y) ∈ ((fixed g ((answer Task.plan (μR (G := G)) x w).run s)).map
      fun q => (q.1.1, q.1.2, (q.2, b))).support := by
    simp only [φ, StateT.run, PMF.map_comp] at h; exact h
  obtain ⟨q, hq, he⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  unfold Does
  simp only [host, fixed_map]
  exact (PMF.mem_support_map_iff _ _ _).2 ⟨q, hq, rfl⟩

theorem inv_path (hG : G.Ok) {z z' : Play G} {xs : List (Move G)} (h : Path Task.plan g z xs z') (i : Core.Inv (z.1, z.2.1)) :
    Core.Inv (z'.1, z'.2.1) := by
  induction h with
  | nil => exact i
  | cons x z r y xs z' hx _ ih => exact ih (Core.step hG x _ r _ i (does_of_step hx)).1

theorem inv_reached (hG : G.Ok) {z : Play G} (h : Reached g z) : Core.Inv (z.1, z.2.1) :=
  h.elim fun _ hp => inv_path hG hp ⟨nofun, nofun, nofun, nofun, nofun, nofun, nofun, nofun, nofun⟩

theorem waves_does {x : Move G} (hx : NoWave x) {z z' : GameState G} {y : x.Reply} (i : Core.Inv z) (d : Does g x z y z') :
    z'.2.sessions = z.2.sessions := by
  obtain ⟨w, s⟩ := z; obtain ⟨w', s'⟩ := z'
  cases x with
  | look => have := does_at (U := fun r => r.2 = s) d (at_pure rfl); exact congrArg State.sessions this
  | abort e => exact congrArg State.sessions (does_at d (at_stop g i.waits e)).2.1
  | start j t =>
    refine congrArg State.sessions (does_at (U := fun r => r.2 = s) d ?_)
    rw [answer_start]
    refine at_then g (at_pure (P := (· = ((s.share t j).isSome, s))) rfl) fun b s' u => ?_
    cases u
    split_ifs <;> exact at_pure rfl
  | reply e r p =>
    obtain ⟨-, ⟨-, -, u, -⟩ | ⟨j, dg, -, -, -, ⟨u, -⟩ | ⟨-, -, -, u, -⟩⟩⟩ := does_at d (at_reply g i.waits i.runs e r p)
    exacts [congrArg State.sessions u, congrArg State.sessions u, u]
  | online x =>
    cases x with
    | ora z => exact congrArg State.sessions (does_at (U := fun r => r.2 = s) d (at_map (at_map (at_any fun _ => rfl))))
    | look => exact congrArg State.sessions (does_at (U := fun r => r.2 = s) d (at_map (at_pure rfl)))
    | next e r p =>
      obtain ⟨-, ⟨-, u⟩ | ⟨j, dg, -, -, -, u, -⟩⟩ := does_after d (at_next g i.runs e r p)
      exacts [congrArg State.sessions u, u]
    | sign e ts m => exact absurd rfl (hx e ts m).1
    | fastSign e ts m v => exact absurd rfl ((hx e ts m).2 v)
    | fastNext e r v =>
      obtain ⟨-, ⟨-, u⟩ | ⟨j, dg, -, -, -, -, u, -⟩⟩ := does_after d (at_onward g i.runs i.briefs e r v)
      exacts [congrArg State.sessions u, u]
    | peek e r =>
      have h : At g (fun y : (OnlineMove.peek e r : OnlineMove G).Reply × State G => y.2 = s) (State.answer realHooks (.peek e r) s) := by
        simp only [State.answer]; split
        exacts [at_map (at_any fun _ => rfl), at_pure rfl]
      exact congrArg State.sessions (does_after d h).2

theorem waves_pathN (hG : G.Ok) {z z' : Play G} {xs : List (Move G)} (h : PathN g z xs z') (i : Core.Inv (z.1, z.2.1)) :
    z'.2.1.sessions = z.2.1.sessions := by
  obtain ⟨h, hx⟩ := h
  induction h with
  | nil => rfl
  | cons x z r y xs z' hs _ ih =>
    exact (ih (Core.step hG x _ r _ i (does_of_step hs)).1 fun x' h' => hx x' (List.mem_cons_of_mem _ h')).trans
      (waves_does (hx x List.mem_cons_self) i (does_of_step hs))

theorem wave_adds {s s' : State G} {c : ℕ} {a : OnlineRun G} (hc : s.runs[c]? = some a) {pool : ReadyBatch}
    (hk : a.result = some (some pool)) {ts : List ℕ} {msg : Bytes}
    (hts : ts ≠ [] ∧ ts.Pairwise (· < ·) ∧ (∀ τ ∈ ts, pool.image τ ≠ none) ∧
      s.attemptsSpent + (if a.transcript.task.IsSpender a.party then ts.length else 0) ≤ G.maxAttempts) {y : Response G}
    (h : fixed g (State.answer realHooks (.sign c ts msg) s) = PMF.pure (y, s')) :
    s'.sessions = (pool.key.keyNo, waveDg a.transcript ts msg, msg, muAt g pool msg) :: s.sessions := by
  obtain ⟨k, hq, hk1⟩ := signing_start a.transcript.task a.party pool ts msg
  obtain ⟨f, k', hf, -, -⟩ := hk1 (muAt g pool msg)
  simp only [State.answer, hc, hk] at h
  rw [if_pos hts, hq, late_ask g _ s.runs.length ⟨a.party, ⟨a.transcript.task, { request := (ts, msg) } :: a.transcript.past⟩, a.own, [], none, none⟩
    (by simp), serve_spend, PMF.pure_bind] at h
  dsimp only at h
  rw [show Hop.eval g (digest hash (pool.key.pk pool.A) msg) = muAt g pool msg from rfl, hf,
    late_fly g _ s.runs.length ⟨a.party, ⟨a.transcript.task, { request := (ts, msg) } :: a.transcript.past⟩, a.own, [], none, none⟩ (by simp)] at h
  rw [← (Prod.mk.inj (pure_inj h)).2]
  rfl

variable (g) (t : Task G) (S : Finset (Party G)) (own : Party G → OutputShares) (no : Party G → ℕ) (D₀ : Transcript G)
  (q₀ : Party G → PostCommit G (Option ReadyBatch))

theorem late_listN (hC : G.corrupt = ∅) (d : Party G → ℕ) (hdi : Set.InjOn d S) {N n : ℕ} (hn : n < N) (hcalm : LCalmW g t S own q₀ N)
    (w : World G) (b : Bool) : ∀ (l : List (Party G)) (D' : Finset (Party G)) (s : State G), l.Nodup →
    (∀ j ∈ l, j ∈ S ∧ j ∉ D') → LHalfW g t S own no D₀ q₀ d n D' s →
    ∃ xs s', PathN g (w, (s, b)) xs (w, (s', b)) ∧ LHalfW g t S own no D₀ q₀ d n (D' ∪ l.toFinset) s' ∧ KeepsW s s'
  | [], D', s, _, _, hs => ⟨[], s, PathN.nil g _, by simpa using hs, KeepsW.refl s⟩
  | j :: l, D', s, hnd, hl, hs => by
    obtain ⟨hj, hjD⟩ := hl j List.mem_cons_self
    obtain ⟨said, s₁, hfix, hs₁, k1, k2, k3, k4⟩ := late_halfW g t S own no D₀ q₀ hC d hdi hn hcalm hs hj hjD
    have hp₁ := PathN.single g (after_mem g w s b _ _ s₁ hfix)
    obtain ⟨xs, s', hp, hs', hk⟩ := late_listN hC d hdi hn hcalm w b l (insert j D') s₁ (List.nodup_cons.1 hnd).2
      (fun i hi => ⟨(hl i (List.mem_cons_of_mem _ hi)).1, by
        rw [mem_insert]; rintro (rfl | h)
        · exact (List.nodup_cons.1 hnd).1 hi
        · exact (hl i (List.mem_cons_of_mem _ hi)).2 h⟩) hs₁
    refine ⟨_ ++ xs, s', PathN.append g hp₁ hp, ?_, KeepsW.trans ⟨k1, k2, k3, k4⟩ hk⟩
    have e : D' ∪ (j :: l).toFinset = insert j D' ∪ l.toFinset := by ext i; simp
    rw [e]; exact hs'

theorem late_roundsN' (hC : G.corrupt = ∅) (d : Party G → ℕ) (hdi : Set.InjOn d S) {N : ℕ} (hcalm : LCalmW g t S own q₀ N)
    (w : World G) (b : Bool) : ∀ (k n : ℕ) (s : State G), n + k ≤ N → LHalfW g t S own no D₀ q₀ d n ∅ s →
    ∃ xs s', PathN g (w, (s, b)) xs (w, (s', b)) ∧ LHalfW g t S own no D₀ q₀ d (n + k) ∅ s' ∧ KeepsW s s'
  | 0, n, s, _, hs => ⟨[], s, PathN.nil g _, hs, KeepsW.refl s⟩
  | k + 1, n, s, hk, hs => by
    obtain ⟨xs₁, s₁, hp₁, hs₁, hk₁⟩ := late_listN g t S own no D₀ q₀ hC d hdi (n := n) (by omega) hcalm w b
      (S.sort (· ≤ ·)) ∅ s (sort_nodup _ _) (fun j hj => ⟨(mem_sort _).1 hj, notMem_empty _⟩) hs
    have hs₁' := LHalfW.next g t S own no D₀ q₀ (by simpa using hs₁)
    obtain ⟨xs, s', hp, hs', hk'⟩ := late_roundsN' hC d hdi hcalm w b k (n + 1) s₁ (by omega) hs₁'
    exact ⟨_ ++ xs, s', PathN.append g hp₁ hp, by rwa [show n + (k + 1) = n + 1 + k by omega], KeepsW.trans hk₁ hk'⟩

theorem waves_only (d : Party G → ℕ) (hd : Function.Injective d) (own : Party G → ℕ × OutputShares) (p : Party G → ReadyBatch)
    (ts : List ℕ) (m : Bytes) (hts : ts ≠ [] ∧ ts.Pairwise (· < ·)) (hp : ∀ j, ∀ τ ∈ ts, (p j).image τ ≠ none)
    (w : World G) (b : Bool) : ∀ (l : List (Party G)) (s : State G), l.Nodup → (∀ j ∈ l, LoadsAt s d own p D₀ j) →
    s.attemptsSpent + l.length * ts.length ≤ G.maxAttempts →
    ∃ xs s', Path Task.plan g (w, (s, b)) xs (w, (s', b)) ∧ s'.runs.length = s.runs.length + l.length ∧
      (∀ x ∈ s.tags, x ∈ s'.tags) ∧ s'.stored = s.stored ∧
      (∀ j ∈ l, j ∈ D₀.task.parties → (j, waveDg D₀ ts m, (0 : Party G → MoulinMajority.Vals)) ∈ s'.tags) ∧
      s'.sessions = (l.reverse.map fun j => ((p j).key.keyNo, waveDg D₀ ts m, m, muAt g (p j) m)) ++ s.sessions ∧
      (∀ i, i < s.runs.length → (∀ j ∈ l, i ≠ d j) → s'.runs[i]? = s.runs[i]?) ∧
      (∀ k (hk : k < l.length), ∃ a, a.party = l[k] ∧ a.transcript = D₀ ∧ a.own = own l[k] ∧
        s'.runs[s.runs.length + k]? = some (waveRun a (p l[k]) ts m (muAt g (p l[k]) m)))
  | [], s, _, _, _ => ⟨[], s, .nil _, by simp, fun _ h => h, rfl, by simp, by simp, fun _ _ _ => rfl,
      fun k hk => absurd hk (by simp)⟩
  | j :: l, s, hnd, hl, hmet => by
    obtain ⟨a, ha, hseat, hdg, hown, hkept⟩ := hl j List.mem_cons_self
    have hts' : ts ≠ [] ∧ ts.Pairwise (· < ·) ∧ (∀ τ ∈ ts, (p j).image τ ≠ none) ∧
        s.attemptsSpent + (if a.transcript.task.IsSpender a.party then ts.length else 0) ≤ G.maxAttempts := by
      refine ⟨hts.1, hts.2, hp j, ?_⟩
      simp only [List.length_cons] at hmet
      split_ifs <;> nlinarith
    obtain ⟨y, s₁, hfix, hlen, htg, -, hrec, -, -, htag, hmet1, hother, hnew⟩ := wave_step g s (d j) a ha (p j) hkept ts m hts'
    have hadd := wave_adds ha hkept hts' hfix
    have hp₁ := Path.single g (after_mem g w s b _ y s₁ hfix)
    have hl₁ : ∀ i ∈ l, LoadsAt s₁ d own p D₀ i := by
      intro i hi
      obtain ⟨a', ha', h1, h2, h3, h4⟩ := hl i (List.mem_cons_of_mem _ hi)
      have hij : d i ≠ d j := fun h => (List.nodup_cons.1 hnd).1 (hd h ▸ hi)
      have hlt : d i < s.runs.length := by rcases List.getElem?_eq_some_iff.1 ha' with ⟨h, -⟩; exact h
      exact ⟨a', by rw [hother _ hij hlt, ha'], h1, h2, h3, h4⟩
    obtain ⟨xs, s', hp, hlen', htg', hrec', htag', hwv', hother', hruns'⟩ :=
      waves_only d hd own p ts m hts hp w b l s₁ (List.nodup_cons.1 hnd).2 hl₁
        (by rw [hmet1]; simp only [List.length_cons] at hmet; split_ifs <;> nlinarith)
    refine ⟨_ ++ xs, s', Path.append g hp₁ hp, by rw [hlen', hlen]; simp; omega, fun x hx => htg' x (htg x hx),
      hrec'.trans hrec, fun i hi ho => ?_, by rw [hwv', hadd, hdg]; simp, fun i hi hne => ?_, fun k hk => ?_⟩
    · rcases List.mem_cons.1 hi with rfl | hi
      · have := htg' _ (htag (by rw [hseat, hdg]; exact ho))
        rw [hseat, hdg] at this; exact this
      · exact htag' i hi ho
    · rw [hother' i (by omega) fun j' hj' => hne j' (List.mem_cons_of_mem _ hj'), hother i (hne j List.mem_cons_self) hi]
    · cases k with
      | zero =>
        refine ⟨a, hseat, hdg, hown, ?_⟩
        have hne : ∀ j' ∈ l, s.runs.length ≠ d j' := by
          intro j' hj' h
          obtain ⟨a', ha', -⟩ := hl j' (List.mem_cons_of_mem _ hj')
          have : d j' < s.runs.length := by rcases List.getElem?_eq_some_iff.1 ha' with ⟨h, -⟩; exact h
          omega
        rw [Nat.add_zero, hother' s.runs.length (by omega) hne, hnew]
        rfl
      | succ k =>
        obtain ⟨a', h1, h2, h3, h4⟩ := hruns' k (by simpa using hk)
        refine ⟨a', h1, h2, h3, ?_⟩
        rw [show s.runs.length + (k + 1) = s₁.runs.length + k by rw [hlen]; omega]
        exact h4
end MoulinHelped.Witness.More

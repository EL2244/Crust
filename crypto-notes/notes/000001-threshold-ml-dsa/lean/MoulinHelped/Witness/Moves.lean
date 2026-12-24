import MoulinHelped.Statement
import Common.Hops.Proof.LawVia
/-! # The game gives the adversary what it says

A bound on a game survives each change that takes a move from the adversary, hides a reply or makes a premise harder to meet. The witnesses of
`Witness/Runs` show that some course of the game reaches each end. The claims here hold on each state: they name the setups, tasks and adversaries that
the premises take, the size of the added terms, the moves that are answered and what the answers show. -/
set_option exponentiation.threshold 600
noncomputable section
namespace MoulinHelped.Witness.Moves
open Classical Finset Function Common Shared.Games Moulin.Proof MoulinMajority
variable {G : Setup}

/-- Committees of up to 128 parties with rising points are fit with each corrupt set of at most f members of a committee, for 1 ≤ f < T and max(T, 2 f + 1) ≤ N. -/
def Setups : Prop := ∀ G : Setup, (∀ j, G.point j ∈ Icc 1 128) → (∀ i j, G.committee i = G.committee j → i < j → G.point i < G.point j) →
  (∀ ρ, #(G.members ρ ∩ G.corrupt) ≤ G.f ρ) → (∀ j, let ρ := G.committee j
    1 ≤ G.f ρ ∧ G.f ρ < G.threshold ρ ∧ G.threshold ρ ≤ #(G.members ρ) ∧ 2 * G.f ρ < #(G.members ρ) ∧ G.params ρ = .c32) → G.Ok
/-- Each set of max(T, 2 f + 1) or more members may run a plain batch of 4, 8, .., 32 attempts for each T signers among them, and each set of T or more members may move the key to each other committee with the same parameters. -/
def Tasks : Prop := ∀ (G : Setup) (S : Finset (Party G)) (key : KeyInfo), S ⊆ G.members key.committee → S.Nonempty → G.threshold key.committee ≤ #S →
  (∀ i ∈ Icc 1 8, ∀ D ⊆ S.image G.point, 2 * G.f key.committee < #S → #D = G.threshold key.committee → (Task.batch S key ⟨4 * i, 0, 0, D⟩).Ok) ∧
  ∀ ρ ≠ key.committee, G.params ρ = G.params key.committee → (G.members ρ).Nonempty → (Task.reshare S key ρ).Ok
/-- The premise on a classical adversary holds up to the caps, where the first count reads the calls of oracles alone and the second all other moves alone. -/
def Counts : Prop := ∀ (G : Setup) (A : Adversary G Win) (n M : ℕ), G.Ok → G.maxKeys ≤ 2 ^ 23 → G.maxBatches ≤ 2 ^ 64 → G.maxAttempts ≤ 2 ^ 64 →
  M ≤ 2 ^ 90 → n ≤ 2 ^ 258 → (∀ i, Law.Calls (· matches .online (.ora _)) (A i) n) → (∀ i, Law.Calls (fun x => !(x matches .online (.ora _))) (A i) M) →
  Classical G A n M
/-- For one key and 2^35 runs, the loss is the factor 1.07 on the power 511/512, beside 2^-132. -/
def Loss : Prop := ∀ (G : Setup) adv, G.maxKeys = 1 → G.maxRuns ≤ 2 ^ 35 → loss G adv ≤ 1.07 * adv 0 ^ (511 / 512 : ℝ) + 1 / 2 ^ 132
/-- The game begins on the empty state, answers moves by `host` on true streams and draws, and reads its verdict on the last state. -/
def Verdict : Prop := ∀ (G : Setup) (A : Adversary G Win), forgery G A = (Game.on Box.Ora.law (pure ((), (⟨[], [], [], []⟩, ⟨[], [], [], [], [], 0, {}⟩)))
  (host (mode realHooks fun _ _ _ => pure 0)) fun a z => KeyOnly.stock false false a z.2).chance A
/-- A valid signature with at most 55 hints wins if each phase on its message under this key has an honest signer that has sent no first message, in six rounds
or in four, whoever else has. -/
def Unsigned : Prop := ∀ (G : Setup) (g : (z : Box.Ora) → z.Ans) (s : State G) no m σ, ∀ y ∈ s.stored[no]?,
  fixed g (verify hash (y.2.1.pk (g (.a y.2.1.rho))) m σ) = .pure True → #{i | σ.h i} ≤ 55 →
  (∀ x ∈ s.sessions, x.1 = y.2.1.keyNo → x.2.2.1 = m → ∃ j ∈ x.2.1.task.signers, j ∉ G.corrupt ∧ (∀ τ ∈ s.tags, τ.1 = j → τ.2.1 ≠ x.2.1) ∧
    ∀ z ∈ s.fast.marks, z.1 ≠ (j, x.2.1)) → fixed g (KeyOnly.stock false false (.forged no m σ) s) = .pure true
/-- A look shows all tags, the number of runs, the last steps and the public parts of stored shares. An oracle answers each call. -/
def Looks : Prop := ∀ (G : Setup) (m : Type → Type) [Monad m] ρ (μ : Mode G m) (η : Hooks G m) (w : World G) (s : State G),
  answer ρ μ .look w = pure ((w.tags, w.runs.length), w) ∧
  State.answer η .look s = pure ((s.tags, s.runs.map (·.log.head?.elim .other (·.1.step)), s.stored.map fun y => (y.1, y.2.1)), s) ∧
  ∀ z, State.answer η (.ora z) s = (·, s) <$> η.lift (call z)
/-- A start is taken if it passes the five tests of `Witness.Refuses`, however many other runs are open, and a step that sends shows its message on what the run holds. -/
def Starts : Prop := ∀ (G : Setup) ρ (μ : Mode G Id) (w : World G),
  (∀ j (t : Task G), t.Ok → j ∈ t.parties ∪ t.receivers → j ∉ G.corrupt → w.runs.length < G.maxRuns → μ.takes t j = true →
    w.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = t.cap.1) < t.cap.2 ∨ ¬ t.IsLeader j →
    ∃ a : PrepRun G, a.party = j ∧ a.transcript = ⟨t, []⟩ ∧
      answer ρ μ (.start j t) w = World.settle { w with runs := w.runs ++ [a] } μ w.runs.length a ((ρ t).party t j)) ∧
  ∀ c a s k, (w.settle μ c a (.send s k)).1 = .sent (s.body (w.own a))
/-- The caps on key generations, batches and resharings are those of the setup, each counted apart. -/
def Caps : Prop := ∀ (G : Setup) ρ S key K, (Task.keygen ρ : Task G).cap = (0, G.maxKeys) ∧ (Task.batch S key K : Task G).cap = (1, G.maxBatches) ∧
  (Task.reshare S key ρ : Task G).cap = (2, G.maxReshares)
/-- A reply with the party's own entry is taken if each other sender is corrupt or has tagged its entry, and a spoiled tag gives a complaint. -/
def Takes : Prop := ∀ (G : Setup) (a : PrepRun G) tags apart r (p : Private G) k s b, a.wait = some k → a.log.head? = some (s, b) →
  let l := if s.spread then p.received false else r.list
  l a.party = b.entry a.party →
  ((∀ j ∈ s.echo, j ≠ a.party → j ∉ p.spoiled ∧ (j ∈ G.corrupt ∨ ¬ apart j ∧ ∃ e, (j, a.transcript, e) ∈ tags ∧ e a.party = l j)) →
    a.take tags apart r p = some (.inr (k r l))) ∧
  ∀ j ∈ s.echo, j ≠ a.party → j ∈ p.spoiled → ∃ i, a.take tags apart r p = some (.inl (.complaint i))
/-- The first reply names the streams that a party shares with corrupt parties, and in key generation with each party. The run then holds the named streams. -/
def Names : Prop := ∀ (G : Setup) ρ (μ : Mode G Id) (w : World G) c a r p k, w.runs[c]? = some a → a.transcript.past = [] →
  a.take w.tags (fun _ => False) r p = some (.inr k) → r.nonces a.party = .inl c → (∀ j i, r.nonces j = .inl i → i < w.runs.length) →
  ∃ (w' : World G) (b : PrepRun G), answer ρ μ (.reply c r p) w = w'.settle μ c b k ∧
    ∀ j x, j ∈ G.corrupt ∨ a.transcript.task matches .keygen _ → p.named j = some x → (w'.own b).streams j = x
/-- A run goes on at each later reply that it takes, before and after the commit point, whatever other runs its party has open. -/
def Continues : Prop := ∀ (G : Setup) c r (p : Private G),
  (∀ ρ (μ : Mode G Id) (w : World G) a k, w.runs[c]? = some a → a.transcript.past ≠ [] →
    a.take w.tags (fun j => a.transcript.past.length = 2 ∧ w.KeysDiffer a j) r p = some (.inr k) →
    ∃ (w' : World G) (b : PrepRun G), (w'.runs = w.runs ∧ w'.tags = w.tags) ∧ (b.party = a.party ∧ b.transcript.past = r :: a.transcript.past) ∧
      answer ρ μ (.reply c r p) w = w'.settle μ c b k) ∧
  ∀ (η : Hooks G Id) (s : State G) a k, s.runs[c]? = some a → a.take s.tags (fun _ => False) r p = some (.inr k) →
    ∃ s' : State G, s'.tags = s.tags ∧ (∃ b ∈ s'.runs[c]?, b.party = a.party ∧ b.own = a.own ∧ b.transcript.past = r :: a.transcript.past) ∧
      State.answer η (.next c r p) s = State.settle η c k s'
/-- A party takes a batch or a resharing on each share that it has stored, also on an older one. -/
def Holds : Prop := ∀ (G : Setup) first (s : State G) j key v S K ρ, (j, key, v) ∈ s.stored →
  ∀ t ∈ [Task.batch S key K, .reshare S key ρ], (mode realHooks first).takes t j s = pure (true, s)
/-- A batch that is told to abort while it waits, after its first reply and before the echo of its commit point, shows all its streams and dithers. -/
def Discloses : Prop := ∀ (G : Setup) ρ (μ : Mode G Id) (w : World G) c a, w.runs[c]? = some a → a.wait.isSome → a.transcript.task.attempts ≠ 0 →
  a.transcript.past ≠ [] → (∀ y ∈ a.log.head?, ¬ y.1.step matches .commit) →
  (answer ρ μ (.abort c) w).1 = .disclosed (w.own a).streams (w.own a).dither
/-- A ready batch opens a session on each message and each rising list of unspent attempts within the cap, which counts at the least honest signer alone. The session is a new run, and the other attempts stay. -/
def Signs : Prop := ∀ (G : Setup) (η : Hooks G Id) (s : State G) c a pool ts msg, s.runs[c]? = some a → a.result = some (some pool) → ts ≠ [] →
  ts.Pairwise (· < ·) → (∀ τ ∈ ts, pool.image τ ≠ none) →
  let met := if a.transcript.task.IsSpender a.party then s.attemptsSpent + ts.length else s.attemptsSpent
  let Kept (s' : State G) := s'.attemptsSpent = met ∧ (s'.runs[s.runs.length]?).map (·.party) = some a.party ∧
    ∃ a' ∈ s'.runs[c]?, ∃ left, a'.result = some (some left) ∧ ∀ τ ∉ ts, left.image τ = pool.image τ
  met ≤ G.maxAttempts → (∃ s', Kept s' ∧
    State.answer η (.sign c ts msg) s = State.settle η s.runs.length ((fun _ => none) <$> signing a.transcript.task a.party pool ts msg) s') ∧
    (a.party ∈ a.transcript.task.signers → ∀ x, ∃ s', Kept s' ∧
      State.answer η (.fastSign c ts msg x) s = State.fastSettle η s.runs.length x (fastSigning a.transcript.task a.party pool ts msg) s')
/-- After the commit point a step that sends shows its message on what the run holds, a helper shows its share of the deposit, and a peek shows the next step. -/
def Sends : Prop := ∀ (G : Setup) (η : Hooks G Id) (s : State G) c a, s.runs[c]? = some a →
  (∀ f k, ∀ b ∈ (State.runs (η.before a f.step s))[c]?, (State.settle η c (.send f k) s).1 = .sent (f.body b.own.2)) ∧
  (∀ pool, a.party ∉ a.transcript.task.signers → (State.settle η c (.done (some pool)) s).1 = .sent { sum := (a.ready (some pool)).own.2 .part }) ∧
  (∀ f k x, (State.fastSettle η c x (.send f k) s).1 = .sent { sum := (η.pad a f x s).1 }) ∧
  ∀ k r f k', s.fast.waits.lookup c = some k → k r 0 = .send f k' → (State.answer η (.peek c r) s).1 = f.step

theorem setups : Setups := fun G hp hm hc hs => by
  refine ⟨fun j => mem_Icc.1 (hp j), fun ρ => ⟨fun i hi j hj => hm i j ?_, hc ρ, ?_⟩⟩
  · simp only [Setup.members, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi hj
    rw [hi, hj]
  · refine (G.members ρ).eq_empty_or_nonempty.imp_right fun ⟨j, hj⟩ => ?_
    obtain rfl : G.committee j = ρ := by simpa [Setup.members] using hj
    obtain ⟨a, b, c, d, e⟩ := hs j
    exact ⟨⟨a, b⟩, max_le c d, e⟩
theorem tasks : Tasks := fun G S key h n t =>
  ⟨fun i hi D hD f e => ⟨h, n, ⟨max_le t f, e, hD⟩, by have := mem_Icc.1 hi; omega, by have := mem_Icc.1 hi; omega, Dvd.intro _ rfl, .inl ⟨rfl, rfl⟩⟩,
    fun _ a b c => ⟨h, n, t, a, b, c⟩⟩
theorem counts : Counts := fun G A n M ok a b c d e f g => by
  have o : (Move.isOra : Move G → Bool) = (· matches .online (.ora _)) := funext fun x => by cases x <;> rfl
  exact ⟨ok, ⟨a, b, c, d⟩, e, o ▸ f, by unfold Common.Sends; rw [o]; exact g⟩
theorem loss_size : Loss := fun G adv a b => by
  have b' : (G.maxRuns : ℝ) ≤ 2 ^ 35 := by exact_mod_cast b
  have c : (G.maxRuns : ℝ) / 2 ^ 329 + G.maxRuns / 2 ^ 169 ≤ 2 ^ 35 / 2 ^ 329 + 2 ^ 35 / 2 ^ 169 := by gcongr
  simp only [loss, a, range_one, sum_singleton]
  norm_num at c ⊢
  linarith
theorem verdict : Verdict := fun _ _ => rfl
theorem unsigned : Unsigned := fun G g s no m σ y hy ok few un => by
  have a : fixed g (adversaryWins false (.forged no m σ) s) = .pure true := by
    simp only [adversaryWins, Option.mem_def.1 hy, Option.elim]
    rw [Hop.fixed_bind, show fixed g (call (Box.Ora.a y.2.1.rho)) = .pure _ from rfl, PMF.pure_bind, Hop.fixed_bind, ok, PMF.pure_bind, Hop.fixed_bind]
    refine (congrArg _ (funext fun _ => ?_)).trans (PMF.bind_const ..)
    rw [Hop.fixed_pure]
    refine congrArg _ (@decide_eq_true _ (_) ⟨trivial, fun x hx e sg em => ?_⟩)
    obtain ⟨j, hj, hc, u, v⟩ := un x hx e em
    obtain ⟨τ, hτ, p, q⟩ | w := sg j (mem_sdiff.2 ⟨hj, hc⟩)
    · exact u τ hτ p q
    · obtain ⟨z, hz, e⟩ := List.mem_map.1 w
      exact v z hz e
  rw [KeyOnly.stock, Hop.fixed_map, a, PMF.pure_map]
  exact congrArg _ (by rw [Bool.true_and]; exact @decide_eq_true _ (_) few)
theorem looks : Looks := fun _ _ _ _ _ _ _ _ => ⟨rfl, rfl, fun _ => rfl⟩
theorem starts : Starts := fun G ρ μ w => by
  refine ⟨fun j t ok hj hc hr ht hl => ⟨⟨j, ⟨t, []⟩, (⟨fun _ => none, 0, ∅⟩, 0), [], none, none⟩, rfl, rfl, ?_⟩, fun _ _ _ _ => rfl⟩
  exact if_pos ⟨ok, mem_sdiff.2 ⟨hj, hc⟩, hr, ht, fun l => hl.resolve_right (not_not_intro l)⟩
theorem caps : Caps := fun _ _ _ _ _ => ⟨rfl, rfl, rfl⟩
theorem takes : Takes := fun G a tags apart r p k s b hk hb => by
  intro l hl
  simp only [Run.take, hk, hb, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq]
  rw [if_neg fun h => h.2 hl]
  refine ⟨fun h => ?_, fun j hj ne sp => ?_⟩
  · rw [filter_eq_empty_iff.2, min_empty]
    · rfl
    intro j hj
    obtain ⟨x, y⟩ := h j (mem_of_mem_erase hj) (ne_of_mem_erase hj)
    rintro (z | ⟨z, u⟩)
    · exact x z
    obtain ⟨v, e, he, h'⟩ := y.resolve_left z
    exact u.elim v fun u => u _ he ⟨rfl, rfl, h'⟩
  · generalize e : Finset.min (α := Party G) _ = y
    cases y with
    | top => exact absurd (.inl sp) (filter_eq_empty_iff.1 (Finset.min_eq_top.1 e) (mem_erase.2 ⟨ne, hj⟩))
    | coe i => exact ⟨i, rfl⟩
theorem names : Names := fun G ρ μ w c a r p k hc h0 ht hn hr => by
  simp only [answer, hc, h0, List.length_nil, show ¬ 0 = 2 by decide, false_and, ht, true_and, hn, zero_ne_one, if_false, if_true,
    if_neg (not_not_intro hr), Transcript.sid, List.getLast?_singleton, Option.map_some]
  split_ifs
  all_goals
    refine ⟨_, _, rfl, fun j x hj hx => ?_⟩
    simp only [World.own]
    rw [if_pos (by tauto), hx]; rfl
theorem continues : Continues := fun G c r p => by
  refine ⟨fun ρ μ w a k hc h0 ht => ?_, fun η s a k hc ht => ?_⟩
  · simp only [answer, hc, ht, mt List.length_eq_zero_iff.1 h0, false_and, if_false]
    repeat' split
    all_goals
      refine ⟨_, _, ?_, ?_, rfl⟩ <;> exact ⟨rfl, rfl⟩
  · simp only [State.answer, hc, ht]
    refine ⟨_, ?_, ?_, rfl⟩
    · rfl
    · exact ⟨_, List.getElem?_set_self (List.getElem?_eq_some_iff.1 hc).1, rfl, rfl, rfl⟩
theorem holds : Holds := fun G first s j key v S K ρ h t ht => by
  have : (s.share t j).isSome := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    obtain rfl | rfl := ht
    all_goals simp only [State.share]; split <;> simp; exact ⟨v, h⟩
  simp only [mode, this]
theorem discloses : Discloses := fun G ρ μ w c a hc h1 h2 h3 h4 => by
  simp only [answer, hc]
  exact if_pos ⟨h1, h2, h3, h4⟩
theorem signs : Signs := fun G η s c a pool ts msg hc hp h1 h2 h3 => by
  intro met Kept hm
  have lt : c < s.runs.length := (List.getElem?_eq_some_iff.1 hc).1
  have e : s.attemptsSpent + (if a.transcript.task.IsSpender a.party then ts.length else 0) = met := by unfold met; split <;> rfl
  have keep (x : OnlineRun G) (s' : State G) (u : s'.attemptsSpent = met) (o : x.party = a.party)
      (v : s'.runs = s.runs.set c { a with result := some (some { pool with image := fun τ => if τ ∈ ts then none else pool.image τ }) } ++ [x]) : Kept s' :=
    ⟨u, by simp [v, o], _, by rw [v, Option.mem_def, List.getElem?_append_left (by simpa), List.getElem?_set_self lt], _, rfl, fun τ h => if_neg h⟩
  simp only [State.answer, hc, hp, e]
  refine ⟨⟨_, ?_, if_pos ⟨h1, h2, h3, hm⟩⟩, fun h x => ⟨_, ?_, if_pos ⟨h1, h2, h3, hm, h⟩⟩⟩
  all_goals exact keep _ _ rfl (by rfl) rfl
theorem sends : Sends := fun G η s c a hc => by
  refine ⟨fun f k => ?_, fun pool h => ?_, fun f k x => ?_, fun k r f k' hk e => ?_⟩
  · intro b hb
    simp only [State.settle, hc, Option.elim_some]
    exact congrArg (fun x : OnlineRun G => Response.sent (f.body x.own.2)) (congrArg (·.getD a) hb)
  · simp only [State.settle, hc, Option.elim_some, OnlineRun.deposit]; exact if_pos ⟨rfl, h⟩
  · simp only [State.fastSettle, hc, Option.elim_some]; rfl
  · simp only [State.answer, hc, hk, e, State.peek]; rfl
end MoulinHelped.Witness.Moves

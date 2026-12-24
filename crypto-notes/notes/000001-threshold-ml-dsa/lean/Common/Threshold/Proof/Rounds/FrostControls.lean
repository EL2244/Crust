import Common.Threshold.Proof.Rounds.FrostObey
import Common.Threshold.Proof.Rounds.Twin
import Common.Threshold.Proof.Rounds.Form
/-! # The positive claim and the controls for the FROST-shaped coordinator -/
noncomputable section
namespace Common.Threshold.Rounds.Frost
open Classical Finset Function Common Common.Threshold.Witness
open scoped ENNReal
variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] {N : ℕ} {Φ : Setting F G N} {place : ℕ → ℕ}
variable {g : Hash F G N → F} {K : Coordinator (scheme Φ place)} {s : ℕ} {M : Model (scheme Φ place)}
  {t : Task (types F G N)} {l : List (Record (scheme Φ place))}

variable (K s l) in
/-- No request is open, each token in the book has its nonces, and each reply of an honest party was heard. Each step was
on the coordinator's link or on a link of `A`. -/
structure Quiet (C : Finset (Fin N)) (p : Polynomial F) (held : Fin N → Option (Store F G)) (k : Book G N)
    (z : Place (scheme Φ place)) (A : ℕ → Prop := fun _ => False) : Prop where
  calm : Calm Φ place C p held z.2.2
  settled : Settled K s (past l z) z.1 z.2.2
  book : Booked s k (past l z)
  clear : ∀ d, z.1 d = none
  fits : ∀ c x, k.token c = some x → ∃ d, (virt held z.2.2 c).nonce (place (Nat.pair s (k.count c))) = some d ∧ Φ.token d = x
  kept : ∀ f ∈ past l z, f.card ∉ C → f.Kept
  own : ∀ i run x o n, .step i run x o n ∈ z.2.2.log.events → run.unpair.1 = s ∨ A run.unpair.1
/-- The change keeps tokens, and leaves the replies of honest parties alone. -/
def Mild (C : Finset (Fin N)) (change : (Fin N → Option (Option F × (G × G))) → Fin N → Option (Option F × (G × G))) : Prop :=
  ∀ said d, (change said d).map (·.2) = (said d).map (·.2) ∧ (d ∉ C → change said d = said d)
variable {C : Finset (Fin N)} {p : Polynomial F} {held : Fin N → Option (Store F G)} {k : Book G N} {z : Place (scheme Φ place)} {A : ℕ → Prop}
  {next : G × (Fin N → G) → List (Record (scheme Φ place)) → Task (types F G N)}
  {before : (Fin N → Option (Input (scheme Φ place))) → Prog (Move (scheme Φ place)) Move.Reply Unit}
  {change : (Fin N → Option (Option F × (G × G))) → Fin N → Option (Option F × (G × G))}
theorem runs_quiet (hK : ∀ run, K.link run = run.unpair.1) (free : ∀ w i run x, K.link run = s → M.allows w i run x) {P y} (sub : P ⊆ t.parties) (cov : t.Covers y)
    (hy : ∀ h d a, y ≠ .reshare h d a) (q : Quiet K s l C p held k z A) (hb : before (asks Φ place s P y k) = pure ())
    (mild : Mild C change) :
    Runs (S := scheme Φ place) g K M t l (meddled s next before change) (round s P y k) (z.2.2.log.pub, held, t.parties.toList) z
      fun x b' z' => x.2 = booked P k x.1 ∧ ∃ held' said, b' = (z'.2.2.log.pub, held', t.parties.toList) ∧
        Quiet K s l C p held' x.2 z' A ∧ ∀ d ∈ P, x.1 d = change said d ∧ ∃ n,
          said d = some (shareOf Φ place g d (Nat.pair s (k.count d)) (.inl y) (virt held z.2.2 d), Φ.token n) := by
  refine (runs_round hK free sub cov hy q.settled q.book q.clear (Pre := (· = z.2.2)) fun u => hb ▸ no_moves q.calm u).mono ?_
  rintro x b' z' ⟨e, rd, _, said, held', u', rfl, eb, o, h₁, h₂, h₃⟩
  refine ⟨e, held', said, eb, ⟨o.calm, rd.settled, e ▸ rd.book, fun d => h₂ d fun hd => ?_, fun c v hv => ?_, fun f hf hc => ?_,
    fun i run y o' n m => (o.own _ _ _ _ _ m).elim (q.own _ _ _ _ _) .inl⟩,
    fun d hd => ⟨h₁ d hd, (o.asked d hd).imp fun _ h => h.1⟩⟩
  · obtain ⟨n, a, -⟩ := o.asked d hd
    have := (mild said d).1
    rw [a] at this
    exact Option.isSome_map.symm.trans (by rw [this]; rfl)
  · rw [e] at hv ⊢
    dsimp only at hv ⊢
    split_ifs at hv ⊢ with hc
    · obtain ⟨n, a, b⟩ := o.asked c hc
      rw [h₁ c hc, (mild said c).1, a] at hv
      exact ⟨n, by rw [b, ← next_pair]; simp [stateOf], Option.some.inj hv⟩
    · rw [(o.rest c hc).1]; exact q.fits c v hv
  · rcases List.mem_append.1 hf with hf | hf
    · rcases h₃ f hf with u | ⟨-, -, u⟩
      exacts [q.kept f (List.mem_append_left _ u) hc, u hc ((mild said _).2 hc)]
    · exact q.kept f (List.mem_append_right _ hf) hc
theorem runs_gather (hK : ∀ run, K.link run = run.unpair.1) (free : ∀ w i run x, K.link run = s → M.allows w i run x) {P} (sub : P ⊆ t.parties) (q : Quiet K s l C p held k z A)
    (hb : ∀ P, before (asks Φ place s P (.other 0) k) = pure ()) (mild : Mild C change) :
    Runs (S := scheme Φ place) g K M t l (meddled s next before change) (gather s P k) (z.2.2.log.pub, held, t.parties.toList) z
      fun k' b' z' => ∃ held', b' = (z'.2.2.log.pub, held', t.parties.toList) ∧ Quiet K s l C p held' k' z' A ∧
        ∀ d ∈ P, k'.token d ≠ none ∧ (k.token d = none → k'.count d = k.count d + 1) := by
  unfold gather
  dsimp only
  split_ifs with h
  · have no : ∀ d ∈ P, k.token d ≠ none := fun d hd e => Finset.notMem_empty d (h ▸ mem_filter.2 ⟨hd, e⟩)
    exact ⟨held, rfl, q, fun d hd => ⟨no d hd, fun e => absurd e (no d hd)⟩⟩
  · rw [Pg.map_eq]
    refine (runs_bind _ _ _ _ _).2 ?_
    refine (runs_quiet hK free ((filter_subset _ _).trans sub) (y := .other 0) (by cases t <;> trivial) (by simp) q (hb _) mild).mono ?_
    rintro x b' z' ⟨e, held', said, eb, q', h⟩
    refine ⟨held', eb, q', fun d hd => ?_⟩
    rw [e]
    dsimp only
    split_ifs with m
    · obtain ⟨a, n, b⟩ := h d m
      exact ⟨by rw [a, (mild said d).1, b]; simp, fun _ => rfl⟩
    · exact ⟨fun u => m (mem_filter.2 ⟨hd, u⟩), fun u => absurd (mem_filter.2 ⟨hd, u⟩) m⟩
/-- The request that the book gives. -/
abbrev requestOf (Φ : Setting F G N) (p : Polynomial F) (P : Finset (Fin N)) (m : ℕ) (k : Book G N) : Request (types F G N) :=
  ⟨Φ.holding (pubOf Φ p).1, P, m, fun c => (k.token c).getD 0⟩
variable (g) in
/-- The verdict on the replies `o` to a request. -/
abbrev verdictOf (Φ : Setting F G N) (p : Polynomial F) (r : Request (types F G N)) (o : Fin N → Option (Option F × (G × G))) :
    Verdict (types F G N) :=
  { sig := some ((chal g r).2.1, ∑ c ∈ r.signers, ((o c).bind (·.1)).getD 0),
    found := silent {c ∈ r.signers | (o c).bind (·.1) = none} ++
      guilty {c ∈ r.signers | ∃ v ∈ (o c).bind (·.1), ¬ Φ.Passes r (chal g r) c ((pubOf Φ p).2 c) v} }
/-- A signing session comes down to its last round. -/
theorem runs_sign (hK : ∀ run, K.link run = run.unpair.1) (free : ∀ w i run x, K.link run = s → M.allows w i run x) {P m} (big : Φ.T ≤ #P) (q : Quiet K s l C p held k z A)
    (hb : ∀ P, before (asks Φ place s P (.other 0) k) = pure ()) (mild : Mild C change) {Q}
    (h : ∀ held' k' z', Quiet K s l C p held' k' z' A → (∀ d ∈ P, k'.token d ≠ none ∧ (k.token d = none → k'.count d = k.count d + 1)) →
      Runs (S := scheme Φ place) g K M (.sign (Φ.holding (pubOf Φ p).1) P m) l (meddled s next before change)
        (round s P (.sign (requestOf Φ p P m k')) k')
        (z'.2.2.log.pub, held', (Task.sign (Φ.holding (pubOf Φ p).1) P m).parties.toList) z'
        fun x => Q (verdictOf g Φ p (requestOf Φ p P m k') x.1, x.2)) :
    Runs (S := scheme Φ place) g K M (.sign (Φ.holding (pubOf Φ p).1) P m) l (meddled s next before change)
      ((coordinator Φ place).lead (pubOf Φ p) s (.sign (Φ.holding (pubOf Φ p).1) P m) k)
      (z.2.2.log.pub, held, (Task.sign (Φ.holding (pubOf Φ p).1) P m).parties.toList) z Q := by
  dsimp only
  rw [if_neg (not_not.2 rfl), if_neg (not_lt.2 big)]
  refine (runs_bind _ _ _ _ _).2 ?_
  refine (runs_gather hK free parties_sign.ge q hb mild).mono ?_
  rintro k' _ z' ⟨held', rfl, q', all⟩
  rw [if_neg fun ⟨d, a, b⟩ => (all d a).1 b]
  refine (runs_bind _ _ _ _ _).2 ?_
  refine (h held' k' z' q' all).mono fun ⟨o, k''⟩ b z u => ?_
  dsimp only
  rw [runs_bind, hashing, runs_via, fixed_challenge]
  intro x hx
  obtain rfl : x = chal g _ := by simpa using hx
  exact u
/-- A party with the nonces of its token gives a share that passes. -/
theorem Quiet.answers (q : Quiet K s l C p held k z A) {P m d} (hd : d ∈ P) (tok : k.token d ≠ none) : ∃ v,
    shareOf Φ place g d (Nat.pair s (k.count d)) (.inl (.sign (requestOf Φ p P m k))) (virt held z.2.2 d) = some v ∧
      Φ.Passes (requestOf Φ p P m k) (chal g (requestOf Φ p P m k)) d ((pubOf Φ p).2 d) v := by
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 tok
  obtain ⟨n, a, b⟩ := q.fits d x hx
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (shareOf_some (g := g) (i := d) (r := requestOf Φ p P m k) a
    (by rw [(q.calm.key d).1]) hd (by simp [hx, b]))
  obtain ⟨r, e, -, -, ok⟩ := shareOf_passes (q.calm.key d).1 (q.calm.key d).2 hv
  cases e
  exact ⟨v, hv, ok⟩
theorem mild_id : Mild (F := F) (G := G) C id := fun _ _ => ⟨rfl, fun _ => rfl⟩
theorem quiet_start {r} (C : Finset (Fin N)) (h : r ∈ (fixed (V := fun _ => F) g (scheme Φ place).setup).support) {D : ∀ i, Decidable (i ∈ C)} :
    ∃ p, Quiet K s [] C p (fun i => @ite _ (i ∈ C) (D i) (some (r.2.1 i)) none) ⟨0, fun _ => none⟩ (fun _ => none, [], start C r) := by
  obtain ⟨p, c⟩ := Calm.start (D := D) C h
  exact ⟨p, c, Settled.start C r, ⟨nofun, nofun⟩, fun _ => rfl, nofun, nofun, by simp⟩
/-- The shares of parties that hold the nonces of their tokens. -/
theorem Quiet.shares (q : Quiet K s l C p held k z A) {P m} (big : Φ.T ≤ #P) (tok : ∀ d ∈ P, k.token d ≠ none) : ∃ v : Fin N → F,
    let r := requestOf Φ p P m k
    (∀ d ∈ P, shareOf Φ place g d (Nat.pair s (k.count d)) (.inl (.sign r)) (virt held z.2.2 d) = some (v d) ∧
      Φ.Passes r (chal g r) d ((pubOf Φ p).2 d) (v d)) ∧ (∑ d ∈ P, v d) • Φ.b = (chal g r).2.1 + (chal g r).2.2 • (pubOf Φ p).1 := by
  choose! v hv using fun d (hd : d ∈ P) => q.answers (g := g) (m := m) hd (tok d hd)
  exact ⟨v, hv, shares_add (r := requestOf Φ p P m k) q.calm.low big v fun d hd => (hv d hd).2⟩
theorem Quiet.authentic (q : Quiet K s l C p held k z A) {v} : Authentic z.2.2.log (closing t l v z) :=
  fun f hf cl => .inl (q.kept f hf fun m => clean_iff.1 cl ((q.calm.bad _).2 m))
theorem Calm.safe {rule P} {c : Config (scheme Φ place)} (q : Calm Φ place C p held c) (few : #C < Φ.T)
    (old : t.old = some (Φ.holding (pubOf Φ p).1, P)) (new : t.new = none) : t.Safe (model Φ place rule) c.log :=
  safe_of (q.pub ▸ old) new C few (fun i => (q.bad i).1) q.still
theorem Calm.able {c : Config (scheme Φ place)} (q : Calm Φ place C p held c) (ex : ∀ s w r c, ¬ K.excuses s w r c)
    (keyless : ∀ q ∈ l, q.verdict.key = none) {P m rs v d} (cl : c.log.Clean d) :
    K.Able s c.log ⟨.sign (Φ.holding (pubOf Φ p).1) P m, rs, v⟩ l d :=
  ⟨cl, by rintro _ ⟨⟩ _; exact (holds_iff keyless).2 (by rw [q.pub]), fun h => ex _ _ _ _ h.2⟩
theorem done_iff {w : Log (scheme Φ place)} {h P m rs v d x} (hx : v.sig = some x)
    (hd : d ∈ (fixed (V := fun _ => F) g (K.done s M w ⟨.sign h P m, rs, v⟩ l)).support) :
    d ↔ x.2 • Φ.b = x.1 + g (.inr (x.1, h.key, m)) • h.key := by
  simp only [Coordinator.done, hx, Option.elim, Pg.map_eq, call_bind, fixed_ask, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at hd
  rw [hd]
theorem sure_pure {P : Prop} (h : P) : Sure (R := fun _ => F) g (pure P) := fun b hb => by
  simp only [Pg.pure_eq, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at hb; exact hb ▸ h
theorem eq_one {p : Prog (Hash F G N) (fun _ => F) Prop} (h : ∀ g, (Env.fixed (R := fun _ => F) g).Pr p = 1) :
    FixedAndRandom fun E => E.Pr p = 1 :=
  (fixedAndRandom_ge p (ε := 0) fun g => by rw [h g]; simp).imp fun E q => le_antisymm (Env.pr_le_one _ _) (by simpa using q)

theorem runs_obedient {α : Type} {next} {q : Prog (Act (scheme Φ place)) Act.Reply α} {b z Q}
    (h : Runs (S := scheme Φ place) g K M t l (meddled s next (fun _ => pure ()) id) q b z Q) :
    Runs (S := scheme Φ place) g K M t l (obedient s next) q b z Q := by
  induction q generalizing z b with
  | ret a => exact h
  | draw p k ih => exact fun a ha => ih a (h a ha)
  | ask x k ih =>
    cases x with
    | oracle x => exact ih _ h
    | net x => exact x.elim
    | round ask =>
      intro y hy
      have e : ∀ ask, (meddled (Φ := Φ) (place := place) s next (fun _ => pure ()) id).answer ask b = (obedient s next).answer ask b :=
        fun _ => Pg.map_id' _
      exact ih _ (h y (by rw [e]; exact hy))
/-- The record shows a valid signature of the whole committee. -/
def Signed (g : Hash F G N → F) (Φ : Setting F G N) (p : Polynomial F) (r : Record (scheme Φ)) : Prop :=
  ∃ m, r.task = .sign (Φ.holding (pubOf Φ p).1) univ m ∧
    ∃ x ∈ r.verdict.sig, x.2 • Φ.b = x.1 + g (.inr (x.1, (pubOf Φ p).1, m)) • (pubOf Φ p).1
/-- One session on the dealt key beside obedient cheaters has no finding, and signs if the whole committee is asked. -/
theorem quiet_session {rule t l k u held next} {c : Config (scheme Φ)} (free : Free s rule) (small : Φ.T ≤ N)
    (q : Quiet (coordinator Φ) s l C p held k (u, [], c) A)
    (task : ∃ P m, t = .sign (Φ.holding c.log.pub.1) P m ∨ t = .prepare (Φ.holding c.log.pub.1) P) :
    Runs (S := scheme Φ) g (coordinator Φ) (model Φ id rule) t l (obedient s next) ((coordinator Φ).lead c.log.pub s t k)
      (c.log.pub, held, t.parties.toList) (u, [], c) fun x b z => b.1 = z.2.2.log.pub ∧
        Quiet (coordinator Φ) s (closing t l x.1 z) C p b.2.1 x.2 (z.1, [], z.2.2) A ∧ x.1.found = [] ∧ x.1.key = none ∧
        ∀ m, t = .sign (Φ.holding c.log.pub.1) univ m → Signed g Φ p ⟨t, z.2.1, x.1⟩ := by
  refine runs_obedient ?_
  have hK : ∀ run, (coordinator Φ).link run = run.unpair.1 := fun _ => rfl
  replace free : ∀ w i run x, (coordinator Φ).link run = s → (model Φ id rule).allows w i run x := free
  have close : ∀ {t v k' held'} {z' : Place (scheme Φ)}, Quiet (coordinator Φ) s l C p held' k' z' A →
      Quiet (coordinator Φ) s (closing t l v z') C p held' k' (z'.1, [], z'.2.2) A := fun q =>
    ⟨q.calm, q.settled, q.book, q.clear, q.fits, q.kept, q.own⟩
  have pub : c.log.pub = pubOf Φ p := q.calm.pub
  obtain ⟨P, m, rfl | rfl⟩ := task
  · rw [show Φ.holding c.log.pub.1 = _ from congrArg (Φ.holding ·.1) pub, show (coordinator Φ).lead c.log.pub = _ from congrArg _ pub]
    by_cases big : Φ.T ≤ #P
    · refine runs_sign hK free big q (fun _ => rfl) mild_id fun held' k' z' q' tok => ?_
      refine (runs_quiet hK free parties_sign.ge (y := .sign _) ⟨rfl, rfl, subset_univ _⟩ (by simp) q' rfl mild_id).mono ?_
      rintro ⟨o, k''⟩ _ z'' ⟨-, held'', said, rfl, q'', h⟩
      obtain ⟨v, hv, sum⟩ := q'.shares (g := g) (m := m) big fun d hd => (tok d hd).1
      have is : ∀ d ∈ P, (o d).bind (·.1) = some (v d) := fun d hd => by
        obtain ⟨a, n, b⟩ := h d hd
        rw [show o d = said d from a, b, (hv d hd).1]; rfl
      refine ⟨rfl, close q'', List.append_eq_nil_iff.2 ⟨silent_nil.2 (filter_eq_empty_iff.2 fun d hd => by simp [is d hd]),
        guilty_nil.2 (filter_eq_empty_iff.2 fun d hd => by simpa [is d hd] using (hv d hd).2)⟩, rfl, fun m' e => ?_⟩
      cases e
      refine ⟨m, rfl, _, rfl, ?_⟩
      rw [Finset.sum_congr rfl fun d hd => show ((o d).bind (·.1)).getD 0 = v d by rw [is d hd]; rfl]
      exact sum
    · dsimp only
      rw [if_neg (not_not.2 rfl), if_pos (not_le.1 big)]
      exact ⟨rfl, close q, rfl, rfl, fun m' e => by cases e; exact absurd (by simpa using small) big⟩
  · dsimp only
    rw [Pg.map_eq]
    refine (runs_bind _ _ _ _ _).2 ((runs_gather (M := model Φ id rule) hK free parties_prepare.ge q (fun _ => rfl) mild_id).mono ?_)
    rintro k' _ z' ⟨held', rfl, q', tok⟩
    exact ⟨rfl, close q', silent_nil.2 (filter_eq_empty_iff.2 fun d hd => (tok d hd).1), rfl, nofun⟩
variable (g Φ s C A) in
/-- What holds between sessions of a life that ends after n + 1 sessions in a signature. -/
def Serving (n j : ℕ) (k : Book G N) (b : (G × (Fin N → G)) × (Fin N → Option (Store F G)) × List (Fin N)) (u : Mail (scheme Φ))
    (l : List (Record (scheme Φ))) (c : Config (scheme Φ)) : Prop :=
  ∃ p, b.1 = c.log.pub ∧ Quiet (coordinator Φ) s l C p b.2.1 k (u, [], c) A ∧ l.length + j = n + 1 ∧
    (∀ q ∈ l, q.verdict.found = [] ∧ q.verdict.key = none) ∧ (j = 0 → ∀ q ∈ l.head?, Signed g Φ p q)
theorem Serving.session {rule n j k b u l t next} {c : Config (scheme Φ)} (free : Free s rule) (small : Φ.T ≤ N)
    (h : Serving Φ g s C A n (j + 1) k b u l c) (task : ∃ P m, t = .sign (Φ.holding b.1.1) P m ∧ (l.length = n → P = univ) ∨
      t = .prepare (Φ.holding b.1.1) P ∧ l.length ≠ n) :
    Runs (S := scheme Φ) g (coordinator Φ) (model Φ id rule) t l (obedient s next) ((coordinator Φ).lead c.log.pub s t k)
      (b.1, b.2.1, t.parties.toList) (u, [], c) fun x b z => Serving Φ g s C A n j x.2 b z.1 (closing t l x.1 z) z.2.2 := by
  obtain ⟨p, e, q, len, old, -⟩ := h
  rw [e] at task ⊢
  obtain ⟨P, m, task⟩ := task
  refine (quiet_session free small q ⟨P, m, task.imp (·.1) (·.1)⟩).mono fun x b z ⟨a, q', f, key, sg⟩ =>
    ⟨p, a, q', by simp only [List.length_cons]; omega, List.forall_mem_cons.2 ⟨⟨f, key⟩, old⟩, fun z₀ r hr => ?_⟩
  cases hr
  rcases task with ⟨e', last⟩ | ⟨-, last⟩
  · exact sg m (last (by omega) ▸ e')
  · exact absurd (by omega) last
theorem Serving.served {rule n k b u l} {c : Config (scheme Φ)} (few : #C < Φ.T) (small : Φ.T ≤ N)
    (h : Serving Φ g s C A n 0 k b u l c) : Sure (R := fun _ => F) g ((coordinator Φ).served (model Φ id rule) {} s l c) := by
  obtain ⟨p, -, q, len, old, last⟩ := h
  obtain _ | ⟨⟨t, rs, v⟩, l⟩ := l
  · simp at len
  obtain ⟨m, (rfl : t = _), x, hx, ok⟩ := last rfl _ rfl
  refine goal_sure (q.calm.safe few rfl rfl) (fun _ f hf cl => .inl (q.kept f hf fun m => clean_iff.1 cl ((q.calm.bad _).2 m)))
    fun d hd => sure_pure ⟨fun _ _ _ x => x.elim, ⟨by rintro _ ⟨⟩; exact subset_rfl, nofun, trivial⟩,
      ⟨by rintro _ ⟨⟩; rw [filter_true]; simpa [Setting.holding] using small, nofun⟩, (done_iff hx hd).2 ok, ⟨_, m, rfl⟩,
      fun q hq => (old q hq).1, fun d _ => ⟨⟨d, rfl, trivial⟩, fun cl => ?_⟩⟩
  exact q.calm.able (fun _ _ _ _ => id) (fun q hq => (old q (List.mem_cons_of_mem _ hq)).2) cl
theorem serves : Serves := by
  intro F G _ _ _ N Φ rule C s next n free few small tasks
  refine eq_one fun g => adv_eq_one (g := g) (K := coordinator Φ) (M := model Φ id rule) (obedient s next) C (n + 1) _
    (Serving Φ g s C (fun _ => False) n) (fun r hr => ?_) (fun j k b u l c h y hy => ?_) fun _ _ _ _ _ h => h.served few small
  · exact (quiet_start (K := coordinator Φ) (s := s) C hr).imp fun p q => ⟨rfl, q, by simp, nofun, nofun⟩
  · obtain rfl := (guarded_pure _ _ _).1 hy
    exact h.session free small (tasks _ l)
theorem servesBesideTwin : ServesBesideTwin := by
  intro F G _ _ _ N Φ rule C s o first next n₀ n ne free free' few small firsts tasks
  refine eq_one fun g => Twin.adv_eq_one (g := g) (K := coordinator Φ) (M := model Φ id rule) ne C n _
    (fun j k b u l c => ∃ p, b.1 = c.log.pub ∧ Quiet (coordinator Φ) o l C p b.2.1 k (u, [], c) ∧ l.length + j = n₀)
    (fun q j k b u l c => q.length = n₀ ∧ Serving Φ g s C (· = o) n j k b u l c) (fun r hr => ?_) ?_ ?_ ?_
    fun _ _ _ _ _ _ h => h.2.served few small
  · exact (quiet_start (K := coordinator Φ) (s := o) C hr).imp fun p q => ⟨rfl, q, by simp⟩
  · rintro j k b u l c ⟨p, e, q, len⟩
    rw [e]
    exact (quiet_session free' small q (firsts _ l)).mono fun x b z ⟨a, q', _⟩ => ⟨p, a, q', by simp only [List.length_cons]; omega⟩
  · rintro k b u q c ⟨p, e, h, len⟩
    have own : ∀ i run x o' n, Event.step i run x o' n ∈ c.log.events → run.unpair.1 = o := fun _ _ _ _ _ m =>
      (h.own _ _ _ _ _ m).resolve_right id
    exact ⟨len, p, e, ⟨h.calm, ⟨⟨nofun, nofun, fun i run y hl ⟨_, _, m⟩ => absurd ((own _ _ _ _ _ m).symm.trans hl) ne⟩, nofun⟩,
      ⟨nofun, nofun⟩, fun _ => rfl, nofun, nofun, fun _ _ _ _ _ m => .inr (own _ _ _ _ _ m)⟩, by simp, nofun, nofun⟩
  · rintro q j k b u l c ⟨len, h⟩
    refine (h.session free small ?_).mono fun _ _ _ h => ⟨len, h⟩
    simpa only [List.length_append, len, add_left_inj, ne_eq] using tasks b.1 (l ++ q)
/-- A coordinator that announces no key meets the form of a claim with error 0, if its goals at the default need are void. -/
theorem inForm {K : Coordinator (scheme Φ)} {keep} (aims : List (Aim (scheme Φ))) (plain : ∀ a ∈ aims, a.needs = {})
    (keyless : ∀ pub s t k, Leaves (·.1.key = none) (K.lead pub s t k))
    (rest : ∀ B C n, FixedAndRandom fun E => ∀ a ∈ aims, K.adv B (model Φ) E C n (a.goal K (model Φ)) ≤ 0) :
    FixedAndRandom fun E => K.Claims (model Φ) keep E aims fun _ _ _ => 0 :=
  Form.claims_of (leaves_all _ fun _ => ⟨Form.carried (S := scheme Φ) fun c => ⟨c, rfl⟩,
      fun _ _ a b => ⟨⟨a, Nat.zero_le _⟩, fun x hx => by rw [plain x hx]; exact ⟨b, le_rfl⟩⟩⟩) (fun _ _ _ => le_rfl)
    (fun B C n => Form.refused_zero B C n fun _ _ _ _ _ => trivial) (fun B C n => Form.misled_zero B C n keep keyless) rest
theorem keyless (pub s t k) : Leaves (·.1.key = none) ((coordinator Φ).lead pub s t k) := by
  cases t with
  | prepare => exact leaves_map _ _ (leaves_all _ fun _ => rfl)
  | sign h P m =>
    dsimp only
    split_ifs
    · rfl
    · rfl
    · refine leaves_bind _ _ (leaves_all _ fun k => ?_)
      split_ifs
      · rfl
      · exact leaves_bind _ _ (leaves_all _ fun _ => leaves_bind _ _ (leaves_all _ fun _ => rfl))
  | _ => rfl
theorem blamesInForm : BlamesInForm := fun F G _ _ _ N Φ keep =>
  inForm _ (by simp [Aim.needs]) keyless
    fun B C n => (blames F G N Φ _ B C n fun _ _ _ _ _ => trivial).imp fun _ h => by simp [Aim.goal, h.1, h.2]

theorem signingTakesARound : SigningTakesARound := by
  intro F G _ _ _ N Φ P s pos big
  refine eq_one fun g => ?_
  rw [obedient_eq]
  have hK : ∀ run, (coordinator Φ).link run = run.unpair.1 := fun _ => rfl
  have free : ∀ w i run x, (coordinator Φ).link run = s → (model Φ).allows w i run x := fun _ _ _ _ _ => trivial
  refine adv_eq_one (g := g) (K := coordinator Φ) (M := model Φ) (meddled s _ (fun _ => pure ()) id) ∅ 2 _
    (fun j k b u l c => match j with
      | 0 => Sure (R := fun _ => F) g (slow (coordinator Φ) (model Φ) 0 s l c)
      | j + 1 => ∃ p, b.1 = c.log.pub ∧ Quiet (coordinator Φ) s l ∅ p b.2.1 k (u, [], c) ∧ (j = 1 ∧ l = [] ∨ j = 0 ∧
          ∃ q, l = [q] ∧ q.task = .prepare (Φ.holding (pubOf Φ p).1) P ∧ q.verdict.key = none))
    (fun r hr => (quiet_start (K := coordinator Φ) (s := s) ∅ hr).imp fun p q => ⟨rfl, q, .inl ⟨rfl, rfl⟩⟩) ?_ fun _ _ _ _ _ h => h
  rintro j k ⟨pub, held, L⟩ u l c ⟨p, rfl, q, ⟨rfl, rfl⟩ | ⟨rfl, r, rfl, prep, key⟩⟩ y hy <;> obtain rfl := (guarded_pure _ _ _).1 hy
  · change Runs (S := scheme Φ) g (coordinator Φ) (model Φ) (.prepare (Φ.holding c.log.pub.1) P) [] (meddled s _ (fun _ => pure ()) id)
      (gather s P k >>= _) (c.log.pub, held, (Task.prepare (Φ.holding c.log.pub.1) P).parties.toList) (u, [], c) _
    refine (runs_bind _ _ _ _ _).2 ((runs_gather hK free parties_prepare.ge q (fun _ => rfl) mild_id).mono ?_)
    rintro k' _ z ⟨held', rfl, q', -⟩
    exact ⟨p, rfl, ⟨q'.calm, q'.settled, q'.book, q'.clear, q'.fits, q'.kept, q'.own⟩,
      .inr ⟨rfl, _, rfl, by rw [← q.calm.pub]; rfl, rfl⟩⟩
  · change Runs (S := scheme Φ) g (coordinator Φ) (model Φ) (.sign (Φ.holding c.log.pub.1) P 0) [r] (meddled s _ (fun _ => pure ()) id)
      ((coordinator Φ).lead c.log.pub s (.sign (Φ.holding c.log.pub.1) P 0) k)
      (c.log.pub, held, (Task.sign (Φ.holding c.log.pub.1) P 0).parties.toList) (u, [], c)
      fun x _ z => Sure (R := fun _ => F) g (slow (coordinator Φ) (model Φ) 0 s (closing (.sign (Φ.holding c.log.pub.1) P 0) [r] x.1 z) z.2.2)
    have pub : c.log.pub = pubOf Φ p := q.calm.pub
    rw [show Φ.holding c.log.pub.1 = _ from congrArg (Φ.holding ·.1) pub, show (coordinator Φ).lead c.log.pub = _ from congrArg _ pub]
    refine runs_sign hK free big q (fun _ => rfl) mild_id fun held' k' z' q' _ => ?_
    refine ((runs_quiet hK free parties_sign.ge (y := .sign _) ⟨rfl, rfl, subset_univ _⟩ (by simp) q' rfl mild_id).and_leads
      (leads_round hK free parties_sign.ge ⟨rfl, rfl, subset_univ _⟩ q'.settled q'.book)).mono ?_
    rintro x _ z ⟨⟨-, held'', said, rfl, q'', -⟩, -, rd⟩
    refine goal_sure (q''.calm.safe (by simpa using pos) rfl rfl) (fun _ => q''.authentic) fun d _ => sure_pure
      ⟨⟨by rintro _ ⟨⟩; exact subset_univ _, nofun, trivial⟩, ⟨by rintro _ ⟨⟩; rw [filter_true]; exact big, nofun⟩,
        fun d _ => ⟨q''.calm.able (fun _ _ _ _ => id) (by simpa using key) (clean_iff.2 (by simp [q''.calm.bad])), ?_⟩,
        ⟨r, rfl, _, rfl, prep, fun d _ ⟨f, hf, _, e⟩ => e (q''.kept f (List.mem_append_right _ (by simpa using hf)) (by simp))⟩,
        .inr (by rw [show _ = _ from rd.len]; exact Nat.succ_pos _)⟩
    rintro (⟨f, hf, -, e⟩ | ⟨⟨⟩, -⟩)
    exact e (q''.kept f (List.mem_append_left _ hf) (by simp))

/-- One signing session beside meddling cheaters. -/
theorem one_session {L} {M : Model (scheme Φ place)} {P before change win}
    (h : ∀ p held c, let K : Coordinator (scheme Φ place) := { coordinator Φ place with lead := L }
      let t := Task.sign (Φ.holding (pubOf Φ p).1) P 0
      Quiet K 0 [] C p held ⟨0, fun _ => none⟩ (fun _ => none, [], c) →
      Runs (S := scheme Φ place) g K M t [] (meddled 0 (fun pub _ => .sign (Φ.holding pub.1) P 0) before change)
        (L (pubOf Φ p) 0 t ⟨0, fun _ => none⟩) (c.log.pub, held, t.parties.toList) (fun _ => none, [], c)
        fun x _ z => Sure (R := fun _ => F) g (win 0 (closing t [] x.1 z) z.2.2)) :
    ({ coordinator Φ place with lead := L } : Coordinator (scheme Φ place)).adv (meddling Φ place P before change) M
      (.fixed (R := fun _ => F) g) C 1 win = 1 := by
  refine adv_eq_one (g := g) (K := { coordinator Φ place with lead := L }) (M := M)
    (meddled 0 (fun pub _ => .sign (Φ.holding pub.1) P 0) before change) C 1 win (fun j k b u l c => match j with
      | 0 => Sure (R := fun _ => F) g (win 0 l c)
      | j + 1 => j = 0 ∧ k = ⟨0, fun _ => none⟩ ∧ u = (fun _ => none) ∧ l = [] ∧ b.1 = c.log.pub ∧
        ∃ p, Quiet { coordinator Φ place with lead := L } 0 [] C p b.2.1 ⟨0, fun _ => none⟩ (fun _ => none, [], c))
    (fun r hr => ⟨rfl, rfl, rfl, rfl, rfl, quiet_start C hr⟩) ?_ fun _ _ _ _ _ h => h
  rintro j k ⟨pub, held, L'⟩ u l c ⟨rfl, rfl, rfl, rfl, rfl, p, q⟩ y hy
  obtain rfl := (guarded_pure _ _ _).1 hy
  have := h p held c q
  rw [← show c.log.pub = _ from q.calm.pub] at this
  exact this
theorem due_sign {L w} {h : Holding (types F G N)} {P m} (sub : P ⊆ h.com.parties) :
    ({ coordinator Φ place with lead := L } : Coordinator (scheme Φ place)).Due w (.sign h P m) :=
  ⟨by rintro _ ⟨⟩; exact sub, nofun, trivial⟩
theorem oneSilentStalls : OneSilentStalls := by
  intro F G _ _ _ N Φ P j pos big hj
  refine eq_one fun g => one_session (L := (coordinator Φ).lead) fun p held c q => ?_
  dsimp only
  rw [if_neg (not_not.2 rfl), if_neg (not_lt.2 big.le)]
  refine (runs_bind _ _ _ _ _).2 ?_
  unfold gather
  dsimp only
  rw [filter_true_of_mem fun _ _ => rfl, if_neg (ne_empty_of_mem hj), Pg.map_eq]
  refine (runs_bind _ _ _ _ _).2 ((runs_round (fun _ => rfl) (fun _ _ _ _ _ => trivial) parties_sign.ge (y := .other 0) trivial (by simp)
    q.settled q.book q.clear (Pre := (· = c)) fun u => no_moves q.calm u).mono ?_)
  rintro ⟨o, k⟩ b z ⟨e, -, _, said, held', u', rfl, -, ob, h₁, -, h₃⟩
  obtain rfl : k = booked P ⟨0, fun _ => none⟩ o := e
  have lost : (booked P ⟨0, fun _ => none⟩ o).token j = none := by simp [hj, show o j = _ from h₁ j hj]
  simp only [Runs]
  rw [if_pos ⟨j, hj, lost⟩]
  have frames : ∀ f ∈ z.2.1.flatten, f.Kept ∨ f.card = j ∧ f.heard = none := fun f hf => by
    obtain ⟨-, a, b⟩ := (h₃ f hf).resolve_left (by simp)
    by_cases e : f.card = j
    · exact .inr ⟨e, by simp [a, e]⟩
    · exact .inl (b (by simp) (by simp [e]))
  refine goal_sure (ob.calm.safe (by simpa using pos) rfl rfl) (fun _ f hf _ => (frames f (by simpa [Record.frames] using hf)).imp_right (·.2))
    fun d hd => sure_pure ⟨due_sign (subset_univ _), ⟨?_, nofun⟩, by simpa [Coordinator.done] using hd⟩
  rintro _ ⟨⟩
  refine le_trans (by rw [card_erase_of_mem hj]; exact Nat.le_sub_one_of_lt big) (card_le_card (s := P.erase j) fun d hd => ?_)
  refine (@mem_filter _ _ (_) _ _).2 ⟨mem_of_mem_erase hd, ob.calm.able (fun _ _ _ _ => id) (by simp) (clean_iff.2 (by simp [ob.calm.bad])), ?_⟩
  rintro (⟨f, hf, e, q⟩ | ⟨⟨⟩, -⟩)
  exact (frames f hf).elim q fun u => ne_of_mem_erase hd (e.symm.trans u.1)
theorem trustingLoses : TrustingLoses := by
  intro F G _ _ _ N Φ P j k nz pos big hj
  refine eq_one fun g => one_session fun p held c q => ?_
  have mild : Mild (F := F) (G := G) {j} fun o => update o j ((o j).map fun y => (y.1.map (· + 1), y.2)) := fun o d => by
    by_cases e : d = j
    · subst e; exact ⟨by simp [Function.comp_def], by simp⟩
    · simp [e]
  rw [Pg.map_eq]
  refine (runs_bind _ _ _ _ _).2 (runs_sign (fun _ => rfl) (fun _ _ _ _ _ => trivial) big q (fun _ => rfl) mild fun held' k' z' q' tok => ?_)
  refine (runs_quiet (fun _ => rfl) (fun _ _ _ _ _ => trivial) parties_sign.ge (y := .sign _) ⟨rfl, rfl, subset_univ _⟩ (by simp) q' rfl
    mild).mono ?_
  rintro ⟨o, k''⟩ _ z ⟨-, held'', said, rfl, q'', h⟩
  obtain ⟨v, hv, sum⟩ := q'.shares (g := g) (m := 0) big fun d hd => (tok d hd).1
  have is : ∀ d ∈ P, (o d).bind (·.1) = some (v d + if d = j then 1 else 0) := fun d hd => by
    obtain ⟨a, n, b⟩ := h d hd
    rw [(hv d hd).1] at b
    rw [show o d = _ from a]
    by_cases e : d = j
    · subst e; simp [b]
    · simp [e, b]
  refine goal_sure (q''.calm.safe (by simpa using pos) rfl rfl) (fun _ => q''.authentic) fun d hd => sure_pure
    ⟨due_sign (subset_univ _), ⟨by rintro _ ⟨⟩; rw [filter_true]; exact big, nofun⟩, fun t => nz ?_, fun f hf => ?_⟩
  · have := (done_iff rfl hd).1 t
    dsimp only at this
    rw [Finset.sum_congr rfl fun d hd => show ((o d).bind (·.1)).getD 0 = v d + if d = j then 1 else 0 by rw [is d hd]; rfl, Finset.sum_add_distrib,
      Finset.sum_ite_eq' P j, if_pos hj, add_smul, sum, one_smul] at this
    exact add_eq_left.1 this
  · obtain ⟨m, a⟩ := List.mem_filter.1 hf
    rcases List.mem_append.1 m with m | m
    · obtain ⟨d, hd, -⟩ := mem_silent.1 m
      obtain ⟨u, v⟩ := mem_filter.1 hd
      exact absurd ((is d u).symm.trans v) (by simp)
    · obtain ⟨d, -, rfl⟩ := mem_guilty.1 m
      cases a

/-- Two runs of party `j` showed one token. -/
def Same (j : Fin N) (a b : ℕ) (l : List (Event (scheme Φ place))) : Prop := ∃ x, tokenAt j a l = some x ∧ tokenAt j b l = some x
theorem same_le {μ} (hμ : Φ.Spread μ) (j : Fin N) {a b : ℕ} (ne : a ≠ b) {α} (A : Prog (Move (scheme Φ place)) Move.Reply α) (C r) :
    mean (fixed (V := fun _ => F) g (A.serve M.answer (start C r))) (fun y => ind (Same j a b y.2.log.events)) ≤ .ofReal μ := by
  let Ψ (c : Config (scheme Φ place)) : ℝ≥0∞ :=
    if tokenAt j a c.log.events = none ∨ tokenAt j b c.log.events = none then .ofReal μ else ind (Same j a b c.log.events)
  rw [fixed_serve]
  refine le_trans (mean_mono _ fun y _ => ?_) ((mean_lawWith_le_potential (Ψ := Ψ) (fun x c => ?_) A _).trans (le_of_eq (if_pos (.inl ?_))))
  · unfold Ψ
    split_ifs with h
    · rw [ind_neg fun ⟨x, u, v⟩ => by simp [u, v] at h]; exact zero_le
    · rfl
  · cases x with
    | oracle o => simp [Model.answer, Pg.map_eq]
    | corrupt i =>
      simp only [Model.answer, Pg.pure_eq, fixed_ret, mean_pure]
      split_ifs <;> exact le_rfl
    | ideal _ x => exact x.elim
    | step i run x =>
      rw [fixed_answer]
      split_ifs with ok
      · have fresh := tokenAt_none (ok.2.2 (by rcases x with _ | x; exacts [rfl, x.elim]))
        rw [mean_map]
        simp only [Ψ, Same, Log.add, tokenAt, replyOf]
        by_cases u : i = j ∧ run = a
        · obtain ⟨rfl, rfl⟩ := u
          rw [if_pos (.inl fresh)]
          cases e : tokenAt i b c.log.events with
          | none => simp [ne]
          | some y => simpa [ne, eq_comm] using mean_token hμ y
        by_cases v : i = j ∧ run = b
        · obtain ⟨rfl, rfl⟩ := v
          rw [if_pos (.inr fresh)]
          cases e : tokenAt i a c.log.events with
          | none => simp [ne.symm]
          | some y => simpa [ne.symm, eq_comm] using mean_token hμ y
        · simp only [if_neg u, if_neg v, mean_const, le_refl]
      · rw [mean_pure]
  · dsimp only
    induction C.toList with
    | nil => rfl
    | cons _ _ ih => exact ih
theorem looseTokensFrame : LooseTokensFrame := by
  intro F G _ _ _ N Φ P j k μ hμ pos big hj
  refine fixedAndRandom_ge _ fun g => ?_
  let K := coordinator Φ fun _ => 0; let M := model Φ fun _ => 0
  let win (s : ℕ) : Goal (scheme Φ fun _ => 0) _ := fun l c => (· ∨ Same j (Nat.pair 0 0) (Nat.pair 1 0) c.log.events) <$> K.framed M k s l c
  have sure : K.adv (thief Φ P j) M (.fixed (R := fun _ => F) g) ∅ 1 win = 1 := by
    refine one_session (L := K.lead) fun p held c q => ?_
    refine runs_sign (fun _ => rfl) (fun _ _ _ _ _ => trivial) big q (fun Q => if_neg ?_) mild_id fun held' k' z' q' tok => ?_
    · rintro ⟨run, r, e⟩
      unfold asks at e; split_ifs at e <;> cases e
    have free : held' j = none := (q'.calm.holds j).2 (by simp)
    refine (runs_round (fun _ => rfl) (fun _ _ _ _ _ => trivial) parties_sign.ge (y := .sign _) ⟨rfl, rfl, subset_univ _⟩ (by simp)
      q'.settled q'.book q'.clear (C := ∅) (p := p) (Pre := fun c => ∃ n x o n', (virt held' c j).nonce 0 = some n ∧
        .step j (Nat.pair 1 0) x (o, Φ.token n) n' ∈ c.log.events) fun u a ha => ?_).mono ?_
    · rw [if_pos ⟨_, _, if_pos hj⟩, guarded_map] at ha
      obtain ⟨a, ha, rfl⟩ := ha
      unfold guarded at ha
      rw [Pg.serve_call] at ha
      simp only [Coordinator.guard, Nat.unpair_pair, one_ne_zero, false_and, if_false, ne_eq, not_false_eq_true, true_or, if_true] at ha
      rw [Pg.serve_map, Pg.serve_call, fixed_map, PMF.mem_support_map_iff] at ha
      obtain ⟨b, hb, rfl⟩ := ha
      rcases answer_step hb with ⟨-, no⟩ | ⟨-, o, -, st⟩
      · exact absurd ⟨by simp [q'.calm.bad], trivial, fun _ t ⟨_, _, m⟩ => by simpa using q'.own _ _ _ _ _ m⟩ no
      · refine ⟨rfl, q'.calm.steps st, ?_⟩
        obtain ⟨-, n, -, rfl, e⟩ := steps_iff st
        exact ⟨n, _, _, _, by simp [virt, free, e, stateOf], by rw [st.events]; exact List.mem_cons_self⟩
    rintro ⟨o, k''⟩ _ z ⟨-, rd, c₁, said, held'', u', ⟨n, x₁, o₁, n₁, slot, ev₁⟩, -, ob, h₁, -, h₃⟩
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 (tok j hj).1
    have kept : ∀ f ∈ z.2.1.flatten, f.Kept := fun f hf =>
      (h₃ f hf).elim (fun u => q'.kept f (List.mem_append_left _ u) (by simp)) fun u => u.2.2 (by simp) rfl
    intro b hb
    rw [fixed_map, PMF.mem_support_map_iff] at hb
    obtain ⟨b, hb, rfl⟩ := hb
    by_cases same : Φ.token n = x
    · obtain ⟨f₀, m₀, a₀, n₀, z₀, h₀⟩ := q'.book.token j x hx
      obtain ⟨y₀, s₀⟩ := (kept_some h₀).1 (q'.kept f₀ m₀ (by simp))
      have ev₀ := party_iff.1 (rd.settled.1.frames f₀ (List.mem_append_left _ (rd.grows _ (by simpa using m₀))) _ s₀)
      rw [(tok j hj).2 rfl, ← next_pair] at n₀
      rw [a₀, next_injective n₀] at ev₀
      exact .inr ⟨x, ob.calm.once _ _ _ _ _ ev₀, same ▸ ob.calm.once _ _ _ _ _ (ob.later.subset ev₁)⟩
    · refine .inl (goal_sure (ob.calm.safe (by simpa using pos) rfl rfl)
        (fun _ f hf _ => .inl (kept f (by simpa [Record.frames] using hf))) (fun d _ => sure_pure ?_) b hb)
      obtain ⟨n', a, -⟩ := ob.asked j hj
      rw [shareOf_none slot (by simpa [hx] using Ne.symm same)] at a
      refine ⟨⟨{j}, true⟩, List.mem_append_left _ (mem_silent.2 ⟨j, mem_filter.2 ⟨hj, by dsimp only; rw [show o j = said j from h₁ j hj, a]; rfl⟩, rfl⟩), ?_⟩
      have cl : z.2.2.log.Clean j := clean_iff.2 (by simp [ob.calm.bad])
      rintro ⟨-, -, d, hd, bad⟩
      obtain rfl := mem_singleton.1 hd
      refine bad.elim (· cl) fun bad => bad.2 ⟨ob.calm.able (fun _ _ _ _ => id) (by simp) cl, ?_⟩
      rintro (⟨f, hf, -, bad⟩ | ⟨⟨⟩, -⟩)
      exact bad (kept f hf)
  change 1 - μ ≤ K.adv (thief Φ P j) M (.fixed (R := fun _ => F) g) ∅ 1 (K.framed M k)
  rw [adv_fixed] at sure ⊢
  rw [sub_le_iff_le_add, ← sure]
  refine toReal_le_add_ofReal (mean_ne_top _ fun _ => mean_le_one _ fun _ => PMF.coe_le_one _ _) hμ.nonneg ?_
  rw [← mean_add_const]
  refine mean_mono _ fun r _ => le_trans (mean_mono _ fun y _ => ?_) ((mean_add _ _ _).le.trans (add_le_add le_rfl
    (same_le hμ j (a := Nat.pair 0 0) (b := Nat.pair 1 0) (by simp) _ ∅ r)))
  by_cases e : Same j (Nat.pair 0 0) (Nat.pair 1 0) y.2.log.events
  · rw [ind_pos e]; exact (PMF.coe_le_one _ _).trans le_add_self
  · simp only [win, e, or_false, Pg.map_id']; exact le_self_add

theorem premisesMet : PremisesMet := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  refine ⟨this, ⟨1, ⟨fun j => (j : ℕ) + 1, by decide +revert⟩, 2, (unif (ZMod 7 × ZMod 7)).map fun x => Polynomial.C x.2 * Polynomial.X + Polynomial.C x.1,
    unif _, fun p hp => ?_⟩, rfl, one_ne_zero, (by decide +revert : ∀ j : Fin 3, ((j : ℕ) : ZMod 7) + 1 ≠ 0), fun x => ⟨_, (PMF.mem_support_map_iff _ _ _).2 ⟨(x, 0), by simp [unif_apply], rfl⟩, by simp⟩,
    fun x => ?_⟩
  · obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hp
    exact Polynomial.degree_linear_lt
  · unfold Setting.token
    simp only [smul_eq_mul, mul_one, Prod.mk.eta]
    rw [show (fun n : ZMod 7 × ZMod 7 => n) = id from rfl, PMF.map_id, unif_apply]
    norm_num
end Common.Threshold.Rounds.Frost

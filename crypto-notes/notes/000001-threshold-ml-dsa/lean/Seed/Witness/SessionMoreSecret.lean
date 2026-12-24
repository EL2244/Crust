import Seed.Witness.SessionMorePlays
/-! # Three rules that secrecy needs -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Witness.Session
open Classical Finset Common Seed.Uq Seed.Session Seed.Session.Frame
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col : Type} {A : Kinds} {k : ℕ} {Y α : Type}
  {w : Frame p Pr A K G Col k} [Fintype Pr] [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P]
  [Fintype K] [Nonempty K] [Fintype G] [Nonempty G] [Fintype Y] [Nonempty Y] {N B : ℕ} {ε η : ℝ}
  {proc : F → Pr} {z : w.Draws Y} {σ₀ σ σ' : w.State} {L M : Finset F} {s : S}
  {H : (x : w.Call) → w.State → x.Reply Y × w.State}
  {rule : w.Rule} {real : Bool} {t : w.τ.Root}

/-- An adversary that knows the real answer c tells the worlds apart. -/
theorem gap_of {Q : Bool → ℝ} (r : w.τ.Run) (u : U) (c : w.Draws Y → Y)
    (hc : ∀ z x, c { z with freshSeed := x } = c z)
    (key : ∀ real, Q real = share fun z : w.Draws Y => real = true ∨ z.freshSeed r u = c z) :
    1 - 1 / Fintype.card Y ≤ |Q true - Q false| := by
  have := Tree.card_meets_le (Ω := w.Draws Y) (fun z => z.freshSeed r u)
    (fun z g => { z with freshSeed := Function.update z.freshSeed r (Function.update (z.freshSeed r) u g) })
    (fun _ _ => by simp) (fun _ => by simp) (fun _ _ _ => by simp) univ (fun _ _ _ => mem_univ _)
    (fun z => {c z}) (fun _ _ _ => by rw [hc]) 1 (fun _ _ => by simp)
  simp only [mem_singleton, card_univ] at this
  have h2 : share (fun z : w.Draws Y => false = true ∨ z.freshSeed r u = c z) ≤ 1 / Fintype.card Y := by
    have h : (#{z : w.Draws Y | z.freshSeed r u = c z} : ℝ) * Fintype.card Y ≤
      1 * Fintype.card (w.Draws Y) := by exact_mod_cast this
    simp only [Bool.false_eq_true, false_or]
    unfold share
    rw [div_le_div_iff₀ (Nat.cast_pos.2 Fintype.card_pos) (Nat.cast_pos.2 Fintype.card_pos)]
    convert h
  rw [key, key]
  simp only [true_or, share_true]
  exact le_trans (by linarith) (le_abs_self _)
/-- The adversary tests the seed and compares the answer with the hash of y. -/
def compare (r : w.τ.Run) (u : U) (y : p.Head) : w.Adversary Y Bool :=
  .ask (.testSeed r u) fun a => .ask (.hashSeed r u y) fun c => .ret (decide (a = some c))
theorem compare_runs {r : w.τ.Run} {u : U} {D y} (h1 : ∀ σ, H (.testSeed r u) σ = game rule real z (.testSeed r u) σ)
    (h2 : ∀ σ, H (.hashSeed r u y) σ = game rule real z (.hashSeed r u y) σ) (hD : σ.record r = some D)
    (hv : (value σ r D (p.row u) 0).1 = y) (b1 : σ.book.seedTests = ∅) (b2 : σ.book.tailTests = ∅)
    (hs : rule { σ.book with seedTests := {(r, u)} } r (p.row u) false) :
    ∃ o, Runs H (compare r u y) σ o ∧ (o.1 = true ↔ real = true ∨ z.freshSeed r u = z.seed r u y) := by
  refine ⟨(_, _), Runs.ask (Runs.ask (Runs.ret ..)), ?_⟩
  simp only [h1, h2, game, step, reply, hD, test_step b1 b2, if_pos hs, decide_eq_true_eq]
  cases real <;> simp [hv]
theorem safe_none (hw : w.Ok N B ε η) (h : Team w proc L s) {b : w.Book} (c1 : b.corrupt = ∅) (c2 : b.exposed = ∅)
    {v : V} (c3 : ∀ j, (runOf' w proc L s, v, j) ∉ b.votes) : Safe b (runOf' w proc L s) v false := by
  simp only [Safe, c1, c2, c3, exposedIn_team h (X := ∅) (by simp), Bool.false_eq_true, if_false, card_empty,
    Nat.zero_le, true_and, notMem_empty, false_or, filter_false]
  exact (Nat.zero_le _).trans_lt (hw.lt s)
/-- The value at 0 of the base's pads in the run r. -/
def headOf (z : w.Draws Y) (r : w.τ.Run) (L : Finset F) (u : U) : p.Head :=
  (through (w.base.low (p.T r.1) L) (fun i => truePairs z r i 0 (p.row u)) 0).1.1

/-! ## H must refuse hidden secrets -/
/-- The game in which H(key; ·) refuses nothing. -/
def loose (rule : w.Rule) (real : Bool) (z : w.Draws Y) : (x : w.Call) → w.State → x.Reply Y × w.State
  | .hashKey r v j h κ, σ => (some (z.key r v j h κ), σ)
  | x, σ => game rule real z x σ
/-- The adversary hashes the long-term secret of each party of the list into its pad. -/
def hashAll (r : w.τ.Run) (v : V) : List F → (F → p.Pair v) → ((F → p.Pair v) → w.Adversary Y α) → w.Adversary Y α
  | [], y, k => k y
  | j :: L, y, k => .ask (.hashKey r v j 0 (w.lasting (p.party r.1 j))) fun c =>
      .ask (.hashPad r v j 0 (c.getD (w.lasting (p.party r.1 j)))) fun a => hashAll r v L (Function.update y j a) k
theorem hashAll_runs (r : w.τ.Run) (v : V) : ∀ (L : List F) (y : F → p.Pair v) (b : w.Book), b.seedTests = ∅ →
    b.tailTests = ∅ → ∃ q, ∀ (k : (F → p.Pair v) → w.Adversary Y α) o, Runs (loose rule real z)
      (k fun j => if j ∈ L then truePairs z r j 0 v else y j) { σ with book := { b with asked := q } } o →
        Runs (loose rule real z) (hashAll r v L y k) { σ with book := b } o
  | [], y, b, _, _ => ⟨b.asked, fun _ _ h => by simpa [hashAll] using h⟩
  | j :: L, y, b, h1, h2 => by
    obtain ⟨q, hr⟩ := hashAll_runs r v L (Function.update y j (truePairs z r j 0 v))
      (b.move (.hashPad r v j 0 (trueKey z r v j 0))) h1 h2
    refine ⟨q, fun k o h => Runs.ask (Runs.ask ?_)⟩
    simp only [loose, game, step, reply, Option.getD_some]
    rw [show z.key r v j 0 (w.lasting (p.party r.1 j)) = trueKey z r v j 0 by simp [trueKey, secret],
      step_free (x := .hashPad r v j 0 (trueKey z r v j 0)) h1 h2]
    refine hr k o ?_
    simp only [Book.move]
    convert h using 3 with i
    by_cases e : i = j
    · subst e; simp
    · simp [e]
variable (w proc L s) in
def fromSecrets (u : U) : w.Adversary Y Bool := quiet w proc L L s fun _ =>
  hashAll (runOf' w proc L s) (p.row u) (w.base.low (p.T s) L).toList 0 fun y =>
    compare (runOf' w proc L s) u (through (w.base.low (p.T s) L) y 0).1.1
/-- If H(key; ·) takes the long-term secrets, which are fixed values here, a seed is open with no vote at all. -/
theorem needs_refusal (hw : w.Ok N B ε η) (hf : AllFind w) (h : Team w proc L s) (u : U) : 1 - 1 / Fintype.card Y ≤
    |chance (loose (Y := Y) Safe true) {} (fromSecrets w proc L s u) (fun b _ _ => b = true) -
      chance (loose (Y := Y) Safe false) {} (fromSecrets w proc L s u) fun b _ _ => b = true| := by
  set r := runOf' w proc L s
  refine gap_of (Q := fun real => chance (loose Safe real) {} (fromSecrets w proc L s u) fun b _ _ => b = true) r u
    (fun z => z.seed r u (headOf z r L u)) (fun _ _ => rfl) fun real => chance_of_runs fun z => ?_
  have hc := crew_of (b := {}) h rfl (by simp)
  obtain ⟨σ, t, e, r1⟩ := quiet_runs (α := Bool) (σ₀ := {}) (H := loose Safe real z) (z := z)
    (hosts_of (hosts_game Safe real) fun _ _ _ => rfl) hw hf hc (fun _ _ => rfl) rfl
  obtain ⟨Fl, hD⟩ := e.record
  obtain ⟨q, r2⟩ := hashAll_runs (α := Bool) (rule := Safe) (real := real) (z := z) (σ := σ) r (p.row u)
    (w.base.low (p.T s) L).toList 0 σ.book (by rw [e.since.book]) (by rw [e.since.book])
  obtain ⟨o, r3, ho⟩ := compare_runs (H := loose Safe real z) (σ := { σ with book := { σ.book with asked := q } })
    (rule := Safe) (u := u) (y := headOf z r L u) (fun _ => rfl) (fun _ => rfl) hD
    (congrArg Prod.fst (value_from hw hc e (fun _ _ => rfl) rfl Fl _ 0)) (by simp [e.since.book])
    (by simp [e.since.book]) (safe_none hw h (by simp [e.since.book]) (by simp [e.since.book]) (by simp [e.since.book]))
  refine ⟨o, r1 _ _ (r2 _ _ ?_), ho⟩
  rw [through_congr (y' := fun i => truePairs z r i 0 (p.row u)) fun i hi => if_pos (mem_toList.2 hi)]
  exact r3

theorem votes_elsewhere {r r' : w.τ.Run} {v : V} {κ : K} (hr : r' ≠ r) : ∀ (L : List F) (y : F → p.Pair v) (b : w.Book),
    b.wiped = ∅ → b.corrupt = ∅ → b.exposed = ∅ → b.seedTests = ∅ → b.tailTests = ∅ → (∀ i, (r', v, i) ∉ b.votes) →
    ∃ b' : w.Book, b'.wiped = ∅ ∧ b'.corrupt = ∅ ∧ b'.exposed = ∅ ∧ b'.seedTests = ∅ ∧ b'.tailTests = ∅ ∧
      (∀ i, (r', v, i) ∉ b'.votes) ∧ ∀ (k : (F → p.Pair v) → w.Adversary Y α) o,
        Runs (game rule real z) (k fun j => if j ∈ L then truePairs z r j 0 v else y j) { σ with book := b' } o →
          Runs (game rule real z) (collect r v κ L y k) { σ with book := b } o
  | [], y, b, h0, h1, h2, h3, h4, h5 => ⟨b, h0, h1, h2, h3, h4, h5, fun _ _ h => by simpa [collect] using h⟩
  | j :: L, y, b, h0, h1, h2, h3, h4, h5 => by
    obtain ⟨b', a0, a1, a2, a3, a4, a5, hr'⟩ := votes_elsewhere hr L (Function.update y j (truePairs z r j 0 v))
      ((b.move (.vote r v j 0 (w.filed r j j).1)).move (.hashPad r v j 0 (trueKey z r v j 0))) h0 h1 h2 h3 h4
      fun i => by simp [Book.move, hr, h5]
    refine ⟨b', a0, a1, a2, a3, a4, a5, fun k o h => Runs.ask (Runs.ask ?_)⟩
    have s1 : b.step rule (.vote r v j 0 (w.filed r j j).1) = b.move (.vote r v j 0 (w.filed r j j).1) :=
      step_free h3 h4
    have e : ((game rule real z (.vote r v j 0 (w.filed r j j).1) { σ with book := b }).1 : Option K).getD κ =
        trueKey z r v j 0 := by
      simp [game, reply, step, s1, Book.move, derived, trueKey, secret]
    rw [e]
    simp only [game, step, s1]
    rw [step_free (x := .hashPad r v j 0 (trueKey z r v j 0)) (b := b.move (.vote r v j 0 (w.filed r j j).1)) h3 h4]
    refine hr' k o ?_
    convert h using 3 with i
    by_cases e : i = j
    · subst e; simp
    · simp [e]

/-! ## The name of a run must hold the join list -/
/-- The draws in which keys and pads are addressed by the attempt alone. -/
def byAttempt (z : w.Draws Y) : w.Draws Y :=
  { z with key := fun r => z.key (r.1, fun _ => none), pad := fun r => z.pad (r.1, fun _ => none) }
variable (w proc L s) in
/-- A first run becomes final and its base votes. All restart, and the seed of the second run is tested. -/
def fromRestart (proc' : F → Pr) (j : F) (u : U) (κ : K) : w.Adversary Y Bool := quiet w proc L L s (install j
  (collect (runOf' w proc L s) (p.row u) κ (w.base.low (p.T s) L).toList 0 fun y => quiet w proc' L L s fun _ =>
    compare (runOf' w proc' L s) u (through (w.base.low (p.T s) L) y 0).1.1))
/-- If addresses name the attempt alone, a restart meets the old pads, and votes in the first run open the second. -/
theorem needs_join_list (hw : w.Ok N B ε η) (hf : AllFind w) {proc' : F → Pr} (h : Team w proc L s)
    (h' : Team w proc' L s) (hn : ∀ i ∈ L, ∀ j ∈ L, proc' i ≠ proc j) {j : F} (hj : j ∈ L) (u : U) (κ : K) :
    1 - 1 / Fintype.card Y ≤
      |chance (fun z => game (Y := Y) Safe true (byAttempt z)) {} (fromRestart w proc L s proc' j u κ)
          (fun b _ _ => b = true) -
        chance (fun z => game (Y := Y) Safe false (byAttempt z)) {} (fromRestart w proc L s proc' j u κ)
          fun b _ _ => b = true| := by
  set r := runOf' w proc L s
  set r' := runOf' w proc' L s
  refine gap_of (Q := fun real => chance (fun z => game Safe real (byAttempt z)) {}
    (fromRestart w proc L s proc' j u κ) fun b _ _ => b = true) r' u
    (fun z => z.seed r' u (headOf (byAttempt z) r' L u)) (fun _ _ => rfl) fun real => chance_of_runs fun z₀ => ?_
  set z := byAttempt z₀
  have hc := crew_of (b := {}) h rfl (by simp)
  obtain ⟨σ, t, e, r1⟩ := quiet_runs (α := Bool) (σ₀ := {}) (hosts_game (z := z) Safe real) hw hf hc
    (fun _ _ => rfl) rfl
  obtain ⟨b, a0, a1, a2, a3, a4, a5, r2⟩ := votes_elsewhere (α := Bool) (rule := Safe) (real := real) (z := z)
    (σ := { σ with fixed := [(t, true)] }) (r := r) (r' := r') (v := p.row u) (κ := κ)
    (fun c => joins_ne h hn ((Nat.zero_le _).trans_lt (hw.lt s)) (congrArg Prod.snd c))
    (w.base.low (p.T s) L).toList 0 {} rfl rfl rfl rfl rfl (by simp)
  obtain ⟨σ', t', e', h0, r3⟩ := again (α := Bool) (rule := Safe) (real := real) hw hf h h' hn e b a1 a0 [(t, true)]
  obtain ⟨Fl, hD⟩ := e'.record
  have hb := e'.since.book
  obtain ⟨o, r4, ho⟩ := compare_runs (H := game Safe real z) (σ := σ') (rule := Safe) (u := u)
    (y := headOf z r' L u) (fun _ => rfl) (fun _ => rfl) hD
    (congrArg Prod.fst (value_from hw (crew_of h' a1 (by simp [a0])) e' h0 rfl Fl _ 0)) (by rw [hb]; exact a3)
    (by rw [hb]; exact a4) (safe_none hw h' (by rw [hb]; exact a1) (by rw [hb]; exact a2) (by rw [hb]; exact a5))
  refine ⟨o, r1 _ _ (install_from (fun _ _ => rfl) hc e (by simp) hj ?_), ho⟩
  rw [e.since.book]
  refine r2 _ _ (r3 _ _ ?_)
  rw [through_congr (y' := fun i => truePairs z r' i 0 (p.row u)) fun i hi => by
    rw [if_pos (mem_toList.2 hi)]
    simp [truePairs, trueKey, secret, z, byAttempt, r, r']]
  exact r4

/-! ## No more than f parties may be exposed -/
/-- Safe, but with f + 1 exposed parties allowed. -/
def OneExposedMore (b : w.Book) (r : w.τ.Run) (v : V) (tail : Bool) : Prop :=
  #(w.exposedIn (if tail then b.exposedTail else b.exposed) r) ≤ p.f r.1 + 1 ∧ #{j ∈ p.committee r.1 |
    p.party r.1 j ∈ b.corrupt ∨ j ∈ w.exposedIn b.exposed r ∨ (r, v, j) ∈ b.votes} < p.T r.1
variable (proc s) in
/-- Each party of the list is corrupted, and the adversary reads the points in the memory of its process. -/
def readAll : List F → (F → F → p.Row) → ((F → F → p.Row) → w.Adversary Y α) → w.Adversary Y α
  | [], y, k => k y
  | j :: L, y, k => .ask (.corrupt (p.party s j)) fun _ => .ask (.memory (proc j)) fun m =>
      readAll L (Function.update y j fun i => (m.bind (Session.share · i)).getD 0) k
theorem readAll_runs (h : Team w proc M s) : ∀ (L : List F) (y : F → F → p.Row) (b : w.Book), (∀ j ∈ L, j ∈ M) →
    b.wiped = ∅ → b.seedTests = ∅ → b.tailTests = ∅ → ∃ b' : w.Book, b'.seedTests = ∅ ∧ b'.tailTests = ∅ ∧
      b'.votes = b.votes ∧ (∀ a ∈ b'.corrupt, a ∈ b.corrupt ∨ ∃ j ∈ L, a = p.party s j) ∧
      (∀ π ∈ b'.exposed, π ∈ b.exposed ∨ ∃ j ∈ L, p.party (w.attempt π) (w.point π) = p.party s j) ∧
      ∀ (k : (F → F → p.Row) → w.Adversary Y α) o, Runs (game rule real z)
        (k fun j => if j ∈ L then fun i => (Session.share (σ.mem (proc j)) i).getD 0 else y j) { σ with book := b' } o →
          Runs (game rule real z) (readAll proc s L y k) { σ with book := b } o
  | [], y, b, _, _, h1, h2 => ⟨b, h1, h2, rfl, by simp, by simp, fun _ _ h => by simpa [readAll] using h⟩
  | j :: L, y, b, hL, h0, h1, h2 => by
    obtain ⟨b', a1, a2, a3, a4, a5, hr⟩ := readAll_runs h L
      (Function.update y j fun i => (Session.share (σ.mem (proc j)) i).getD 0) (b.move (.corrupt (p.party s j)))
      (fun i hi => hL i (by simp [hi])) h0 h1 h2
    refine ⟨b', a1, a2, a3, fun a ha => ?_, fun π hπ => ?_, fun k o e => Runs.ask (Runs.ask ?_)⟩
    · have := a4 a ha
      simp only [Book.move, mem_insert, List.mem_cons, exists_eq_or_imp] at this ⊢
      tauto
    · have := a5 π hπ
      simp only [Book.move, mem_union, mem_filter, List.mem_cons, exists_eq_or_imp] at this ⊢
      tauto
    · have ex : proc j ∈ (b.move (.corrupt (p.party s j))).exposed := by
        simp [Book.move, h0, h.proc j (hL j (by simp))]
      simp only [game, step, reply, step_free (b := b) (x := .corrupt (p.party s j)) h1 h2, if_pos ex,
        step_free (b := b.move (.corrupt (p.party s j))) (x := .memory (proc j)) h1 h2, Option.bind_some]
      refine hr k o ?_
      convert e using 3 with i
      by_cases c : i = j
      · subst c; simp
      · simp [c]
variable (w proc L s) in
def fromMemory (E : Finset F) (u : U) : w.Adversary Y Bool := quiet w proc L L s fun _ =>
  readAll proc s E.toList 0 fun y => compare (runOf' w proc L s) u
    (through (w.base.low (p.T s) L) (fun i => (through E (y · i) 0).1 (p.row u)) 0).1.1
/-- With f + 1 exposed parties, fewer than T, a seed is open with no vote at all. -/
theorem needs_few_exposed (hw : w.Ok N B ε η) (hf : AllFind w) (h : Team w proc L s)
    (hi : Set.InjOn (p.party s) (p.committee s)) {E : Finset F} (hE : E ⊆ L) (hc : #E = p.f s + 1)
    (hT : p.f s + 1 < p.T s) (u : U) : 1 - 1 / Fintype.card Y ≤
    |play (Y := Y) OneExposedMore true (fromMemory w proc L s E u) (fun b _ _ => b = true) -
      play (Y := Y) OneExposedMore false (fromMemory w proc L s E u) fun b _ _ => b = true| := by
  set r := runOf' w proc L s
  refine gap_of (Q := fun real => play OneExposedMore real (fromMemory w proc L s E u) fun b _ _ => b = true) r u
    (fun z => z.seed r u (headOf z r L u)) (fun _ _ => rfl) fun real => chance_of_runs fun z => ?_
  have cr := crew_of (b := {}) h rfl (by simp)
  obtain ⟨σ, t, e, r1⟩ := quiet_runs (α := Bool) (σ₀ := {}) (hosts_game (z := z) OneExposedMore real) hw hf cr
    (fun _ _ => rfl) rfl
  obtain ⟨Fl, hD⟩ := e.record
  obtain ⟨b, a1, a2, a3, a4, a5, r2⟩ := readAll_runs (α := Bool) (rule := OneExposedMore) (real := real) (z := z)
    (σ := σ) h E.toList 0 {} (fun j hj => hE (mem_toList.1 hj)) rfl rfl rfl
  have hx : w.exposedIn b.exposed r ⊆ E := fun j hj => by
    obtain ⟨j1, j2⟩ := mem_filter.1 (exposedIn_sub h _ hj)
    obtain ⟨i, hi', c⟩ := (a5 _ j2).resolve_left (by simp)
    rw [(h.proc j j1).1, (h.proc j j1).2] at c
    exact hi (h.sub j1) (h.sub (hE (mem_toList.1 hi'))) c ▸ mem_toList.1 hi'
  obtain ⟨o, r3, ho⟩ := compare_runs (H := game OneExposedMore real z) (σ := { σ with book := b })
    (rule := OneExposedMore) (u := u) (y := headOf z r L u) (fun _ => rfl) (fun _ => rfl) hD
    (congrArg Prod.fst (value_from hw cr e (fun _ _ => rfl) rfl Fl _ 0)) a1 a2
    ⟨(card_le_card hx).trans hc.le, (card_le_card (t := E) fun j hj => by
      obtain ⟨j1, j2 | j2 | j2⟩ := mem_filter.1 hj
      · obtain ⟨i, hi', c⟩ := (a4 _ j2).resolve_left (by simp)
        exact hi j1 (h.sub (hE (mem_toList.1 hi'))) c ▸ mem_toList.1 hi'
      · exact hx j2
      · simp [a3] at j2).trans_lt (hc ▸ hT)⟩
  refine ⟨o, r1 _ _ ?_, ho⟩
  rw [show σ = { σ with book := {} } by rw [← show σ.book = {} from e.since.book]]
  refine r2 _ _ ?_
  rw [through_congr (y' := fun i => truePairs z r i 0 (p.row u)) fun i hi' => ?_]
  · exact r3
  have hi2 := (hw.low _ _ h.many).1 hi'
  rw [through_congr (y' := fun j => (hshare z r i j).1) fun j hj => ?_,
    through_poly (poly_row hw h.members.ge h.many hi2) hc.ge, hshare_zero]
  dsimp only
  rw [if_pos (mem_toList.2 hj), (e.has j (hE hj)).1.share hi2, (h.proc j (hE hj)).2]
  rfl

/-! ## These adversaries make few calls -/
variable {mark : w.Call → Bool} {c n : ℕ} {u : U} (h1 : ∀ π x, mark (.round π x) = false)
  (h2 : ∀ r u, mark (.testSeed r u) = false) (h3 : ∀ r u y, (mark (.hashSeed r u y)).toNat = n)
include h2 h3 in
theorem compare_calls (r : w.τ.Run) (y) : (compare (Y := Y) r u y).Calls mark n := by
  simp [compare, Prog.Calls, h2, h3]
theorem hashAll_calls {r : w.τ.Run} {v : V} (hk : ∀ j κ, mark (.hashKey r v j 0 κ) = false)
    (hp : ∀ j κ, (mark (.hashPad r v j 0 κ)).toNat = c) {k : (F → p.Pair v) → w.Adversary Y α}
    (h : ∀ y, (k y).Calls mark n) : ∀ (L : List F) y, (hashAll r v L y k).Calls mark (c * L.length + n)
  | [], y => by simpa [hashAll] using h y
  | j :: L, y => by
    refine ⟨by simp [hk], fun r => ⟨by rw [hk, hp]; simp [mul_add]; omega, fun a => ?_⟩⟩
    rw [hk, hp]
    convert hashAll_calls hk hp h L _ using 1
    simp [mul_add]; omega
theorem readAll_calls (hc : ∀ a, mark (.corrupt a) = false) (hm : ∀ π, mark (.memory π) = false)
    {k : (F → F → p.Row) → w.Adversary Y α} (h : ∀ y, (k y).Calls mark n) :
    ∀ (L : List F) y, (readAll proc s L y k).Calls mark n
  | [], y => h y
  | j :: L, y => ⟨by simp [hc], fun _ => ⟨by simp [hc, hm], fun _ => by
      rw [hc, hm]; exact readAll_calls hc hm h L _⟩⟩
include h1 h2 h3
theorem fromMemory_calls (hc : ∀ a, mark (.corrupt a) = false) (hm : ∀ π, mark (.memory π) = false) (E : Finset F) :
    (fromMemory (Y := Y) w proc L s E u).Calls mark n :=
  quiet_calls h1 fun _ => readAll_calls hc hm (fun _ => compare_calls h2 h3 _ _) _ _
theorem fromSecrets_calls (hw : w.Ok N B ε η) (h : Team w proc L s)
    (hk : ∀ r v j h κ, mark (.hashKey r v j h κ) = false)
    (hp : ∀ r v j h κ, (mark (.hashPad r v j h κ)).toNat = c) :
    (fromSecrets (Y := Y) w proc L s u).Calls mark (c * p.T s + n) := quiet_calls h1 fun _ => by
  have := hashAll_calls (Y := Y) (r := runOf' w proc L s) (v := p.row u) (fun _ _ => hk ..) (fun _ _ => hp ..)
    (fun y => compare_calls (u := u) h2 h3 (runOf' w proc L s) (through (w.base.low (p.T s) L) y 0).1.1)
    (w.base.low (p.T s) L).toList 0
  rwa [length_toList, (hw.low _ _ h.many).2] at this
theorem fromRestart_calls (hw : w.Ok N B ε η) (h : Team w proc L s) (hf : ∀ t, mark (.fix t) = false)
    (hv : ∀ r v j h c, mark (.vote r v j h c) = false) (hp : ∀ r v j h κ, (mark (.hashPad r v j h κ)).toNat = c)
    {proc' j κ} : (fromRestart (Y := Y) w proc L s proc' j u κ).Calls mark (c * p.T s + n) :=
  quiet_calls h1 fun a => install_calls hf (by
    have := collect_calls (Y := Y) (runOf' w proc L s) (p.row u) κ c (fun _ => hv ..) (fun _ _ => hp ..)
      (fun y => quiet_calls (proc := proc') (L := L) (M := L) (s := s) h1 fun _ => compare_calls (u := u) h2 h3
        (runOf' w proc' L s) (through (w.base.low (p.T s) L) y 0).1.1) (w.base.low (p.T s) L).toList 0
    rwa [length_toList, (hw.low _ _ h.many).2] at this) _ a
end Seed.Witness.Session

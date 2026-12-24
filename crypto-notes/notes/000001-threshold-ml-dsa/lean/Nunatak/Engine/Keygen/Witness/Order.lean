import Nunatak.Engine.Keygen.Proof.Bind.Order
import Nunatak.Engine.Keygen.Proof.Bind.Counts
import Nunatak.Engine.Keygen.Proof.Bind.Pair
import Nunatak.Engine.Keygen.Witness.Bind
/-! # Witnesses for the binding in both directions and in time

The adversary of `Witness.ReplayWins` replays the broadcasts of an opened instance. Under a constant digest it passes on an older
digest (`ReplayPasses`), and the finder of collisions wins on it (`FinderWins`). Under a random oracle it fails (`ReplayFails`). The events
of `Statement.Order` catch two ends of a replay that those of `Statement.Bind` miss (`Caught`). An adversary that asks nothing shows that
`Reduces` has content only for a guess that is rare in the byte game (`Idle`). -/
noncomputable section
namespace Nunatak.Engine.Keygen.Bind.Witness
open Classical Function Common Nunatak.Protocol Nunatak.Whole
variable {G : FieldQ} {κ : Kem} {Yb α β : Type} {L : ℕ} [Fintype Yb] [Nonempty Yb]
variable (c : Party) (C : Wire.Code G L) (nm : Str64 → Bytes → Str64) (Mac : Str32 → Bytes → Wire.Tag)
  (F : Str32 → Name → (Yb × Wire.Link L) × KRec G) (expandA : Rho → Mat) (dg : Digest G κ)

/-! ## The calls of the replay -/

section Calls
variable {o : Call G κ ⊕ Ask G κ Yb → Bool} {l b : ℕ} (hl : ∀ x, (o (.inl x)).toNat ≤ l)
omit [Fintype Yb] [Nonempty Yb] in
theorem fold_calls {m : ℕ} {step : α → Adversary G κ Yb α} (h : ∀ u, (step u).Calls o m) (t : List β) (u : α) :
    (t.foldlM (fun u _ => step u) u).Calls o (t.length * m) := by
  induction t generalizing u with
  | nil => trivial
  | cons a t ih => exact (h u).bind_le ih (by rw [List.length_cons, Nat.succ_mul]; omega)
omit [Fintype Yb] [Nonempty Yb] in
theorem give_calls {k src : ℕ} (hb : ∀ i bad peer d xs, (o (.inr (.deliver k i bad peer d (some src) xs))).toNat ≤ b) (i z) :
    (give c k i src z).Calls o b := ((Prog.Calls.call _).mono (hb ..)).map
include hl in
theorem plays_calls (p cs st z) : (plays C nm Mac F expandA p cs st z).Calls o (l * 216) := by
  refine oracle_calls hl (Prog.Calls.map (Prog.Calls.bind (a := 16) (b := 200) ?_ fun _ => act_calls ..))
  refine .ite trivial ?_
  exact Prog.Calls.bind_le (a := 8 * 1) (b := 8) ((arrive_heads ..).via (lans_calls Mac F _ _ p _ _ _))
    (fun _ => Prog.Calls.bind_le (a := 8 * 1) (b := 0) ((arrive_heads ..).via (lans_calls Mac F _ _ p _ _ _))
      (fun _ => Prog.Calls.pure _ _) le_rfl) le_rfl
/-- The replay up to the opening: two starts, and rounds 0 and 1 of run 0. -/
def before (ρ : Roles) : Adversary G κ Yb (Str32 × (Party → κ.Coins)) :=
  twoRuns ρ fun f cs => (fun _ => (f, cs)) <$> carried c C nm Mac F expandA (fun _ => 0) 2 ρ f cs
/-- The replay after the opening, which showed `o`. -/
def later (i : Party) (ρ : Roles) (t : Str32 × (Party → κ.Coins)) (o : Option (PState G κ × (Party → κ.Coins))) :
    Adversary G κ Yb ((ℕ × Party) × Prop) := do
  let y := o.getD (.init c ρ t.1, t.2)
  let u ← (List.range 10).foldlM (fun u _ => against c C nm Mac F expandA i t.2 y.2 u)
    (.init c ρ t.1, .init (third i c) ρ y.1.fresh, fun _ => (fun _ => none, none))
  let s ← asks (.share 1 i)
  pure ((1, i), AgreeShares expandA fun j => if j = c then u.1.kept else if j = i then s else u.2.1.kept)
omit [Fintype Yb] [Nonempty Yb] in
theorem replay_eq (i : Party) (ρ : Roles) : twoRuns (κ := κ) ρ (replay c C nm Mac F expandA i ρ) =
    before c C nm Mac F expandA ρ >>= fun t => asks (.opens 0 (third i c)) >>= later c C nm Mac F expandA i ρ t := by
  simp only [twoRuns, replay, replayed, before, bind_assoc, pure_bind, bind_map_left]
  rfl
include hl in
theorem before_calls (hb : ∀ i bad peer d xs, (o (.inr (.deliver 0 i bad peer d (some 0) xs))).toNat ≤ b) (ρ : Roles) :
    (before c C nm Mac F expandA ρ).Calls o (2 * (o (.inr (.start ρ))).toNat + 2 * (2 * b + l * 216)) := fun f cs => by
  have one (u) : (carry c C nm Mac F expandA (fun _ => 0) cs u).Calls o (2 * b + l * 216) := by
    refine (give_calls c hb ..).bind_le (b := b + l * 216) (fun _ => (give_calls c hb ..).bind fun _ => ?_) (by omega)
    exact (plays_calls C nm Mac F expandA hl ..).bind_le (b := 0) (fun _ => Prog.Calls.pure _ _) le_rfl
  have := fold_calls one (List.range 2) (.init c ρ f, fun _ => (fun _ => none, none))
  rw [List.length_range] at this
  refine (Prog.Calls.call (.inr (.start ρ))).bind_le (b := (o (.inr (.start ρ))).toNat + 2 * (2 * b + l * 216))
    (fun _ => (Prog.Calls.call (.inr (.start ρ))).bind fun _ => this.map) ?_
  omega
include hl in
theorem later_calls (hb : ∀ i bad peer d xs, (o (.inr (.deliver 1 i bad peer d (some 0) xs))).toNat ≤ b)
    (hs : ∀ k i, o (.inr (.share k i)) = false) (i ρ t y) : (later c C nm Mac F expandA i ρ t y).Calls o (10 * (b + l * 432)) := by
  have one (cs ch u) : (against c C nm Mac F expandA i cs ch u).Calls o (b + l * 432) := by
    refine (give_calls c hb ..).bind_le (b := l * 216 + l * 216)
      (fun _ => (plays_calls C nm Mac F expandA hl ..).bind fun _ => ?_) (by omega)
    exact (plays_calls C nm Mac F expandA hl ..).bind_le (b := 0) (fun _ => Prog.Calls.pure _ _) le_rfl
  exact (fold_calls (one _ _) (List.range 10) _).bind_le (b := 0)
    (fun _ => (Prog.Calls.call_zero (hs ..) 0).bind_le (b := 0) (fun _ => Prog.Calls.pure _ _) le_rfl) le_rfl
include hl in
theorem replay_calls (hb : ∀ k i bad peer d src xs, (o (.inr (.deliver k i bad peer d src xs))).toNat ≤ b)
    (hs : ∀ k i, o (.inr (.share k i)) = false) (ho : ∀ k i, o (.inr (.opens k i)) = false) (i ρ) :
    (twoRuns ρ (replay c C nm Mac F expandA i ρ)).Calls o (2 * (o (.inr (.start ρ))).toNat + (14 * b + l * 4752)) := by
  rw [replay_eq]
  exact (before_calls c C nm Mac F expandA hl (fun _ _ _ _ _ => hb ..) ρ).bind_le (b := 10 * (b + l * 432))
    (fun _ => (Prog.Calls.call_zero (ho ..) 0).bind_le
      (fun _ => later_calls c C nm Mac F expandA hl (fun _ _ _ _ _ => hb ..) hs ..) (by omega)) (by omega)
end Calls

/-! ## On all paths, a pass of the replay is a pass on an older digest -/

/-- The asks that the part before the opening does not make, and those that the part after it does not make. -/
def notBefore : Call G κ ⊕ Ask G κ Yb → Bool
  | .inr (.deliver k ..) => k ≠ 0
  | .inr (.opens ..) => true
  | _ => false
def notLater : Call G κ ⊕ Ask G κ Yb → Bool
  | .inr (.deliver k _ _ _ _ src _) => ¬ (k = 1 ∧ src = some 0)
  | .inr (.start _) => true
  | _ => false
/-- A digest of party `j` in run 0 was formed in the notes `N`, and party `i` of run 1 passed on no run but 0. -/
def Since (N : List (Note κ)) (i j : Party) (s : Runs G κ Yb L) : Prop :=
  (Formed (s.map Run.note) 0 j → Formed N 0 j) ∧ ∀ r a, s[1]? = some r → r.note.passed i = some a → a = 0
theorem host_since {N : List (Note κ)} {i j : Party} {s : Runs G κ Yb L} (h : Since N i j s) (x) (hx : notLater x = false) :
    Leaves (fun y => Since N i j y.2) (hostOn c C nm Mac F expandA dg (fun _ => draws) x s) := by
  have set {m : ℕ} {r r' : Run G κ (Yb × Wire.Link L)} (e : s[m]? = some r) (a : m = 0 → r'.note.digest j = r.note.digest j)
      (b : ∀ a, r'.note.passed i = some a → r.note.passed i = some a ∨ a = 0) : Since N i j (s.set m r') := by
    have l := (List.getElem?_eq_some_iff.1 e).1
    refine ⟨fun ⟨n, hn, d⟩ => h.1 ?_, fun u v eu p => ?_⟩
    · obtain ⟨u, eu, rfl⟩ := note_at hn
      by_cases x : m = 0
      · subst x
        obtain rfl := Option.some.inj ((List.getElem?_set_self l).symm.trans eu)
        exact ⟨_, at_note e, a rfl ▸ d⟩
      · exact ⟨_, at_note ((List.getElem?_set_ne x).symm.trans eu), d⟩
    · by_cases x : m = 1
      · subst x
        obtain rfl := Option.some.inj ((List.getElem?_set_self l).symm.trans eu)
        exact (b v p).elim (h.2 r v e) id
      · exact h.2 u v ((List.getElem?_set_ne x).symm.trans eu) p
  rcases x with x | ρ | ⟨m, p, bad, peer, d, src, xs⟩ | ⟨m, p⟩ | ⟨m, p, p', x⟩ | ⟨m, p⟩ | ⟨m, p⟩
  · exact fun _ => h
  · cases hx
  · obtain ⟨rfl, rfl⟩ : m = 1 ∧ src = some 0 := by simpa [notLater] using hx
    simp only [hostOn]
    rcases e : s[1]? with _ | r
    · exact h
    dsimp only
    split
    · exact h
    refine leaves_bind (leaves_all (P := fun _ => True) (fun _ => trivial) _) fun y _ => ?_
    rw [mark_eq, Functor.map_map]
    refine leaves_map _ (leaves_all (fun g => set e nofun fun a ha => ?_) _)
    unfold noteAfter at ha
    split_ifs at ha
    iterate 2 exact .inl ha
    swap
    · exact .inl ha
    by_cases x : i = p
    · subst x
      exact .inr (Option.some.inj ((update_self i (some 0) r.note.passed).symm.trans ha)).symm
    · exact .inl ((update_of_ne x _ _).symm.trans ha)
  iterate 3 exact h
  simp only [hostOn]
  rcases e : s[m]? with _ | r
  · exact h
  dsimp only
  split
  · exact h
  · exact set e (fun _ => rfl) fun _ => .inl
theorem replay_older (i : Party) (ρ : Roles) : Leaves (fun y => Wins c y.1 (y.2.1.map Run.note) → Replayed c y.2.2 (y.2.1.map Run.note))
    ((twoRuns ρ (replay c C nm Mac F expandA i ρ)).serve (tracedOn c C nm Mac F expandA dg) ([], [])) := by
  have next (x) {s : Runs G κ Yb L} (t : Inv c s) : Leaves (fun y => Inv c y.2) (hostOn c C nm Mac F expandA dg (fun _ => draws) x s) :=
    leaves_mono (host_next c C nm Mac F expandA dg (W := fun _ => True) (leaves_all (fun _ => trivial) _) x) fun _ h => h.inv t
  rw [replay_eq, serve_seq]
  refine leaves_bind (leaves_serve_calls (o := notBefore) (m := 0)
    (Inv := fun m (u : Trace G κ Yb L) => m = 0 ∧ Inv c u.1 ∧ Silent (u.1.map Run.note) 1 i) (fun x u m l ⟨z, t, q⟩ => ?_)
    (before_calls c C nm Mac F expandA (l := 0) (b := 0) (fun _ => le_rfl) (fun _ _ _ _ _ => le_rfl) ρ) ⟨rfl, nofun, nofun⟩)
    fun ⟨t, s, past⟩ ⟨_, _, iv, q⟩ => ?_
  · refine leaves_map _ (leaves_mono (leaves_and (next x t) (host_silent 1 i C nm Mac F expandA dg q x fun sh => ?_))
      fun y h => ⟨by omega, h⟩)
    subst z
    rcases x with _ | _ | _ | _ | _ | _ | _ <;> first | exact sh.elim | skip
    · obtain ⟨rfl, -⟩ := sh
      simp [notBefore] at l
    · simp [notBefore] at l
  dsimp only at iv q ⊢
  have since : Since (s.map Run.note) i (third i c) s := ⟨id, fun r a e p => by
    obtain ⟨-, -, g, -, x, -⟩ := ((iv r (List.mem_of_getElem? e)).2 i).2 a p
    have := ((iv r (List.mem_of_getElem? e)).2 i).1.mine (by simp [x])
    rw [(q _ (at_note e)).1] at this
    cases this⟩
  rw [serve_seq, asks, outerCall, serve_call]
  refine leaves_bind (P := fun y => Inv c y.2.1 ∧ Since (s.map Run.note) i (third i c) y.2.1 ∧ s.map Run.note ∈ y.2.2)
    (leaves_map _ (leaves_mono (leaves_and (next _ iv) (host_since c C nm Mac F expandA dg since _ rfl))
      fun y h => ⟨h.1, h.2, List.mem_cons_self⟩)) fun y hy => ?_
  refine leaves_mono (leaves_and (leaves_served (P := fun a => a.1 = (1, i)) ?_ _ _) (leaves_serve_calls (o := notLater) (m := 0)
    (Inv := fun m (u : Trace G κ Yb L) => m = 0 ∧ Inv c u.1 ∧ Since (s.map Run.note) i (third i c) u.1 ∧ s.map Run.note ∈ u.2)
    (fun x u m l ⟨z, t, a, b⟩ => ?_)
    (later_calls c C nm Mac F expandA (l := 0) (b := 0) (fun _ => le_rfl) (fun _ _ _ _ _ => by simp [notLater]) (fun _ _ => rfl) ..)
    ⟨rfl, hy⟩)) fun z ⟨e, _, _, t, a, b⟩ ⟨_, n, en, pa, _⟩ => ?_
  · exact leaves_bind (leaves_all (P := fun _ => True) (fun _ => trivial) _) fun _ _ _ => rfl
  · exact leaves_map _ (leaves_mono (leaves_and (next x t) (host_since c C nm Mac F expandA dg a x (by
      subst z; simpa using l))) fun y h => ⟨by omega, h.1, h.2, List.mem_cons_of_mem _ b⟩)
  rw [e] at en pa
  obtain ⟨v, pv⟩ := Option.isSome_iff_exists.1 pa
  obtain ⟨r, er, rfl⟩ := note_at en
  obtain rfl := a.2 r v er pv
  obtain ⟨-, u, g, eu, -, d⟩ := ((t r (List.mem_of_getElem? er)).2 i).2 0 pv
  exact ⟨1, i, _, 0, en, pv, _, b, q, a.1 ⟨_, at_note eu, by simp [d]⟩⟩

/-! ## The witnesses and controls -/

/-- **The control: with a constant digest a replay passes on an older digest.** The adversary of `ReplayWins` meets `Replayed`, and
wins on the instance that it names, but with a chance of three times ML-KEM's rate of failure and `2^-256`. -/
def ReplayPasses : Prop :=
  ∀ (G : FieldQ) (κ : Kem) (Yb : Type) [Fintype Yb] [Nonempty Yb] (L : ℕ) (C : Wire.Code G L) (nm : Str64 → Bytes → Str64)
    (Mac : Str32 → Bytes → Wire.Tag) (F : Str32 → Name → (Yb × Wire.Link L) × KRec G) (expandA : Rho → Mat) (c i : Party)
    (δ : Str64) (ρ : Roles), i ≠ c → third i c < i →
    1 - 3 * κ.fails - 1 / 2 ^ 256 ≤ timed c C nm Mac F expandA (byFunction fun _ _ => δ)
      (fun y past N => Wins c y N ∧ Replayed c past N) (twoRuns (κ := κ) ρ (replay c C nm Mac F expandA i ρ))
/-- **Under a random oracle the same adversary fails.** It wins with chance at most `2^-252`. -/
def ReplayFails : Prop :=
  ∀ (G : FieldQ) (κ : Kem) (Yb : Type) [Fintype Yb] [Nonempty Yb] (L : ℕ) (C : Wire.Code G L) (nm : Str64 → Bytes → Str64)
    (Mac : Str32 → Bytes → Wire.Tag) (F : Str32 → Name → (Yb × Wire.Link L) × KRec G) (expandA : Rho → Mat) (c i : Party)
    (ρ : Roles), chance c C nm Mac F expandA byOracle (Wins c) (twoRuns (κ := κ) ρ (replay c C nm Mac F expandA i ρ)) ≤ 1 / 2 ^ 252
/-- **The finder wins on a constant hash**, and a one-to-one code exists if the encapsulation keys can be counted. -/
def FinderWins : Prop :=
  (∀ κ : Kem, Countable κ.EK → ∃ code : Heard κ → Bytes, Injective code) ∧
  ∀ (G : FieldQ) (κ : Kem) (Yb : Type) [Fintype Yb] [Nonempty Yb] (L : ℕ) (C : Wire.Code G L) (nm : Str64 → Bytes → Str64)
    (Mac : Str32 → Bytes → Wire.Tag) (F : Str32 → Name → (Yb × Wire.Link L) × KRec G) (expandA : Rho → Mat) (c i : Party)
    (δ : Str64) (ρ : Roles) (code : Heard κ → Bytes), i ≠ c → third i c < i → Injective code →
    1 - 3 * κ.fails - 1 / 2 ^ 256 ≤ collision (Env.random Call.law) (fun _ : Bytes => pure δ)
      (toCollision c C nm Mac F expandA (fun _ => δ) code (twoRuns ρ (replay c C nm Mac F expandA i ρ)))
/-- **An idle adversary.** It asks nothing, names an instance and guesses true. It never wins, and each pair that holds this
instance gives a term of 1 in the sum of `Reduces`. -/
def Idle : Prop :=
  ∀ (G : FieldQ) (κ : Kem) (Yb : Type) [Fintype Yb] [Nonempty Yb] (L : ℕ) (C : Wire.Code G L) (nm : Str64 → Bytes → Str64)
    (Mac : Str32 → Bytes → Wire.Tag) (F : Str32 → Name → (Yb × Wire.Link L) × KRec G) (expandA : Rho → Mat) (c : Party)
    (dg : Digest G κ), chance c C nm Mac F expandA dg (Wins c) (pure ((0, c + 1), True)) = 0 ∧ ∀ k,
      Wire.realPr C nm Mac F c expandA (onePair c C nm Mac F expandA dg (pair c 0 k) (within (pair c 0 k) (pure ((0, c + 1), True)))) = 1
/-- The note of a run in which the parties of `S` answered round 1 on the broadcasts `hs`, with party 2 corrupt. -/
def noteOn (ρ : Roles) (hs : Party → Hello κ) (g : Str64) (S : Finset Party) (passed : Party → Option ℕ) (opened : Party → Bool) :
    Note κ :=
  ⟨ρ, fun i => if i ∈ S then some (hs i) else none, fun i => if i ∈ S then some (hs (third i 2)) else none, fun _ => hs,
    fun i => if i ∈ S then some g else none, passed, opened⟩
/-- **The new events catch what the old ones miss.** Party 1 of run 1 passed on the digest of party 0 of run 0, which was opened
and heard the same broadcasts. These notes are no win, not unbound and no collision. They are `Stale`, `Replayed` and a win of
`WinsLater` if run 0 stood so before run 1 started, and they are `Shared` if party 1 of run 0 heard these broadcasts too. -/
def Caught : Prop := ∀ (κ : Kem) (ρ : Roles) (hs : Party → Hello κ) (g : Str64) (S : Finset Party), 0 ∈ S →
  let old := noteOn ρ hs g S (fun _ => none) (· = 0)
  let N := [old, noteOn ρ hs g {1} (fun i => if i = 1 then some 0 else none) fun _ => false]
  (¬ Wins 2 ((1, 1), True) N ∧ ¬ Unbound 2 N ∧ ¬ Collides N) ∧
    (Stale 2 [[old]] N ∧ Replayed 2 [[old]] N ∧ WinsLater 2 ((1, 1), True) [[old]] N) ∧ (1 ∈ S → Shared 2 N)
/-- **Sizes.** At `2^128` calls, `2^64` deliveries and `2^20` runs, the statistical term of key generation is above `2^-80` when it is paid
for each pair, at every field, while the terms of `Matched` are below `2^-213`. -/
def Sizes : Prop := (∀ G : FieldQ, (1 : ℝ) / 2 ^ 80 < (2 ^ 20) ^ 2 * slack G 1 (2 ^ 64 + 2) (2 ^ 128 + 301 * 2 ^ 64 + (2 ^ 64 + 2))) ∧
  ((2 : ℝ) ^ 128 + 301 * 2 ^ 64) ^ 2 / 2 ^ 512 + (2 ^ 20) ^ 2 / 2 ^ 254 < 1 / 2 ^ 213

theorem replayPasses : ReplayPasses := by
  intro G κ Yb _ _ L C nm Mac F expandA c i δ ρ hi lt
  refine (replayWins G κ Yb L C nm Mac F expandA c i δ ρ hi lt).trans ?_
  rw [← same_game, timed_eq, timed_eq]
  exact Env.pr_mono_map _ _ fun y hy h => ⟨h.1, law_leaves _ (replay_older c C nm Mac F expandA _ i ρ) y hy h.1⟩
set_option exponentiation.threshold 600 in
theorem replayFails : ReplayFails := by
  intro G κ Yb _ _ L C nm Mac F expandA c i ρ
  have a : chance c C nm Mac F expandA byOracle (Wins c) (twoRuns (κ := κ) ρ (replay c C nm Mac F expandA i ρ)) ≤
      timed c C nm Mac F expandA byOracle (fun _ => Replayed c) (twoRuns (κ := κ) ρ (replay c C nm Mac F expandA i ρ)) := by
    rw [← same_game, timed_eq, timed_eq]
    exact Env.pr_mono_map _ _ fun y hy => law_leaves _ (replay_older c C nm Mac F expandA _ i ρ) y hy
  have b := replays G κ Yb L C nm Mac F expandA c byOracle _ _ 2
    (replay_calls c C nm Mac F expandA (l := 0) (b := 0) (fun _ => le_rfl) (fun _ _ _ _ _ _ _ => le_rfl) (fun _ _ => rfl)
      (fun _ _ => rfl) i ρ)
  have e := birthday G κ Yb L C nm Mac F expandA c _ _ 14 4752
    (replay_calls c C nm Mac F expandA (l := 0) (b := 1) (fun _ => le_rfl) (fun _ _ _ _ _ _ _ => le_rfl) (fun _ _ => rfl)
      (fun _ _ => rfl) i ρ)
    (replay_calls c C nm Mac F expandA (l := 1) (b := 0) (fun _ => le_rfl) (fun _ _ _ _ _ _ _ => le_rfl) (fun _ _ => rfl)
      (fun _ _ => rfl) i ρ)
  exact a.trans (b.trans ((add_le_add e le_rfl).trans (by norm_num)))
theorem finderWins : FinderWins := by
  refine ⟨fun κ _ => ?_, fun G κ Yb _ _ L C nm Mac F expandA c i δ ρ code hi lt inj => ?_⟩
  · obtain ⟨f, hf⟩ := exists_injective_nat (Heard κ)
    exact ⟨fun x => List.replicate (f x) 0, fun x y h => hf (by simpa using congrArg List.length h)⟩
  refine (replayWins G κ Yb L C nm Mac F expandA c i δ ρ hi lt).trans
    (le_trans ?_ (finds G κ Yb L C nm Mac F expandA c (fun _ => δ) code _ _ inj))
  rw [chance_eq, chance_eq]
  exact Env.pr_mono_map _ _ fun y _ h => h.2.2
theorem chance_pure (E : α → List (Note κ) → Prop) (a : α) :
    chance c C nm Mac F expandA dg E (pure a) = if E a [] then 1 else 0 := by
  show ((Env.random Call.law).law (Prog.ret (E a [])) True).toReal = _
  simp only [Env.law, Env.random, lawWith, PMF.pure_bind, PMF.pure_map, PMF.pure_apply]
  by_cases h : E a [] <;> simp [h]
theorem idle : Idle := by
  intro G κ Yb _ _ L C nm Mac F expandA c dg
  refine ⟨by rw [chance_pure]; simp [Wins], fun k => ?_⟩
  rw [← one_pair G κ Yb L C nm Mac F expandA c dg]
  show chance c C nm Mac F expandA dg _ (pure (True ∧ 0 = pair c 0 k (c + 1))) = 1
  rw [chance_pure]
  simp [pair, Clean]
theorem caught : Caught := by
  intro κ ρ hs g S h₀ old N
  have t₁ : third 1 2 = (0 : Party) := by decide
  have t₀ : third 0 2 = (1 : Party) := by decide
  have pd (a : ℕ) : Paired 2 N 1 1 a ↔ a = 0 := by
    refine ⟨fun ⟨n, n', _, e, _, h, _⟩ => ?_, fun e => e ▸ ⟨_, _, rfl, rfl, by simp [noteOn], by simp [old, noteOn, t₁, h₀], rfl, rfl⟩⟩
    rcases a with _ | _ | a
    · rfl
    · obtain rfl := Option.some.inj e
      simp [noteOn, t₁] at h
    · simp [N] at e
  have ol : Older 2 [[old]] 1 1 0 := ⟨[old], List.mem_cons_self, nofun, old, rfl, by simp [old, noteOn, t₁, h₀]⟩
  refine ⟨⟨fun ⟨_, _, _, _, _, h⟩ => h 0 old ((pd 0).2 rfl) rfl (by simp [old, noteOn, t₁]), ?_, ?_⟩,
    ⟨⟨1, 1, 0, by decide, (pd 0).2 rfl, ol⟩, ⟨1, 1, _, 0, rfl, rfl, ol⟩, trivial, _, rfl, rfl, nofun,
      fun a _ p _ _ => (pd a).1 p ▸ ol⟩, fun h₁ => ⟨0, 0, 0, 1, by decide, by decide,
      ⟨_, _, rfl, rfl, by simp [old, noteOn, h₀], by simp [old, noteOn, t₀, h₁], rfl, rfl⟩,
      _, _, rfl, rfl, by simp [old, noteOn, h₀], by simp [noteOn, t₀], rfl, rfl⟩⟩
  · rintro ⟨k, i, n, a, e, p, h⟩
    rcases k with _ | _ | k
    · obtain rfl := Option.some.inj e
      cases p
    · obtain rfl := Option.some.inj e
      by_cases x : i = 1
      · subst x
        obtain rfl : 0 = a := by simpa [noteOn] using p
        exact h pd
      · simp [noteOn, x] at p
    · simp [N] at e
  · rintro ⟨n, hn, n', hn', i, i', g, -, -, ne⟩
    simp only [N, List.mem_cons, List.not_mem_nil, or_false] at hn hn'
    rcases hn with rfl | rfl <;> rcases hn' with rfl | rfl <;> exact ne rfl
set_option exponentiation.threshold 600 in
theorem sizes : Sizes := by
  refine ⟨fun G => ?_, by norm_num⟩
  unfold slack
  dsimp only
  generalize ha : _ * 31 / ((Fintype.card G.E - 2 ^ 16 : ℕ) : ℝ) = a
  have h : 0 ≤ a := by rw [← ha]; positivity
  push_cast
  norm_num
  nlinarith [h]
end Nunatak.Engine.Keygen.Bind.Witness

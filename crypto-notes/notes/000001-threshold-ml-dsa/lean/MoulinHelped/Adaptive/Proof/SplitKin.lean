import MoulinHelped.Adaptive.Proof.SplitPlan
/-! # The static game as a mixture of families

A family fixes the view, and its members differ in the tag keys and in the hiding values of the tests. A weight keeps the tag keys that
no test has met so far. Each move takes a family to a mixture of families, but for members in which a miss shows. So an inequality
between two payoffs that holds in each family holds in the game, if the left payoff is 0 once a miss shows. -/
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
open MoulinMajority
namespace MoulinHelped.Adaptive.Rift
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open MoulinHelped.Adaptive.Tags
open scoped ENNReal
variable {G : Setup} {β : Type} (g : Oracles)

structure Kin (G : Setup) where (s : State G) (Γ : Ghost G) (w : World G) (ds : List (Due G)) (W : Noise G → Prop)
def Kin.at (i : Kin G) (n : Noise G) : Z3 G := member i.s i.Γ i.w i.ds n
def Kin.mean (i : Kin G) (Φ : Z3 G → ℝ≥0∞) : ℝ≥0∞ := avg (unif (Noise G)) fun n => if i.W n then Φ (i.at n) else 0
abbrev Kin.cs (i : Kin G) : List (Crowd G) := crowds i.s i.w i.ds
/-- The steps of tests in the logs are those of the tags. -/
structure Logged (s : State G) (cs : List (Crowd G)) : Prop where
  tag : ∀ b ∈ s.runs, ∀ k of x sm, Sent b k of x sm → ∃ C, cs[b.own.1]? = some C ∧ Tests C ∧ k ∈ Icc 2 5 ∧
    ∃ τ ∈ s.tags, τ.1 = b.party ∧ AtStep C τ.2.1 k ∧ of = C.keyNo ∧ x = C.record τ.2.1 ∧ sm = C.sums τ.2.1
  log : ∀ C ∈ cs, Tests C → ∀ τ ∈ s.tags, ∀ k ∈ Icc 2 5, AtStep C τ.2.1 k →
    ∃ b ∈ s.runs, b.party = τ.1 ∧ b.own.1 = C.no ∧ Sent b k C.keyNo (C.record τ.2.1) (C.sums τ.2.1)
/-- The weight reads the keys of tests that have reached step 4 alone, and drops a small part at steps 4 and 5. -/
structure Weighed (i : Kin G) : Prop where
  keys : ∀ n n' : Noise G, (∀ C ∈ i.cs, Tests C → (drew i.s C.no 4).isSome → ∀ c : Fin 8, 6 ≤ c.val → nth n' C.keyNo c = nth n C.keyNo c) → (i.W n ↔ i.W n')
  mass : avg (unif (Noise G)) (fun n => if i.W n then 0 else 1) ≤
    (#{no ∈ range i.ds.length | (drew i.s no 4).isSome} + #{no ∈ range i.ds.length | (drew i.s no 5).isSome} : ℕ) / 2 ^ 346
/-- All but the clause that each draw has its message, which fails between the two. -/
structure Even (i : Kin G) : Prop where
  good : Good i.s i.Γ g i.w i.ds
  logged : Logged i.s i.cs
  weighed : Weighed i
def Told (i : Kin G) (but : Option (ℕ × ℕ)) : Prop :=
  ∀ C ∈ i.cs, Tests C → ∀ k ∈ Icc 3 5, (drew i.s C.no k).isSome → some (C.no, k) = but ∨ ∃ τ ∈ i.s.tags, AtStep C τ.2.1 k
structure Fine (i : Kin G) : Prop extends Even g i where
  told : Told i none
def RootFit (s : State G) (C : Crowd G) (d : Transcript G) : Prop := Fit C ∧ Root (errs s C d) C.r ∨
  C.t.receivers ≠ ∅ ∧ Hidden G.point (C.t.testers \ G.corrupt) (C.t.degree true) (dealt C) C.r
def Rooty (s : State G) (Γ : Ghost G) (w : World G) (ds : List (Due G)) : Prop := ∃ C ∈ crowds s w ds, Tests C ∧ ¬ Γ.stuck C.no ∧
  ∃ j d, s.Reached C j d ∧ C.lag 2 < C.at d ∧ RootFit s C d
def Marred (s : State G) (Γ : Ghost G) (w : World G) (ds : List (Due G)) : Prop :=
  Rooty s Γ w ds ∨ ∃ C ∈ crowds s w ds, Tests C ∧ ¬ Γ.stuck C.no ∧ Fooled s C
abbrev Kin.Rooty (i : Kin G) : Prop := Rift.Rooty i.s i.Γ i.w i.ds
abbrev Kin.Marred (i : Kin G) : Prop := Rift.Marred i.s i.Γ i.w i.ds
/-- The family i follows i₀ by a move after the commit point, in which at most the party j enters session number no. -/
structure Follows (new : Option (Party G × ℕ)) (i₀ i : Kin G) : Prop where
  ds : i.ds = i₀.ds
  w : i.w = { i₀.w with committed := i.w.committed }
  ids : i.w.committed.map (·.1) = i₀.w.committed.map (·.1)
  runs : ∀ b ∈ i.s.runs, (∃ a ∈ i₀.s.runs, a.party = b.party ∧ a.own.1 = b.own.1) ∨ new = some (b.party, b.own.1)
structure Lower (new : Option (Party G × ℕ)) (i₀ : Kin G) (F F' : β × Z3 G → ℝ≥0∞) : Prop where
  dead : ∀ r z, Broken z.2.1 → F (r, z) = 0
  fam : ∀ r i, Fine g i → Follows new i₀ i → i.mean (fun z => F (r, z)) ≤ i.mean fun z => F' (r, z)
def onMove (x : OnlineMove G) (f : x.Reply → β) (F : β × Z3 G → ℝ≥0∞) (z : Z3 G) : ℝ≥0∞ :=
  avg (fixed g (State.answer real x z.2.1)) fun r => F (f r.1, z.1, r.2, false)
/-- The entry of party j in session number no, in the world w, with r as the reply to the commit echo. -/
def entryOf (D : Due G) (no : ℕ) (j : Party G) (r : Broadcast G) (w : World G) : Entry G :=
  ⟨j, ⟨D.base.afterCommit.task, r :: D.base.afterCommit.past⟩, no, w.of no, D.told, D.raw j + w.committed[no]?.elim 0 (·.2 j)⟩
/-- The tag key meets the errors of the test of C on d. -/
def Met (s : State G) (C : Crowd G) (d : Transcript G) (k : ℕ) (n : Noise G) : Prop :=
  let x := xOf (nth n C.keyNo 6) (nth n C.keyNo 7) (first s C d) (errs s C d) C.r
  k = 4 ∧ C.t.receivers ≠ ∅ ∧ Either x (x - tagKey (errs s C d) * combineBy C.r (shareBlock (keyOf (first s C d)))) ∨
    k = 5 ∧ (Dirty4 (errs s C d) ∧ x.1 = 0 ∨ Dirty8 (errs s C d) ∧ x.2 = 0)

/-! ## The steps -/
/-- As Tags.Blinds, with the weaker premise. -/
def Blinds' : Prop := ∀ (G : Setup) g (s : State G) Γ w ds C (a : OnlineRun G) (n : Noise G), G.Ok → Good s Γ g w ds → ¬ Rooty s Γ w ds →
  (crowds s w ds)[a.own.1]? = some C → s.Reached C a.party a.transcript → (∃ u, a.own.2 = C.owns g a + Pi.single .wideMask u) →
  (C.at a.transcript = 0 → ¬ Barred C.base w a.party) → (∀ k ∈ Icc 3 5, Tests C → AtStep C a.transcript k → (drew s C.no k).isSome) →
  (Shut s C Γ → AtStep C a.transcript 2 → a.party ∈ C.t.testers → nth n C.no 5 = 0) →
  (Tests C → ∀ τ ∈ s.tags, τ.1 = a.party → C.Under τ.2.1 → C.at τ.2.1 < C.at a.transcript) →
  let P := C.flow g a.party a.transcript; let R := realGap s Γ (crowds s w ds) n
  let a' := (shift w (mask s Γ (crowds s w ds) n)).run a; let a'' := R.run a'
  (∀ f k, P.head g = .send f k → f.body a'.own.2 = f.body a.own.2 ∧ f.body a''.own.2 = f.body a.own.2) ∧
  (∀ key share, .store key share ∈ P.asks g → share a'.own.2 = share a.own.2 ∧
    share a''.own.2 = share a.own.2 + vanishing key.committee a.party • R.recs key.keyNo) ∧ (¬ Tests C → a' = a ∧ a'' = a)
def Lasts' : Prop := ∀ (G : Setup) g (s : State G) Γ w ds n, G.Ok → Good s Γ g w ds → ¬ Marred s Γ w ds → ¬ (member s Γ w ds n).2.1.Split
/-- A guess of a blinding value shows as a miss. -/
def Guesses : Prop := ∀ (G : Setup) g (i : Kin G) n, G.Ok → Fine g i → ¬ i.Marred → (i.at n).2.1.Guessed → Broken (i.at n).2.1
/-- The draw before step k. At steps 4 and 5 the weight drops the keys that meet the errors. -/
def Draws' : Prop := ∀ (G : Setup) g (i : Kin G) C j d, ∀ k ∈ Icc 3 5, G.Ok → Fine g i → ¬ i.Rooty → C ∈ i.cs → Tests C → i.s.Reached C j d →
  C.at d = C.lag k → drew i.s C.no k = none → let W' (n : Noise G) := i.W n ∧ ¬ Met i.s C d k n
  let i' (u : Fin 128 → Twin) : Kin G := { i with s := Tags.after i.w i.s C d k u, W := W' }
  (∀ u, Even g (i' u) ∧ Told (i' u) (some (C.no, k)) ∧ ¬ (i' u).Rooty) ∧
    ∀ Φ : Z3 G → ℝ≥0∞, Kin.mean { i with W := W' } Φ = avg (unif (Fin 128 → Twin)) fun u => (i' u).mean Φ
/-- A miss of the family shows in each member, and so does a key that meets the errors once the step goes out. -/
def Visible : Prop := ∀ (G : Setup) g (i : Kin G) n, G.Ok → (Fine g i → i.Marred → Broken (i.at n).2.1) ∧
  ∀ C c b r p k, Fine g i → ¬ i.Marred → i.s.runs[c]? = some b → i.cs[b.own.1]? = some C → Tests C → AtStep C (b.took r).transcript k →
    i.s.Reached C b.party (b.took r).transcript → drew i.s C.no k = none →
    b.take i.s.tags (fun _ => False) r p = some (.inr (C.flow g b.party (b.took r).transcript)) → Met i.s C (b.took r).transcript k n →
    Broken (nextOf g (i.at n).2.1 c r p).2
/-- The logs stay in step with the tags. -/
def Logs : Prop := ∀ (G : Setup) g (w : World G) s ds, G.Ok → Well w g s ds → Logged s (w.crowds ds) →
  (∀ x wide pad, Pad.Fits g pad → ∀ r ∈ (fixed g (State.answer (plainHooks wide pad) x s)).support, Logged r.2 (w.crowds ds)) ∧
  (∀ no D j r wide pad, ds[no]? = some D → (∀ b ∈ s.runs, b.party = j → b.own.1 ≠ no) →
    j ∈ (D.base.afterCommit.task.parties ∪ D.base.afterCommit.task.receivers) \ G.corrupt →
    ∀ y ∈ (fixed g (State.enter (plainHooks wide pad) (entryOf D no j r w) s)).support, Logged y.2 (w.crowds ds)) ∧
  (∀ w' I v D, Well (World.with w' I v) g s (ds ++ [D]) → w'.committed = w.committed → Logged s ((World.with w' I v).crowds (ds ++ [D]))) ∧
  ∀ (s' : State G) (w' : World G), w'.committed.map (·.1) = w.committed.map (·.1) → s'.tags = s.tags →
    s'.runs.map (fun b => (b.party, b.own.1, b.log)) = s.runs.map (fun b => (b.party, b.own.1, b.log)) → Logged s' (w'.crowds ds)
def Laters' : Prop := ∀ (G : Setup) (β : Type) g (i : Kin G) (x : OnlineMove G) (f : x.Reply → β) F F', G.Ok → Fine g i → Lower g none i F F' →
  i.mean (onMove g x f F) ≤ i.mean (onMove g x f F')
def Frees : Prop := ∀ (G : Setup) (β : Type) g (i : Kin G) no D j r (f : Response G → β) F F', G.Ok → Fine g i → i.ds[no]? = some D →
  (∀ b ∈ i.s.runs, b.party = j → b.own.1 ≠ no) → j ∈ (D.base.afterCommit.task.parties ∪ D.base.afterCommit.task.receivers) \ G.corrupt →
  i.w.Entered D.base j → Lower g (some (j, no)) i F F' →
  let go (F : β × Z3 G → ℝ≥0∞) (z : Z3 G) := avg (fixed g (State.enter real (entryOf D no j r z.1) z.2.1)) fun y => F (f y.1, z.1, y.2, false)
  i.mean (go F) ≤ i.mean (go F')
/-- The first commit in a session. -/
def Passes' : Prop := ∀ (G : Setup) g (i : Kin G) (w : World G) a κ I (Φ Φ' : Z3 G → ℝ≥0∞), G.Ok → Fine g i →
  (virt i.w i.s).Passing i.s.takes (virt w i.s) a κ I → w.committed = i.w.committed → i.w.committed.lookup I = none →
  w.Sound Task.plan a.transcript → let ds' := i.ds ++ [w.due a κ i.s]
  (∀ Γ' v, Fine g ⟨i.s, Γ', w.with I v, ds', i.W⟩ → Ready (virt (w.with I v) i.s) g i.s ds' a κ I →
    Kin.mean ⟨i.s, Γ', w.with I v, ds', i.W⟩ Φ ≤ Kin.mean ⟨i.s, Γ', w.with I v, ds', i.W⟩ Φ') →
  let go (Φ : Z3 G → ℝ≥0∞) (z : Z3 G) := avg (w.ideal a κ) fun x => avg (unif (Table G)) fun π => Φ (z.1.with I (w.added a κ x π), z.2)
  Kin.mean { i with w := w } (go Φ) ≤ Kin.mean { i with w := w } (go Φ')
/-- An inequality that holds in each family holds in the game. -/
def Mixes : Prop := ∀ (G : Setup) (β : Type) g (pay pay' : β → State G → ℝ≥0∞) (B : Prog (Move G) Move.Reply (Option β)), G.Ok →
  (∀ o s, Broken s → pay o s = 0) → (∀ o i, Fine g i → ¬ i.Marred → i.mean (fun z => pay o z.2.1) ≤ i.mean fun z => pay' o z.2.1) →
  worth Task.plan (heldMode g G.maxRuns) (heldOf g pay) B Held.init ≤ worth Task.plan (heldMode g G.maxRuns) (heldOf g pay') B Held.init
/-- In a family, few members miss at the next move. -/
def Rare (k : ℕ) : Prop := ∀ (G : Setup) g (i : Kin G) I m, G.Ok → Fine g i → ¬ i.Marred →
  avg (unif (Noise G)) (fun n => if Strikes g (i.at n).2.1 k I m then 1 else 0) ≤ 200 / 2 ^ 346
end MoulinHelped.Adaptive.Rift

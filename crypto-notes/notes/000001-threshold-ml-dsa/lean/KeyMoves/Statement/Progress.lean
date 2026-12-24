import KeyMoves.Statement.LeadRows

/-! # Moves of a key on rows: names and progress

Lemma 3 and the second part of Theorem 6 of proofs/key-moves-by-rows.md, and names and progress in a resharing. The claims start in any state that the adversary can bring about. The file
`Lead` says which roles are good.

**Against that proof.** Decapsulation never fails in the table game, so the term for such failures, by which the proof on rows (section 9 of
proofs/adaptive-moulin-majority-ahead.md) lets an honest receiver be identified in a
dispute, does not show. Admission is assumed, an unspent ticket included. Timers, ranks, the pace and the other rules that only refuse more are left out,
which favours the claims on progress. Links are timely from the first round on, so one late round of one role voids each claim on progress and on silence.
The loops drop a silent role for good, and the queue of silent parties is never emptied, but a fresh start that invites all good lines is covered.
Each claim starts from its own premise. No claim joins them, or leads from the sound places of `NotLost`, which may not have entered yet, to good places that serve. -/
noncomputable section
namespace KeyMoves
open Finset Function Common Classical
variable {T : Sorts} (D : Design T) (C : Picks T)

/-- The places of the lines in `G` sit at these lines and have not erased. -/
def Seated (st : State T) (K : Com T) (G : Finset ℕ) : Prop := ∀ j ∈ G, (st.place (K.owner j)).seat = some (K, j) ∧ (st.place (K.owner j)).gone = false
/-- The premises on a run: the invited lines show keys and hold the good ones, and the rule of the profile passes all tests on them. -/
def Ready (st : State T) (K : Com T) (kind : Kind) (G I : Finset ℕ) : Prop :=
  G.Nonempty ∧ Seated st K G ∧ G ⊆ I ∧ (∀ j ∈ I, (K.line j).isSome) ∧ (D.forest K kind I).Fits D I K kind
/-- The places of `G` are members, and have admitted the name with this kind. -/
def Recorded (st : State T) (K : Com T) (kind : Kind) (G : Finset ℕ) (z : Finset ℕ × T.Name) : Prop :=
  G ⊆ z.1 ∧ ∀ j ∈ G, ∃ s ∈ (st.place (K.owner j)).setups z.2, s.admitted = true ∧ s.kind = kind ∧ s.L = z.1
/-- No good role is ever late. -/
def Cheats.Timely {X : Type} (A : Cheats T X) : Prop := ∀ x j, A.late x j = false
/-- No good place restarts, erases, drops a set-up or loses a sharing during the runs. -/
def Cheats.Steady {X : Type} (A : Cheats T X) : Prop := A.faults = false
/-- **Lemma 3.** No good line is identified, also if some are late. Each run ends with a record at all good places that are not out, or with an invited line
out. On timely links no good line is silent either. On late links the record may stand at no place. -/
def NamesInSetup : Prop := ∀ (T : Sorts) (D : Design T) (C : Picks T), Injective D.H → Always D C fun k st =>
  ∀ X (A : Cheats T X) x K kind G I, Ready D st K kind G I → A.Steady → Leaves (fun r => let (out, record) := r.1; let st := r.2.2.1
    (∀ y ∈ out, y.1 ∈ roles I ∅ ∧ (y.2 = true → y.1.index ∉ G)) ∧ Seated st K G ∧
    (match record with | some z => Recorded st K kind (G.filter (old · ∉ out.map (·.1))) z | none => out ≠ []) ∧
    (A.Timely → ∀ y ∈ out, y.1.index ∉ G)) (lead D C A K kind G I (x, st, k))
/-- **A record stands after at most one run more than there are other invited lines,** so after `f + 1` runs if at most `f` invited lines are not good. -/
def RecordComes : Prop := ∀ (T : Sorts) (D : Design T) (C : Picks T), Injective D.H → Always D C fun k st =>
  ∀ X (A : Cheats T X) x K kind G I, Ready D st K kind G I → A.Steady → A.Timely → (∀ L, G ⊆ L → L ⊆ I → (D.forest K kind L).Fits D L K kind) →
    Leaves (fun r => Seated r.2.2.1 K G ∧ ∃ z ∈ r.1, Recorded r.2.2.1 K kind G z) (leadOn D C A K kind G (#(I \ G) + 1) I (x, st, k))
/-- **Each sound place of the first committee holds its point of the first key** while it stays sound and has not erased, so it needs no repair, if genesis
names a first committee of its own setting. Premise (G) is a test of `publish`, so the claim
shows that these points stay. -/
def FirstHeld : Prop := ∀ (T : Sorts) (D : Design T) (C : Picks T), Injective D.H → Always D C fun _ st =>
  ∀ σ G, st.gens σ = some G → G.first.setting = σ → ∀ j ∈ G.first.all, Sound D st G.first j → let x := st.place (G.first.owner j)
    x.gone = false → ∃ v, x.Holds G.kid G.key v

/-! ## Repairs and the bare load

Here the good places are those of the lines in `G`. They may restart between rounds, and they do not erase, drop a set-up or lose a sharing. That none erases
stands for the premise that no higher committee gets a trigger meanwhile. In a round each message among good places is delivered, and the adversary has no turn. The public sheet is
handed in, and the limits on the number of answers are left out. The load decodes once, after all good points are in, so the claim in Theorem 6 of proofs/key-moves-by-rows.md that it
needs no timer is not tested. -/
/-- The result of code over a table with uniform entries. -/
def onTable {α : Type} (c : Tab T α) : PMF α := lazy (fun _ => unif (Val T)) c fun _ => none
/-- The state after a step, which a refusal keeps. -/
def attempt (st : State T) (c : Step T) : Tab T (State T) := (fun r => (r.map (·.2)).getD st) <$> c.run
/-- Place `u` asks line `j` of `K` and files the answer on which this line has just sent its tag. -/
def exchange (K : Com T) (names : List T.Name) (st : State T) (z : ℕ × ℕ) : Tab T (State T) := do
  let u := K.owner z.1; let n := (st.place u).count
  let st ← attempt st (ask D st u K z.2 names)
  match (st.place u).asked n with
  | none => pure st
  | some (q, _) =>
    let st ← attempt st (answer D st (K.owner z.2) q)
    if h : ∃ a : Answer T, st.logs.tags.getLast? = some (q.ct.secret, D.H (.answer q (a.ct.map fun _ => u) a)) then attempt st (file D st u n h.choose)
    else pure st
/-- The lines whose claims on the sheet place `u` has filed. -/
def claimed (K : Com T) (s : Sheet T) (st : State T) (u : ℕ) : Finset ℕ := K.all.filter fun j => (K, j, D.H (.sheet s), s.key) ∈ (st.place (K.owner u)).claims
/-- One round of requests among the lines of `G`. A place names the sharing only if it has filed `f + 1` claims on it before the round. Then each place tries
to form its row from each `f + 1` lines. -/
def requests (K : Com T) (G : Finset ℕ) (s : Sheet T) (before : State T) : Tab T (State T) := do
  let st ← ((rising G).flatMap fun u => (rising (G.erase u)).map (u, ·)).foldlM
    (fun st z => exchange D K (if K.f + 1 ≤ #(claimed D K s before z.1) then [D.H (.sheet s)] else []) st z) before
  ((rising G).flatMap fun u => ((rising K.all).sublistsLen (K.f + 1)).map (u, ·)).foldlM
    (fun st z => attempt st (mend D st (K.owner z.1) s (claimed D K s st z.1) z.2.toFinset)) st
/-- The real world, where no place of `G` erases, drops a set-up or loses a sharing. -/
def calm (K : Com T) (G : Finset ℕ) (k : ℕ → T.V) (x : Act T) (st : State T) : Tab T (Reply T × State T) := match x with
  | .erase p .. | .lose p _ | .dropSetup p _ => if ∃ j ∈ G, p = K.owner j then pure (none, st) else real D C k x st
  | x => real D C k x st
/-- The adversary runs, and names what follows. Then come the rounds, with further acts of the adversary after each. The result holds what was named,
the state at that time, and the last state with the keys. -/
def thenRounds {X Y : Type} (A : Environment T X) (pick : X → Com T × Finset ℕ × Y) (B : X → Environment T X)
    (rounds : List (Com T × Finset ℕ × Y → X → State T → Tab T (State T))) : Tab T ((Com T × Finset ℕ × Y) × State T × State T × (ℕ → T.V)) := do
  let (x, st, k) ← A.serve (keyed (real D C)) ({}, 0); let y := pick x
  let z ← rounds.foldlM (fun z round => do (B z.1).serve (keyed (calm D C y.1 y.2.1)) (← round y z.1 z.2.1, z.2.2)) (x, st, k)
  pure (y, st, z.2)
/-- The good places sit at their lines and have taken genesis with the key `g`, and at most `f` lines are not good. -/
def Serving (st : State T) (K : Com T) (G : Finset ℕ) (g : ℕ) : Prop :=
  G.Nonempty ∧ Seated st K G ∧ K.N - K.f ≤ #G ∧ ∀ j ∈ G, ∃ x ∈ (st.place (K.owner j)).gen, x.key = g
def Stores (st : State T) (K : Com T) (R : T.Name) (j : ℕ) : Prop := ((st.place (K.owner j)).rows.lookup R).isSome

/-- **Three rounds of requests give all good places their rows,** if `f + 1` of them store the sharing. Then they still serve, and all points are true. -/
def RepairsEnd : Prop := ∀ (T : Sorts) (D : Design T) (C : Picks T) (e₁ e₂ e₃ : ℝ) (q q' : ℕ) (X : Type) (A : Environment T X)
  (pick : X → Com T × Finset ℕ × Sheet T) (B : X → Environment T X), D.Ok e₁ e₂ e₃ → C.Ok D →
  Law.Calls Act.opensCoin A q → (∀ x, Law.Calls Act.opensCoin (B x) q') →
  chance (onTable (thenRounds D C A pick B (.replicate 3 fun y _ => requests D y.1 y.2.1 y.2.2))) (fun (y, st, st', k) =>
    let K := y.1; let G := y.2.1; let R := D.H (.sheet y.2.2); let g := y.2.2.key
    Serving st K G g ∧ K.f + 1 ≤ #(G.filter (Stores st K R)) ∧ ¬ ((∀ j ∈ G, Stores st' K R j) ∧ Serving st' K G g ∧ TrueState D C k [st'])) ≤
    (q + 3 * q') * 128 ^ 2 * e₁

/-- The bare load beside an honest coordinator. The other lines send the points `lie`, and the decoder takes a polynomial that meets `2f + 1` points. -/
def loadBare (K : Com T) (G : Finset ℕ) (R su : T.Name) (lie : ℕ → Option T.V) (st : State T) : Tab T (State T) := do
  let sent ← (rising G).mapM fun j => (fun r => (j, r.bind (·.1.head?.map (·.1.1)))) <$> (bare D st (K.owner j) R su).run
  let point (j : ℕ) := if j ∈ G then (sent.lookup j).join else lie j
  match decode (D.rings K.setting.profile) K.f (2 * K.f + 1) (K.all.filter fun j => (point j).isSome) fun j => (point j).getD 0 with
  | none => pure st
  | some c =>
    let st ← (rising G).foldlM (fun st j => attempt st (vouch D st (K.owner j) R su c)) st
    (rising G).foldlM (fun st j => attempt st (holdBare D st (K.owner j) R su (c.headD 0) (D.H (.rest c.tail)) G)) st
/-- The sum of all pieces of a bare load, read as in `falseShift`. -/
def allPieces (st : State T) (p : Place) (R su : T.Name) : Code T T.V := do
  let (s, _, y) ← st.admitted D p su
  sumOver y.members fun U => (·.1.1) <$> read D (namedSeeds D st su s U) (.seed su U (.shift R))
/-- **One bare load gives a working key at all good places,** if they have admitted a whole set-up and store one sharing. Its shift is the key less all pieces. -/
def LoadEnds : Prop := ∀ (T : Sorts) (D : Design T) (C : Picks T) (e₁ e₂ e₃ : ℝ) (q q' : ℕ) (X : Type) (A : Environment T X)
  (pick : X → Com T × Finset ℕ × T.Name × T.Name × ℕ) (lie : X → ℕ → Option T.V) (B : X → Environment T X), D.Ok e₁ e₂ e₃ → C.Ok D →
  Law.Calls Act.opensCoin A q → (∀ x, Law.Calls Act.opensCoin (B x) q') →
  chance (onTable do
    let r@((K, G, R, su, _), _, st', _) ← thenRounds D C A pick B [fun y x => loadBare D y.1 y.2.1 y.2.2.1 y.2.2.2.1 (lie x)]
    pure (r, ← (rising G).mapM fun j => (j, ·) <$> (allPieces D st' (K.owner j) R su).run)) (fun (((K, G, R, su, g), st, st', k), sums) =>
    Serving st K G g ∧ (∀ j ∈ G, Stores st K R j ∧ ∃ s ∈ (st.place (K.owner j)).setups su, s.admitted = true ∧ s.kind = .whole) ∧
      ¬ ∃ kid, ∀ j ∈ G, ∃ w ∈ (st'.place (K.owner j)).works kid, w.su = su ∧ w.use = .shift R ∧ (sums.lookup j).join = some (k g - w.shift)) ≤ q * 128 ^ 2 * e₁

/-! ## A resharing

A run has at most 13 turns of the adversary, and it takes up to 256 replies to round 3. -/
/-- What the adversary names before a resharing: both committees, the source, the key, the ticket, the good lines and the invited lines. -/
structure Move (T : Sorts) where (K K' : Com T) (source : T.Name) (g ticket : ℕ) (G G' I I' : Finset ℕ)
/-- One run of the coordinator on this move. -/
def Move.run {X : Type} (A : Cheats T X) (z : Move T) := leadRows D C A z.K z.K' z.source z.g z.ticket z.G z.G' z.I z.I'
/-- The adversary runs and names a move. Then the coordinator runs `c`, and the result says that the premise `P` held and `E` failed. -/
def thenMove {X Y : Type} (B : Environment T X) (pick : X → Move T) (P : Move T → State T → Prop) (c : Move T → Led T X Y)
    (E : Move T → Y → State T × (ℕ → T.V) → Prop) : PMF Prop := onTable do
  let (x, s) ← B.serve (keyed (real D C)) ({}, 0); let (r, _, s') ← c (pick x) (x, s)
  pure (P (pick x) s.1 ∧ ¬ E (pick x) r s')
/-- The coordinator has a link to the place of each invited line outside `C`. -/
def Move.Linked (z : Move T) : Prop := z.I \ z.G ⊆ z.K.bad D ∧ z.I' \ z.G' ⊆ z.K'.bad D
/-- **Nobody is framed in a resharing** (Theorem 8 of the proof on rows for resharings, in Lemma 1 (c)). If the move is `Linked`, each role that is identified is not good, and its line
lies in `C`. There is no count beside premise (B), at most `f` lines of each committee in `C`, which the game enforces, and no premise on the state or on faults. Good places may be late, may not sit at their lines, may lack genesis or the source, may
refuse, and may restart, erase or lose data before or during the run. -/
def NobodyFramed : Prop := ∀ (T : Sorts) (D : Design T) (C : Picks T) (e₁ e₂ e₃ : ℝ) (q q' : ℕ) (X : Type) (B : Environment T X) (pick : X → Move T)
  (A : Cheats T X), D.Ok e₁ e₂ e₃ → C.Ok D → Law.Calls Act.opensCoin B q → (∀ x l, Law.Calls Act.opensCoin (A.acts x l) q') →
  chance (thenMove D C B pick (fun z _ => z.Linked D) (·.run D C A) fun z r _ =>
    ∀ l ∈ r.1, l.2 = true → l.1 ∉ roles z.G z.G' ∧ l.1 ∈ roles (z.K.bad D) (z.K'.bad D)) id ≤ (q + 13 * q' + 256) * 128 ^ 2 * e₁

/-- All but `f` old lines are good and store the source, all but `f'` new lines are good, all good lines are invited, and all invited lines show keys. Both
sides serve the named key under one profile, with the same good lines if both committees are one. -/
def Move.Ready (z : Move T) (st : State T) : Prop := Serving st z.K z.G z.g ∧ Serving st z.K' z.G' z.g ∧ z.G ⊆ z.I ∧ z.G' ⊆ z.I' ∧ (z.K = z.K' → z.G = z.G') ∧
  z.K.setting.profile = z.K'.setting.profile ∧ (∀ j ∈ z.I, (z.K.line j).isSome) ∧ (∀ j ∈ z.I', (z.K'.line j).isSome) ∧ ∀ j ∈ z.G, Stores st z.K z.source j
/-- No good role is identified. If the run gives a name, all good new places that are not out store the new sharing. On timely links no good role is silent
either, and a run that gives no name puts an invited role out. On late links all good new roles may be out, and a run may end with no name and no finding. -/
def Move.Ended (z : Move T) (timely : Prop) (r : Found × Option T.Name) (st : State T) : Prop :=
  (∀ l ∈ r.1, l.1 ∈ roles z.I z.I' ∧ (l.2 = true ∨ timely → l.1 ∉ roles z.G z.G')) ∧
  match r.2 with | some R => ∀ j ∈ z.G', ⟨true, j⟩ ∉ r.1.map (·.1) → Stores st z.K' R j | none => timely → r.1 ≠ []
/-- **How a resharing ends,** while all but `f` lines of each side are good and the adversary is steady. The other lines may be honest. -/
def NamesInRows : Prop := ∀ (T : Sorts) (D : Design T) (C : Picks T) (e₁ e₂ e₃ : ℝ) (q q' : ℕ) (X : Type) (B : Environment T X) (pick : X → Move T)
  (A : Cheats T X), D.Ok e₁ e₂ e₃ → C.Ok D → Law.Calls Act.opensCoin B q → (∀ x l, Law.Calls Act.opensCoin (A.acts x l) q') → A.Steady →
  chance (thenMove D C B pick Move.Ready (·.run D C A) fun z r s => z.Ended A.Timely r s.1) id ≤ (q + 13 * q' + 256) * 128 ^ 2 * e₁
/-- **Progress of a resharing.** On timely links a loop of `m` runs serves, if `f + f' < m` for each move that the adversary may name. Then all good new places store one sharing and still serve, and all points are true. -/
def RowsCome : Prop := ∀ (T : Sorts) (D : Design T) (C : Picks T) (e₁ e₂ e₃ : ℝ) (q q' m : ℕ) (X : Type) (B : Environment T X) (pick : X → Move T)
  (A : Cheats T X), D.Ok e₁ e₂ e₃ → C.Ok D → Law.Calls Act.opensCoin B q → (∀ x l, Law.Calls Act.opensCoin (A.acts x l) q') → A.Steady →
  A.Timely → (∀ x, (pick x).K.f + (pick x).K'.f < m) →
  chance (thenMove D C B pick Move.Ready (fun z => leadRowsOn D C A z.K z.K' z.source z.g z.ticket z.G z.G' m z.I z.I')
    fun z r s => (∃ R ∈ r, ∀ j ∈ z.G', Stores s.1 z.K' R j) ∧ Serving s.1 z.K' z.G' z.g ∧ TrueState D C s.2 [s.1]) id ≤ (q + m * (13 * q' + 256)) * 128 ^ 2 * e₁

end KeyMoves

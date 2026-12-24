import MoulinMajority.Adaptive.Model.LightSimulator
import MoulinMajority.Proof.LightSimulator.Inv
/-! # The light simulator: the state of the full simulator from the light one and the draws that it left out -/
noncomputable section
namespace MoulinMajority.Adaptive.Light
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup}

/-- For each session, draws that stand for those that the light simulator has not made. -/
abbrev Ghost (G : Setup) := SessionId G → Coins G
/-- The draws ω for the parties s, and u for all others. -/
def merge (s : Finset (Party G)) (ω u : Coins G) : Coins G :=
  ⟨fun a b => if a ∈ s ∧ b ∈ s then ω.T a b else u.T a b, fun j => if j ∈ s then ω.dith j else u.dith j,
    fun j => if j ∈ s then ω.wide j else u.wide j, fun a b => if a ∈ s ∧ b ∈ s then ω.π a b else u.π a b, ω.u,
    fun j => if j ∈ s then ω.R j else u.R j⟩
/-- The sessions with streams, oldest first. -/
def keys (w : World G) : List (SessionId G) := w.tables.reverse.map (·.1)
def fillCoins (K : List (SessionId G)) (U : Ghost G) (l : List (Coins G)) : List (Coins G) :=
  l.mapIdx fun k ω => K[k]?.elim ω fun I => merge (seats I.1) ω (U I)
/-- The streams of the ghosts. -/
def Ghost.tables (U : Ghost G) (I : SessionId G) : Table G := (U I).T
/-- The state of the full simulator. -/
def full (k : Kept G) (U : Ghost G) : Stand G × Notes G :=
  ({ k.z with w := fill k.owed U.tables k.z.w }, { k.n with coins := fillCoins (keys k.z.w) U k.n.coins })

/-- Two states of a party agree on all that the steps of the task read. -/
structure Near (t : Task G) (o o' : PartyState G) : Prop where
  keys : ∀ j ∈ seats t, o.streams j = o'.streams j
  handed : o.received = o'.received
  dith : o.dither = o'.dither
def Outs (t : Task G) (κ : PrepResult G) : Prop := ∀ j o o', Near t o o' → κ.out j o = κ.out j o'
/-- The steps read streams within the session alone. -/
def Local (t : Task G) : PreCommit G (PrepResult G) → Prop
  | .done κ => Outs t κ
  | .send m k => (∀ o o', Near t o o' → m.body o = m.body o') ∧ ∀ r l, Local t (k r l)
  | _ => True
structure Good (K : List (SessionId G)) (c : ℕ) (a : PrepRun G) : Prop where
  ok : a.transcript.task.Ok
  seat : a.party ∈ seats a.transcript.task
  flow : ∀ k ∈ a.wait, ∀ r l, Local a.transcript.task (k r l)
  named : ∀ I ∈ a.transcript.sid, I.2.1 a.party = some (.inl c) ∧ I ∈ K
/-- What holds of the world w, the notes n and the noted streams. -/
structure Sane (w : World G) (n : Notes G) (owed : Owed G) : Prop where
  runs : ∀ (c : ℕ) a, w.runs[c]? = some a → Good (keys w) c a
  count : n.coins.length = w.tables.length
  passed : n.moved.length = w.committed.length
  moved : ∀ (no : ℕ) I y, w.committed[no]? = some I → n.moved[no]? = some y → (keys w)[y.k]? = some I.1 ∧ y.crew = I.1.1.parties
  noted : ∀ y ∈ owed, ∃ a ∈ w.runs, a.party = y.2.1 ∧ a.transcript.sid = some y.1 ∧ a.own.1.named y.2.2 ≠ none
def Inv (k : Kept G) : Prop := Sane k.z.w k.n k.owed
/-- A step keeps the invariant, the sessions with streams, the rows and the noted streams. -/
def Stays (k : Kept G) (K : List (SessionId G)) (k' : Kept G) : Prop := Inv k' ∧ keys k'.z.w = K ∧ k'.rows = k.rows ∧ k'.owed = k.owed

/-- The ghosts with the row v of party p in session I. -/
def setRow (I : SessionId G) (p : Party G) (v : Row G) (U : Ghost G) : Ghost G := update U I { U I with
  T := fun a b => if a = p ∧ b ∉ seats I.1 then (v b).1 else if b = p ∧ a ∉ seats I.1 then (v a).2 else (U I).T a b }
/-- The law Λ of the ghosts agrees with the rows that were shown, and each other row is uniform and independent of the rest. -/
structure Fair (K : List (SessionId G)) (rows : Rows G) (Λ : PMF (Ghost G)) : Prop where
  within : ∀ I p, (rows.lookup (I, p)).isSome → I ∈ K ∧ p ∈ seats I.1
  fits : ∀ U ∈ Λ.support, ∀ I p v, rows.lookup (I, p) = some v → ∀ i ∉ seats I.1, ((U I).T p i, (U I).T i p) = v i
  fresh : ∀ I ∈ K, ∀ p ∈ seats I.1, rows.lookup (I, p) = none → Λ = Λ.bind fun U => (outside (seats I.1)).map (setRow I p · U)
/-- The law of the ghosts after a new session. -/
def grown (Λ : PMF (Ghost G)) (I : SessionId G) : PMF (Ghost G) := Λ.bind fun U => (coinLaw G).map (update U I)

theorem rid_task {d : Transcript G} {I : SessionId G} (h : d.sid = some I) : I.1 = d.task := by
  obtain ⟨r, -, rfl⟩ := Option.map_eq_some_iff.1 h; rfl
theorem mem_keys {w : World G} {I : SessionId G} : I ∈ keys w ↔ (w.tables.lookup I).isSome := by
  rw [keys, List.map_reverse, List.mem_reverse]
  induction w.tables with
  | nil => simp
  | cons e L ih =>
    obtain ⟨J, T⟩ := e
    by_cases h : I = J
    · subst h; simp
    · rw [List.lookup_cons, show (I == J) = false from by simpa using h, List.map_cons, List.mem_cons, ← ih]; simp [h]
theorem keys_fill (owed : Owed G) (V) (w : World G) : keys (fill owed V w) = keys w := by
  simp only [keys, fill, List.map_reverse, List.map_map]; rfl
theorem lookup_fill (owed : Owed G) (V) (w : World G) (I : SessionId G) : (fill owed V w).tables.lookup I =
    (w.tables.lookup I).map fun T a b => if a ∈ seats I.1 ∧ b ∈ seats I.1 then T a b else V I a b := by
  simp only [fill]
  induction w.tables with
  | nil => rfl
  | cons e L ih =>
    obtain ⟨J, T⟩ := e
    rw [List.map_cons, List.lookup_cons, List.lookup_cons]
    by_cases h : I = J
    · subst h; simp
    · rw [show (I == J) = false from by simpa using h]; exact ih
theorem index_fill (owed : Owed G) (V) (w : World G) (d : Transcript G) : (fill owed V w).index d = w.index d := by
  have := keys_fill owed V w
  simp only [keys] at this
  simp only [World.index, this]
/-- One party has one run in a session. -/
theorem Sane.unique {w : World G} {n owed} (h : Sane w n owed) {a b : PrepRun G} {I} (ha : a ∈ w.runs) (hb : b ∈ w.runs) (e : a.party = b.party)
    (u : a.transcript.sid = some I) (v : b.transcript.sid = some I) : a = b := by
  obtain ⟨c, x⟩ := List.mem_iff_getElem?.1 ha
  obtain ⟨c', y⟩ := List.mem_iff_getElem?.1 hb
  have p := ((h.runs c a x).named I u).1; have q := ((h.runs c' b y).named I v).1
  rw [e, q] at p
  obtain rfl : c' = c := Sum.inl.inj (Option.some.inj p)
  exact Option.some.inj (x.symm.trans y)
theorem fillCoins_get (K : List (SessionId G)) (U : Ghost G) (l : List (Coins G)) (k : ℕ) {I} (e : K[k]? = some I) :
    (fillCoins K U l)[k]? = l[k]?.map fun ω => merge (seats I.1) ω (U I) := by
  rw [fillCoins, List.getElem?_mapIdx, e]; rfl
/-- Within its session a run holds the same in both states. -/
theorem own_near [Bad] (owed : Owed G) (V) (w : World G) {a : PrepRun G} (m : a.party ∈ seats a.transcript.task) :
    Near a.transcript.task ((fill owed V w).own (fillRun owed V a)) (w.own a) := by
  refine ⟨fun j hj => ?_, rfl, rfl⟩
  simp only [World.own, fillRun]
  cases e : a.transcript.sid with
  | none => simp
  | some I =>
    have t := rid_task e
    simp only [Option.bind_some, lookup_fill, Option.elim, t, hj, not_true, false_and, if_false, Option.map_id']
    cases w.tables.lookup I <;> simp [m, hj]
theorem peer_fill [Bad] (owed : Owed G) (V) (w : World G) (d : Transcript G) (j : Party G) :
    (fill owed V w).peerRun d j = (w.peerRun d j).map (fillRun owed V) := List.find?_map ..
end MoulinMajority.Adaptive.Light

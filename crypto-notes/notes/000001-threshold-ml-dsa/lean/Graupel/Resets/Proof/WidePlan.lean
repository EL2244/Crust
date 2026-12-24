import Graupel.Adaptive.Whole.Proof.WidePlan
import Graupel.Resets.Proof.Boxes
/-! # Graupel under copies: the games on single attempts, and their hops -/
noncomputable section
namespace Graupel.Resets.Wide
export Graupel.Falls.Wide (table cut coins box Sealed)
open Graupel.Falls.Wide (Table' Table'.Ans Table'.law)
open Classical Finset Function Common Graupel.Adaptive Graupel.Proof Graupel.Falls
open Common (Game Layer Nothing)
variable {Q Z σ γ π τ : Type} {R : Q → Type} {V : Z → Type} {E : Evaluator}

/-- The dealer's keys, the parties' shares and the keys of pairs. -/
structure Dealt where (keys : Up.Keys engine) (share : Party → RQ) (K : Party × Party → Key)
variable (F : Primitives E) (n N : ℕ) (C : Finset Party) (rel : Bool)
/-- The setting for these keys, and what the caller is handed. -/
abbrev setting (κ : Dealt) : Setting E := ⟨⟨F, n, N, .above κ.keys.table⟩, C, κ.K⟩
def Dealt.handed (κ : Dealt) : Handed := (κ.keys.table.toPublic, fun i => if i ∈ C then some (κ.share i) else none, κ.K)
/-- The dealer's draws. -/
def dealing (up : (z : Top) → Prog Q R (z.Ans engine)) : Prog Q R Dealt := do
  let κ ← (Two.Up.start engine).via up; let a ← sample (unif (Fin (n - 1) → RQ)); let K ← sample (unif (Party × Party → Key))
  pure ⟨κ, shares n (ringElement κ.x') a, K⟩
/-- A layer that deals the key, answers by code under the rules, and returns whether the caller forged on a message off
the list that rel chooses, with no flag set. -/
def vault (ν : (z : Z) → PMF (V z)) (up : (z : Top) → Prog (Q ⊕ Z) (Two R V) (z.Ans engine))
    (code : Setting E → Dealt → Code (Two R V) E σ) (s₀ : σ) (ok : σ → Prop) :
    Layer Handed (Call.Reply (E := E)) Output Unit R Bool where
  σ := Dealt × Memory E × σ
  Z := Z
  V := V
  ν := ν
  first _ := (fun κ => (κ.handed C, κ, .start, s₀)) <$> dealing n up
  host x s := (fun r => (r.1, s.1, r.2)) <$> (code (setting F n N C s.1) s.1).serve (setting F n N C s.1) x s.2
  last o s := (· && decide (¬ s.2.1.bad ∧ ok s.2.2)) <$>
    Up.forges s.1.keys.table up o (if rel then s.2.1.freed else s.2.1.mus)
section
variable (P : Setting E) (κ : Dealt)
/-- The test for a release at one party. -/
def frees (y : Live E) (l' : Fin P4) : Prop := Sums.Holds E P.T κ.keys.x' y.j y.b y.a y.pick.2 l'
/-- The coins, and the whole pad of j on x, from tables. -/
def read (z : Place) : Prog (Q ⊕ Table') (Two R Table'.Ans) z.Ans := table (.place z)
def padOf (x : Input E) (j : Party) : Prog (Q ⊕ Table') (Two R Table'.Ans) Pads :=
  (· + P.toward x j) <$> Up.among (fun z => table (.pad z)) (x.name P) (P.among x) j
/-- The shares of v, and of the lock and z, with these pads. -/
def telling (y : Live E) : Prog (Q ⊕ Table') (Two R Table'.Ans) ValueShare := do
  let v ← y.value P read (κ.share y.j); (fun p => v + p.2.1) <$> padOf P (y.onValue P) y.j
def closing (up : (z : Top) → Prog (Q ⊕ Table') (Two R Table'.Ans) (z.Ans engine)) (y : Live E) (v' : ByAttempt (Fin P4))
    (l' : Fin P4) : Prog (Q ⊕ Table') (Two R Table'.Ans) (LockShare × ResponseShare) := do
  let z ← y.response P read up (κ.share y.j) v' l'; let p ← padOf P (y.onResponse P v') y.j
  let f ← y.lock P read up (κ.share y.j) v' l'; let p' ← padOf P (y.onLock P v' l') y.j
  pure (cut y.B.t.signers (f + p'.2.2.1), z + p.2.2.2)
/-- The rounded, padded share of w. -/
def veiled (u : At E) : Prog (Q ⊕ Table') (Two R Table'.Ans) Rounded := do
  let y ← u.nonce P read (κ.share u.j); (fun v => round14 (Common.image P.T.A y + v.1)) <$> padOf P (.w u.B u.a) u.j
/-- The message of j on W, as a call of the games on the gate. -/
def sending (j : Party) (W : Content E) (r : Attempt → Opener) : Shifted.Call :=
  .send (W.view P) j (P.honest W.t.signers) (P.shift (W.view P) W.t.signers) W.I r

/-! ## The real steps -/
/-- The steps of Protocol on the dealt shares, over the games on the gate. -/
def plain : Code (Two Shifted.Call.Reply Table'.Ans) E Unit :=
  let gate (x : Shifted.Call) : Prog _ (Two Shifted.Call.Reply Table'.Ans) x.Reply := call (Sum.inl x)
  { up z := table (.top z)
    commit st o _ := table (.seal (st, o))
    coin _ tid L pieces s := (·, s) <$> table (.coin (tid, L, pieces))
    gate d i k a _ := gate (.ask d i k a)
    lot _ x tid s := read ⟨x.party, x.string, .coinOpener, ⟨tid, 0, 0⟩⟩ >>= fun o => (·.1, s) <$> table (.seal (.coin tid x.party, o))
    fix _ u s := do
      let w ← veiled P κ u
      let o ← read ⟨u.j, u.s, .wOpener, ⟨u.B.rid P, u.a, 0⟩⟩; let c ← table (.seal (.w (u.B.rid P) u.a u.j, o))
      pure ((c.1, c.2.2 + w), s)
    bare _ x tid s := (·, s) <$> read ⟨x.party, x.string, .coinOpener, ⟨tid, 0, 0⟩⟩
    «unseal» _ u s := (·, s) <$> read ⟨u.j, u.s, .wOpener, ⟨u.B.rid P, u.a, 0⟩⟩
    test st c o s := (fun y => (if y.1 = c then some y.2 else none, s)) <$> table (.seal (st, o))
    settle _ _ _ s := pure s
    free d j a o s := (fun _ => s) <$> gate (.free d j a o)
    emit j string W s := do
      let r ← each 56 fun a => if a ∈ W.I then read ⟨j, string, .wOpener, ⟨W.rid P, a, 0⟩⟩ else pure 0
      (·, s) <$> gate (sending P j W r)
    tell _ y s := (·, s) <$> telling P κ y
    close _ y v' l' s := (·, s) <$> closing P κ (fun z => table (.top z)) y v' l'
    frees := frees P κ }

/-! ## Commitments as a box -/
local instance : Zero (seals caps engine).Stream := inferInstanceAs (Zero (Digest × Rounded))
/-- The steps over the games on commitments, with the gate's late keys. -/
def sealing : Code (Two Sealed Table'.Ans) E Gate.State :=
  let up (z : Top) := box (.ora (.inl z))
  let gate := Shifted.lateHost fun z => table (R := Sealed) (.gate z)
  { up := up
    commit st o _ := box (.ora (.inr (st, o)))
    coin _ tid L pieces s := (·, s) <$> table (.coin (tid, L, pieces))
    gate d i k a s := Prod.fst <$> gate (.ask d i k a) s
    lot h x tid s := (fun r => ((r.map (·.1)).getD 0, s)) <$> box (.lot h (.coin tid x.party) none)
    fix h u s := do
      let w ← veiled P κ u
      (fun r => let r := r.getD (0, none); ((r.1, (r.2.getD 0).2), s)) <$> box (.lot h (.w (u.B.rid P) u.a u.j) (some (0, w)))
    bare h _ _ s := (·.getD 0, s) <$> box (.opens h)
    «unseal» h _ s := (·.getD 0, s) <$> box (.opens h)
    test st c o s := (·, s) <$> box (.test st c o)
    settle _ _ _ s := pure s
    free d j a o s := Prod.snd <$> gate (.free d j a o) s
    emit j _ W := gate (sending P j W 0)
    tell _ y s := (·, s) <$> telling P κ y
    close _ y v' l' s := (·, s) <$> closing P κ up y v' l'
    frees := frees P κ }

/-! ## Values that wait for the opening -/
/-- The setting of the games on pads, among honest signers alone. -/
abbrev pads : Pad.Setup := { X := Input E, M := Masked × Context, G := Pads, name := Falls.Wide.Input.name P, set := P.among }
/-- The state of the commitments with bodies and fixed streams, the gate, the coins that were due, and the states of the
routines on pads and coins. -/
structure Waiting (π τ : Type) where
  (seals : Commit.State (seals caps engine)) (body : Handle → Digest × Rounded) (stream : Handle → Option (Digest × Rounded))
  (gate : Gate.State) (kept : Task × ByParty Digest → Option (List Digest × Digest)) (pads : π) (coins : τ)
def Waiting.start (p : π) (c : τ) : Waiting π τ := ⟨.start _, 0, fun _ => none, .start, fun _ => none, p, c⟩
variable (pad : (x : Pad.Call (pads P)) → π → Prog (Q ⊕ Table') (Two R Table'.Ans) (x.Reply × π))
  (toss : Toss.Call coins → τ → Prog (Q ⊕ Table') (Two R Table'.Ans) (Digest × τ))
/-- The steps with late openers, where the share of w is formed when w is fixed. -/
def waiting : Code (Two R Table'.Ans) E (Waiting π τ) :=
  let up (z : Top) := table (R := R) (.top z)
  let cell (z : Commit.Cell (seals caps engine)) := (Commit.factored _ z).via fun z => table (R := R) (.own z)
  let gate := Shifted.lateHost fun z => table (R := R) (.gate z)
  { up := up
    commit st o s := s.seals.read cell st o
    coin m tid L pieces s := m.due P s.seals (fun z => table (.own (.inr z))) s.kept tid L pieces >>= fun
      | none => (fun r => (r.1, { s with coins := r.2 })) <$> toss (.ask (tid, L, pieces) false) s.coins
      | some (.inl c) => pure (c, s)
      | some (.inr y) => (fun r => (r.1, { s with coins := r.2, kept := update s.kept y (some (pieces, r.1)) })) <$>
          toss (.ask (tid, L, pieces) true) s.coins
    gate d i k a s := Prod.fst <$> gate (.ask d i k a) s.gate
    lot h x tid s := (fun r => ((r.1.map (·.1)).getD 0, { s with seals := r.2 })) <$> s.seals.lot (unif Digest) h (.coin tid x.party) false
    fix h u s := (fun r => let y := r.1.getD (0, none)
      ((y.1, (y.2.getD 0).2), { s with seals := r.2, body := update s.body h (y.2.getD 0) })) <$>
      s.seals.lot (unif Digest) h (.w (u.B.rid P) u.a u.j) true
    bare h _ _ s := do
      let u ← toss .draw s.coins; let x ← sample (unif Rounded)
      (fun r => (r.1.getD 0, { s with seals := r.2, coins := u.2 })) <$> s.seals.opens h (u.1, x)
    «unseal» h _ s := (fun r => (r.1.getD 0, { s with seals := r.2 })) <$> s.seals.opens h ((s.stream h).getD 0)
    test st c o s := (fun r => (r.1, { s with seals := r.2 })) <$> s.seals.test cell true st c o
    settle m W a s := do
      let B := W.toFixed; let H := P.honest B.t.signers
      let p ← pad (.all (.w B a)) s.pads
      let y ← each 128 fun k => if k ∈ H then (m.at' k B a).elim (pure 0) fun u =>
        Common.image P.T.A <$> u.1.nonce P read (κ.share k) else pure 0
      let h (k : Party) := (m.at' k B a).map (·.2.1)
      pure { s with
        pads := p.2
        stream := fun g => if e : ∃ k ∈ H, h k = some g then
          some (s.body g - (0, round14 (y e.choose + (p.1 e.choose + P.toward (.w B a) e.choose).1))) else s.stream g }
    free d j a o s := (fun r => { s with gate := r.2 }) <$> gate (.free d j a o) s.gate
    emit j _ W s := (fun r => (r.1, { s with gate := r.2 })) <$> gate (sending P j W 0) s.gate
    tell _ y s := do
      let v ← y.value P read (κ.share y.j)
      (fun p => (v + (p.1 + P.toward (y.onValue P) y.j).2.1, { s with pads := p.2 })) <$> pad (.pad (y.onValue P) y.j) s.pads
    close _ y v' l' s := do
      let z ← y.response P read up (κ.share y.j) v' l'; let p ← pad (.pad (y.onResponse P v') y.j) s.pads
      let f ← y.lock P read up (κ.share y.j) v' l'; let p' ← pad (.pad (y.onLock P v' l') y.j) p.2
      pure ((cut y.B.t.signers (f + (p'.1 + P.toward (y.onLock P v' l') y.j).2.2.1),
        z + (p.1 + P.toward (y.onResponse P v') y.j).2.2.2), { s with pads := p'.2 })
    frees := frees P κ }
end

/-! ## The layers and games -/
def gated : Layer Handed (Call.Reply (E := E)) Output Unit Shifted.Call.Reply Bool :=
  vault F n N C rel Table'.law (fun z => table (.top z)) plain () fun _ => True
def committed : Layer Handed (Call.Reply (E := E)) Output Unit Sealed Bool :=
  vault F n N C rel Table'.law (fun z => box (.ora (.inl z))) sealing .start fun _ => True
/-- The waiting steps over the games on coins, with real pads. -/
def tossing : Layer Handed (Call.Reply (E := E)) Output Unit (fun _ : Toss.Call coins => Digest) Bool :=
  vault F n N C rel Table'.law (fun z => table (.top z))
    (fun P κ => waiting (π := Book (Input E)) P κ (Pad.realHost (pads P) fun z => table (.pad z)) fun x _ => (·, ()) <$> call (Sum.inl x))
    (.start .start ()) fun s => ¬ s.seals.clash ∧ ¬ s.pads.bad
/-- The game with fresh coins and the given routines on pads. -/
def padded (s₀ : π) (good : π → Prop)
    (pad : (P : Setting E) → (x : Pad.Call (pads P)) → π → Prog (Empty ⊕ Table') (Two Nothing Table'.Ans) (x.Reply × π)) :
    Game Handed (Call.Reply (E := E)) Output :=
  vault F n N C rel Table'.law (fun z => table (.top z))
    (fun P κ => waiting P κ (pad P) (Toss.host coins (fun z => table (.coin z)) (some fun k u => table (.fresh (k, u)))))
    (.start s₀ (.start _)) fun s => ¬ s.seals.clash ∧ good s.pads ∧ ¬ s.coins.bad
/-- The record, the solved pads and the inner pads of the ideal routines, whose types do not read the setting. -/
abbrev Ideal (E : Evaluator) := Book (Input E) × (Edge → Option Pads) × (Input E → Party → Pads)
def realPads := padded F n N C rel (.start : Book (Input E)) (¬ ·.bad) fun P => Pad.realHost (pads P) fun z => table (.pad z)
def idealPads := padded F n N C rel ((.start, fun _ => none, 0) : Ideal E) (¬ ·.1.bad) fun P x s =>
  (fun r => (r.1, r.2.book, r.2.edge, r.2.inner)) <$> Pad.idealHost (pads P) (fun z => table (.pad z)) x ⟨s.1, s.2.1, s.2.2⟩

/-! ## The hops -/
abbrev Caller (E : Evaluator) := Handed → Prog (Call E) Call.Reply Output
/-- One statement for all settings and callers. -/
def Always (p : ∀ (E : Evaluator) (_ : Primitives E) (_ _ : ℕ) (_ : Finset Party) (_ : Bool), Caller E → Prop) : Prop :=
  ∀ E F n N C rel B, #C < n → n ≤ N → N ≤ 128 → p E F n N C rel B
/-- The rules keep the order of calls that the games on the gate ask for. -/
def Entered : Prop := Always fun _ F n N C rel B =>
  Shifted.loose.chance ((gated F n N C rel).run B) ≤ Shifted.real.chance ((gated F n N C rel).run B)
/-- The gate's keys are drawn late, and commitments become a box. -/
def Gates : Prop := Always fun _ F n N C rel B => ∀ q m : ℕ, (∀ i, Law.Calls Call.isOra (B i) q) → Sends Call.isOra B m →
  Shifted.real.chance ((gated F n N C rel).run B) ≤ (Commit.real _).chance ((committed F n N C rel).run B) + (q + 112 * m) / 2 ^ 256
/-- Openers are drawn late, for a caller with q oracle calls and m other calls. -/
def Seals : Prop := Always fun _ F n N C rel B => ∀ q m : ℕ, (∀ i, Law.Calls Call.isOra (B i) q) → Sends Call.isOra B m →
  let k : ℝ := q + 2 ^ 8 * (m + 2)
  (Commit.real _).chance ((committed F n N C rel).run B) ≤ (Commit.last _).chance ((committed F n N C rel).run B) +
    (k / 2 ^ 319 + 1 / 2 ^ 250 + k * (k - 1) / 2 / 2 ^ 512)
/-- Values wait for the opening, and a coin that is due is hit only by a guessed piece. -/
def Waits : Prop := Always fun _ F n N C rel B =>
  (Commit.last _).chance ((committed F n N C rel).run B) ≤ (Toss.real coins).chance ((tossing F n N C rel).run B)
/-- Coins that are due are fresh. -/
def Tosses : Prop := Always fun _ F n N C rel B => ∀ k : ℕ, (∀ i, Law.Calls (fun _ => true) (B i) k) →
  (Toss.real coins).chance ((tossing F n N C rel).run B) ≤ (realPads F n N C rel).chance B + k / 2 ^ 441
/-- Pads show nothing but sums. -/
def Pads' : Prop := Always fun _ F n N C rel B => (realPads F n N C rel).chance B ≤ (idealPads F n N C rel).chance B
/-- Padded messages are formed from sums. -/
def Joins : Prop := Always fun E F n N C rel B =>
  (idealPads F n N C rel).chance B ≤ (Sums.sums E n rel).chance ((imitate F n N C).run B)
end Graupel.Resets.Wide

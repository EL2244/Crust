import Graupel.Adaptive.Whole.Proof.Boxes
import Graupel.Adaptive.Whole.Proof.SumPlan
import Graupel.Adaptive.Whole.Statement.Imitate
/-! # Graupel under adaptive corruption: the games on single attempts, and their hops -/
noncomputable section
namespace Graupel.Falls.Wide
open Classical Finset Function Common Graupel.Adaptive Graupel.Proof
open Common (Game Layer Nothing)
open Common.Hop (Keyed.Call Keyed.early Keyed.late)
variable {Q Z σ γ π τ : Type} {R : Q → Type} {V : Z → Type} {E : Evaluator}

/-- The dealer's keys with the parties' shares. -/
abbrev Dealt := Up.Keys engine × (Party → RQ)
/-- A layer that deals the key, answers by code under the rules, and returns whether the caller forged on a message off
the list that rel chooses, with no flag set. -/
def vault (F : Primitives E) (n N : ℕ) (rel : Bool) (ν : (z : Z) → PMF (V z)) (up : (z : Top) → Prog (Q ⊕ Z) (Two R V) (z.Ans engine))
    (code : Setting E → Dealt → Code (Two R V) E σ) (s₀ : σ) (ok : σ → Prop) :
    Layer (Public engine) (Call.Reply (E := E)) Output Unit R Bool where
  σ := Dealt × Memory E × σ
  Z := Z
  V := V
  ν := ν
  first _ := do
    let κ ← (Two.Up.start engine).via up; let a ← sample (unif (Fin (n - 1) → RQ))
    pure (κ.table.toPublic, (κ, shares n (ringElement κ.x') a), .start, s₀)
  host x s := let P : Setting E := ⟨F, n, N, .above s.1.1.table⟩
    (fun r => (r.1, s.1, r.2)) <$> (code P s.1).serve P x s.2
  last o s := (· && decide (¬ s.2.1.bad ∧ ¬ s.2.1.book.bad ∧ ok s.2.2)) <$>
    Up.forges s.1.1.table up o (if rel then s.2.1.freed else s.2.1.mus)
variable (P : Setting E) (κ : Dealt)
/-- The test for a release at one party. -/
def frees (y : Live E) (l' : Fin P4) : Prop := Sums.Holds E P.T κ.1.x' y.j y.b y.a y.pick.2 l'
/-- The lock as it is sent, with 0 at the places that are not in use. -/
def cut (S : Finset Party) (f : LockShare) : LockShare := fun π => if π.val < lockPlaces #S then f π else 0

/-! ## The real steps -/
/-- The routines on which the real steps run: the oracles, the PRF under the key of the pair that an input names, the
PRF under another key, a key that is shown, and the gate with a state γ. -/
structure Tools (R : Q → Type) (γ : Type) where
  (up : (z : Top) → Prog Q R (z.Ans engine)) («seal» : Stem × Opener → Prog Q R (Digest × Digest × Rounded))
  (toss : Toss → Prog Q R Digest) (prf : (x : PrfInput) → Prog Q R x.Ans) (other : Key → (x : PrfInput) → Prog Q R x.Ans)
  (key : Party × Party → Prog Q R Key) (gate : (x : Gate.Call) → γ → Prog Q R (x.Reply × γ))
variable (t : Tools R γ)
def Tools.read (z : Place) : Prog Q R z.Ans := t.prf (.coins z.j z.string z.u z.x)
/-- The pad of Protocol. -/
def Tools.pad (k : Masked) (x : Context) (S : Finset Party) (i : Party) : Prog Q R k.Pad := (fun v => ∑ j, if i < j then v j else -v j) <$>
  each 128 fun j => if j ∈ S.erase i then t.prf (.pad (min i j) (max i j) k x) else pure 0
/-- The steps of Protocol on the dealt shares. -/
def plain : Code R E γ where
  up := t.up
  commit st o _ := t.seal (st, o)
  coin _ tid L pieces s := (·, s) <$> t.toss (tid, L, pieces)
  gate d i k a s := Prod.fst <$> t.gate (.ask d i k a) s
  other := t.other
  edge k x i j s := (·, s) <$> t.prf (.pad i j k x)
  value e := t.gate (.edge e)
  look := t.read
  key := t.key
  lot _ j string tid s := t.read ⟨j, string, .coinOpener, ⟨tid, 0, 0⟩⟩ >>= fun o => (·.1, s) <$> t.seal (.coin tid j, o)
  fix _ u s := do
    let x : Context := ⟨u.B.rid P, u.a, 0⟩
    let y ← u.nonce P t.read (κ.2 u.j); let v ← t.pad .w x u.B.t.signers u.j
    let o ← t.read ⟨u.j, u.s, .wOpener, x⟩; let c ← t.seal (.w (u.B.rid P) u.a u.j, o)
    pure ((c.1, c.2.2 + round14 (Common.image P.T.A y + v)), s)
  bare _ j string tid s := (·, s) <$> t.read ⟨j, string, .coinOpener, ⟨tid, 0, 0⟩⟩
  «unseal» _ u s := (·, s) <$> t.read ⟨u.j, u.s, .wOpener, ⟨u.B.rid P, u.a, 0⟩⟩
  test st c o s := (fun y => (if y.1 = c then some y.2 else none, s)) <$> t.seal (st, o)
  settle _ _ _ s := pure s
  free d j a o s := Prod.snd <$> t.gate (.free d j a o) s
  emit j string W s := do
    let r ← each 56 fun a => if a ∈ W.I then t.read ⟨j, string, .wOpener, ⟨W.rid P, a, 0⟩⟩ else pure 0
    t.gate (.send (W.view P) j W.t.signers W.I r) s
  tell _ y s := do
    let v ← y.value P t.read (κ.2 y.j); (v + ·, s) <$> t.pad .value ((y.onValue P).context P) y.W.t.signers y.j
  close _ y v' l' s := do
    let z ← y.response P t.read t.up (κ.2 y.j) v' l'; let p ← t.pad .response ((y.onResponse P v').context P) y.W.t.signers y.j
    let f ← y.lock P t.read t.up (κ.2 y.j) v' l'; let p' ← t.pad .lock ((y.onLock P v' l').context P) y.W.t.signers y.j
    pure ((cut y.B.t.signers (f + p'), z + p), s)
  mark i s := pure (κ.2 i, s)
  sync _ _ _ s := pure s
  frees := frees P κ
variable (F : Primitives E) (n N : ℕ) (rel : Bool)
/-- A key may be used on the inputs that name its pair. -/
abbrev names (h : Party × Party) (x : PrfInput) : Prop := pair x = h
/-- The oracles beside the PRF. -/
inductive Ground | top (z : Top) | «seal» (z : Stem × Opener) | coin (z : Toss) | mask (z : Digest × Party × Key × Attempt)
abbrev Ground.Ans : Ground → Type | top z => z.Ans engine | .seal _ => Digest × Digest × Rounded | coin _ => Digest | mask _ => Opener
def Ground.law : (z : Ground) → PMF z.Ans | top z => Sign.Top.dist engine z | .seal _ => unif _ | coin _ => unif _ | mask _ => unif _
/-- The real steps over the games on hidden keys. -/
def keyed : Layer (Public engine) (Call.Reply (E := E)) Output Unit (Keyed.Call.Reply (N := Key) PrfInput.Ans names) Bool :=
  let own (z : Ground) : Prog _ (Two (Keyed.Call.Reply (N := Key) PrfInput.Ans names) Ground.Ans) z.Ans := call (Sum.inr z)
  let prf (x : PrfInput) : Prog _ (Two (Keyed.Call.Reply (N := Key) PrfInput.Ans names) Ground.Ans) x.Ans :=
    call (Sum.inl (Keyed.Call.eval (pair x) x rfl))
  vault F n N rel Ground.law (fun z => own (.top z)) (fun P κ => plain P κ
    { up z := own (.top z), «seal» z := own (.seal z), toss z := own (.coin z), prf := prf
      other k x := call (Sum.inl (Keyed.Call.ask k x)), key h := call (Sum.inl (Keyed.Call.show h))
      gate := Gate.realHost (fun e => prf (.gate e.1.1 e.1.2 e.2.1 e.2.2)) fun z => own (.mask z) }) .start (¬ ·.bad)
/-- The tables of the games with late keys. Each game reads some of them. -/
inductive Table'
  | top (z : Top) | «seal» (z : Stem × Opener) | own (z : Commit.Own (seals caps engine)) | coin (z : Toss) | gate (z : Gate.Cell)
  | pad (z : Edge) | place (z : Place) | prf (k : Key) (x : PrfInput) | fresh (z : (Digest × ByParty Digest) × Digest)
abbrev Table'.Ans : Table' → Type
  | top z => z.Ans engine | .seal _ => Digest × Digest × Rounded | own z => z.Ans | coin _ | fresh _ => Digest | gate _ => Opener
  | pad _ => Pads | place z => z.Ans | prf _ x => x.Ans
def Table'.law : (z : Table') → PMF z.Ans
  | top z => Sign.Top.dist engine z | .seal _ => unif _ | own z => z.dist | coin _ => unif _ | fresh _ => unif _ | gate _ => unif _
  | pad _ => unif _ | place z => z.law | prf _ x => x.dist
/-- One private call. -/
def table (z : Table') : Prog (Q ⊕ Table') (Two R Table'.Ans) z.Ans := call (Sum.inr z)
/-- The real steps over the games on the gate. Pads and coins come from tables, and keys are drawn when they are shown. -/
def gated : Layer (Public engine) (Call.Reply (E := E)) Output Unit Gate.Call.Reply Bool :=
  vault F n N rel Table'.law (fun z => table (.top z)) (fun P κ => plain P κ
    { up z := table (.top z), «seal» z := table (.seal z), toss z := table (.coin z)
      prf := fun | .pad i j k x => part k <$> table (.pad ((k, x), i, j)) | .gate .. => pure 0 | .coins i s u x => table (.place ⟨i, s, u, x⟩)
      other k x := table (.prf k x), key _ := sample (unif Key), gate x _ := (·, ()) <$> call (Sum.inl x) }) () fun _ => True

/-! ## Commitments as a box -/
section
local instance : Zero (seals caps engine).Stream := inferInstanceAs (Zero (Digest × Rounded))
abbrev Sealed := Commit.Call.Reply (seals caps engine)
def box (x : Commit.Call (seals caps engine)) : Prog (_ ⊕ Table') (Two Sealed Table'.Ans) x.Reply := call (Sum.inl x)
/-- The steps over the games on commitments, with the gate's late keys. -/
def sealing : Code (Two Sealed Table'.Ans) E Gate.State :=
  let up (z : Top) := box (.ora (.inl z)); let read (z : Place) := table (R := Sealed) (.place z)
  let pad (x : Input E) (j : Party) := Up.among (fun z => table (R := Sealed) (.pad z)) (x.name P) x.set j
  let gate := Gate.lateHost fun z => table (R := Sealed) (.gate z)
  { up := up
    commit st o _ := box (.ora (.inr (st, o)))
    coin _ tid L pieces s := (·, s) <$> table (.coin (tid, L, pieces))
    gate d i k a s := Prod.fst <$> gate (.ask d i k a) s
    other k x := table (.prf k x)
    edge k x i j s := (part k ·, s) <$> table (.pad ((k, x), i, j))
    value e := gate (.edge e)
    look := read
    key _ := sample (unif Key)
    lot h j _ tid s := (fun r => ((r.map (·.1)).getD 0, s)) <$> box (.lot h (.coin tid j) none)
    fix h u s := do
      let y ← u.nonce P read (κ.2 u.j); let v ← pad (.w u.B u.a) u.j
      (fun r => let r := r.getD (0, none); ((r.1, (r.2.getD 0).2), s)) <$>
        box (.lot h (.w (u.B.rid P) u.a u.j) (some (0, round14 (Common.image P.T.A y + v.1))))
    bare h _ _ _ s := (·.getD 0, s) <$> box (.opens h)
    «unseal» h _ s := (·.getD 0, s) <$> box (.opens h)
    test st c o s := (·, s) <$> box (.test st c o)
    settle _ _ _ s := pure s
    free d j a o s := Prod.snd <$> gate (.free d j a o) s
    emit j _ W := gate (.send (W.view P) j W.t.signers W.I 0)
    tell _ y s := do let v ← y.value P read (κ.2 y.j); (fun p => (v + p.2.1, s)) <$> pad (y.onValue P) y.j
    close _ y v' l' s := do
      let z ← y.response P read up (κ.2 y.j) v' l'; let p ← pad (y.onResponse P v') y.j
      let f ← y.lock P read up (κ.2 y.j) v' l'; let p' ← pad (y.onLock P v' l') y.j
      pure ((cut y.B.t.signers (f + p'.2.2.1), z + p.2.2.2), s)
    mark i s := pure (κ.2 i, s)
    sync _ _ _ s := pure s
    frees := frees P κ }
def committed : Layer (Public engine) (Call.Reply (E := E)) Output Unit Sealed Bool :=
  vault F n N rel Table'.law (fun z => box (.ora (.inl z))) sealing .start fun _ => True
end

/-! ## Values that wait for the opening -/
/-- The settings of the games on pads and on coins. -/
abbrev pads : Pad.Setup := { X := Input E, M := Masked × Context, G := Pads, name := Input.name P, set := Input.set }
abbrev coins : Toss.Setup := { X := Toss, K := Digest × ByParty Digest, key p := (p.1, p.2.1), pieces p := p.2.2, cap := 2 ^ 64 }
/-- The state of the commitments with bodies and fixed streams, the gate, the coins that were due, and the states of the
routines on pads and coins. -/
structure Waiting (π τ : Type) where
  (seals : Commit.State (seals caps engine)) (body : Handle → Digest × Rounded) (stream : Handle → Option (Digest × Rounded))
  (gate : Gate.State) (kept : Task × ByParty Digest → Option (List Digest × Digest)) (pads : π) (coins : τ)
def Waiting.start (p : π) (c : τ) : Waiting π τ := ⟨.start _, 0, fun _ => none, .start, fun _ => none, p, c⟩
section
variable (pad : (x : Pad.Call (pads P)) → π → Prog (Q ⊕ Table') (Two R Table'.Ans) (x.Reply × π))
  (toss : Toss.Call coins → τ → Prog (Q ⊕ Table') (Two R Table'.Ans) (Digest × τ))
/-- The signed pads of j with the parties of l, read one by one. -/
def edges (name : Masked × Context) (j : Party) : List Party → π → Prog (Q ⊕ Table') (Two R Table'.Ans) (Pads × π)
  | [], p => pure (0, p)
  | k :: l, p => pad (.edge name (min j k) (max j k)) p >>= fun r => (fun t => (Up.signed j k r.1 + t.1, t.2)) <$> edges name j l r.2
/-- The steps with late openers, where the share of w is formed when w is fixed or its party is corrupted. -/
def waiting : Code (Two R Table'.Ans) E (Waiting π τ) :=
  let up (z : Top) := table (R := R) (.top z); let read (z : Place) := table (R := R) (.place z)
  let cell (z : Commit.Cell (seals caps engine)) := (Commit.factored _ z).via fun z => table (R := R) (.own z)
  let gate := Gate.lateHost fun z => table (R := R) (.gate z)
  { up := up
    commit st o s := s.seals.read cell st o
    coin m tid L pieces s := m.due P s.seals (fun z => table (.own (.inr z))) s.kept tid L pieces >>= fun
      | none => (fun r => (r.1, { s with coins := r.2 })) <$> toss (.ask (tid, L, pieces) false) s.coins
      | some (.inl c) => pure (c, s)
      | some (.inr y) => (fun r => (r.1, { s with coins := r.2, kept := update s.kept y (some (pieces, r.1)) })) <$>
          toss (.ask (tid, L, pieces) true) s.coins
    gate d i k a s := Prod.fst <$> gate (.ask d i k a) s.gate
    other k x := table (.prf k x)
    edge k x i j s := (fun r => (part k r.1, { s with pads := r.2 })) <$> pad (.edge (k, x) i j) s.pads
    value e s := (fun r => (r.1, { s with gate := r.2 })) <$> gate (.edge e) s.gate
    look := read
    key _ := sample (unif Key)
    lot h j _ tid s := (fun r => ((r.1.map (·.1)).getD 0, { s with seals := r.2 })) <$> s.seals.lot (unif Digest) h (.coin tid j) false
    fix h u s := (fun r => let y := r.1.getD (0, none)
      ((y.1, (y.2.getD 0).2), { s with seals := r.2, body := update s.body h (y.2.getD 0) })) <$>
      s.seals.lot (unif Digest) h (.w (u.B.rid P) u.a u.j) true
    bare h _ _ _ s := do
      let u ← toss .draw s.coins; let x ← sample (unif Rounded)
      (fun r => (r.1.getD 0, { s with seals := r.2, coins := u.2 })) <$> s.seals.opens h (u.1, x)
    «unseal» h u s := do
      let x ← (s.stream h).elim (do
        let y ← u.nonce P read (κ.2 u.j); let v ← edges P pad (.w, ⟨u.B.rid P, u.a, 0⟩) u.j (u.B.t.signers.erase u.j).sort s.pads
        pure (s.body h - (0, round14 (Common.image P.T.A y + v.1.1)), v.2)) fun x => pure (x, s.pads)
      (fun r => (r.1.getD 0, { s with seals := r.2, pads := x.2 })) <$> s.seals.opens h x.1
    test st c o s := (fun r => (r.1, { s with seals := r.2 })) <$> s.seals.test cell true st c o
    settle m W a s := do
      let B := W.toFixed; let H := B.t.signers \ m.book.marked
      let p ← pad (.all (.w B a)) s.pads
      let y ← each 128 fun k => if k ∈ H then m.worth P read up (κ.2 k) (.w B a) k else pure 0
      let h (k : Party) := (m.at' k B a).map (·.2.1)
      pure { s with
        pads := p.2
        stream := fun g => if e : ∃ k ∈ H, h k = some g then some (s.body g - (0, round14 (y e.choose + p.1 e.choose).1)) else s.stream g }
    free d j a o s := (fun r => { s with gate := r.2 }) <$> gate (.free d j a o) s.gate
    emit j _ W s := (fun r => (r.1, { s with gate := r.2 })) <$> gate (.send (W.view P) j W.t.signers W.I 0) s.gate
    tell _ y s := do
      let v ← y.value P read (κ.2 y.j); (fun p => (v + p.1.2.1, { s with pads := p.2 })) <$> pad (.pad (y.onValue P) y.j) s.pads
    close _ y v' l' s := do
      let z ← y.response P read up (κ.2 y.j) v' l'; let p ← pad (.pad (y.onResponse P v') y.j) s.pads
      let f ← y.lock P read up (κ.2 y.j) v' l'; let p' ← pad (.pad (y.onLock P v' l') y.j) p.2
      pure ((cut y.B.t.signers (f + p'.1.2.2.1), z + p.1.2.2.2), { s with pads := p'.2 })
    mark i s := (fun r => (κ.2 i, { s with pads := r.2 })) <$> pad (.mark i) s.pads
    sync _ x i s := (fun r => { s with pads := r.2 }) <$> pad (.drop x i) s.pads
    frees := frees P κ }
end
/-- These steps over the games on coins, with real pads. -/
def tossing : Layer (Public engine) (Call.Reply (E := E)) Output Unit (fun _ : Toss.Call coins => Digest) Bool :=
  vault F n N rel Table'.law (fun z => table (.top z))
    (fun P κ => waiting (π := Book (Input E)) P κ (Pad.realHost (pads P) fun z => table (.pad z)) fun x _ => (·, ()) <$> call (Sum.inl x))
    (.start .start ()) fun s => ¬ s.seals.clash ∧ ¬ s.pads.bad
/-- The game with fresh coins and the given routines on pads. -/
def padded (s₀ : π) (good : π → Prop) (pad : (P : Setting E) → (x : Pad.Call (pads P)) → π → Prog (Empty ⊕ Table') (Two Nothing Table'.Ans) (x.Reply × π)) :
    Game (Public engine) (Call.Reply (E := E)) Output :=
  vault F n N rel Table'.law (fun z => table (.top z))
    (fun P κ => waiting P κ (pad P) (Toss.host coins (fun z => table (.coin z)) (some fun k u => table (.fresh (k, u)))))
    (.start s₀ (.start _)) fun s => ¬ s.seals.clash ∧ good s.pads ∧ ¬ s.coins.bad
/-- The record, the solved pads and the inner pads of the ideal routines, whose types do not read the setting. -/
abbrev Ideal (E : Evaluator) := Book (Input E) × (Edge → Option Pads) × (Input E → Party → Pads)
def realPads := padded F n N rel (.start : Book (Input E)) (¬ ·.bad) fun P => Pad.realHost (pads P) fun z => table (.pad z)
def idealPads := padded F n N rel ((.start, fun _ => none, 0) : Ideal E) (¬ ·.1.bad) fun P x s =>
  (fun r => (r.1, r.2.book, r.2.edge, r.2.inner)) <$> Pad.idealHost (pads P) (fun z => table (.pad z)) x ⟨s.1, s.2.1, s.2.2⟩

/-! ## The hops -/
abbrev Caller (E : Evaluator) := Public engine → Prog (Call E) Call.Reply Output
/-- One statement for all settings and callers. -/
def Always (p : ∀ (E : Evaluator) (_ : Primitives E) (_ _ : ℕ) (_ : Bool), Caller E → Prop) : Prop :=
  ∀ E F n N rel B, 1 ≤ n → n ≤ N → N ≤ 128 → p E F n N rel B
/-- The real game on single attempts. -/
def early : Game (Public engine) (Call.Reply (E := E)) Output := (keyed F n N rel).comp (Keyed.early names PrfInput.dist)
/-- Keys are drawn when they are shown, and the gate becomes a box. -/
def Keys : Prop := Always fun _ F n N rel B => ∀ q : ℕ, (∀ i, Law.Calls Call.isOra (B i) q) →
  (early F n N rel).chance B ≤ Gate.real.chance ((gated F n N rel).run B) + q / 2 ^ 256
/-- The gate's keys are drawn late, and commitments become a box. -/
def Gates : Prop := Always fun _ F n N rel B => ∀ q m : ℕ, (∀ i, Law.Calls Call.isOra (B i) q) → Sends Call.isOra B m →
  Gate.real.chance ((gated F n N rel).run B) ≤ (Commit.real _).chance ((committed F n N rel).run B) + (q + 56 * m) / 2 ^ 256
/-- Openers are drawn late, for a caller with q oracle calls and m other calls. -/
def Seals : Prop := Always fun _ F n N rel B => ∀ q m : ℕ, (∀ i, Law.Calls Call.isOra (B i) q) → Sends Call.isOra B m →
  let k : ℝ := q + 2 ^ 8 * (m + 2)
  (Commit.real _).chance ((committed F n N rel).run B) ≤ (Commit.last _).chance ((committed F n N rel).run B) +
    (k / 2 ^ 319 + 1 / 2 ^ 250 + k * (k - 1) / 2 / 2 ^ 512)
/-- Values wait for the opening, and a coin that is due is hit only by a guessed piece. -/
def Waits : Prop := Always fun _ F n N rel B =>
  (Commit.last _).chance ((committed F n N rel).run B) ≤ (Toss.real coins).chance ((tossing F n N rel).run B)
/-- Coins that are due are fresh. -/
def Tosses : Prop := Always fun _ F n N rel B => ∀ k : ℕ, (∀ i, Law.Calls (fun _ => true) (B i) k) →
  (Toss.real coins).chance ((tossing F n N rel).run B) ≤ (realPads F n N rel).chance B + k / 2 ^ 441
/-- Pads show nothing but sums. -/
def Pads' : Prop := Always fun _ F n N rel B => (realPads F n N rel).chance B ≤ (idealPads F n N rel).chance B
/-- Padded messages are formed from sums. -/
def Joins : Prop := Always fun E F n N rel B =>
  (idealPads F n N rel).chance B ≤ (Sums.sums E n rel).chance ((imitate F n N).run B)
end Graupel.Falls.Wide

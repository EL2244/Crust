import RangeKeys.Proof.Inv
/-! # The plan of the step to one signer: the games between, and the hops

Every game runs the same steps (`host`, `act`) and meets their needs in its own way.
1. `realGame`: the protocol, won on `Core`, which leaves out forged vouches and two signatures at one point (`Outer`).
2. `naming` on the box `Keyed.early`: shares are interpolated from a value and uniform points at `E`, and openings are
   the box's hidden names (`Reshares`, exact).
3. `naming` on `Keyed.late`: the box `Keys`.
4. `reading` on `factoring false`: bodies are uniform, and a pad is set when its lot is shown (`Seals`, exact).
5. `reading` on `factoring true`: the box `Factors`. This is `idealGame false` (`Reads`, exact).
6. `idealGame true`: tests pass on shown openings alone, and requests count by their digest (`Guards`, a collision).
7. The game of one signer, for one of the sessions (`Guesses`). -/
noncomputable section
namespace RangeKeys
open Common Common.Hop ShortLived Classical Finset Function
variable {G : Setting} {Q' Z σ I' α' α : Type} {R' : Q' → Type} {V : Z → Type}

/-! ## The common frame -/
/-- The verifier's verdict, the points `w₁` of the signatures and the digest of the message. -/
structure Facts where (ok : Prop) (ws : List (Vec 6 (ZMod 16))) (mu : Bytes)
def facts (a : Rho × Mat) (pub : Keys G) (f : Forgery G) : P Facts := do
  pure ⟨← passes a pub f, ← points call f.pk f.msg f.sigs, ← digest call f.pk f.msg⟩
/-- `heldOn`, by the digest of the message. -/
def State.heldAt (s : State G) (a : Rho × Mat) (pk : PK) (mu : Bytes) : Finset (Fin G.U × ℕ) :=
  {x ∈ univ ×ˢ range G.L | ∃ l π r t,
    s.HoldsRequest x.1 l π x.2 r ∧ r.mu = mu ∧ (s.proc x.1 l).t = some t ∧ (PK.of a t).encode = pk.encode}
/-- A forgery with distinct points under the key of an honest party in some session, counted against the requests held in
that session. -/
def Core (byMu : Bool) (a : Rho × Mat) (f : Forgery G) (x : Facts) (s : State G) : Prop :=
  x.ok ∧ x.ws.Nodup ∧ ∃ κ l t, (s.proc κ l).t = some t ∧ (PK.of a t).encode = f.pk.encode ∧
    #{y ∈ (if byMu then s.heldAt a f.pk x.mu else s.heldOn a f.pk f.msg) | y.1 = κ} < f.sigs.length
abbrev Pairs (G : Setting) := Party G → G.Γ.PK × G.Γ.SK
abbrev Under (R' : Q' → Type) (V : Z → Type) := Prog (Q' ⊕ Z) (Two R' V)
/-- A way to meet the needs of the steps, with a state of its own. -/
abbrev Meet (G : Setting) (R' : Q' → Type) (V : Z → Type) (σ : Type) := Mat → (x : Need G) → σ → Under R' V (x.Ans × σ)
/-- The challenger's calls, given a way `h` to call `H` and a way to meet needs. -/
def meetAll (h : Bytes → Under R' V Out) (meet : Meet G R' V σ) (A : Mat) (k : Pairs G) :
    (x : Need G ⊕ Party G × Bytes) → σ → Under R' V (Below G x × σ)
  | .inl y, u => meet A y u
  | .inr y, u => (·, u) <$> (G.Γ.sign (k y.1).2 y.2).via h
/-- The layer that draws identity keys, runs the steps and ends with `last`. -/
def around (ν : (z : Z) → PMF (V z)) (src : I' → Under R' V (Rho × Mat)) (h : Bytes → Under R' V Out) (start : σ)
    (meet : Meet G R' V σ) (last : Rho × Mat → Keys G → Forgery G → State G → Under R' V α') :
    Layer ((Rho × Mat) × Keys G) (Move.Reply (G := G)) (Forgery G) I' R' α' where
  σ := ((Rho × Mat) × Pairs G) × State G × σ
  Z := Z
  V := V
  ν := ν
  first i := do
    let a ← src i; let k ← each G.N fun _ => G.Γ.keygen.via h
    pure ((a, fun j => (k j).1), (a, k), .empty, start)
  host x u := (fun r => (r.1, u.1, r.2)) <$> Law.nest (host u.1.1) (meetAll h meet u.1.1.2 u.1.2) x u.2
  last f u := last u.1.1 (fun j => (u.1.2 j).1) f u.2.1
/-- The same with a drawn matrix and the verdict `Core`. -/
def judged (ν : (z : Z) → PMF (V z)) (h : Bytes → Under R' V Out) (start : σ) (meet : Meet G R' V σ) (byMu : Bool) :=
  around ν (fun _ : Unit => sample (unif _)) h start meet fun a pub f s =>
    (fun x => decide (Core byMu a f x s)) <$> (facts a pub f).via h
abbrev Verdict (G : Setting) := Game ((Rho × Mat) × Keys G) (Move.Reply (G := G)) (Forgery G)

/-! ## The games -/
def realGame (G : Setting) : Verdict G :=
  judged Point.law (fun x => lower (hash x)) () (fun A x u => (·, u) <$> lower (real A x)) false
/-- `H` and the reduction's own oracles, as private oracles of a layer. -/
abbrev Cell (G : Setting) := Bytes ⊕ Own G
abbrev Cell.Ans (G : Setting) : Cell G → Type := Two (fun _ => Out) Own.Ans
def Cell.law (G : Setting) : (z : Cell G) → PMF (Cell.Ans G z) := laws (fun _ => unif Out) Own.law
def cellH (x : Bytes) : Under R' (Cell.Ans G) Out := call (Sum.inr (Sum.inl x))
def cell (z : Own G) : Under R' (Cell.Ans G) z.Ans := call (Sum.inr (Sum.inr z))
/-- The box of hidden names: a name is an opening, and the handle of a lot reads the label of that lot alone. -/
abbrev Names (G : Setting) := Keyed.Call (H := Label G) (X := Label G) Op Eq
abbrev Names.Reply (G : Setting) : Names G → Type := Keyed.Call.Reply (fun _ => Dig × Cover G) Eq
variable (E : Fin G.f ↪ Party G)
section Naming
abbrev OnNames (G : Setting) := Under (Names.Reply G) (Cell.Ans G)
def nameOf (e : Label G) : OnNames G Op := call (Sum.inl (Keyed.Call.show e))
def askAt (e : Label G) (op : Op) : OnNames G (Dig × Cover G) := call (Sum.inl (Keyed.Call.ask op e))
def vecAt (e : Label G) (l : Party G) : OnNames G (Vec 5 Fq) := do
  let u : Fin G.f → Dealt ← cell (.points e); let x : Pair ← cell (.vec e); pure (through E (modq x.1) (fun n => (u n).2) l)
def opAt (e : Label G) (l : Party G) : OnNames G Op := do
  let op ← nameOf e; let u : Fin G.f → Dealt ← cell (.points e); pure (through E op (fun n => (u n).1) l)
def vecsAt (κ : Fin G.U) (π : Plan G) (w : Option ℕ) (l : Party G) : OnNames G (Vec 5 Fq) := do
  let y : Fin G.D → Vec 5 Fq ← each G.D fun i => if (π.place w i).1 ∈ G.C then pure 0 else vecAt E (κ, π.place w i) l
  pure (∑ i, y i)
def named (A : Mat) : (x : Need G) → OnNames G x.Ans
  | .hash x => cellH x
  | .commit e op => askAt e op
  | .test e op => some <$> askAt e op
  | .sealed e => do
    let x : Pair ← cell (.vec e); let o : Dig × Cover G ← call (Sum.inl (Keyed.Call.eval e e rfl))
    pure (o.1, content A e.2.2 x + o.2)
  | .points e => through E 0 <$> cell (.points e)
  | .spare e l => do
    let op ← nameOf e; let u : Fin G.f → Dealt ← cell (.points e)
    pure ((through E op (fun n => (u n).1) l, ← vecAt E e l), ← cell (.vec e), op)
  | .openings κ π w l => each G.D fun i =>
    if (π.place (w.map (·.1)) i).1 ∈ G.C then pure 0 else opAt E (κ, π.place (w.map (·.1)) i) l
  | .response κ π v l c => do pure ((← vecsAt E κ π (some v) l) + scale c (← vecsAt E κ π none l))
def naming := judged (Cell.law G) cellH () (fun A x u => (·, u) <$> named E A x) false
end Naming
/-- Code of the reduction that calls the signer for `H` alone, on private oracles. -/
def route : (y : ToSigner G ⊕ Own G) → Under R' (Cell.Ans G) (Two ShortLived.Move.Reply Own.Ans y)
  | .inl (.hash x) => cellH x
  | .inl (.key ..) | .inl (.open ..) | .inl (.answer _) => pure none
  | .inr z => cell z
/-- The answers of the box `factoring`, at a label and an opening. -/
abbrev Fresh (G : Setting) : Label G × Op → Type := fun _ => Dig × Cover G
/-- `answerG`, with a call of the box for an opening that is not shown. -/
def answerF (e : Label G) (op : Op) (u : Shown G) : Under (Fresh G) (Cell.Ans G) (Dig × Cover G) :=
  match (u e).filter (·.1 = op) with
  | some y => (fun o : Dig × Cover G => (o.1, y.2)) <$> cell (.sealed e)
  | none => call (Sum.inl (e, op))
def reading := judged (R' := Fresh G) (Cell.law G) cellH (fun _ => none : Shown G) (fun A x u => match x with
  | .commit e op => (·, u) <$> answerF e op u
  | .test e op => (fun o => (some o, u)) <$> answerF e op u
  | x => (simulated E A none x u).via route) false
/-- The reduction with no session of the signer's. Without `guard`, a test is a plain call of `G`. -/
def idealGame (guard : Bool) : Verdict G := judged (Cell.law G) cellH (fun _ => none : Shown G) (fun A x u =>
  match guard, x with
  | false, .test e op => ((some <$> answerG e op : Sim G _) u).via route
  | _, x => (simulated E A none x u).via route) guard
/-- `toOne` as a layer. -/
def oneLayer (τ : Fin G.U) := around (R' := ShortLived.Move.Reply) Own.law pure
  (fun x => call (Sum.inl (ShortLived.Move.hash x : ToSigner G))) (fun _ => none : Shown G)
  (fun A x u => simulated E A (some τ) x u) fun _ _ f _ => pure (f.msg, f.sigs)
abbrev sealLaw (G : Setting) : Label G → PMF (Dig × Cover G) := fun _ => unif _
abbrev factorBox (G : Setting) := factoring (X := Label G × Op) Dig (fun _ : Label G => Cover G) Prod.fst

/-! ## The hops -/
def Outer : Prop := ∀ (G : Setting) E w, G.Fit E w → ∀ (𝒜 : Adversary G) m, (∀ i, Leaves (·.sigs.length ≤ m) (𝒜 i)) →
  chance 𝒜 Ending.Forged ≤ outer 𝒜 m + (realGame G).chance 𝒜
def Reshares : Prop := ∀ (G : Setting) E w, G.Fit E w → ∀ 𝒜 : Adversary G,
  (realGame G).chance 𝒜 ≤ (Keyed.early Eq (sealLaw G)).chance ((naming E).run 𝒜)
def Seals : Prop := ∀ (G : Setting) E w, G.Fit E w → ∀ 𝒜 : Adversary G,
  (Keyed.late Eq (sealLaw G)).chance ((naming E).run 𝒜) ≤ (factorBox G false).chance ((reading E).run 𝒜)
def Reads : Prop := ∀ (G : Setting) E w, G.Fit E w → ∀ 𝒜 : Adversary G,
  (factorBox G true).chance ((reading E).run 𝒜) ≤ (idealGame E false).chance 𝒜
def Guards : Prop := ∀ (G : Setting) E w, G.Fit E w → ∀ (𝒜 : Adversary G) n m (v : Gains), Asks 𝒜 n m →
  v.Bounds Move.isHash 𝒜 →
  (idealGame E false).chance 𝒜 ≤ (idealGame E true).chance 𝒜 + v.collide 2 (G.extra w n m) (1 / 2 ^ 512)
def Guesses : Prop := ∀ (G : Setting) E w, G.Fit E w → ∀ 𝒜 : Adversary G,
  (idealGame E true).chance 𝒜 ≤ ∑ τ, ShortLived.chance G.signer (toOne E 𝒜 τ)
/-- Profiles and own calls of the three layers, and `toOne` as the run of its layer. -/
def Counts : Prop := ∀ (G : Setting) E w, G.Fit E w → ∀ (𝒜 : Adversary G) n m, Asks 𝒜 n m → let c := G.extra w n m
  ((naming E).Profile Move.isHash (· matches .ask ..) (max · 1) ∧
    (naming E).Own Move.isHash (onBelow (· matches .ask ..)) 𝒜 c) ∧
  ((reading E).Profile Move.isHash (fun _ => true) (max · 1) ∧ (reading E).Own Move.isHash (onBelow fun _ => true) 𝒜 c) ∧
  ∀ τ, (oneLayer E τ).Profile Move.isHash ShortLived.Move.isHash (max · 2) ∧
    (oneLayer E τ).Own Move.isHash (onBelow ShortLived.Move.isHash) 𝒜 c ∧ toOne E 𝒜 τ = (oneLayer E τ).run 𝒜 ∧
    ∀ a, Leaves (·.2.length ≤ m) (toOne E 𝒜 τ a)
end RangeKeys

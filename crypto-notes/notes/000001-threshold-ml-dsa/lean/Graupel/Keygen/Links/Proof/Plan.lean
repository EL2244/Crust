import Graupel.Keygen.Links.Statement.Claim
import Graupel.Keygen.Links.Proof.Parts
import Graupel.Keygen.Whole.Proof.Step
/-! # The plan of the proof for rounds 23 to 32

The adversary and the parties' code form one program over the key store. The store is laid over six parts, which become ideal
one by one. The last store is then compared with the simulator in the ideal game. -/
noncomputable section
namespace Graupel.Keygen.Links
open Classical Finset Function Common Common.Threshold Whole
open MoulinUnaided (Bits shareBits)
open MoulinUnaided.EngineWire (value)
open Common.Channels (win)
open scoped ENNReal
variable (Λ : Tools) (T N : ℕ) (C : Finset Party) (loads : Table → Prop) {E : Evaluator} (F : Primitives E)

/-! ## The program over the key store -/
/-- The ideal engine and the parties, over the key store. -/
def upper : (x : Call Λ T N F ⊕ Names) → Bool × Floor Λ T N F → Steps Λ (Tamper.Named (Call.Ans Λ T N F) Names x × Bool × Floor Λ T N F)
  | .inl x, s => (fun r => (r.1, s.1, r.2)) <$> front Λ T N C loads F x s.2
  | .inr σ, s => if s.1 then pure ((), s) else (fun d : Whole.Drawn =>
      ((), true, fun i => { s.2.1 i with held := handed N C σ d.whole i, round := 22 }, s.2.2)) <$> sample Whole.Drawn.law
def closing (f : Forgery types) (s : Floor Λ T N F) : Steps Λ Prop :=
  ((∃ i, (s.1 i).round = 32) ∧ ·) <$> onOracles Λ (Graupel.Release.goal F T N s.2.2 f s.2.1)
variable {Λ T N C loads F} in
def atop (A : Adversary Λ T N C loads F) : Steps Λ Prop := do
  let r ← (A ()).serve (upper Λ T N C loads F) (false, Seat.blank, firstConfig T N C F, [])
  closing Λ T N F r.1 r.2.2
def Ring.init : Ring Λ := ⟨default, 0, fun _ => none⟩
/-- The real store over the random oracles, as one host. -/
def store : Hosting (Two (Two Oracle.Ans Stream.Ans) (Prim.Ans Λ)) (Ring Λ × Tab (Two Public.Ans (Tools.Secret.Ans Λ (S := Λ.Name) (D := Λ.Hist)))) :=
  under (ro fun | .inl z => z.dist | .inr z => Tools.Secret.dist Λ z) (below Λ N C)
/-- Honest parties call the store, for peers in the committee. The pad of the check share is read inside a commitment alone. -/
def Prim.Fair : Prim Λ → Prop
  | .link i .. | .masks i _ | .errors i _ | .coinKey i .. | .vow i .. | .reveal i => i ∈ honest N C
  | .pad i ι .. => i ∈ honest N C ∧ ι ≠ 31
  | .tag i j .. | .test i j .. | .point i j .. | .encrypt i j .. | .decrypt i j .. | .stored i j _ => i ∈ honest N C ∧ Peer N i j
  | .G _ => True
/-- All calls are fair, and no party pads twice in one round or in a round of S. -/
def Fresh {α : Type} : Steps Λ α → Set (Party × ℕ) → Prop
  | .ret _, _ => True
  | .draw p k, S => ∀ b ∈ p.support, Fresh (k b) S
  | .ask (.inl _) k, S => ∀ r, Fresh (k r) S
  | .ask (.inr x) k, S => x.Fair Λ N C ∧ match x, k with
    | .pad i ι .., k => (i, ι) ∉ S ∧ ∀ r, Fresh (k r) (insert (i, ι) S)
    | _, k => ∀ r, Fresh (k r) S
def isTest : (Oracle ⊕ Stream) ⊕ Prim Λ → Bool | .inr (.test ..) => true | _ => false
def isVow : (Oracle ⊕ Stream) ⊕ Prim Λ → Bool | .inr (.G _) | .inr (.vow ..) | .inr (.reveal _) => true | _ => false

/-! ## The layer over the parts -/
/-- The values that are drawn before the run. -/
inductive Class | masks (i : Party) | errors (i : Party) | coin (i : Party) | stream (i j : Party) | sealed (i j : Party)
  | stored (i j : Party)
  deriving Fintype
abbrev Class.Value : Class → Type | masks _ | errors _ | coin _ => Coins | stream .. | sealed .. | stored .. => Lines
instance : (n : Class) → Fintype n.Value | .masks _ | .errors _ | .coin _ | .stream .. | .sealed .. | .stored .. => inferInstance
instance : (n : Class) → Nonempty n.Value | .masks _ | .errors _ | .coin _ | .stream .. | .sealed .. | .stored .. => inferInstance
instance : (z : Λ.Secret Λ.Name Λ.Hist) → Fintype (Tools.Secret.Ans Λ z) | .inl _ | .inr _ => inferInstance
instance : (z : Λ.Secret Λ.Name Λ.Hist) → Nonempty (Tools.Secret.Ans Λ z) | .inl _ | .inr _ => inferInstance
abbrev Early := (n : Class) → n.Value
abbrev Read := Plant.Call (Tools.Secret.Ans Λ (S := Λ.Name) (D := Λ.Hist)) Class.Value
/-- The calls of the oracles, the tags, the pads, the commitments, G at corrupt parties, and the other streams. -/
abbrev Piece := (Oracle ⊕ Stream) ⊕ MoulinUnaided.EngineWire.Tags.Call (Λ.Paired Λ.Name Λ.Hist) Key ⊕
  Named.Call Party (Λ.KeyName × Λ.Hist) Padded ⊕ Vows.Call Digest Party Digest Bits ⊕ Prints.Call Digest Party Digest Digest ⊕ Read Λ
abbrev Piece.Ans : Piece Λ → Type := Two (Two Oracle.Ans Stream.Ans) <| Two MoulinUnaided.EngineWire.Tags.Call.Ans <| Two (fun _ => Padded) <|
  Two (Vows.Call.Ans Digest) <| Two (Prints.Call.Ans Bits) fun c => Tools.Secret.Ans Λ c.x
abbrev Pieces := Prog (Piece Λ) (Piece.Ans Λ)
/-- The named keys, and the history on which each party committed with the pads of its corrupt peers. -/
structure Lay where (names : Party → Party → Λ.KeyName) (keys : Party → Party → Key) (vowed : Party → Option Padded)
variable {Λ}
def tagging (x : MoulinUnaided.EngineWire.Tags.Call (Λ.Paired Λ.Name Λ.Hist) Key) : Pieces Λ x.Ans := .ask (.inr (.inl x)) .ret
def padding (x : Named.Call Party (Λ.KeyName × Λ.Hist) Padded) : Pieces Λ Padded := .ask (.inr (.inr (.inl x))) .ret
def vowing (x : Vows.Call Digest Party Digest Bits) : Pieces Λ (x.Ans Digest) := .ask (.inr (.inr (.inr (.inl x)))) .ret
def printing (x : Prints.Call Digest Party Digest Digest) : Pieces Λ (x.Ans Bits) := .ask (.inr (.inr (.inr (.inr (.inl x))))) .ret
def readingAt (c : Read Λ) : Pieces Λ (Tools.Secret.Ans Λ c.x) := .ask (.inr (.inr (.inr (.inr (.inr c))))) .ret
/-- Takes x from the point of a stream. -/
def less (x : Point) : Lines ≃ Lines := (Equiv.refl _).prodCongr ((Equiv.subRight x).prodCongr (Equiv.refl _))
namespace Lay
variable (w : Lay Λ)
def known (i c : Party) (x : Input Λ.Name Λ.Hist) : Lines := Λ.pair (w.keys i c) (Λ.hashed x)
def sides (i : Party) (ι : ℕ) (h : Λ.Hist) : Padded :=
  ∑ c ∈ C with Peer N i c, signed i c (w.known i c (min i c, max i c, .pad ι h)).1
def at' (i j : Party) (x : Input Λ.Name Λ.Hist) : Λ.Paired Λ.Name Λ.Hist := ((w.names i j, min i j, max i j), x)
def stream (i j : Party) (x : Input Λ.Name Λ.Hist) (o : Option ((n : Class) × (n.Value ≃ Lines))) : Pieces Λ Lines :=
  if j ∈ C then pure (w.known i j x) else readingAt ⟨.inl (w.at' i j x), o⟩
/-- The store over the parts. If late holds, a commitment gets its value at the opening. -/
def answer (late : Bool) : (x : (Oracle ⊕ Stream) ⊕ Prim Λ) → Lay Λ → Pieces Λ (Two (Two Oracle.Ans Stream.Ans) (Prim.Ans Λ) x × Lay Λ)
  | .inl z, w => .ask (.inl z) fun r => .ret (r, w)
  | .inr (.link i names keys), w => pure ((), { w with names := update w.names i names, keys := update w.keys i keys })
  | .inr (.pad i ι h x), w => do
    let _ ← padding (.fix ι i (fun j => (w.names i j, h)) x)
    (· + w.sides N C i ι h, w) <$> padding (.reveal ι i)
  | .inr (.tag i j e h), w => (·, w) <$> if j ∈ C then pure (w.known i j (i, j, .tag e h)).2.2 else tagging (.make (w.at' i j (i, j, .tag e h)))
  | .inr (.test i j e h t), w => (·, w) <$> if j ∈ C then (fun _ => (w.known i j (j, i, .tag e h)).2.2 = t) <$> match e with
      | .vow c => printing (.peek (Λ.sid h.1, j, c.1))
      | _ => pure ()
    else tagging (.test (w.at' i j (j, i, .tag e h)) t)
  | .inr (.point i j sends h), w => (·.2.1, w) <$> if sends then w.stream C i j (i, j, .point h.1 h) (some ⟨.stream i j, .refl _⟩)
      else w.stream C i j (j, i, .point h.1 h) none
  | .inr (.encrypt i j h x), w => (x + ·.2.1, w) <$> w.stream C i j (i, j, .encrypt h.1 h) (some ⟨.sealed i j, less x⟩)
  | .inr (.decrypt i j h c), w => (c - ·.2.1, w) <$> w.stream C i j (j, i, .encrypt h.1 h) none
  | .inr (.stored i j s), w => (·.2.2, w) <$> w.stream C i j (min i j, max i j, .stored s) (some ⟨.stored (min i j) (max i j), .refl _⟩)
  | .inr (.masks i s), w => (·.1, w) <$> readingAt ⟨.inr (.masks s i), some ⟨.masks i, .refl _⟩⟩
  | .inr (.errors i h), w => (·.2.1, w) <$> readingAt ⟨.inr (.errors h.1 i h), some ⟨.errors i, .refl _⟩⟩
  | .inr (.coinKey i h x), w => (·.2.2.2, w) <$> readingAt ⟨.inr (.coinKey i h x), some ⟨.coin i, .refl _⟩⟩
  | .inr (.vow i h x), w => if (w.vowed i).isSome then (·, w) <$> vowing (.vow (Λ.sid h.1) i none) else do
    let z := w.sides N C i 31 h
    let _ ← padding (.fix 31 i (fun j => (w.names i j, h)) x)
    let y ← if late then pure none else (fun m => some (shareBits (m + z).2.2.2)) <$> padding (.reveal 31 i)
    (·, { w with vowed := update w.vowed i z }) <$> vowing (.vow (Λ.sid h.1) i y)
  | .inr (.reveal i), w => match w.vowed i with
    | none => pure (0, w)
    | some z => do let m ← padding (.reveal 31 i); (·, w) <$> vowing (.reveal i (shareBits (m + z).2.2.2))
  | .inr (.G x), w => (·, w) <$> if x.2.1 ∈ C then printing (.G x) else vowing (.G x)
end Lay
/-- The program over the parts. It loses if two fingerprints met. -/
def laid (late : Bool) (Z : Steps Λ Prop) : Pieces Λ Prop := do
  let r ← Z.serve (Lay.answer N C late) ⟨default, 0, fun _ => none⟩
  let lost : Prop ← printing .lost
  pure (r.1 ∧ ¬ lost)
section
variable {σ₁ σ₂ σ₃ : Type} (tags vows : Bool) (pads : Hosting (fun _ : Named.Call Party (Λ.KeyName × Λ.Hist) Padded => Padded) σ₁)
  (prints : Hosting (Prints.Call.Ans (X := Digest) (Id := Party) (Rnd := Digest) (Fp := Digest) Bits) σ₂)
  (reads : Hosting (fun c : Read Λ => Tools.Secret.Ans Λ c.x) σ₃)
/-- The six parts side by side, and the chance to win beside them from their first states. -/
def parts := both (ro dist) <| both (MoulinUnaided.EngineWire.Tags.host (X := Λ.Paired Λ.Name Λ.Hist) (Tag := Key) tags) <| both pads <|
  both (Vows.host (Cx := Digest) (Id := Party) (Rnd := Digest) (Fp := Digest) (W := Bits) vows) <| both prints reads
def worth (a : σ₁) (b : σ₂) (c : σ₃) (P : Pieces Λ Prop) : ℝ≥0∞ :=
  win (parts tags vows pads prints reads) P (fun _ => none, fun _ => none, a, (fun _ => none, fun _ => none), b, c)
end
def realParts (tags vows late : Bool) (Z : Steps Λ Prop) : ℝ≥0∞ := worth tags vows (Named.real (honest N C)) Prints.real Plant.real
  (fun _ => none, fun _ _ => none) (fun _ => none) (fun _ => none) (laid N C late Z)
def idealParts (v : Early) (Z : Steps Λ Prop) : ℝ≥0∞ := worth false false (Named.ideal (honest N C)) Prints.ideal (Plant.planted v)
  .init ⟨fun _ => none, fun _ => none, False⟩ (fun _ => none, fun _ => False) (laid N C true Z)

/-! ## The last store, on one state -/
variable (Λ) in
/-- The tables of the simulator, the ideal pads, the commitments, the other streams with the classes that are used, and the flag. In
round 31 the tables say on what a party committed. -/
structure Mid where
  (t : Tables Λ) (fixed shown : ℕ → Party → Option Padded) (more : ℕ → Party → Padded) (vowed : Party → Option (Digest × Vow × Padded × Option Digest))
  (read : Tab (Tools.Secret.Ans Λ (S := Λ.Name) (D := Λ.Hist))) (used : Class → Prop) (lost : Prop)
namespace Mid
variable (v : Early) (m : Mid Λ)
def init : Mid Λ := ⟨⟨default, 0, fun _ => none, fun _ => none, fun _ => none, fun _ => none, fun i j => (v (.sealed i j)).2.1, fun _ _ => none⟩,
  fun _ _ => none, fun _ _ => none, 0, fun _ => none, fun _ => none, fun _ => False, False⟩
def fix (i : Party) (ι : ℕ) (h : Λ.Hist) (x : Padded) : PMF (Mid Λ) := if i ∈ honest N C ∧ m.fixed ι i = none then
    (if m.t.Split N C i ι h then unif Padded else .pure 0).map fun u => { m with
      t := { m.t with said := update m.t.said ι (update (m.t.said ι) i (m.t.names i, h)) }
      fixed := update m.fixed ι (update (m.fixed ι) i x), more := update m.more ι (update (m.more ι) i u) }
  else .pure m
def reveal (i : Party) (ι : ℕ) : PMF (Padded × Mid Λ) := if m.fixed ι i = none then .pure (0, m) else match m.shown ι i with
  | some y => .pure (y + m.more ι i, m)
  | none => (if ∀ j ∈ (honest N C).erase i, (m.shown ι j).isSome then
      PMF.pure (∑ j ∈ honest N C, (m.fixed ι j).getD 0 - ∑ j ∈ (honest N C).erase i, (m.shown ι j).getD 0) else unif Padded).map fun y =>
      (y + m.more ι i, { m with shown := update m.shown ι (update (m.shown ι) i y) })
def draw (c : Read Λ) : PMF (Tools.Secret.Ans Λ c.x × Mid Λ) :=
  (Plant.planted v c (m.read, m.used)).map fun r => (r.1, { m with read := r.2.1, used := r.2.2 })
def stream (i j : Party) (x : Input Λ.Name Λ.Hist) (o : Option ((n : Class) × (n.Value ≃ Lines))) : PMF (Lines × Mid Λ) :=
  if j ∈ C then .pure (m.t.known i j x, m) else m.draw v ⟨.inl ((m.t.names i j, min i j, max i j), x), o⟩
/-- The simulator's answer, as a distribution. -/
def tables (x : Prim Λ) : PMF (x.Ans × Mid Λ) :=
  (lawWith (ro dist) (Tables.answer C x m.t) fun _ => none).map fun r => (r.1.1, { m with t := r.1.2 })
def answer : Hosting (Prim.Ans Λ) (Mid Λ)
  | .link i names keys, m => m.tables C (.link i names keys)
  | .tag i j e h, m => m.tables C (.tag i j e h)
  | .test i j e h t, m => m.tables C (.test i j e h t)
  | .G x, m => (m.tables C (.G x)).map fun r => (r.1, { r.2 with
      lost := m.lost ∨ x.2.1 ∈ C ∧ m.t.prints x = none ∧ ∃ y, m.t.prints (x.1, x.2.1, y) = some r.1.1 })
  | .pad i ι h x, m => (m.fix N C i ι h x).bind fun m' => (m'.reveal N C i ι).map fun r => (r.1 + m.t.sides N C i ι h, r.2)
  | .point i j sends h, m => (if sends then m.stream C v i j (i, j, .point h.1 h) (some ⟨.stream i j, .refl _⟩)
      else m.stream C v i j (j, i, .point h.1 h) none).map fun r => (r.1.2.1, r.2)
  | .encrypt i j h x, m => (m.stream C v i j (i, j, .encrypt h.1 h) (some ⟨.sealed i j, less x⟩)).map fun r => (x + r.1.2.1, r.2)
  | .decrypt i j h c, m => (m.stream C v i j (j, i, .encrypt h.1 h) none).map fun r => (c - r.1.2.1, r.2)
  | .stored i j s, m => (m.stream C v i j (min i j, max i j, .stored s) (some ⟨.stored (min i j) (max i j), .refl _⟩)).map fun r => (r.1.2.2, r.2)
  | .masks i s, m => (m.draw v ⟨.inr (.masks s i), some ⟨.masks i, .refl _⟩⟩).map fun r => (r.1.1, r.2)
  | .errors i h, m => (m.draw v ⟨.inr (.errors h.1 i h), some ⟨.errors i, .refl _⟩⟩).map fun r => (r.1.2.1, r.2)
  | .coinKey i h x, m => (m.draw v ⟨.inr (.coinKey i h x), some ⟨.coin i, .refl _⟩⟩).map fun r => (r.1.2.2.2, r.2)
  | .vow i h x, m => match m.vowed i with
    | some y => .pure (y.2.1, m)
    | none => (m.fix N C i 31 h x).bind fun m' => (unif Vow).map fun c =>
        (c, { m' with vowed := update m'.vowed i (some (Λ.sid h.1, c, m.t.sides N C i 31 h, none)) })
  | .reveal i, m => match m.vowed i with
    | none => .pure (0, m)
    | some (s, c, z, o) => (m.reveal N C i 31).bind fun y => match o with
      | some r => .pure (r, y.2)
      | none => (unif Digest).map fun r => (r, { y.2 with
          t := { y.2.t with com := update y.2.t.com (s, i, r) (c.1, c.2 - shareBits (y.1 + z).2.2.2) }
          vowed := update y.2.vowed i (some (s, c, z, some r)) })
end Mid
/-- The chance to win beside the last store, with no two fingerprints alike. -/
def lastStore (v : Early) (Z : Steps Λ Prop) : ℝ≥0∞ :=
  mean (lawWith (both (ro dist) (Mid.answer N C v)) Z (fun _ => none, .init v)) fun r => ind (r.1 ∧ ¬ r.2.2.lost)

/-! ## The ideal game on the drawn values -/
def drawOf (v : Early) (i : Party) : Draw := { masks (v (.masks i)).1 with e := errors (v (.errors i)).2.1 }
def keyOf (v : Early) (p : Party × Party) : Key := if p.1 = p.2 then (v (.coin p.1)).2.2.2 else (v (.stored p.1 p.2)).2.2
def firstRun (v : Early) : Whole.Run :=
  ⟨drawOf v, fun i j => (v (.stream i j)).2.1, keyOf v, 0, fun _ => 21, fun _ _ => none, 0, 0, 0, none⟩
variable {T N C loads F} in
/-- The simulator in the ideal game, where both start on v. -/
def beyond (v : Early) (A : Adversary Λ T N C loads F) : Whole.Code Prop := do
  let H := host T N C loads F
  let r ← (Prod.fst <$> (A ()).serve (simulated T N C F) (false, Seat.blank, (Mid.init (Λ := Λ) v).t)).serve (H.ideal N C)
    (false, firstRun v, firstConfig T N C F, [])
  H.last r.1 r.2.2

/-! ## The steps -/
/-- The real game is the program over the real store. -/
def Opens : Prop := ∀ Λ T N C loads E (F : Primitives E) (A : Adversary Λ T N C loads F),
  (Env.random (wire Λ T N C loads F).ν).law ((wire Λ T N C loads F).game N C A) True = win (store Λ N C) (atop A) (.init Λ, fun _ => none)
/-- The program is fresh, and it makes few tests and calls of G. -/
def Tidy : Prop := Always fun Λ T N C _ _ _ A _ q M => T ≤ N → Fresh Λ N C (atop A) ∅ ∧ Law.Calls (isTest Λ) (atop A) (128 * M) ∧
  Law.Calls (isVow Λ) (atop A) (q + 256 * M)
/-- The real store is the layer over the real parts. -/
def Lays : Prop := ∀ Λ N C (Z : Steps Λ Prop), Fresh Λ N C Z ∅ → win (store Λ N C) Z (.init Λ, fun _ => none) ≤ realParts N C true true false Z
/-- Tags and commitments become ideal. -/
def Hides : Prop := ∀ Λ N C (Z : Steps Λ Prop) (n t : ℕ), Law.Calls (isTest Λ) Z n → Law.Calls (isVow Λ) Z t →
  realParts N C true true false Z ≤ realParts N C false false false Z + (n / 2 ^ 256 + 2 * t ^ 2 / 2 ^ 512)
/-- An ideal commitment may get its value at the opening. -/
def Delays : Prop := ∀ Λ N C (Z : Steps Λ Prop), realParts N C false false false Z ≤ realParts N C false false true Z
/-- Pads and G at corrupt parties become ideal, and values are drawn before the run. -/
def Plants : Prop := ∀ Λ N C (Z : Steps Λ Prop) (t : ℕ), Law.Calls (isVow Λ) Z t →
  realParts N C false false true Z ≤ mean (unif Early) (idealParts N C · Z) + t ^ 2 / 2 ^ 512
/-- The layer over the ideal parts is the last store. -/
def Flattens : Prop := ∀ Λ N C v (Z : Steps Λ Prop), idealParts N C v Z ≤ lastStore N C v Z
/-- The last store gives no more than the simulator in the ideal game. -/
def Simulates : Prop := ∀ Λ T N C loads E (F : Primitives E) v (A : Adversary Λ T N C loads F), T ≤ N → N ≤ 128 →
  lastStore N C v (atop A) ≤ win (ro dist) (beyond v A) fun _ => none
/-- The drawn values have the laws of the ideal game. -/
def Starts : Prop := ∀ Λ T N C loads E (F : Primitives E) (A : Adversary Λ T N C loads F),
  mean (unif Early) (fun v => win (ro dist) (beyond v A) fun _ => none) = .ofReal (Whole.forge T N C loads F (simulate T N C F A))
end Graupel.Keygen.Links

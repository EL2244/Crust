import MoulinCores.Statement.Wire.FirstTranslator

/-! # Serac on messages: three forms of a build

Beside byte forms, the messages of specs/serac.md differ from those of `Wire/Game` and `Wire/First` in four points. This file treats three.

* A stage is sent on the points of `ξ' - 16 c s₂`, so it lacks the weighted public term `μ = x - ξ'`, 16 times `J` cells, and a signer adds `μ` to the
  reply. This `μ` is the term of the specification for `r₂ ≤ r ≤ 13`. The adversary still names points of `x`. The reply to Top keeps its public part, and labels
  hold the view with `μ`. Both are known shifts once `J` is fixed.
* A build holds 128 values for `Γ`, from which the 256 of the model follow (`spread`).
* A kit holds the 63 products of six bits in place of 64 cell bits (`cells`). In the first kind deposits and hand pads stand at the 128 places and at these
  products, and the pool's place for `λ'` stands for the empty product 1. The second kind has no deposits, so there both forms are a case of named points.
* **Not treated:** in the first kind a build sends points of the masks of tags, and tests the low part less `μ`. Here the tags in the last stage and
  Check keep the form of `Wire/First`. The step between these two forms stands in `Engine/First`, which lacks the three forms above.

The games run the code of the model on points and hand pads of these forms. In the first kind the adversary names 128 points of `Γ` and 63 of the products,
in the first slot. A deposit shows in the 256 or 64 places that follow from it, so a deposit for a kit also shows the pool's place for `λ'`, which gives
the adversary more. The model is that of the two files: one key, ideal key generation and batches, exact noise, classical calls, and no count of
running time. **Not joined** are the engine in both kinds, and the chains and opened values of `Joined`. On the engine a helper deposits only after its own
pass, so the translator of the first kind does not carry over as it stands. -/
noncomputable section
namespace MoulinCores.Wire
open Common Common.KeyOnly SeedEngine Finset Function Classical
variable {p : Profile} {R : Rings p}

/-! ## The public term -/
/-- The terms `μ` after a call with the reply `r`. -/
def moves (μ : Name → Vec 6 Fq) : (x : Call p) → x.Reply → Name → Vec 6 Fq
  | .act n (.round i J ..), some _ => update μ (n, i) (16 * p.moved J)
  | _, _ => μ
/-- The share of `μ` in the message of a stage `s` that the call `x` asks for. -/
def share (R : Rings p) (requests : List (Request p)) (μ : Name → Vec 6 Fq) (s : ℕ) : Call p → Vec 6 Fq
  | .act n (.open i j _) => fun l => requests[n]?.elim 0 fun r => let O := p.openers r.crew (p.slot l)
      if p.stage (p.slot l) = s ∧ j ∈ O then R.prLow ((R.pts .low).weight (R.slot .low default) O j * R.upLow (μ (n, i) l)) else 0
  | _ => 0
/-- The requests after a call. -/
def proposed (requests : List (Request p)) : Call p → List (Request p) | .propose r => requests ++ [r] | _ => requests
/-- The points of `x` lie in the first slot. -/
def inFirst (h : R.Holds) : R.Holds := { h with point i := (default, (h.point i).2) }

namespace Built
variable (C C' : Finset p.Party) (N : Counts)
/-- The message without the share of `μ`. -/
def strip (requests : List (Request p)) (μ : Name → Vec 6 Fq) (x : Call p) : Message R → Message R
  | ⟨.stage a s v, m⟩ => ⟨.stage a s v, m.1 - share R requests μ s x, m.2⟩
  | m => m
/-- One move of the second kind. -/
def move (key : Key) : (x : Move R) → State (R := R) × (Name → Vec 6 Fq) →
    With (R := R) Bytes (fun _ => Out) (x.Reply × State (R := R) × (Name → Vec 6 Fq))
  | .hash z, (s, μ) => (fun o => (o.1, o.2, μ)) <$> Wire.move C C' N key (.hash z) s
  | .call x named marks, (s, μ) =>
    let go (x : Call p) := (fun o => ((o.1.1, o.1.2.map (strip o.2.1.book.requests μ x)), o.2, moves μ x o.1.1)) <$>
      Wire.move C C' N key (.call x (fun i => inFirst (named i)) marks) s
    match x with | .act n (.tell i j ψ D) => go (.act n (.tell i j (ψ + μ (n, i)) D)) | x => go x
def game (A : Player R (Bytes × Sig)) : P Prop := do
  let key ← sample (ideal Stock.key)
  let ((msg, σ), s, _) ← aside Table.law (A.serve (σ := State × (Name → Vec 6 Fq)) (fun
    | .inl z, s => (·, s) <$> call (R := Two (fun _ => Out) Table.Val) (.inl z) | .inr x, s => move C C' N key x s) (({}, {}, 0), 0))
  pure ((← accepts call 55 key.pub.pk msg σ) ∧ s.1.book.key ≠ none ∧ msg ∉ s.1.book.signed)
/-- The adversary of `Wire/Game`. It keeps the requests and the terms `μ`, which are public. -/
def translate {α : Type} (A : Player R α) : Player R α :=
  let pass := call (R := Two (fun _ => Out) (Move.Reply (R := R)))
  Prod.fst <$> A.serve (σ := List (Request p) × (Name → Vec 6 Fq)) (fun
    | .inr (.call x named marks), (q, μ) =>
      let go (x : Call p) := (fun o : x.Reply × Option (Message R) => ((o.1, o.2.map (strip (proposed q x) μ x)), proposed q x, moves μ x o.1)) <$>
        pass (.inr (.call x (fun i => inFirst (named i)) marks))
      match x with | .act n (.tell i j ψ D) => go (.act n (.tell i j (ψ + μ (n, i)) D)) | x => go x
    | x, s => (·, s) <$> pass x) ([], 0)
/-- **Second kind.** A forger on the built messages wins as often in `Wire/Game` through the translator, with the same counts of calls. -/
def Translates : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Party) (N : Counts) (A : Player R (Bytes × Sig)),
  Pr (game C C' N A) = Pr (Wire.game C C' N (translate A)) ∧ ∀ h h' m, A.Calls h h' m → (translate A).Calls h h' m
/-- **The bounds of `Wire/Translator` hold for these messages.** -/
def Unforgeable : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Party) (N : Counts) (A : Player R (Bytes × Sig)) (h h' m : ℕ) (ε : ℝ),
  p.Ok → R.Ok ε → C ⊆ C' → #C' = p.f → N.tries ≤ 2 ^ 67 → A.Calls h h' m →
  let y := endTerm C N (Wire.translate C C' N (translate A)) (h + 4 * m) (2 * m)
  (∀ α : ℝ, 2 ≤ α → α ≤ 1024 → Pr (game C C' N A) ≤ (h' + m) * ε + bits 217 + 2 * N.tests * bits 167 +
    smoothFactor ^ (3 * N.tries) * Real.exp (N.tests * loss p.k α) * y ^ (1 - 1 / α)) ∧
  ∀ a : ℝ, N.tests ≤ 2 ^ 65 → Pr (game C C' N A) ≤ (h' + m) * ε + bits 217 + N.tests * bits 166 + 2 ^ (0.185 + a / 1024) * max y (bits a)
end Built

namespace First.Built
variable (panel : p.Crew → Finset p.Party) (C C' : Finset p.Party) (N : Counts)

/-! ## Places for `Γ` and for the cells -/
/-- 256 values with the symmetry of `Γ`, from the first 128 entries of `g`. -/
def spread {β : Type} [AddGroup β] (g : Fin 256 → β) (i : Fin 256) : β := if i.val < 128 then g i else if i.val = 128 then 0 else -g (-i)
/-- The number of bits that are set. -/
def ones (a : Fin 64) : ℕ := #{i ∈ range 6 | a.val.testBit i}
/-- The cell bits from the products `g a` of the bits in `a`, where `e` stands for the empty product. In characteristic 2 all signs are 1. -/
def cells {β : Type} [CommRing β] (e : β) (g : Fin 64 → β) (c : Fin 64) : β :=
  ∑ a : Fin 64 with a.val &&& c.val = c.val, (-1) ^ (ones a + ones c) * update g 0 e a
/-- The points of the model, from those that the adversary names. -/
def fit (m : Named R) : Named R := { m with holds := { inFirst m.holds with
  gamma i := (default, fun j => spread (fun i => (m.holds.gamma i).2 j) i)
  cells c := (default, fun j => cells 1 (fun a => (m.holds.cells a).2 j) c) } }
/-- The tables of a build. Of a uniform table for a pool the first 128 entries are read, and of one for a kit the entries 1 to 63. -/
def read : (z : Bytes ⊕ Table R) → Code R (Two (fun _ => Out) Table.Val z)
  | .inr (.hands (.pool n)) => (fun t h l => (spread (t h l).1, (t h l).2)) <$> look (.hands (.pool n))
  | .inr (.hands (.kit κ)) => do
    let o ← look (.hands (.pool κ.1)); let t ← look (.hands (.kit κ))
    pure fun h l => ((t h l).1, cells (o h l).2.2 (t h l).2.1, (t h l).2.2)
  | z => call z

/-! ## The game -/
def strip (requests : List (Request p)) (μ : Name → Vec 6 Fq) (x : Call p) : (l : Label R) × l.Msg → (l : Label R) × l.Msg
  | ⟨.stage a s v, m⟩ => ⟨.stage a s v, m.1 - share R requests μ s x, m.2⟩
  | m => m
/-- One move of the first kind. -/
def move (key : Key) : (x : Move R) → State R × (Name → Vec 6 Fq) → Code R (x.Reply × State R × (Name → Vec 6 Fq))
  | .call x named pool reply, (s, μ) =>
    let go (x : Call p) := (fun o => ((o.1.1, o.1.2.1.map (strip o.2.desk.book.requests μ x), o.1.2.2), o.2, moves μ x o.1.1)) <$>
      (First.move panel C C' N key (.call x (fun i => fit (named i)) pool reply) s).via read
    match x with | .act n (.tell i j ψ D) => go (.act n (.tell i j (ψ + μ (n, i)) D)) | x => go x
  | .deposit j y named, (s, μ) => (fun o => (o.1, o.2, μ)) <$> (First.move panel C C' N key (.deposit j y fun i => fit (named i)) s).via read
  | x, (s, μ) => (fun o => (o.1, o.2, μ)) <$> (First.move panel C C' N key x s).via read
def game (A : Player R (Bytes × Sig)) : P Prop := do
  let key ← sample (ideal Stock.key)
  let ((msg, σ), s, _) ← aside Table.law (A.serve (σ := State R × (Name → Vec 6 Fq)) (fun
    | .inl z, s => (·, s) <$> call (R := Two (fun _ => Out) Table.Val) (.inl z) | .inr x, s => move panel C C' N key x s) ({}, 0))
  pure ((← accepts call 55 key.pub.pk msg σ) ∧ s.desk.book.key ≠ none ∧ msg ∉ s.desk.book.signed)

/-! ## The translator -/
variable (R) in
/-- The requests, the terms `μ`, the deposits that the model has given, those that were handed on, and the views on which an Open was sent. -/
structure Memo where
  requests : List (Request p) := []
  terms : Name → Vec 6 Fq := 0
  got : p.Party → (y : Lot) → Option (y.Msg R) := fun _ _ => none
  given : Set (p.Party × Lot) := ∅
  seen : Set (Name × View) := ∅
def pass (x : Bytes ⊕ Move R) : Player R (Two (fun _ => Out) Move.Reply x) := call (R := Two (fun _ => Out) Move.Reply) x
/-- A deposit of the model, which is asked for once. -/
def fetch (j : p.Party) (y : Lot) (named : ℕ → Named R) (M : Memo R) : Player R (Memo R) :=
  if M.got j y = none then (fun d : Option (y.Msg R) => { M with got := update M.got j (update (M.got j) y d) }) <$> pass (.inr (.deposit j y named))
  else pure M
/-- The sum of the deposits for the cells, less the deposit for `λ'`. The products cancel, and only hand pads are left. -/
def Memo.excess (M : Memo R) (κ : Name) (j : p.Party) : R.Λ .pass :=
  (M.got j (.kit κ)).elim 0 (∑ c, ·.2.1 c) - (M.got j (.pool κ.1)).elim 0 (·.2.2)
/-- The part of `x` with the symmetry of `Γ`. The weights `c c*` have this symmetry, so they read no other part. -/
def even (x : Fin 256 → R.Λ .mask) (i : Fin 256) : R.Λ .mask := if i = 0 then x 0 else R.upMask 2⁻¹ * (x i - x (-i))
/-- The deposit that is handed on. Only cell 0 holds the empty product, so the excess goes off there. -/
def Memo.shown (M : Memo R) (j : p.Party) : (y : Lot) → y.Msg R → y.Msg R
  | .pool _, d => (even d.1, d.2)
  | .kit κ, d => (d.1, d.2.1 - Pi.single 0 (M.excess κ j), d.2.2)
  | .nonce _, d => d
/-- One move. The first Open on a view carries the excess of all helpers, whose deposits are asked for first. The pads among the signers hide which
signer carries it. -/
def relay : (x : Move R) → Memo R → Player R (x.Reply × Memo R)
  | .deposit j y named, M => if (j, y) ∈ M.given then pure (none, M) else do
      let named i := fit (named i)
      let M ← fetch j y named M
      match M.got j y with
      | none => pure (none, M)
      | some d => do
        let M ← match y with | .kit κ => fetch j (.pool κ.1) named M | _ => pure M
        pure (some (M.shown j y d), { M with given := insert (j, y) M.given })
  | .call x named pool reply, M =>
    let go (x : Call p) : Player R ((Move.call x named pool reply).Reply × Memo R) := do
      let (r, m, ok) : (Move.call x named pool reply).Reply ← pass (.inr (.call x (fun i => fit (named i)) pool reply))
      let q := proposed M.requests x; let μ := M.terms; let M := { M with requests := q, terms := moves μ x r }
      match m with
      | some ⟨.«open» a v, y⟩ => if (a, v) ∈ M.seen then pure ((r, m, ok), M) else do
          let M ← univ.toList.foldlM (fun M j => fetch j (.pool v.kit.1) (fun _ => {}) M >>= fetch j (.kit v.kit) fun _ => {}) M
          let e := if (0 - firstCell p.k v.mask) % 64 ≤ 32 then ∑ j, M.excess v.kit j else 0
          pure ((r, some ⟨.open a v, y - (0, e)⟩, ok), { M with seen := insert (a, v) M.seen })
      | m => pure ((r, m.map (strip q μ x), ok), M)
    match x with | .act n (.tell i j ψ D) => go (.act n (.tell i j (ψ + M.terms (n, i)) D)) | x => go x
  | x, M => (·, M) <$> pass (.inr x)
/-- The adversary of `Wire/First`. It runs the adversary on built messages once. -/
def translate {α : Type} (A : Player R α) : Player R α :=
  Prod.fst <$> A.serve (σ := Memo R) (fun | .inl z, M => (·, M) <$> pass (.inl z) | .inr x, M => relay x M) {}

/-! ## The claims -/
/-- **First kind.** A forger on the built messages gives one in `Wire/First`, with no added term. -/
def Translates : Prop := ∀ (p : Profile) (R : Rings p) (panel : p.Crew → Finset p.Party) (C C' : Finset p.Party) (N : Counts)
  (A : Player R (Bytes × Sig)) (ε : ℝ), p.Ok → Ok R panel ε → #C ≤ p.f → Pr (game panel C C' N A) ≤ Pr (First.game panel C C' N (translate A))
/-- The translator adds no call but deposits, at most `2 N` for each move. -/
def TranslatorCalls : Prop := ∀ (p : Profile) (R : Rings p) (α : Type) (A : Player R α) (h h' m : ℕ), A.Calls h h' m →
  (translate A).Calls h h' ((2 * p.N + 1) * m) ∧ Law.Calls (fun | .inr (.call ..) | .inr (.answer ..) => true | _ => false) (translate A) m
/-- **The bounds of `Wire/FirstTranslator` hold for these messages,** with the same counts, since deposits cost nothing there. The adversary on the ideal steps
makes at most `h + 4m` calls of `H` and `m` calls of the game. -/
def Unforgeable : Prop := ∀ (p : Profile) (R : Rings p) (panel : p.Crew → Finset p.Party) (C C' : Finset p.Party) (N : Counts)
  (A : Player R (Bytes × Sig)) (h h' m : ℕ) (ε : ℝ), p.Ok → Ok R panel ε → C ⊆ C' → #C' = p.f → N.tries ≤ 2 ^ 67 → A.Calls h h' m →
  let B := First.translate panel C C' N (translate A); let y := endTerm C N B (h + 4 * m) m
  B.Calls (h + 4 * m) m ∧
  (∀ α : ℝ, 2 ≤ α → α ≤ 1024 → Pr (game panel C C' N A) ≤ (h' + 4 * m) * ε + bits 217 + 2 * N.tests * bits 167 +
    smoothFactor ^ (3 * N.tries) * Real.exp (N.tests * loss p.k α) * y ^ (1 - 1 / α)) ∧
  ∀ a : ℝ, N.tests ≤ 2 ^ 65 → Pr (game panel C C' N A) ≤ (h' + 4 * m) * ε + bits 217 + N.tests * bits 166 + 2 ^ (0.185 + a / 1024) * max y (bits a)
end First.Built

end MoulinCores.Wire

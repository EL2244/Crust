import MoulinCores.Proof.Wire.FirstPlan
import MoulinCores.Proof.Cells

/-! # Boards between the messages of the first kind and those of the translator

All boards run on one table of cells, each drawn at its first read: `H`, the oracles of the game, and finer cells that some boards read in
place of them. `mid τ ϑ` treats the tags in the form `τ` and Open and Answer in the form `ϑ`. -/
noncomputable section
namespace MoulinCores.Wire.First.Mid
open Common Common.KeyOnly SeedEngine Finset Function Classical
open scoped ENNReal
variable {p : Profile} (R : Rings p) (panel : p.Crew → Finset p.Party)

/-- The values in the last ring and the response of an answer. -/
abbrev Hid := (p.Party → R.Λ .pass) × Vec 5 Fq
/-- Finer cells: the pad of a pair, the entry of the tags that a signer keeps, the two blinds of a pool, the screens and the factors of a
kit, and the two keys and the hidden values of the signer that is treated apart. -/
inductive Cell
  | pad (l : Label R) (s : Sym2 p.Party) | own (a : Name) (v : View) (j : p.Party) | blind₁ (n : ℕ) | blind₂ (n : ℕ)
  | screen (κ : Name) | factor (κ : Name)
  | key₁ (a : Name) (v : View) (e : Twin R) | key₂ (a : Name) (v : View) (e : Twin R) | inner (a : Name) (v : View) (e : Twin R)
variable {R} in
abbrev Cell.Val : Cell R → Type
  | pad l _ => l.Msg | own .. => Tag R | blind₁ _ | key₁ .. => R.Λ .mask | blind₂ _ | key₂ .. => R.Λ .pass | screen _ => Twin R
  | factor _ => p.Party → Twin R | inner .. => Hid R
instance (l : Label R) : Fintype l.Msg := match l with | .top .. | .stage .. | .open .. | .answer .. => inferInstance
instance (y : Lot) : Fintype (y.Msg R) := match y with | .pool _ | .kit _ | .nonce _ => inferInstance
variable {R} in
def Cell.law : (c : Cell R) → PMF c.Val
  | pad .. | own .. | blind₁ _ | blind₂ _ | screen _ | factor _ | key₁ .. | key₂ .. | inner .. => unif _
abbrev Z := (Bytes ⊕ Cell R) ⊕ Table R
abbrev V : Z R → Type := Two (Two (fun _ => Out) Cell.Val) Table.Val
def ν : (z : Z R) → PMF (V R z) | .inl (.inl _) => unif Out | .inl (.inr c) => c.law | .inr z => z.law
abbrev Run := Prog (Z R) (V R)
abbrev Reply : Bytes ⊕ Post R → Type := Two (fun _ => Out) Post.Reply
/-- A board beside `H`. -/
abbrev Side := (x : Bytes ⊕ Post R) → Board R → Run R (Reply R x × Board R)

variable {R} (C C' : Finset p.Party)
def cell (c : Cell R) : Run R c.Val := call (R := V R) (.inl (.inr c))
/-- A board from its rule. -/
def side (f : (x : Post R) → Board R → Run R (x.Reply × Notes R × (Name → p.Party → Tag R))) : Side R
  | .inl z, B => (·, B) <$> call (R := V R) (.inl (.inl z))
  | .inr x, B => if B.1.Allows panel C B.2.1.who x then (fun r => (r.1, B.1.note x r.1, r.2)) <$> f x B else pure (x.refuse, B)
/-- The chance that the caller's result is true. -/
def win (k : Side R) (D : Caller R Prop) : ℝ≥0∞ := mean (lawWith (under (ro (ν R)) k) D (({}, {}, 0), fun _ => none)) fun r => ind r.1
/-- The premises of all steps. -/
structure Fine (ε : ℝ) : Prop where (ok : p.Ok) (rings : Ok R panel ε) (sub : C ⊆ C') (card : #C' = p.f)

/-- The notes after `j` has sent `y`. -/
def noted (M : Notes R) (j : p.Party) (l : Label R) (y : l.Msg) : Notes R :=
  { M with who := update M.who l (insert j (M.who l)), sent := update M.sent l (update (M.sent l) j y) }
/-- The honest signers. -/
def crowd (J : Job R) : Finset p.Party := p.signers J.crew \ C
/-- All other honest signers have sent under the label. -/
def Done (M : Notes R) (J : Job R) (j : p.Party) (l : Label R) : Prop := (crowd C J).erase j ⊆ M.who l
/-- The terms of the corrupt senders among `O`, and the messages of the honest ones but those in `X`. -/
def rest (M : Notes R) (J : Job R) (l : Label R) (O X : Finset p.Party) : l.Msg :=
  known panel C C' J.crew J.named l O + ∑ i ∈ (O \ C) \ X, M.sent l i
def hidden (κ : Name) : Run R (Hidden R) := do
  let s : Twin R × (p.Party → Twin R) ← look (.screens κ)
  pure ⟨← look .tagKeys, ← look (.blinds κ.1), s.1, s.2⟩
/-- The test of the protocol. -/
def trueTest (B : Board R) (a : Name) (j : p.Party) (v : View) (x : Tag R) : Run R Prop := (fun K : p.Party → R.Weights =>
  x = tagOf (tagKey C' (B.1.named a j) K j) (fun e => R.upTop (R.digitsOf (((B.1.fixed a).map (·.lead)).getD 0) v.top e)) fun i => R.upLow (v.low i)) <$> look .tagKeys

/-! ## Pads are gone -/
/-- The terms of all signers. -/
def terms (J : Job R) (l : Label R) : Run R ((p.Party → Finset p.Party → l.Msg) × (p.Party → Twin R)) := do
  let from' (y : Lot) : Run R (p.Party → y.Msg R) := (fun h j => ∑ i ∈ (panel J.crew \ p.signers J.crew) \ C, h i j) <$> look (.hands y)
  let x ← from' (.pool l.kit.1); let y ← from' (.kit l.kit); let z ← from' (.nonce J.nonce)
  let ξ : p.Party → Twin R ← (match l with | .answer a v e => look (.keys a v e) | _ => pure 0)
  let s ← hidden l.kit
  pure (fun j => term panel C' J.crew J.named s J.base.values (J.noise j) (joined (x j) (y j) (z j)) (ξ j) j l, ξ)
/-- An entry is uniform, or completes the sum of the honest terms. -/
def padSide : Side R := side panel C fun
  | .fix .., B => pure ((), B.2)
  | .hash z, B => (·, B.2) <$> look (.hash z)
  | .send j l J, (_, M, kept) => do
    let (t, ξ) ← terms panel C C' J l
    let u ← sample (unif l.Msg)
    let y := l.gather J.crew j fun O => if (O \ C).erase j ⊆ M.who l then ∑ i ∈ O \ C, t i O - ∑ i ∈ (O \ C).erase j, M.sent l i else u
    pure (l.shown j (← cover J.crew (ξ j) j l y), noted M j l y, keep kept j l y)
  | .give j y J, B => do
    let pads ← look (.hands y)
    pure ((products C' (panel J.crew) J.named (← hidden J.kit) J.base.values j).part y + ∑ l ∈ crowd C J, pads j l, B.2)
  | .test a j v reply, B => (·, B.2) <$> trueTest C' B a j v (reply + B.2.2 a j)

/-! ## Top and stages -/
/-- The tags of the true values under the challenge `c`. -/
def trueTag (J : Job R) (c : Chal) (K : R.Weights) : Tag R :=
  tagOf K (fun e => R.upTop (R.digitsOf J.fixed.lead J.fixed.arc e)) fun i => R.upLow (J.base.low c i)
def top (M : Notes R) (j : p.Party) (a : Name) (msg : Bytes) (J : Job R) : PMF (Label.top (R := R) a msg).Msg :=
  let l := Label.top (R := R) a msg
  (fun u : l.Msg => l.gather J.crew j fun O => if (O \ C).erase j ⊆ M.who l then
    R.digitsOf J.fixed.lead J.fixed.arc - rest panel C C' M J l O {j} else u) <$> unif l.Msg
/-- The entries toward honest signers at the last message of a last stage. Form 0 completes their sums, form 1 does so with the kept entries
in cells, and later forms leave them uniform. -/
def toHonest (τ : ℕ) (M : Notes R) (j : p.Party) (a : Name) (v : View) (J : Job R) (u : p.Party → Tag R) : Run R (p.Party → Tag R) :=
  let l := Label.stage (R := R) a p.last v; let S := p.signers J.crew
  match τ with
  | 0 => (fun (K : p.Party → R.Weights) i => trueTag J v.chal (tagKey C' J.named.tagKey K i) - (rest panel C C' M J l S {j}).2.2 i) <$> look .tagKeys
  | 1 => do
    let K : p.Party → R.Weights ← look .tagKeys
    let own ← ((crowd C J).erase j).toList.foldr (fun i k => do let x : Tag R ← cell (.own a v i); (update · i x) <$> k) (pure 0)
    pure fun i => if i = j then u i else trueTag J v.chal (tagKey C' J.named.tagKey K i) - own i - (rest panel C C' M J l S {i, j}).2.2 i
  | _ => pure u
def stage (τ : ℕ) (M : Notes R) (j : p.Party) (a : Name) (s : ℕ) (v : View) (J : Job R) : Run R (Label.stage (R := R) a s v).Msg := do
  let l := Label.stage (R := R) a s v
  let u ← sample (unif l.Msg)
  let t ← (if s = p.last ∧ Done C M J j (.stage a p.last v) then toHonest panel C C' τ M j a v J u.2.2 else pure u.2.2)
  pure (l.gather J.crew j fun O => if (O \ C).erase j ⊆ M.who l then
    let r := rest panel C C' M J l O {j}
    (J.base.low v.chal - r.1, J.base.masked v.chal - r.2.1, fun i => if i ∈ C then trueTag J v.chal (J.named.tagKey i) - r.2.2 i else t i)
    else u)
/-- The view and job of the last stage of `j`, if all honest signers have sent under it. -/
def Closed (B : Board R) (a : Name) (j : p.Party) (v₀ : View) (J : Job R) : Prop :=
  B.1.last a j = some v₀ ∧ B.1.jobs (.stage a p.last v₀) = some J ∧ crowd C J ⊆ B.2.1.who (.stage a p.last v₀)
/-- The reply less all other entries toward `j`. -/
def excess (B : Board R) (a : Name) (j : p.Party) (v₀ : View) (J : Job R) (reply : Tag R) : Tag R :=
  reply - (rest panel C C' B.2.1 J (.stage a p.last v₀) (p.signers J.crew) {j}).2.2 j
/-- The test with no hidden key, on the excess `x` of the reply. -/
def Verified (J : Job R) (j : p.Party) (v₀ v : View) (x : Tag R) : Prop :=
  if j ∈ C' then x = tagOf (J.named.tagKey j) (fun e => R.upTop (R.digitsOf J.fixed.lead v.top e)) (fun i => R.upLow (v.low i)) -
    trueTag J v₀.chal (J.named.tagKey j) else v.top = J.fixed.arc ∧ v.low = J.base.low v₀.chal ∧ x = 0
/-- Check. Forms 1 and 2 refuse before all have sent, and form 3 also refuses false values outside `C⁺`. -/
def test (τ : ℕ) (B : Board R) (a : Name) (j : p.Party) (v : View) (reply : Tag R) : Run R Prop :=
  match τ with
  | 0 => trueTest C' B a j v (reply + B.2.2 a j)
  | 1 | 2 => if h : ∃ x : View × Job R, Closed C B a j x.1 x.2 then do
      let K : p.Party → R.Weights ← look .tagKeys
      trueTest C' B a j v (excess panel C C' B a j h.choose.1 h.choose.2 reply + trueTag h.choose.2 h.choose.1.chal (tagKey C' h.choose.2.named.tagKey K j))
    else pure False
  | _ => pure (∃ v₀ J, Closed C B a j v₀ J ∧ Verified C' J j v₀ v (excess panel C C' B a j v₀ J reply))

/-! ## Open and Answer -/
/-- `(Δ₁, Δ')`. -/
def gaps (J : Job R) (v : View) : Twin R := (R.upMask (J.base.masked v.chal - v.mask), 1 - J.base.values.passes v.mask)
/-- The sum of the honest responses and of the known terms. -/
def response (J : Job R) (v : View) : Vec 5 Fq := ∑ j ∈ crowd C J, J.noise j + scale v.chal (modq J.fixed.key.1)
def sums (J : Job R) : Run R (Products R) := aid panel C C' J.crew J.named J.nonce J.kit
def «open» (ϑ : ℕ) (M : Notes R) (j : p.Party) (a : Name) (v : View) (J : Job R) : Run R (Twin R) := do
  let u ← sample (unif (Twin R))
  if ϑ = 0 ∧ Done C M J j (.open a v) then do
    let x ← sums panel C C' J; let b : Twin R ← look (.blinds J.kit.1); let s : Twin R × (p.Party → Twin R) ← look (.screens J.kit)
    pure (b * gaps J v - s.1 - x.weigh v - rest panel C C' M J (.open a v) (p.signers J.crew) {j})
  else pure u
/-- The keys of the honest signers less the deposits: the sums toward each signer if `e + a` is zero. -/
def bare (x : Products R) (ξ : p.Party → Twin R) (i : p.Party) : Twin R := (if i ∈ C then 0 else ξ i) - x.screened i
/-- A message of Answer from its values toward the signers and its response. -/
def pack (J : Job R) (y₁ : p.Party → R.Λ .mask) (y₂ : Hid R) : (p.Party → R.Λ .mask) × Hid R :=
  (fun i => if i ∈ p.signers J.crew then y₁ i else 0, fun i => if i ∈ p.signers J.crew then y₂.1 i else 0, y₂.2)
/-- `D` and `e` are true. -/
def Opens (M : Notes R) (J : Job R) (x : Products R) (a : Name) (v : View) (e : Twin R) : Prop :=
  v.mask = J.base.masked v.chal ∧ e.1 = (M.opening panel C C' J.crew J.named x a v).1
/-- `e + a = 0`, for the blind `b`. -/
def Shut₁ (M : Notes R) (J : Job R) (x : Products R) (a : Name) (v : View) (e : Twin R) (b : R.Λ .mask) : Prop :=
  b * (gaps J v).1 + e.1 - (M.opening panel C C' J.crew J.named x a v).1 = 0
/-- `e' + a' = 0`, for the blind `b`. -/
def Shut (M : Notes R) (J : Job R) (x : Products R) (a : Name) (v : View) (e : Twin R) (b : R.Λ .pass) : Prop :=
  b * (gaps J v).2 + e.2 - (M.opening panel C C' J.crew J.named x a v).2 = 0
/-- Forms 0 to 2: all signers wrap and lock. -/
def inner (ϑ : ℕ) (M : Notes R) (j : p.Party) (a : Name) (v : View) (e : Twin R) (J : Job R) (ξ : p.Party → Twin R)
    (u : (p.Party → R.Λ .mask) × Hid R) : Run R ((p.Party → R.Λ .mask) × Hid R) :=
  let l := Label.answer a v e
  if Done C M J j l then do
    let x ← sums panel C C' J
    let r : l.Msg := rest panel C C' M J l (p.signers J.crew) {j}
    if ϑ = 0 then do
      let s : Twin R × (p.Party → Twin R) ← look (.screens J.kit)
      let t (i : p.Party) := s.2 i * (e + s.1) + bare C x ξ i
      pure (pack J (fun i => (t i).1 - r.1 i) (fun i => (t i).2 - r.2.1 i, response C J v - r.2.2))
    else do
      let c₁ : Prop ← (if ϑ = 1 then Shut₁ panel C C' M J x a v e <$> cell (.blind₁ J.kit.1) else pure (Opens panel C C' M J x a v e))
      let c₂ := Shut panel C C' M J x a v e (← cell (.blind₂ J.kit.1))
      pure (pack J (if c₁ then fun i => (bare C x ξ i).1 - r.1 i else u.1)
        (if c₂ then fun i => (bare C x ξ i).2 - r.2.1 i else u.2.1, response C J v - r.2.2))
  else pure (pack J u.1 u.2)
/-- Sets the wrap, and the lock if there is one. -/
def setAt (M : Notes R) (a : Name) (v : View) (e : Twin R) (j : p.Party) (k₁ : R.Λ .mask) (w : p.Party → R.Λ .pass)
    (lock : Option (R.Λ .pass × Vec 5 Fq)) : Notes R :=
  let set := update M.set (.wrap a v e j k₁) (some w)
  { M with set := lock.elim set fun y => update set (.lock a v e j (k₁, y.1)) (some y.2) }
/-- Forms 3 to 5 at the last message: the values before wrap and lock, and what is set once they are noted. In form 3 the hidden values of
the signer apart lie in a cell, in form 4 the last message is uniform there, and form 5 reads the verdict in place of the blind. -/
def closing (ϑ : ℕ) (M : Notes R) (j : p.Party) (a : Name) (v : View) (e : Twin R) (J : Job R) (ξ : p.Party → Twin R)
    (u : (p.Party → R.Λ .mask) × Hid R) : Run R (((p.Party → R.Λ .mask) × Hid R) × (Notes R → Notes R)) := do
  let l := Label.answer a v e; let S := p.signers J.crew; let j₀ := apart C J.crew j
  let x ← sums panel C C' J
  let w ← sample (unif (p.Party → R.Λ .pass))
  let opens := Opens panel C C' M J x a v e
  let k₁ : R.Λ .mask ← (if opens then cell (.key₁ a v e) else pure 0)
  let c₂ : Prop ← (if ϑ = 5 then pure ((J.base.verdict C v).isSome ∧ e.2 = (M.opening panel C C' J.crew J.named x a v).2)
    else if ϑ = 3 ∨ opens then Shut panel C C' M J x a v e <$> cell (.blind₂ J.kit.1) else pure False)
  let k₂ : R.Λ .pass ← (if c₂ ∧ (ϑ = 3 ∨ opens) then cell (.key₂ a v e) else pure 0)
  let t := bare C x (update ξ j₀ (k₁, k₂))
  let y₁ := if opens then fun i => (t i).1 - (rest panel C C' M J l S {j}).1 i else u.1
  let whole (r : l.Msg) : Hid R := (fun i => (t i).2 - r.2.1 i, response C J v - r.2.2)
  if ϑ = 3 ∧ j ≠ j₀ then do
    let ι : Hid R ← cell (.inner a v e)
    let h := whole (rest panel C C' M J l S {j, j₀}) - ι
    pure (pack J y₁ (if c₂ then h.1 else u.2.1, h.2), fun M => if opens then setAt M a v e j₀ k₁
      (fun i => if i ∈ S then (M.sent l j₀).2.1 i - ι.1 i else ι.1 i) (if c₂ then some (k₂, (M.sent l j₀).2.2 - ι.2) else none) else M)
  else pure (pack J y₁ u.2, fun M => let h := whole (rest panel C C' M J l S {j₀}); if opens then setAt M a v e j₀ k₁
    (if c₂ then fun i => if i ∈ S then (M.sent l j₀).2.1 i - h.1 i else w i else w) (if c₂ then some (k₂, (M.sent l j₀).2.2 - h.2) else none) else M)
def answer (ϑ : ℕ) (M : Notes R) (j : p.Party) (a : Name) (v : View) (e : Twin R) (J : Job R) :
    Run R (((p.Party → R.Λ .mask) × Hid R) × Notes R) := do
  let l := Label.answer a v e
  let ξ : p.Party → Twin R ← look (.keys a v e)
  let u ← sample (unif l.Msg)
  if ϑ ≤ 2 then do
    let y ← inner panel C C' ϑ M j a v e J ξ u
    pure (← cover J.crew (ξ j) j l y, noted M j l y)
  else do
    let y ← (if Done C M J j l then closing panel C C' ϑ M j a v e J ξ u else pure (pack J u.1 u.2, id))
    let out ← (if j = apart C J.crew j then pure y.1 else cover J.crew (ξ j) j l y.1)
    pure (out, y.2 (noted M j l y.1))

/-- The middle boards. -/
def mid (τ ϑ : ℕ) : Side R := side panel C fun
  | .fix .., B => pure ((), B.2)
  | .hash z, B => (·, B.2) <$> (B.2.1.set z).elim (look (.hash z)) pure
  | .give j y _, B => (fun d => (d j, B.2)) <$> deposit y
  | .test a j v reply, B => (·, B.2) <$> test panel C C' τ B a j v reply
  | .send j (.top a msg) J, (_, M, kept) => (fun y => (y, noted M j (.top a msg) y, kept)) <$> sample (top panel C C' M j a msg J)
  | .send j (.stage a s v) J, (_, M, kept) => (fun y => ((Label.stage a s v).shown j y, noted M j _ y, keep kept j (.stage a s v) y)) <$>
      stage panel C C' τ M j a s v J
  | .send j (.open a v) J, (_, M, kept) => (fun y => (y, noted M j (.open a v) y, kept)) <$> «open» panel C C' ϑ M j a v J
  | .send j (.answer a v e) J, (_, M, kept) => (fun y => (y.1, y.2, kept)) <$> answer panel C C' ϑ M j a v e J

/-! ## The steps -/
variable (R) (ε : ℝ)
def isHash : Bytes ⊕ Post R → Bool | .inr (.hash _) => true | _ => false
def isGuess : Bytes ⊕ Post R → Bool | .inr (.test ..) | .inr (.send _ (.answer ..) _) => true | _ => false
def Exact (k k' : Side R) : Prop := ∀ D, win k D ≤ win k' D
def Within (o : Bytes ⊕ Post R → Bool) (k k' : Side R) : Prop := ∀ D n, Law.Calls o D n → win k D ≤ win k' D + n * .ofReal ε
variable {R}
def Pads : Prop := ∀ D : Caller R Prop, Pr (run (realBoard panel C C') D) ≤ (win (padSide panel C C') D).toReal
def Hands : Prop := Exact R (padSide panel C C') (mid panel C C' 0 0)
def Tags : Prop := Within R ε (isGuess R) (mid panel C C' 0 0) (mid panel C C' 1 0) ∧ Exact R (mid panel C C' 1 0) (mid panel C C' 2 0) ∧
  Within R ε (isGuess R) (mid panel C C' 2 0) (mid panel C C' 3 0)
def Screens : Prop := Exact R (mid panel C C' 3 0) (mid panel C C' 3 1) ∧ Within R ε (isGuess R) (mid panel C C' 3 1) (mid panel C C' 3 2)
def Locks : Prop := Within R ε (isHash R) (mid panel C C' 3 2) (mid panel C C' 3 3) ∧ Exact R (mid panel C C' 3 3) (mid panel C C' 3 4)
def Last : Prop := Within R ε (isGuess R) (mid panel C C' 3 4) (mid panel C C' 3 5) ∧
  ∀ D : Caller R Prop, (win (mid panel C C' 3 5) D).toReal ≤ Pr (run (lockBoard panel C C') D)

end MoulinCores.Wire.First.Mid

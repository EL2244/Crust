import MoulinTables.Statement.Claims
import Common.KeyOnly.Statement.Unguarded

/-! # The hybrid games and the steps between them

From the late game on, all is written for any *form* of the test. A state `none` means that the run is lost. -/
noncomputable section
namespace MoulinTables
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal bits smoothFactor Good)
open scoped ENNReal

/-! ## Forms, calls and rules -/
/-- What the late games read of a form: what a nonce and a kit show, the public rate and the true chance of a pass given `D`. -/
structure Form where
  row : Row
  (Named₁ Cover Named₂ Face M : Type) [fin : Fintype M] [some : Nonempty M] [cover : Inhabited Cover] [face : Inhabited Face]
  (coverLaw : Named₁ → PMF Cover) (faceLaw : Named₂ → PMF Face)
  rate : Cover → Face → Chal → M → ℝ
  /-- The key, the nonce, the public values, the challenge and `D`. -/
  chance : Pair → Pair → Cover → Face → Chal → M → ℝ≥0∞
  (Small₁ : Cover → Chal → Prop) (Small₂ : Face → Prop) (widest : ℝ)
attribute [instance] Form.fin Form.some Form.cover Form.face
structure Form.Ok (F : Form) : Prop where
  wide : F.widest ≤ F.row.mostWide
  small₁ : ∀ v c, Fit c → (F.coverLaw v).toOuterMeasure {r | ¬ F.Small₁ r c} ≤ .ofReal (bits 340)
  small₂ : ∀ v, (F.faceLaw v).toOuterMeasure {φ | ¬ F.Small₂ φ} ≤ .ofReal (bits 340)
  verdict : ∀ s x r φ c D, Fit c → ShortShift (shift c s) → F.Small₁ r c → F.Small₂ φ →
    let rate := F.rate r φ c D; let θ := logRatio F.row (shift c s) x; let ε := bits F.row.testBits; let b := (F.chance s x r φ c D).toReal
    F.chance s x r φ c D ≤ 1 ∧ (Real.exp (-F.row.level - F.widest) ≤ rate ∧ rate ≤ Real.exp (-F.row.level)) ∧
    (-F.row.farEnd F.widest ≤ θ → b ≤ rate * Real.exp θ * (1 + ε) ∧ (θ ≤ F.row.level - bits 15 → rate * Real.exp θ * (1 - ε) ≤ b) ∧
      (F.row.level - bits 15 ≤ θ → θ ≤ F.row.topEnd → rate * Real.exp (F.row.level - bits 14) * (1 - ε) ≤ b))

/-- What the late games read of a Commit: the known offsets, the deviations of the summed noise, and a test of the form's own. -/
structure Moves where (offset : Vec 5 ℝ × Vec 6 ℝ) (dev : Vec 5 ℝ × Vec 6 ℝ) (fit : Prop)
namespace Moves
variable (v : Moves) (r : Row)
def Wide : Prop := (∀ i, 0 ≤ v.dev.1 i ∧ r.smooth₁ + 32 * 1183 ^ 2 ≤ v.dev.1 i ^ 2) ∧ ∀ i, 0 ≤ v.dev.2 i ∧ r.smooth₂ + 1200 ^ 2 ≤ v.dev.2 i ^ 2
def response : PMF Pair := do
  let x ← r.table
  indep₂ (fun i => gauss (v.dev.1 i) (r.step₁ * x.1 i + v.offset.1 i)) fun i => gauss (v.dev.2 i) (r.step₂ * x.2 i + v.offset.2 i)
/-- The rest of the summed noise, once the variances `V_s` are taken out. -/
def rest (z : Pair) : PMF Pair :=
  indep₂ (fun i => gauss √(v.dev.1 i ^ 2 - r.smooth₁) (z.1 i)) fun i => gauss √(v.dev.2 i ^ 2 - r.smooth₂) (z.2 i)
end Moves

variable (F : Form) (p : Profile)
inductive Use
  | key | nonce (a : Name) (v : F.Named₁) | kit (κ : Name) (v : F.Named₂) | coin (n : Name) | commit (a : Name) (v : Moves)
  | plus (κ : Toss) (l : Listing p) (i : ℕ) | complete (l : Listing p) | mask (a κ : Name) (c : Chal) | verdict (a κ : Name) (c : Chal) (D : F.M)
variable {F p} in
abbrev Use.Reply : Use F p → Type
  | key => Option Public | nonce .. => F.Cover | kit .. => F.Face | coin _ => Unit | commit .. => Vec 5 Fq × Vec 6 Fq | plus .. => Plus
  | complete _ => Toss | mask .. => F.M | verdict .. => Option (Vec 5 Fq)
variable {F p} in
def Use.refuse : (x : Use F p) → x.Reply
  | key | verdict .. => none | nonce .. | kit .. => default | coin _ => () | commit .. | plus .. | complete _ => 0 | mask .. => Classical.arbitrary _
/-- A complete list: the picks at its positions, the number of verdicts so far and the position that passed. -/
structure Entry where (list : Listing p) (picks : List (Option Chal)) (asked : ℕ := 0) (passed : Option ℕ := none)
/-- The record of the calls and replies, with the table of `H₊`. -/
structure Seen where
  keyed : Prop := False
  covers : Name → Option F.Cover := fun _ => none
  faces : Name → Option F.Face := fun _ => none
  coins : Set Name := ∅
  commits : Name → Option (Moves × Vec 5 Fq × Vec 6 Fq) := fun _ => none
  (tries calls : ℕ := 0)
  lists : Name → Option (Entry p) := fun _ => none
  /-- The latest complete list that names a kit, and the position there. -/
  home : Name → Option (Name × ℕ) := fun _ => none
  masks : Name → Option (Name × Chal × F.M) := fun _ => none
  shifts : Toss × Listing p × ℕ → Option Plus := fun _ => none
/-- The caps on commitments and on all calls. -/
structure Counts where (tries calls : ℕ)
/-- The shift and the pick at each position of a list. -/
abbrev Drawn := List (Plus × Option Chal)
variable {F p}
namespace Seen
variable (s : Seen F p)
/-- The kit `κ` stands beside the attempt `a` at position `i` of its latest list, which has the entry `e`. -/
def At (a κ : Name) (e : Entry p) (i : ℕ) : Prop :=
  s.home κ = some (e.list.coin, i) ∧ s.lists e.list.coin = some e ∧ ∃ x ∈ e.list.positions[i]?, x.attempt = a ∧ x.kit = κ
/-- The rules of use, for at most `Q` commitments. -/
def Rules (Q : ℕ) : Use F p → Prop
  | .nonce a _ => s.covers a = none
  | .kit κ _ => s.faces κ = none
  | .coin n => n ∉ s.coins
  | .commit a v => s.covers a ≠ none ∧ s.commits a = none ∧ s.tries < Q ∧ v.fit ∧ v.Wide F.row
  | .complete l => l.coin ∈ s.coins ∧ s.lists l.coin = none ∧ l.positions.length ≤ 16 ∧ l.items.Nodup ∧ ∀ x ∈ l.positions,
      s.commits x.attempt ≠ none ∧ s.faces x.kit ≠ none ∧ s.masks x.kit = none ∧
      ∀ n e i y, s.lists n = some e → e.list.positions[i]? = some y → y.attempt = x.attempt ∨ y.kit = x.kit → ∃ i' < i, e.passed = some i'
  | .mask a κ c => Fit c ∧ s.masks κ = none ∧ ∃ e i, s.At a κ e i
  | .verdict a κ c D => s.masks κ = some (a, c, D) ∧ ∃ e, s.At a κ e e.asked ∧ e.passed = none ∧ e.picks[e.asked]? = some (some c)
  | _ => True
def Allows (N : Counts) (x : Use F p) : Prop := s.Rules N.tries x ∧ s.calls < N.calls
/-- The record after a call, apart from the count of calls. The values `o` are read when a list is complete. -/
def after : (x : Use F p) → x.Reply → Drawn → Seen F p
  | .key, _, _ => { s with keyed := True }
  | .nonce a _, r, _ => { s with covers := update s.covers a (some r) }
  | .kit κ _, φ, _ => { s with faces := update s.faces κ (some φ) }
  | .coin n, _, _ => { s with coins := insert n s.coins }
  | .commit a v, r, _ => { s with commits := update s.commits a (some (v, r)), tries := s.tries + 1 }
  | .plus κ l i, y, _ => { s with shifts := update s.shifts (κ, l, i) (some y) }
  | .complete l, κ, o => { s with
      lists := update s.lists l.coin (some { list := l, picks := o.map (·.2) })
      home := fun k => ((l.positions.map (·.kit)).idxOf? k).elim (s.home k) fun i => some (l.coin, i)
      shifts := fun z => if z.1 = κ ∧ z.2.1 = l then (o[z.2.2]?.map (·.1)).or (s.shifts z) else s.shifts z }
  | .mask a κ c, D, _ => { s with masks := update s.masks κ (some (a, c, D)) }
  | .verdict _ κ .., z, _ => { s with
      lists := fun n => if (s.home κ).map (·.1) = some n then
        (s.lists n).map (fun e => { e with asked := e.asked + 1, passed := z.map fun _ => e.asked }) else s.lists n }
def note (x : Use F p) (r : x.Reply) (o : Drawn := []) : Seen F p := { s.after x r o with calls := s.calls + 1 }
/-- The coin was guessed: `H₊` was called on it with this list. -/
def Guessed (κ : Toss) (l : Listing p) : Prop := ∃ i, s.shifts (κ, l, i) ≠ none
/-- A call of `H₊`. -/
def plus (κ : Toss) (l : Listing p) (i : ℕ) : PMF Plus := (s.shifts (κ, l, i)).elim (unif Plus) pure
def cover (a : Name) : F.Cover := (s.covers a).getD default
def face (κ : Name) : F.Face := (s.faces κ).getD default
def commit (a : Name) : Moves × Vec 5 Fq × Vec 6 Fq := (s.commits a).getD (⟨0, 0, False⟩, 0)
/-- From the smoothed value to the reply: the response on the coset of `Ω + c t`, less the sum that Commit showed. -/
def finish (k : Public) (a : Name) (c : Chal) : Option Pair → PMF (Option (Vec 5 Fq))
  | none => pure none
  | some z => let y := s.commit a
    (fun Z => some (modq Z.1 - y.2.1)) <$> given (y.1.rest F.row z) (image k.1.2 · = y.2.2 + k.1.2.app y.2.1 + scale c k.2)
end Seen
/-- A host that loses at a call outside the rules. -/
def guarded {Q τ : Type} {R : Q → Type} (ok : Q → τ → Prop) (no : (x : Q) → R x) (h : (x : Q) → τ → PMF (R x × Option τ)) (x : Q) :
    Option τ → PMF (R x × Option τ)
  | none => pure (no x, none)
  | some s => if ok x s then h x s else pure (no x, none)
/-- A reply with the values that the hash takes. -/
abbrev Use.Shown (x : Use F p) : Type := x.Reply × Writes

/-! ## The late game -/
variable (N : Counts) (ball : Seed → Out) (k : Public)
/-- The pick from 16 values of the hash. -/
def pickOf (o : Fin 16 → Out) : Option Chal := firstAdmitted fun j => sampleInBall (ball fun i => o j (i.castLE (by norm_num)))
/-- The values at the candidates of a position. -/
def opened (A : Mat) (l : Listing p) (x : Position) (y : Plus) (o : Fin 16 → Out) : Bytes × Opened :=
  (l.msg, List.ofFn fun j => (p.candidate A x.commit y j, o j))
/-- Fresh shifts and values at all positions. -/
def openAll (A : Mat) (l : Listing p) : List Position → PMF (Writes × Drawn)
  | [] => pure ([], [])
  | x :: rest => do
    let y ← unif Plus; let o ← unif (Fin 16 → Out); let w ← openAll A l rest
    pure (opened A l x y o :: w.1, (y, pickOf ball o) :: w.2)
/-- A test gives `none` for a refusal, and a smoothed value for a pass. -/
abbrev Test (F : Form) := F.Cover → F.Face → Chal → F.M → Moves → PMF (Option Pair)
/-- All replies are drawn from public values, but for the test. -/
def lateAnswer (test : Test F) : (x : Use F p) → Seen F p → PMF (x.Shown × Option (Seen F p)) := fun x s =>
  let plain (r : PMF x.Reply) : PMF (x.Shown × Option (Seen F p)) := (fun r => ((r, []), some (s.note x r))) <$> r
  match x, plain with
  | .key, plain => plain (pure (some k))
  | .nonce _ v, plain => plain (F.coverLaw v)
  | .kit _ v, plain => plain (F.faceLaw v)
  | .coin _, plain => plain (pure ())
  | .commit .., plain => plain do let e ← unif (Vec 5 Fq); let Ω ← unif (Vec 6 Fq); pure (e, Ω - k.1.2.app e)
  | .plus κ l i, plain => plain (s.plus κ l i)
  | .complete l, _ => do
    let κ ← unif Toss
    if s.Guessed κ l then pure ((κ, []), none) else
      (fun w => ((κ, w.1), some (s.note (.complete l) κ w.2))) <$> openAll ball k.1.2 l l.positions
  | .mask .., plain => plain (unif F.M)
  | .verdict a κ c D, plain => plain do s.finish k a c (← test (s.cover a) (s.face κ) c D (s.commit a).1)
def late (test : Test F) := guarded (fun x (s : Seen F p) => s.Allows N x) (fun x => (x.refuse, [])) (lateAnswer ball k test)
/-- One true test on a fresh nonce. The first part marks the far end. -/
def trueTest (F : Form) (s : Pair) (r : F.Cover) (φ : F.Face) (c : Chal) (D : F.M) (v : Moves) : PMF (Prop × Option Pair) := do
  let x ← F.row.table; let far := logRatio F.row (shift c s) x < -F.row.farEnd F.widest
  if ← biased (F.chance s x r φ c D) then (fun z => (far, some (z + shift c s))) <$> smoothed F.row v.offset x else pure (far, none)
def keyed (F : Form) (s : Pair) : Test F := fun r φ c D v => Prod.snd <$> trueTest F s r φ c D v
/-- The test by a coin. -/
def coinTest (F : Form) : Test F := fun r φ c D v => do
  if ← biased (.ofReal (F.rate r φ c D)) then do some <$> smoothed F.row v.offset (← F.row.table) else pure none

/-! ## The early game -/
variable (F p) in
/-- The record, the values of each committed attempt, and for a kit at a live position its attempt, challenge, `D` and outcome. -/
structure Early where
  seen : Seen F p := {}
  values : Name → Fin 16 → Out := 0
  plans : Name → Option (Name × Chal × F.M × Option Pair) := fun _ => none
/-- The walk along a complete list. If `strict` holds, a live position with a large known error loses. -/
def earlyWalk (test : Test F) (strict : Prop) (s : Early F p) (l : Listing p) : List Position → Bool →
    (Name → Option (Name × Chal × F.M × Option Pair)) → PMF (Option (Writes × Drawn × (Name → Option (Name × Chal × F.M × Option Pair))))
  | [], _, plans => pure (some ([], [], plans))
  | x :: rest, live, plans => do
    let y ← unif Plus; let o ← if live then pure (s.values x.attempt) else unif (Fin 16 → Out)
    let go (live : Bool) plans := Option.map (fun w => (opened k.1.2 l x y o :: w.1, (y, pickOf ball o) :: w.2.1, w.2.2)) <$>
      earlyWalk test strict s l rest live plans
    (if live then pickOf ball o else none).elim (go false plans) fun c =>
      let r := s.seen.cover x.attempt; let φ := s.seen.face x.kit
      if strict ∧ ¬ (F.Small₁ r c ∧ F.Small₂ φ) then pure none else do
        let D ← unif F.M; let z ← test r φ c D (s.seen.commit x.attempt).1
        go z.isNone (update plans x.kit (some (x.attempt, c, D, z)))
def earlyAnswer (test : Test F) (strict : Prop) : (x : Use F p) → Early F p → PMF (x.Shown × Option (Early F p))
  | .commit a v, s => do
    let o ← unif (Fin 16 → Out); let r ← lateAnswer ball k test (.commit a v) s.seen
    pure (r.1, r.2.map fun t => { s with seen := t, values := update s.values a o })
  | .complete l, s => do
    let κ ← unif Toss
    if s.seen.Guessed κ l then pure ((κ, []), none) else
      (fun | none => ((κ, []), none) | some w => ((κ, w.1), some { s with seen := s.seen.note (.complete l) κ w.2.1, plans := w.2.2 })) <$>
        earlyWalk ball k test strict s l l.positions true s.plans
  | .mask a κ c, s => (fun D => let D := (s.plans κ).elim D fun π => if π.1 = a ∧ π.2.1 = c then π.2.2.1 else D
      ((D, []), some { s with seen := s.seen.note (.mask a κ c) D })) <$> unif F.M
  | .verdict a κ c D, s => (fun z => ((z, []), some { s with seen := s.seen.note (.verdict a κ c D) z })) <$>
      s.seen.finish k a c ((s.plans κ).bind (·.2.2.2))
  | x, s => (fun r => (r.1, r.2.map fun t => { s with seen := t })) <$> lateAnswer ball k test x s.seen
def early (test : Test F) (strict : Prop) :=
  guarded (fun x (s : Early F p) => s.seen.Allows N x) (fun x => (x.refuse, [])) (earlyAnswer ball k test strict)

/-! ## The simulator, for any form -/
variable (F p) in
structure Blind where
  covers : Name → F.Cover := default
  faces : Name → F.Face := default
  ahead : Name → Ahead := fun _ => {}
  plans : Name → Option (Name × Chal × F.M × Bool) := fun _ => none
  shifts : Toss × Listing p × ℕ → Option Plus := fun _ => none
def blindWalk (A : Mat) (l : Listing p) (κ : Toss) : List Position → ℕ → Bool → Blind F p → PMF (Writes × Blind F p)
  | [], _, _, s => pure ([], s)
  | x :: rest, i, live, s => do
    let r ← lookUp s.shifts (κ, l, i); let h := s.ahead x.attempt
    let o ← if live then pure h.values else unif (Fin 16 → Out)
    let D ← unif F.M; let b ← biased (.ofReal (F.rate (s.covers x.attempt) (s.faces x.kit) (h.chal.getD 0) D))
    let tested := live && h.chal.isSome
    let plans := if tested then update s.plans x.kit (some (x.attempt, h.chal.getD 0, D, b)) else s.plans
    let w ← blindWalk A l κ rest (i + 1) (tested && !b) { s with shifts := r.2, plans }
    pure (opened A l x r.1 o :: w.1, w.2)
def blind : (x : Use F p) → Blind F p → PMF (x.Shown × Blind F p)
  | .key, s => pure ((some k, []), s)
  | .nonce a v, s => (fun r => ((r, []), { s with covers := update s.covers a r })) <$> F.coverLaw v
  | .kit κ v, s => (fun φ => ((φ, []), { s with faces := update s.faces κ φ })) <$> F.faceLaw v
  | .coin _, s => pure (((), []), s)
  | .commit a v, s => do
    let o ← unif (Fin 16 → Out); let e ← unif (Vec 5 Fq); let z ← v.response F.row; let Ω ← unif (Vec 6 Fq)
    let Ω := (pickOf ball o).elim Ω fun c => image k.1.2 z - scale c k.2
    pure (((e, Ω - k.1.2.app e), []), { s with ahead := update s.ahead a ⟨o, pickOf ball o, modq z.1 - e⟩ })
  | .plus κ l i, s => (fun r => ((r.1, []), { s with shifts := r.2 })) <$> lookUp s.shifts (κ, l, i)
  | .complete l, s => do let κ ← unif Toss; (fun w => ((κ, w.1), w.2)) <$> blindWalk k.1.2 l κ (l.positions.take 16) 0 true s
  | .mask a κ c, s => (fun D => (((s.plans κ).elim D fun π => if π.1 = a ∧ π.2.1 = c then π.2.2.1 else D, []), s)) <$> unif F.M
  | .verdict a κ _ _, s => pure (((s.plans κ).bind fun π => if π.2.2.2 then some (s.ahead a).response else none, []), s)

/-! ## The steps for any form -/
/-- A run of a host that can lose. The event asks that the run is not lost. -/
abbrev kept {Q τ : Type} {R : Q → Type} (h : (x : Q) → Option τ → PMF (R x × Option τ)) (s : τ) : Run R Prop :=
  ⟨_, h, some s, fun r => r.1 ∧ r.2 ≠ none⟩
/-- A short key that passes its test, under a matrix with even cosets and spread candidates. -/
def GoodKey (key : Key) : Prop := Good key.1.2 ∧ Spread key.1.2 ∧ size key.2.1 ≤ 4 ∧ size key.2.2 ≤ 4 ∧ KeyTest key.2
/-- Under this function on seeds, the mean excess of a pick from fresh values is near that of Lemma 6. -/
def GoodBall (s : Pair) (ball : Seed → Out) : Prop :=
  mean (unif (Fin 16 → Out)) (fun o => .ofReal ((pickOf ball o).elim 0 fun c => excess (shift c s))) ≤ .ofReal (1.004 * bits 61.4)
/-- The bound on the moment of one test at the excess `ξ`. -/
def Row.weight (r : Row) (ξ : ℝ) : ℝ :=
  let ε := bits r.testBits + bits 52 + 2 * bits 68.1 + bits 100; let rate := Real.exp (-r.level)
  1 + 256 * (1.005 * rate * (2 * ξ / 256 + bits 68.1 + 256 * ε ^ 2 * (1 + rate / (2 * (1 - rate)))))

/-- The values, `D` and the outcome of the one live position of an attempt may be drawn early. It is exact. -/
def StepEarly : Prop := ∀ (F : Form) (p : Profile) (N : Counts) ball k (test : Test F),
  Bounded (kept (late (p := p) N ball k test) {}) (kept (early N ball k test False) {}) fun y => y
/-- Large known errors. -/
def StepSmall : Prop := ∀ (F : Form) (p : Profile) (N : Counts) ball k (test : Test F), F.Ok →
  Bounded (kept (early (p := p) N ball k test False) {}) (kept (early N ball k test True) {}) fun y => y + N.calls * bits 340
/-- One test. -/
def OneTest : Prop := ∀ (F : Form) (s : Pair) r φ c D (v : Moves), F.Ok → Fit c → ShortShift (shift c s) → F.Small₁ r c → F.Small₂ φ →
  (trueTest F s r φ c D v).toOuterMeasure {y | y.1} ≤ .ofReal (bits F.row.farBits) ∧
  ∑' y, trueTest F s r φ c D v (False, y) ^ (256 : ℝ) / coinTest F r φ c D v y ^ (255 : ℝ) ≤ .ofReal (F.row.weight (excess (shift c s)))
/-- Hops 5 and 6. -/
def StepTilt : Prop := ∀ (F : Form) (p : Profile) (N : Counts) ball (key : Key), F.Ok → GoodKey key → GoodBall key.2 ball →
  Bounded (kept (early (p := p) N ball key.pub (keyed F key.2) True) {}) (kept (early N ball key.pub (coinTest F) True) {})
    fun y => N.tries * bits F.row.farBits + Real.exp (N.tries * F.row.loss) * y ^ (1 - 1 / 256 : ℝ)
/-- Hop 7. -/
def StepSwap : Prop := ∀ (F : Form) (p : Profile) (N : Counts) ball (k : Public), Good k.1.2 →
  Bounded (kept (early (p := p) N ball k (coinTest F) True) {}) ⟨_, blind ball k, {}, (·.1)⟩ fun y => smoothFactor ^ (2 * N.tries) * y
/-- Most functions on seeds are good. -/
def MostBalls : Prop := ∀ s : Pair, size s.1 ≤ 4 → size s.2 ≤ 4 → KeyTest s →
  (unif (Seed → Out)).toOuterMeasure {ball | ¬ GoodBall s ball} ≤ .ofReal (bits 300)
/-- `Common.KeyOnly.Ordinary`, where the simulation is close for most pairs of a key and a function on seeds. -/
def OrdinaryBall : Prop := ∀ (S : Signer) (C : Caps) (χ : PMF Pair) (good : Key → (Seed → Out) → Prop) (stages : List Stage) (δ y : ℝ)
  (A : Forger S) (v : Gains) (n w : ℕ), (∀ s ∈ stages, s.Ok) → S.key = ideal χ →
  (∀ ball k, good k ball → Bounded ⟨_, detached S C ball k, (S.start, 0), fun r => r.1 ∧ S.valid r.2.1⟩
    ⟨_, fun x s => fixed ball (S.sim k.pub x s), S.simStart, fun r => r.1⟩ (chain stages)) →
  0 ≤ δ → (∀ k, (unif (Seed → Out)).toOuterMeasure {ball | ¬ good k ball} ≤ .ofReal δ) →
  0 ≤ C.ε → Light S w → Sends Sum.isLeft (fun _ : Unit => A) n → v.Bounds Sum.isLeft (fun _ : Unit => A) → 0 < y →
  World.rom.nma true χ 55 (toNma S A) + v.collide 1 (n * (4 * w) + 3) (1 / 2 ^ 512) + 1 / 2 ^ 512 ≤ y →
  let n' := ((C.m + 2) * w + 7) * (n + 2)
  Near (Pr (KeyOnly.game S C A)) (chain stages y + δ) (v.freshX 1 n' C.Q C.ε) (v.freshE 1 n' C.Q C.ε)

end MoulinTables

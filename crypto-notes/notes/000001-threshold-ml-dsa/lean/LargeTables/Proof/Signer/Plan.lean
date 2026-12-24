import LargeTables.Statement.Claims
import MoulinTables.Proof.Plan

/-! # The hybrid games and the steps between them

The late games of Frazil (`MoulinTables`), for the coin of the profile and for a form with the error 2^-40.4 and the far end 2^-166. A state none means that the run is lost. -/
noncomputable section
namespace LargeTables.Signer
open Common Common.KeyOnly Finset Function Classical MoulinTables
open MoulinCores (Chal bits smoothFactor Good)
open scoped ENNReal

/-! ## Forms, calls and rules -/
/-- What the steps read of a form. No error is known, so no test on it fails. -/
structure Fine (F : Form) : Prop where
  wide : F.widest ≤ F.row.mostWide
  small : (∀ r c, F.Small₁ r c) ∧ ∀ φ, F.Small₂ φ
  far : ∀ ν, ShortShift ν → F.row.table.toOuterMeasure {x | logRatio F.row ν x < -F.row.farEnd F.widest} ≤ .ofReal (bits 166)
  verdict : ∀ s x r φ c D, Fit c → ShortShift (shift c s) →
    let rate := F.rate r φ c D; let θ := logRatio F.row (shift c s) x; let ε := bits 40.4; let b := (F.chance s x r φ c D).toReal
    F.chance s x r φ c D ≤ 1 ∧ (Real.exp (-F.row.level - F.widest) ≤ rate ∧ rate ≤ Real.exp (-F.row.level)) ∧
    (-F.row.farEnd F.widest ≤ θ → b ≤ rate * Real.exp θ * (1 + ε) ∧ (θ ≤ F.row.level - bits 15 → rate * Real.exp θ * (1 - ε) ≤ b) ∧
      (F.row.level - bits 15 ≤ θ → θ ≤ F.row.topEnd → rate * Real.exp (F.row.level - bits 14) * (1 - ε) ≤ b))
/-- The loss for one attempt. -/
def lossOf (r : Row) : ℝ :=
  let ε := bits 40.4 + bits 52 + 2 * bits 68.1 + bits 100; let rate := Real.exp (-r.level)
  1.01 * rate * (2 * bits 61.4 / 256 + bits 68.1 + 256 * ε ^ 2 * (1 + rate / (2 * (1 - rate))))
/-- The bound on the moment of one test at the excess ξ. -/
def weightOf (r : Row) (ξ : ℝ) : ℝ :=
  let ε := bits 40.4 + bits 52 + 2 * bits 68.1 + bits 100; let rate := Real.exp (-r.level)
  1 + 256 * (1.005 * rate * (2 * ξ / 256 + bits 68.1 + 256 * ε ^ 2 * (1 + rate / (2 * (1 - rate)))))

variable (F : Form) (p : Profile)
inductive Use
  | key | nonce (a : Name) (v : F.Named₁) | kit (κ : Name) (v : F.Named₂) | coin (n : Name) | commit (a : Name) (v : Moves)
  | plus (κ : p.Toss) (l : Listing p) (i : ℕ) | complete (l : Listing p) | mask (a κ : Name) (c : Chal) | verdict (a κ : Name) (c : Chal) (D : F.M)
variable {F p} in
abbrev Use.Reply : Use F p → Type
  | key => Option Public | nonce .. => F.Cover | kit .. => F.Face | coin _ => Unit | commit .. => Vec 5 Fq × Vec 6 Fq | plus .. => Plus
  | complete _ => p.Toss | mask .. => F.M | verdict .. => Option (Vec 5 Fq)
variable {F p} in
def Use.refuse : (x : Use F p) → x.Reply
  | key | verdict .. => none | nonce .. | kit .. | complete _ => default | coin _ => () | commit .. | plus .. => 0 | mask .. => Classical.arbitrary _
/-- The record of the calls and replies, with the table of `H₊`. -/
structure Seen where
  keyed : Prop := False
  covers : Name → Option F.Cover := fun _ => none
  faces : Name → Option F.Face := fun _ => none
  coins : Set Name := ∅
  commits : Name → Option (Moves × Vec 5 Fq × Vec 6 Fq) := fun _ => none
  (tries calls : ℕ := 0)
  lists : Name → Option (Entry p.base) := fun _ => none
  /-- The latest complete list that names a kit, and the position there. -/
  home : Name → Option (Name × ℕ) := fun _ => none
  masks : Name → Option (Name × Chal × F.M) := fun _ => none
  shifts : p.Toss × Listing p × ℕ → Option Plus := fun _ => none
variable {F p}
namespace Seen
variable (s : Seen F p)
/-- The kit `κ` stands beside the attempt `a` at position `i` of its latest list, which has the entry `e`. -/
def At (a κ : Name) (e : Entry p.base) (i : ℕ) : Prop :=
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
def Guessed (κ : p.Toss) (l : Listing p) : Prop := ∃ i, s.shifts (κ, l, i) ≠ none
/-- A call of `H₊`. -/
def plus (κ : p.Toss) (l : Listing p) (i : ℕ) : PMF Plus := (s.shifts (κ, l, i)).elim (unif Plus) pure
def cover (a : Name) : F.Cover := (s.covers a).getD default
def face (κ : Name) : F.Face := (s.faces κ).getD default
def commit (a : Name) : Moves × Vec 5 Fq × Vec 6 Fq := (s.commits a).getD (⟨0, 0, False⟩, 0)
/-- From the smoothed value to the reply: the response on the coset of `Ω + c t`, less the sum that Commit showed. -/
def finish (k : Public) (a : Name) (c : Chal) : Option Pair → PMF (Option (Vec 5 Fq))
  | none => pure none
  | some z => let y := s.commit a
    (fun Z => some (modq Z.1 - y.2.1)) <$> given (y.1.rest F.row z) (image k.1.2 · = y.2.2 + k.1.2.app y.2.1 + scale c k.2)
end Seen
/-- A reply with the values that the hash takes. -/
abbrev Use.Shown (x : Use F p) : Type := x.Reply × Writes

/-! ## The late game -/
variable (N : Counts) (ball : Seed → Out) (k : Public)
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
    let κ ← unif p.Toss
    if s.Guessed κ l then pure ((κ, []), none) else
      (fun w => ((κ, w.1), some (s.note (.complete l) κ w.2))) <$> openAll ball k.1.2 l l.positions
  | .mask .., plain => plain (unif F.M)
  | .verdict a κ c D, plain => plain do s.finish k a c (← test (s.cover a) (s.face κ) c D (s.commit a).1)
def late (test : Test F) := guarded (fun x (s : Seen F p) => s.Allows N x) (fun x => (x.refuse, [])) (lateAnswer ball k test)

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
    let κ ← unif p.Toss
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
  shifts : p.Toss × Listing p × ℕ → Option Plus := fun _ => none
def blindWalk (A : Mat) (l : Listing p) (κ : p.Toss) : List Position → ℕ → Bool → Blind F p → PMF (Writes × Blind F p)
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
  | .complete l, s => do let κ ← unif p.Toss; (fun w => ((κ, w.1), w.2)) <$> blindWalk k.1.2 l κ (l.positions.take 16) 0 true s
  | .mask a κ c, s => (fun D => (((s.plans κ).elim D fun π => if π.1 = a ∧ π.2.1 = c then π.2.2.1 else D, []), s)) <$> unif F.M
  | .verdict a κ _ _, s => pure (((s.plans κ).bind fun π => if π.2.2.2 then some (s.ahead a).response else none, []), s)

/-! ## The steps for any form -/
/-- The values, D and the outcome of the one live position of an attempt may be drawn early. It is exact. -/
def StepEarly : Prop := ∀ (F : Form) (p : Profile) (N : Counts) ball k (test : Test F),
  Bounded (kept (late (p := p) N ball k test) {}) (kept (early N ball k test False) {}) fun y => y
/-- The test on known errors never fails. -/
def StepSmall : Prop := ∀ (F : Form) (p : Profile) (N : Counts) ball k (test : Test F), Fine F →
  Bounded (kept (early (p := p) N ball k test False) {}) (kept (early N ball k test True) {}) fun y => y
/-- One test. -/
def OneTest : Prop := ∀ (F : Form) (s : Pair) r φ c D (v : Moves), Fine F → Fit c → ShortShift (shift c s) →
  (trueTest F s r φ c D v).toOuterMeasure {y | y.1} ≤ .ofReal (bits 166) ∧
  ∑' y, trueTest F s r φ c D v (False, y) ^ (256 : ℝ) / coinTest F r φ c D v y ^ (255 : ℝ) ≤ .ofReal (weightOf F.row (excess (shift c s)))
/-- Hops 5 and 6. -/
def StepTilt : Prop := ∀ (F : Form) (p : Profile) (N : Counts) ball (key : Key), Fine F → GoodKey key → GoodBall key.2 ball →
  Bounded (kept (early (p := p) N ball key.pub (keyed F key.2) True) {}) (kept (early N ball key.pub (coinTest F) True) {})
    fun y => N.tries * bits 166 + Real.exp (N.tries * lossOf F.row) * y ^ (1 - 1 / 256 : ℝ)
/-- Hop 7. -/
def StepSwap : Prop := ∀ (F : Form) (p : Profile) (N : Counts) ball (k : Public), Good k.1.2 →
  Bounded (kept (early (p := p) N ball k (coinTest F) True) {}) ⟨_, blind ball k, {}, (·.1)⟩ fun y => smoothFactor ^ (2 * N.tries) * y

end LargeTables.Signer

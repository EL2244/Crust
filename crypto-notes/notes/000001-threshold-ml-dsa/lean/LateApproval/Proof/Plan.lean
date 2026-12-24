import LateApproval.Statement.Bound
import MoulinTables.Proof.Plan
import Common.KeyOnly.Statement.Stages

/-! # The games after the step by Rényi divergence, for any form of the test

The verdict is cut at `p̄₀` and drawn late again. Then each attempt gets a hidden bit with its cover, the values of attempts with this bit are drawn at Commit,
and their responses come first. -/
noncomputable section
namespace LateApproval
open Common Common.KeyOnly Finset Function Classical
open MoulinTables
open MoulinCores (Chal bits smoothFactor Good)
open scoped ENNReal

/-! ## A caller with a log -/
/-- The caller `D`, with a log of its calls and replies. -/
def logged {Q α L : Type} {R : Q → Type} (note : (x : Q) → R x → L → L) (D : Prog Q R α) (l : L) : Prog Q R (α × L) :=
  D.serve (fun x l => (fun r => (r, note x r l)) <$> call x) l
/-- The message of the latest complete list that names a kit, the messages with a pass, each opened position with its attempt, message and candidates, and the
attempts whose cover has shown a flag. -/
structure Log where
  home : Name → Bytes := fun _ => []
  released : Set Bytes := ∅
  points : List (Name × Bytes × List High) := []
  may : Name → Bool := fun _ => false
variable {F : Form} {p : Profile}
def Log.note (flag : F.Cover → Bool) : (x : Use F p) → x.Shown → Log → Log
  | .nonce a _, r, L => { L with may := update L.may a (L.may a || flag r.1) }
  | .complete l, r, L => { L with
      home := fun κ => if κ ∈ l.positions.map (·.kit) then l.msg else L.home κ
      points := L.points ++ List.zipWith (fun x w => (x.attempt, w.1, w.2.map (·.1))) l.positions r.2 }
  | .verdict _ κ .., r, L => if r.1 = none then L else { L with released := insert (L.home κ) L.released }
  | _, _, L => L
/-- A caller that names a win, a message and a commitment. -/
abbrev Namer (F : Form) (p : Profile) := Prog (Use F p) Use.Shown (Prop × Bytes × High)
/-- A win on a message with no pass. -/
def unreleased (D : Namer F p) : Prog (Use F p) Use.Shown Prop :=
  (fun r => r.1.1 ∧ r.1.2.1 ∉ r.2.released) <$> logged (Log.note fun _ => false) D {}
/-- A list on the message has a position that passed. -/
def Passed (s : Seen F p) (msg : Bytes) : Prop := ∃ n, ∃ e ∈ s.lists n, e.list.msg = msg ∧ e.passed ≠ none

/-! ## The hidden bit -/
/-- The test by a coin whose chance is cut at `p̄₀`. -/
def clipTest (F : Form) : Test F := fun r φ c D v => do
  if ← biased (.ofReal (min (F.rate r φ c D) (most F.row))) then do some <$> smoothed F.row v.offset (← F.row.table) else pure none
/-- The form in which a cover holds the bit `b⁺`. -/
abbrev flagged (F : Form) : Form where
  row := F.row
  Named₁ := F.Named₁
  Cover := F.Cover × Bool
  Named₂ := F.Named₂
  Face := F.Face
  M := F.M
  cover := ⟨(default, false)⟩
  coverLaw v := do pure (← F.coverLaw v, ← biased (.ofReal (most F.row)))
  faceLaw := F.faceLaw
  rate r φ c D := if r.2 then F.rate r.1 φ c D / most F.row else 0
  chance _ _ _ _ _ _ := 0
  Small₁ _ _ := True
  Small₂ _ := True
  widest := F.widest
def up : Use F p → Use (flagged F) p
  | .key => .key | .nonce a v => .nonce a v | .kit κ v => .kit κ v | .coin n => .coin n | .commit a v => .commit a v
  | .plus κ l i => .plus κ l i | .complete l => .complete l | .mask a κ c => .mask a κ c | .verdict a κ c D => .verdict a κ c D
def down : (x : Use F p) → (up x).Reply → x.Reply
  | .nonce .., r => r.1
  | .key, r | .kit .., r | .coin _, r | .commit .., r | .plus .., r | .complete _, r | .mask .., r | .verdict .., r => r
/-- The caller, which does not see the bits. -/
def blinded {α : Type} (D : Prog (Use F p) Use.Shown α) : Prog (Use (flagged F) p) Use.Shown α :=
  D.via fun x => (fun r => (down x r.1, r.2)) <$> call (R := Use.Shown) (up x)
/-- A host with bits, as a host that does not show them. -/
def veiled {τ : Type} (h : (x : Use (flagged F) p) → τ → PMF (x.Shown × τ)) (x : Use F p) (s : τ) : PMF (x.Shown × τ) :=
  (fun r => ((down x r.1.1, r.1.2), r.2)) <$> h (up x) s
/-- A win at a point that is a candidate of no attempt with the bit 1. -/
def unflagged (D : Namer F p) : Prog (Use (flagged F) p) Use.Shown Prop :=
  (fun r => r.1.1 ∧ ∀ y ∈ r.2.points, y.2.1 = r.1.2.1 → r.1.2.2 ∈ y.2.2 → r.2.may y.1 = false) <$> logged (Log.note Prod.snd) (blinded D) {}

/-! ## Values ahead, for flagged attempts alone -/
variable (flag : F.Cover → Bool) (N : Counts) (ball : Seed → Out) (k : Public)
abbrev Plans (F : Form) := Name → Option (Name × Chal × F.M × Option Pair)
/-- `earlyWalk`, where a live position with no flag takes fresh values. -/
def aheadWalk (test : Test F) (s : Early F p) (l : Listing p) : List Position → Bool → Plans F → PMF (Writes × Drawn × Plans F)
  | [], _, plans => pure ([], [], plans)
  | x :: rest, live, plans => do
    let y ← unif Plus; let o ← if live && flag (s.seen.cover x.attempt) then pure (s.values x.attempt) else unif (Fin 16 → Out)
    let go (live : Bool) plans := (fun w => (opened k.1.2 l x y o :: w.1, (y, pickOf ball o) :: w.2.1, w.2.2)) <$> aheadWalk test s l rest live plans
    (if live then pickOf ball o else none).elim (go false plans) fun c => do
      let D ← unif F.M; let z ← test (s.seen.cover x.attempt) (s.seen.face x.kit) c D (s.seen.commit x.attempt).1
      go z.isNone (update plans x.kit (some (x.attempt, c, D, z)))
def aheadAnswer (test : Test F) : (x : Use F p) → Early F p → PMF (x.Shown × Option (Early F p))
  | .complete l, s => do
    let κ ← unif Toss
    if s.seen.Guessed κ l then pure ((κ, []), none) else
      (fun w => ((κ, w.1), some { s with seen := s.seen.note (.complete l) κ w.2.1, plans := w.2.2 })) <$>
        aheadWalk flag ball k test s l l.positions true s.plans
  | x, s => earlyAnswer ball k test False x s
def ahead (test : Test F) := guarded (fun x (s : Early F p) => s.seen.Allows N x) (fun x => (x.refuse, [])) (aheadAnswer flag ball k test)

/-! ## The simulator, for any form -/
variable (F p) in
/-- The state of `blind`, the number of calls and the points that were written. -/
structure Spare where (sim : Blind F p := {}) (calls : ℕ := 0) (armed : Armed := [])
def spareWalk (A : Mat) (l : Listing p) (κ : Toss) : List Position → ℕ → Bool → Blind F p → PMF (Writes × Armed × Blind F p)
  | [], _, _, s => pure ([], [], s)
  | x :: rest, i, live, s => do
    let y ← unif Plus; let arm := live && flag (s.covers x.attempt)
    let o ← if arm then pure (s.ahead x.attempt).values else unif (Fin 16 → Out)
    let c := pickOf ball o
    let D ← unif F.M; let b ← biased (.ofReal (F.rate (s.covers x.attempt) (s.faces x.kit) (c.getD 0) D))
    let tested := live && c.isSome
    let w ← spareWalk A l κ rest (i + 1) (tested && !b) { s with
      shifts := update s.shifts (κ, l, i) (some y), plans := if tested then update s.plans x.kit (some (x.attempt, c.getD 0, D, b)) else s.plans }
    pure (opened A l x y o :: w.1, (if arm then List.ofFn fun j => (l.msg, p.candidate A x.commit y j) else []) ++ w.2.1, w.2.2)
def spareAnswer : (x : Use F p) → Spare F p → PMF (x.Shown × Option (Spare F p))
  | .commit a v, s => do
    let o ← unif (Fin 16 → Out); let e ← unif (Vec 5 Fq); let z ← v.response F.row; let Ω ← unif (Vec 6 Fq)
    let Ω := (if flag (s.sim.covers a) then pickOf ball o else none).elim Ω fun c => image k.1.2 z - scale c k.2
    pure (((e, Ω - k.1.2.app e), []), some { s with
      sim := { s.sim with ahead := update s.sim.ahead a ⟨o, pickOf ball o, modq z.1 - e⟩ }, calls := s.calls + 1 })
  | .complete l, s => do
    let κ ← unif Toss
    if ∃ i, s.sim.shifts (κ, l, i) ≠ none then pure ((κ, []), none) else
      (fun w => ((κ, w.1), some ⟨w.2.2, s.calls + 1, s.armed ++ w.2.1⟩)) <$> spareWalk flag ball k.1.2 l κ l.positions 0 true s.sim
  | x, s => (fun r => (r.1, some { s with sim := r.2, calls := s.calls + 1 })) <$> blind ball k x s.sim
def spare := guarded (fun x (s : Spare F p) => s.calls < N.calls ∧ ∀ l, x = .complete l → l.positions.length ≤ 16) (fun x => (x.refuse, []))
  (spareAnswer flag ball k)
/-- A win at a point that was not written, on a run that is not lost. -/
def Unwritten (r : (Prop × Bytes × High) × Option (Spare F p)) : Prop := r.1.1 ∧ ∃ t ∈ r.2, r.1.2 ∉ t.armed

/-! ## The steps -/
/-- The abort on large errors is dropped, and the coin is cut. -/
def StepClip : Prop := ∀ (F : Form) (p : Profile) (N : Counts) ball k, F.Ok →
  Bounded (kept (early (p := p) N ball k (coinTest F) True) {}) (kept (early N ball k (clipTest F) False) {}) fun y => y
/-- `StepEarly`, backwards. -/
def StepBack : Prop := ∀ (F : Form) (p : Profile) (N : Counts) ball k (test : Test F),
  Bounded (kept (early (p := p) N ball k test False) {}) (kept (late N ball k test) {}) fun y => y
/-- The hidden verdict. The last term pays for two positions with one candidate. -/
def StepHide : Prop := ∀ (F : Form) (p : Profile) (N : Counts) ball (k : Public) (D : Namer F p), Spread k.1.2 →
  (kept (late N ball k (clipTest F)) {}).odds (unreleased D) ≤
    (kept (late N ball k (coinTest (flagged F))) {}).odds (unflagged D) / (1 - most F.row) + 2 ^ 12 * N.calls ^ 2 * bits 500
/-- `StepEarly`, with values ahead for flagged attempts alone. -/
def StepAhead : Prop := ∀ (F : Form) (p : Profile) (flag : F.Cover → Bool) (N : Counts) ball k (test : Test F),
  Bounded (kept (late (p := p) N ball k test) {}) (kept (ahead flag N ball k test) {}) fun y => y
/-- `StepSwap`, for flagged attempts alone. -/
def StepSpare : Prop := ∀ (F : Form) (p : Profile) (flag : F.Cover → Bool) (N : Counts) ball (k : Public), Good k.1.2 →
  (∀ r φ c D, flag r = false → F.rate r φ c D ≤ 0) →
  Bounded (kept (ahead (p := p) flag N ball k (coinTest F)) {}) (kept (spare flag N ball k) {}) fun y => smoothFactor ^ N.tries * y
/-- Only candidates of flagged attempts are written. -/
def StepArm : Prop := ∀ (F : Form) (p : Profile) (N : Counts) ball (k : Public) (D : Namer F p),
  (kept (spare (F := flagged F) Prod.snd N ball k) {}).odds (unflagged D) ≤
    Run.odds ⟨_, veiled (spare (F := flagged F) Prod.snd N ball k), some {}, Unwritten⟩ D
/-- `Common.KeyOnly.Released`, where the simulation is close for most pairs of a key and a function on seeds. -/
def ReleasedBall : Prop := ∀ (S : Signer) (C : Caps) (X : Sparing S) excused (χ : PMF Pair) (good : Key → (Seed → Out) → Prop) (fine : Key → Prop)
  (stages : List Stage) (δ y : ℝ) (A : Forger S) (v : Gains) (n w : ℕ), (∀ s ∈ stages, s.Ok) → S.key = ideal χ →
  (∀ ball k, good k ball → Bounded (α := Prop × Bytes × High)
    ⟨_, detached S C ball k, (S.start, 0), fun r => r.1.1 ∧ S.valid r.2.1 ∧ ¬ excused r.2.1 r.1.2.1 r.1.2.2⟩
    ⟨_, spared C X ball k.pub, (X.start, 0, []), fun r => r.1.1 ∧ r.1.2 ∉ r.2.2.2⟩ (chain stages)) →
  0 ≤ δ → (∀ k, (unif (Seed → Out)).toOuterMeasure {ball | ¬ good k ball} ≤ .ofReal δ) → 0 ≤ C.ε →
  (∀ k x s, (S.step k x s).Calls (fun _ => true) w) → (∀ k x s, (X.step k x s).Calls (fun _ => true) w) → (∀ s o, (X.fix s o).Calls (fun _ => true) w) →
  (∀ k x s, fine k → Only C.Fit (X.step k.pub x s)) → Sends Sum.isLeft (fun _ : Unit => A) n → v.Bounds Sum.isLeft (fun _ : Unit => A) → 0 < y →
  let n₁ := ((C.m + 2) * w + 7) * (n + 2); let n₂ := ((C.m + w + 2) * w + 7) * (n + 2)
  (√(World.rom.nma true χ 55 (toNmaStrict C X A) + ((ideal χ).toOuterMeasure {k | ¬ fine k}).toReal +
    v.collide 1 (n * (w * (C.m + w + 3)) + 3) (1 / 2 ^ 512) + 1 / 2 ^ 512 + v.freshE 1 n₂ C.Q C.ε) + v.freshX 1 n₂ C.Q C.ε) ^ 2 ≤ y →
  Near (Pr (strict S C excused A)) (chain stages y + δ) (v.freshX 1 n₁ C.Q C.ε) (v.freshE 1 n₁ C.Q C.ε)

/-- The stages from the late game on. -/
def stages (r : Row) (N : Counts) : List Stage := [⟨1, 1, N.calls * bits 340⟩, ⟨Real.exp (N.tries * r.loss), 1 - 1 / 256, N.tries * bits r.farBits⟩,
  ⟨1 / (1 - most r), 1, 2 ^ 12 * N.calls ^ 2 * bits 500⟩, ⟨smoothFactor ^ N.tries, 1, 0⟩]
/-- **All steps from the late game to the simulator,** for any form. -/
def StepCore : Prop := ∀ (F : Form) (p : Profile) (N : Counts) ball (key : Key) (D : Namer F p), F.Ok → GoodKey key → GoodBall key.2 ball →
  (kept (late N ball key.pub (keyed F key.2)) {}).odds (unreleased D) ≤
    chain (stages F.row N) (Run.odds ⟨_, veiled (spare (F := flagged F) Prod.snd N ball key.pub), some {}, Unwritten⟩ D)
/-- From the signer with rules to the bound, for either form. The premise `close` is what the form proves. -/
def StepSigner : Prop := ∀ (S : Signer) (X : Sparing S) (excused : S.State → Bytes → High → Prop) (r : Row) (Q h m : ℕ) (B : Forger S), Q ≤ 2 ^ 65 →
  let N : Counts := ⟨Q, 32 * m + 1⟩
  S.key = ideal Stock.key → Fresh S (caps m) (fun _ => True) → (∀ k x s, (S.step k x s).Calls (fun _ => true) 272) →
  (∀ k x s, (X.step k x s).Calls (fun _ => true) 272) → (∀ s o, (X.fix s o).Calls (fun _ => true) 272) →
  (∀ (k : Key) x s, Spread k.1.2 → Only (caps m).Fit (X.step k.pub x s)) →
  (∀ ball k, (GoodKey k → GoodBall k.2 ball) → Bounded (α := Prop × Bytes × High)
    ⟨_, detached S (caps m) ball k, (S.start, 0), fun r => r.1.1 ∧ S.valid r.2.1 ∧ ¬ excused r.2.1 r.1.2.1 r.1.2.2⟩
    ⟨_, spared (caps m) X ball k.pub, (X.start, 0, []), fun r => r.1.1 ∧ r.1.2 ∉ r.2.2.2⟩ (chain (⟨smoothFactor ^ Q, 1, 0⟩ :: stages r N))) →
  Law.Calls Sum.isLeft B (h + 544 * m) → Law.Calls (!Sum.isLeft ·) B (32 * m) →
  bits 217 + bits 300 + 32 * m * bits 512 + Pr (strictAll S (caps m) excused B) ≤ bound r Q h m (World.rom.nma65 true (toNmaStrict (caps m) X B))

end LateApproval

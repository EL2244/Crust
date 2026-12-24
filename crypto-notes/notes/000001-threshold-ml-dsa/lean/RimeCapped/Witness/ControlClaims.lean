import RimeCapped.Witness.Claims
/-! # Controls: each rule is needed

Each control takes one rule out of the game, of the books or of a slot, and shows a failure that the proof excludes. Steady contradicts the premise on draws, so
clauses under it hold on toys alone, and NearClaims has forms of Steers, Twice and Apart that hold beside it. -/
noncomputable section
namespace RimeCapped.Wit
open Classical Finset Function MeasureTheory ProbabilityTheory Common Row Relation
variable {ρ : Row} {α : Type} (D : Draws ρ) (i : Fin ρ.T)

/-! ## Rules of a session -/
/-- (C3), (C7), two seeds for the low indices and the top bits, and fresh bytes at Commit. -/
inductive Rule | lows | tops | seeds | fresh deriving DecidableEq
/-- Without (C3) or (C7), the list takes the digests of the seeds that come, so the test passes. -/
def relist (r : Rule) (m : Move ρ) (s : State ρ) : Code D (State ρ) := match r, m, s.gid with
  | .lows, .refine h sds _, some gid => match s.sessions.getD h .gone with
    | .opened u => (fun d => { s with sessions := s.sessions.set h (.opened { u with list := fun l => (d l, (u.list l).2) }) }) <$>
        each _ fun l => (·.1) <$> Code.ask D (.low gid l (sds l))
    | _ => pure s
  | .tops, .sign h sds, some gid => match s.sessions.getD h .gone with
    | .revealed u => (fun d => { s with sessions := s.sessions.set h (.revealed { u with list := fun l => ((u.list l).1, d l) }) }) <$>
        each _ fun l => (·.1) <$> Code.ask D (.high gid l (sds l))
    | _ => pure s
  | _, _, _ => pure s
/-- With one seed, the second seed equals the first, so the top bits open at Open. Without fresh bytes, each token reads the bytes 0. -/
def rewire (r : Rule) (p : Code D α) : Code D α := p.via fun
  | .inr (.inl (.seeds tk)) => (fun x => if r = .seeds then (x.1, x.1) else x) <$> Code.ask D (.seeds tk)
  | .inr (.inl (.token gid l x)) => Code.ask D (.token gid l (if r = .fresh then 0 else x))
  | c => call c
/-- The party without the rule r. -/
def without (r : Rule) : Host D := fun a x m s => do rewire D r (answer D i a x m (← relist D r m s))

/-- Commit and Open of the session h, beside corrupt parties whose seeds are 0. It gives the list and the party's first seed. -/
def begin (gid : Dig) (h : ℕ) (S : Fin ρ.K → ρ.Index) : OptionT (Lead D) ((Fin ρ.T → Dig × Dig) × Seed) := do
  let c ← OptionT.mk (call Move.commit : Lead D _)
  let d ← (each _ fun l => do pure ((← ask D (.low gid l 0)).1, (← ask D (.high gid l 0)).1) : Lead D _)
  let list := update d i (c.1, c.2.1)
  pure (list, ← OptionT.mk (call (Move.open h list S) : Lead D _))
/-- The session h on msg, at the offset e. Before Reveal the caller asks H at the inputs that a guess of the party's second seed gives: its first seed,
or 0 without (C7). It gives the response of the attempt j. -/
def lone (r : Rule) (a : Rho × Mat) (t : Vec 6 Fq) (gid : Dig) (h : ℕ) (msg : Bytes) (e : Fin ρ.J) (j : Fin ρ.K) : OptionT (Lead D) (Vec 5 ℤ) := do
  let (list, sd) ← begin D i gid h 0
  let live ← OptionT.mk (call (Move.refine h (update 0 i sd) fun _ => some e) : Lead D _)
  let q : Asked ρ := ⟨gid, list, 0, update 0 i sd, update 0 i (if r = .tops then 0 else sd), fun _ => some e, live⟩
  let mu ← (digest (hash D) (.of a t) msg : Lead D _)
  discard (each _ fun j => (do discard (hash D (mu ++ w1Encode (← aimed D a.2 q j).2)) : OptionT (Lead D) _).run : Lead D _)
  let sd' ← OptionT.mk (call (Move.reveal h msg live) : Lead D _)
  let _ ← OptionT.mk (call (Move.sign h (update 0 i (if r = .tops then 0 else sd'))) : Lead D _)
  OptionT.mk (call (Move.respond h j))
/-- The key, then one session for each message. -/
def sessions (r : Rule) (gid : Dig) (msgs : List Bytes) (e : Fin ρ.J) (j : Fin ρ.K) (inp : (Rho × Mat) × List ρ.Samples) :
    Lead D (List (Option (Vec 5 ℤ))) := do
  let t := (← call (Move.deal 0)).getD 0
  call (Move.name gid)
  msgs.zipIdx.mapM fun x => (lone D i r inp.1 t gid x.2 x.1 e j).run
/-- The caller asked H at y before its first request for Reveal. -/
def Early (log : List (Move ρ)) (y : Bytes) : Prop := ∃ l l', log = l ++ .hash y :: l' ∧ ∀ h msg live, .reveal h msg live ∉ l'
/-- **The top bits must stay closed.** Without (C7), or with one seed for both streams, the caller names each flagged input before Reveal, which the
proof excludes in Game 8. If nothing can fail, flags are surely set. And whoever adds to the indices after seeing them sets w₁ at will. -/
def Names : Prop := (∀ (ρ : Row) (D : Draws ρ) i gid msg e j, ∀ r ∈ [Rule.tops, .seeds],
    odds D (without D i r) (sessions D i r gid [msg] e j) (fun v => pure (∃ y ∈ v.state.flagged, ¬ Early v.log y)) = 0 ∧
    (Steady D 1 → (∀ A x keys e, (places (ρ := ρ) A x keys e).isSome) →
      odds D (without D i r) (sessions D i r gid [msg] e j) (fun v => pure (v.state.flagged ≠ [] ∧ ∀ y ∈ v.state.flagged, Early v.log y)) = 1)) ∧
  ∀ ρ : Row, (ρ.L : ℕ) ∣ 523776 → ∀ A e (I : Places ρ.m) k r w, highs A e I (k + pad 0 (w - highs A e I k r)) r = w
/-- The caller wants the value hi on I and lo elsewhere. It fixes the sum from the pads of the seeds 0, and sends these seeds at Refine. -/
def steer (gid : Dig) (e : Fin ρ.J) (I : Places ρ.m) (hi lo : ZMod ρ.L) (inp : (Rho × Mat) × List ρ.Samples) : Lead D Unit := do
  discard (call (Move.deal 0)); call (Move.name gid)
  let p ← each _ fun l => (·.2.getD 0) <$> ask D (.low gid l 0)
  let b (j : Fin ρ.K) : ρ.Low := fun x => (if x ∈ I.1 then hi else lo) + ∑ l, p l j x - ((moved inp.1.2 e x + ρ.dA / 2) / ρ.dA : ℕ)
  discard (begin D i gid 0 fun j => pad (b j) 0).run
  discard (call (Move.refine 0 0 fun _ => some e))
/-- **(C3) is needed.** Without it the caller surely names the set of refined places, which the proof needs uniform, if two values differ in gain and
pass the bound on scores. The toy has such values. -/
def Steers : Prop := (∀ (ρ : Row) (D : Draws ρ) i gid e (I : Places ρ.m) hi lo, Steady D 1 → ρ.gain lo < ρ.gain hi →
    6 * ρ.m * ρ.score hi + (1536 - 6 * ρ.m) * ρ.score lo ≤ ρ.S0 → odds D (without D i .lows) (steer D i gid e I hi lo) (fun v =>
      pure (∃ u, v.state.sessions = [.refined u] ∧ ∀ j, ∃ k ∈ u.kept j, k.I = I)) = 1) ∧
  ∀ m, (toy m).gain 0 < (toy m).gain 16 ∧ (toy m).score = 0
/-- **A nonce serves once.** Without fresh bytes two sessions share their nonces. The two responses then differ by (c - c') s₁, which fixes s₁ if the
challenges differ, and they differ but for a chance of 2^-200 if a session has at most 256 attempts. -/
def Twice : Prop := (∀ (ρ : Row) (D : Draws ρ) i gid msg msg' e j, Steady D 2 → (∀ A x keys e, (places (ρ := ρ) A x keys e).isSome) → msg ≠ msg' →
    let E (new : Challenge → Challenge → Prop) (v : View ρ (List (Option (Vec 5 ℤ)))) : Code D Prop := pure (∃ z z' I I' c c',
      v.out = [some z, some z'] ∧ v.state.books.charged = [(I', c'), (I, c)] ∧ z - z' = scale (c - c') (whole v.x).1 ∧ new c c')
    let run := odds D (without D i .fresh) (sessions D i .fresh gid [msg, msg'] e j)
    run (E fun _ _ => True) = 1 ∧ (ρ.K ≤ 256 → 1 - 1 / 2 ^ 200 ≤ run (E (· ≠ ·)))) ∧
  ∀ c c' : Challenge, c ≠ c' → Injective fun s : Vec 5 ℤ => scale (c - c') s

/-- The caller knows the piece x and makes the key t = 0. It takes msg through Reveal with no live attempt, and signs msg alone. -/
def approved (x : Pair) (gid : Dig) (msg : Bytes) : Adversary D := fun (a, _) => do
  discard (call (Move.deal (-image a.2 (whole x)))); call (Move.name gid)
  discard (do
    let (_, sd) ← begin D i gid 0 0
    let _ ← OptionT.mk (call (Move.refine 0 (update 0 i sd) fun _ => none) : Lead D _)
    OptionT.mk (call (Move.reveal 0 msg fun _ => none)) : OptionT (Lead D) _).run
  pure (msg, ⟨(← challengeOf (hash D) (← digest (hash D) (.of a 0) msg) 0).1, 0, fun _ => false⟩)
/-- **The two wins differ.** A forgery on an approved message at an input with no flag is a released win and no approval win. -/
def Apart : Prop := ∀ (ρ : Row) (D : Draws ρ) i x gid msg, Steady D 1 → D.piece = pure (some x) →
  chance D i .released (approved D i x gid msg) = 1 ∧ chance D i .approval (approved D i x gid msg) = 0

/-! ## Rules of the books -/
/-- The steps of the books with no test of the ledger at Open. -/
inductive Unledgered : Books ρ → Books ρ → Prop
  | step {b b'} : Books.Step b b' → Unledgered b b'
  | «open» (b) : b.att + ρ.K ≤ ρ.Qa → Unledgered b ((b.opened ρ.ns).drawn ρ.K)
/-- **The ledger is needed.** Without its test, the books answer n times on one pair. If n charges of its challenge exceed the first budget in some direction v, the
ledger then fails with no open slot. The books allow a repeated challenge. No caller is shown that steers the challenges of the game. -/
def Overdrawn : Prop := ∀ (ρ : Row) (n : ℕ) (I : Places ρ.m) c (v : Vec 5 ℝ), Peak ρ.P c → ρ.Ledgered → 1 ≤ ρ.ns → n * ρ.K ≤ ρ.Qa → n ≤ ρ.Q →
  ρ.pool1 * ρ.V1 * energy v < n * ρ.υ1 ^ 2 * energy (scale c v) → ∃ b : Books ρ, ReflTransGen Unledgered .empty b ∧ b.charged = .replicate n (I, c) ∧ b.slots = ∅ ∧ ¬ b.Holds 0
/-- The steps of processes with one more: a new process that starts at zero and keeps what the last one had accrued. On disk it restores the counts from
a seed. By a clock it is a second process over the same time. -/
inductive Reborn (way : Counts.Way) : Counts.World ρ → Counts.World ρ → Prop
  | step {w w'} : Counts.Step way w w' → Reborn way w w'
  | zero (w) : Reborn way w { w with books := w.books.closed w.books.slots, own := some .zero }
/-- **Both ways can be run up to the bound, and counts at zero pass it.** With no ledger and one attempt in a session, a run gives Q responses, and
with the further step it gives Q + 1. -/
def Reached : Prop := ∀ (ρ : Row) (I : Places ρ.m) c, Peak ρ.P c → ρ.Ledgered → ρ.υ1 = 0 → ρ.υ2 = 0 → ρ.K = 1 → ρ.ns = 1 → 1 ≤ ρ.Q → ρ.Q ≤ ρ.Qa →
  ∀ way ∈ ({.disk} ∪ {.clock n | n ≥ 1} : Set Counts.Way), (∃ w : Counts.World ρ, ReflTransGen (Counts.Step way) .start w ∧ w.books.res = ρ.Q) ∧
    ∃ w : Counts.World ρ, ReflTransGen (Reborn way) .start w ∧ w.books.res = ρ.Q + 1

/-! ## One response for a slot -/
/-- One coefficient. The slot holds W = p x + √p ω₀. The attempt n draws its centre around υ c W / p with the variance D - E, for E = υ² c² / p, and its
response around the centre with the variance Σ - D. -/
def response (υ p D S x c : ℝ) (n : Fin 2) (ω : Fin 5 → ℝ) : ℝ :=
  υ * c * (p * x + √p * ω 0) / p + √(D - υ ^ 2 * c ^ 2 / p) * ω ⟨n + 1, by omega⟩ + √(S - D) * ω ⟨n + 3, by omega⟩
/-- **A slot serves once.** One response has the law that the piece gives, normal around υ c x with the variance Σ. Two responses from one slot share its
noise: their difference has the variance 2 (Σ - E), where two responses from the piece have 2 Σ. -/
def Shared : Prop := ∀ υ p D S x c : ℝ, 0 < p → υ ^ 2 * c ^ 2 / p ≤ D → D ≤ S → υ * c ≠ 0 →
  let μ : Measure (Fin 5 → ℝ) := .pi fun _ => gaussianReal 0 1; let z := response υ p D S x c
  (∀ n, μ.map (z n) = gaussianReal (υ * c * x) S.toNNReal) ∧
  μ.map (z 0 - z 1) = gaussianReal 0 (2 * (S - υ ^ 2 * c ^ 2 / p)).toNNReal ∧
  μ.map (fun ω => (z 0 ω, z 1 ω)) ≠ (gaussianReal (υ * c * x) S.toNNReal).prod (gaussianReal (υ * c * x) S.toNNReal)
end RimeCapped.Wit

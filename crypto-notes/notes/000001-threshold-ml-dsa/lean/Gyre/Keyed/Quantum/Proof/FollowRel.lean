import Gyre.Keyed.Quantum.Proof.Values
import Common.Tools.Coupled
/-! # Follows by moves: game 3 beside the late game under the simulator

On fixed tables the two runs make the same draws, and their replies agree until honest code of game 3 makes a clash. The
simulator keeps a shadow of the typed state. The shadow differs from game 3 only where the simulator does not know honest
secrets: the points and own row of each honest process, and the share that a key generation stores. The first openings are
kept by the late game alone. Each process of game 3 has a process of the late game at the same number. -/
noncomputable section
namespace Gyre.Keyed.Typed.Lifted
open Common Gyre.Circuit Gyre.Engine Classical Finset
open scoped BigOperators ENNReal
variable {p : Setup} {π : Primitives}

/-- The hook of `Late.game`, which releases values as they are. -/
def plainHook : Late.Hook (kinds p π) Empty (fun _ => Unit) Unit := fun _ _ _ _ _ _ v u => pure (v, u)
/-- The late game before the first move. -/
def lateStart : Late.State (kinds p π) := ⟨[], [], [], [], []⟩

variable (T : Table p π) (z : Seeds p.N π) (ω : Late.Draws (kinds p π)) (enc : Use × Digest → Bytes)
  (mat : Rho → Vec 6 Fq → List Fq) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)

/-! ## The simulator over the late game, as one host -/
/-- The late game with its plain hook, as a host of the simulator's calls, over the two tables. -/
def lateHost : (x : (Late.In (kinds p π) ⊕ Late.Move (kinds p π)) ⊕ Side p π) → Late.State (kinds p π) →
    Tabs p π (Two (Two Late.In.Out fun _ => Late.Reply (kinds p π)) Side.Out x × Late.State (kinds p π))
  | .inl y, s => (fun r => (r.1, r.2.1)) <$> (Late.answer (format (p := p) (π := π) mat) Γ H E plainHook ω y (s, ())).via fun
      | .inl e => e.elim
      | .inr a => late a
  | .inr y, s => (·, s) <$> side y
/-- The simulator and the late game below it. -/
def simHost (x : In p π ⊕ Move p π) (u : Mem p π × Late.State (kinds p π)) :
    Tabs p π (Two In.Out (fun _ => Sent p π) x × Mem p π × Late.State (kinds p π)) :=
  (fun y => (y.1.1, y.1.2, y.2)) <$> (respond z enc mat Γ H E x u.1).serve (lateHost ω mat Γ H E) u.2
/-- The rule for winning of `Late.game`, on the last state of the late game. -/
def LateWins (NG N : ℕ) (y : Digest × Bytes × Sig) (s : Late.State (kinds p π)) : Prop :=
  ∃ k ∈ s.disk.find? (·.name = y.1), Valid H (k.rho, E k.rho) k.t y.2.1 y.2.2 ∧ ¬ s.Excused y.1 y.2.1 ∧ s.born.length ≤ NG ∧
    (s.first.map (·.2.2.2)).sum ≤ N
/-- The chance of a win of the simulator over the late game, on given seeds and draws, and over them. -/
def simAt (NG N : ℕ) (𝒜 : Adversary p π) : ℝ≥0∞ :=
  mean (lazy law₂ ((𝒜 z.public).serve (simHost z ω enc mat Γ H E) (.empty, lateStart)) fun _ => none) fun y =>
    Common.ind (LateWins H E NG N y.1 y.2.2)
def simWins (NG N : ℕ) (𝒜 : Adversary p π) : ℝ := (mean (Env.closed.law (seeds (n := p.N) π)) fun z =>
  mean (unif (Late.Draws (kinds p π))) fun ω => Common.ind (Function.Injective ω.2) * simAt z ω enc mat Γ H E NG N 𝒜).toReal

/-! ## The relation -/
/-- The name of the record, or zero before it. -/
def Mem.context (m : Mem p π) : Digest := (m.state.record.map (·.name)).getD 0
/-- What a claim of the late game says as a digest of game 3, by a node of the list `l`. The kind of a statement is not kept below. -/
def Says (l : Log p π) (sid d : Digest) : Late.Claim (kinds p π) → Prop
  | .vouch V => ∃ k, (.statement k sid V 0, d) ∈ l ∧ k ≠ 7
  | .shares V b => ∃ k v, (.statement k sid V b, d) ∈ l ∧ (.body v, b) ∈ l
  | .vote => (.statement 7 sid 0 0, d) ∈ l
/-- The process's own caller approved the message for its key, or enough parties did. -/
def Backed (ap : List (Party p × (Rho × Vec 6 Fq) × Bytes)) (x : Proc p π) (msg : Bytes) : Prop :=
  x.job ≠ .keygen → (x.party, (x.key.1, x.key.2.1), msg) ∈ ap ∨ p.T ≤ #p.C + #{j | (j, (x.key.1, x.key.2.1), msg) ∈ ap}
/-- Process `x` of game 3 and process `y` of the late game at the same number, under the name `c` of the record. -/
structure Twins (c : Digest) (l : Log p π) (s : Late.State (kinds p π)) (x : Proc p π) (y : Late.Proc (kinds p π)) : Prop where
  party : y.party = x.party
  job : y.job = job' c x.job
  hello : y.hello = (x.nonce, x.spare.1)
  key : s.key y = (x.key.1, x.key.2.1, x.s1)
  batch : y.batch = x.batch.map fun b => (b.sid, b.M)
  own : y.own = x.own.map fun h => head' h.1
  seen : y.seen.map (fun W => (W.D, W.rest, W.V)) = x.seen.map fun V => (V.D, V.rest, V.V)
  halted : y.halted = x.halted
  points : y.points = x.points
  said : List.Forall₂ (fun d a => ∃ b ∈ x.batch, Says l b.sid d a.1) x.said y.said
  views : ∀ a ∈ y.said, a.2 <+: y.seen.elim [] (·.rest)
/-- Game 3 in `u`, and the simulator's memory over the late game in `v`, on the tables `T`. The shadow keeps all of the
typed state but the shares and rows that honest parties hold. The streams that the adversary may read are the same, and those
of game 3 follow the polynomials drawn at the start. -/
structure Rel (u : Mem p π × Log p π) (v : Mem p π × Late.State (kinds p π)) : Prop where
  state : v.1.state = { u.1.state with procs := v.1.state.procs, disk := v.1.state.disk, first := v.1.state.first }
  shadows : List.Forall₂ (fun x x' => x' = { x with s1 := x'.s1, mine := x'.mine, points := x'.points }) u.1.state.procs v.1.state.procs
  shares : List.Forall₂ (fun k k' => k' = { k with s1 := k'.s1 }) u.1.state.disk v.1.state.disk
  book : v.1.book = u.1.book
  opened : v.1.opened = u.1.opened
  shown : ∀ a l, l ∈ p.C ∨ a ∈ u.1.opened → (v.1.streams a).1 = (u.1.streams a).1 ∧ (v.1.streams a).2 l = (u.1.streams a).2 l
  streams : ∀ (n : ℕ) x, u.1.state.procs[n]? = some x → ∀ b ∈ x.batch, u.1.streams (b.sid, x.party) =
    (rows x.job b.M, fun l t => (trim (rows x.job b.M) (ω.1.of n) t).at l - v.1.items (b.sid, x.party) l t)
  length : v.2.procs.length = u.1.state.procs.length
  procs : ∀ (n : ℕ) x, u.1.state.procs[n]? = some x → ∃ y, v.2.procs[n]? = some y ∧ Twins u.1.context u.2 v.2 x y
  disk : v.2.disk.map (fun k => (k.party, k.name, k.rho, k.t, k.s1)) = u.1.state.disk.map fun k => (k.party, k.name, k.rho, k.t, k.s1)
  first : v.2.first = u.1.state.first.map fun a => (job' u.1.context a.1, a.2)
  pads : ∀ (n : ℕ) x y, u.1.state.procs[n]? = some x → v.2.procs[n]? = some y → ∀ b ∈ x.batch, x.seen.isSome → ∀ i ∈ p.C,
    y.pads i = padKey T z (nth ω.2) ((3 : Stage) = 3) u.1 x b.sid i
  disclosed : ∀ a ∈ u.1.opened, (a.2, a.1) ∈ v.2.disclosed
  backed : ∀ x ∈ u.1.state.procs, ∀ V ∈ x.seen, ∀ msg, .message msg ∈ V.rest → Backed u.1.state.approved x msg
  names : ∀ k ∈ u.1.state.disk, ∃ sid V, (.name sid V (T.hash (.key k.rho k.t)), k.name) ∈ u.2 ∧
    (.key k.rho k.t, T.hash (.key k.rho k.t)) ∈ u.2
  filled : ∀ (n : ℕ) x x', u.1.state.procs[n]? = some x → v.1.state.procs[n]? = some x' → ∀ b ∈ x.batch, ∀ h ∈ x.own,
    let a := (b.sid, x.party); let r := rows x.job b.M; let σ := coefficients (listed b.M) x.party h.1.sums
    gaps r (listed b.M) x.party (v.1.items a) = v.1.items a ∧ x'.mine = filler σ x.party ∧
      (a ∉ u.1.opened → (v.1.streams a).1 = r ∧ ∀ l ∉ p.C, (v.1.streams a).2 l = filler σ l - v.1.items a l)
/-- The same reply and related states, or a clash in game 3. -/
def Alike {α : Type} (r : α × Mem p π × Log p π) (r' : α × Mem p π × Late.State (kinds p π)) : Prop :=
  Clash r.2.2 ∨ r.1 = r'.1 ∧ Rel T z ω r.2 r'.2
/-- One call from related states, where game 3 has no clash and is sound. The same draws give the same reply and related
states, unless game 3 makes a clash. -/
def Mirrors (x : In p π ⊕ Move p π) : Prop := ∀ u v, ¬ Clash u.2 → Sound T z (nth ω.2) ((3 : Stage) = 3) enc u.1 u.2 → Rel T z ω u v →
  Coupled (Alike T z ω) 1 0 (fixed T (host 3 z ω enc mat Γ H E x u)) (fixed T (simHost z ω enc mat Γ H E x v))

/-- The two runs start related. -/
theorem rel_start : Rel T z ω (.empty, []) (.empty, lateStart) := by
  refine ⟨rfl, .nil, .nil, rfl, rfl, fun _ _ _ => ⟨rfl, rfl⟩, ?_, rfl, ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [Mem.empty]

/-! ## The steps, by move -/
/-- The setting of each step. -/
def Along (P : (p : Setup) → (π : Primitives) → Table p π → Seeds p.N π → Late.Draws (kinds p π) → (Use × Digest → Bytes) →
    (Rho → Vec 6 Fq → List Fq) → Suite → (Bytes → Out) → (Rho → Mat) → Prop) : Prop :=
  ∀ p π T z ω enc mat (Γ : Suite) (_ : Γ.Good) H E, p.Ok → 2 ≤ p.T → p.rows ≤ 2 ^ 24 → Function.Injective enc → Function.Injective ω.2 →
    P p π T z ω enc mat Γ H E
/-- The moves that the simulator plays on its shadow alone, with no move of the late game. -/
def Move.Quiet : Move p π → Prop
  | .link .. | .record _ | .answer .. | .attest .. | .approve .. | .endorse .. | .certify .. | .status _ => True
  | _ => False
namespace Step
/-- A read of the oracle by the adversary. -/
def Reads : Prop := Along fun p _ T z ω enc mat Γ H E => ∀ x : In p _, Mirrors T z ω enc mat Γ H E (.inl x)
/-- Moves of the shadow alone. -/
def Quiet : Prop := Along fun _ _ T z ω enc mat Γ H E => ∀ mv, Move.Quiet mv → Mirrors T z ω enc mat Γ H E (.inr mv)
def Start : Prop := Along fun _ _ T z ω enc mat Γ H E => ∀ i job, Mirrors T z ω enc mat Γ H E (.inr (.start i job))
def Deal : Prop := Along fun _ _ T z ω enc mat Γ H E => ∀ n M a o, Mirrors T z ω enc mat Γ H E (.inr (.deal n M a o))
def Test : Prop := Along fun _ _ T z ω enc mat Γ H E => ∀ n D h w s a, Mirrors T z ω enc mat Γ H E (.inr (.test n D h w s a))
def Parts : Prop := Along fun _ _ T z ω enc mat Γ H E => ∀ n g, Mirrors T z ω enc mat Γ H E (.inr (.parts n g))
def Sums : Prop := Along fun _ _ T z ω enc mat Γ H E => ∀ n o, Mirrors T z ω enc mat Γ H E (.inr (.sums n o))
def Coin : Prop := Along fun _ _ T z ω enc mat Γ H E => ∀ n, Mirrors T z ω enc mat Γ H E (.inr (.coin n))
def Vouch : Prop := Along fun _ _ T z ω enc mat Γ H E => ∀ n, Mirrors T z ω enc mat Γ H E (.inr (.vouch n))
def Pass : Prop := Along fun _ _ T z ω enc mat Γ H E => ∀ n τ, Mirrors T z ω enc mat Γ H E (.inr (.pass n τ))
def Release : Prop := Along fun _ _ T z ω enc mat Γ H E => ∀ n, Mirrors T z ω enc mat Γ H E (.inr (.release n))
def Take : Prop := Along fun _ _ T z ω enc mat Γ H E => ∀ n P τ, Mirrors T z ω enc mat Γ H E (.inr (.take n P τ))
def Message : Prop := Along fun _ _ T z ω enc mat Γ H E => ∀ n m a, Mirrors T z ω enc mat Γ H E (.inr (.message n m a))
def Vote : Prop := Along fun _ _ T z ω enc mat Γ H E => ∀ n, Mirrors T z ω enc mat Γ H E (.inr (.vote n))
def Disclose : Prop := Along fun _ _ T z ω enc mat Γ H E => ∀ n τ, Mirrors T z ω enc mat Γ H E (.inr (.disclose n τ))
/-- A win of game 3 from related states with no clash is a win of the late game. -/
def Ends : Prop := Along fun _ _ T z ω enc _ _ H E => ∀ (NG N : ℕ) y u v, ¬ Clash u.2 → Sound T z (nth ω.2) ((3 : Stage) = 3) enc u.1 u.2 →
  Rel T z ω u v → Wins H E NG N y u → LateWins H E NG N y v.2
/-- The late game under the simulator is one run of the simulator's host over both tables. -/
def Flattens : Prop := ∀ (p : Setup) (π : Primitives) enc mat (Γ : Suite) (_ : Γ.Good) H E (𝒜 : Adversary p π) (NG N : ℕ),
  simWins enc mat Γ H E NG N 𝒜 ≤ Env.closed.Pr (Late.game (format mat) Γ H E NG N (simulator enc mat Γ H E 𝒜))
end Step
end Gyre.Keyed.Typed.Lifted

import Gyre.Records.Quantum.Proof.Values
import Common.Tools.Coupled
/-! # Follows by moves: game 3 beside the late game under the simulator

On fixed tables the two runs make the same draws, and their replies agree until game 3 stops. The simulator keeps a shadow of the
typed state. The shadow differs from game 3 only where the simulator does not know honest secrets: the points and own row of each
honest process, and the stored shares. The first openings and the shares for honest newcomers are kept by the late game alone.
Each process of game 3 has a process of the late game at the same number, and each stored share has its path. -/
noncomputable section
namespace Gyre.Records.Typed.Lifted
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open Gyre.Keyed.Typed.Lifted (block inlay)
open Gyre.Engine (Valid)
open scoped BigOperators ENNReal
variable {p : Setup} {π : Primitives}

/-- The hook of `Late.game`, which releases values as they are. -/
def plainHook : Late.Hook (kinds p π) Empty (fun _ => Unit) Unit := fun _ _ _ _ _ _ v u => pure (v, u)
/-- The late game before the first move. -/
def lateStart : Late.State (kinds p π) := ⟨[], [], [], [], [], []⟩

variable (T : Table p π) (z : Seeds p.N π) (ω : Late.Draws (kinds p π)) (enc : Use × Digest → Bytes)
  (mat : Rho → Vec 6 Fq → List Fq) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)

/-! ## The simulator over the late game, as one host -/
/-- The rule for winning of `Late.game`, on the last state of the late game. -/
def LateWins (NG N : ℕ) (y : Digest × Bytes × Sig) (s : Late.State (kinds p π)) : Prop :=
  (∃ k ∈ s.disk.find? (·.line.name = y.1), Valid H (k.line.key.1, E k.line.key.1) k.line.key.2 y.2.1 y.2.2 ∧ k.line.Fit ∧
    s.Protects k.line.root ∧ ¬ s.Excused k.line.root y.2.1 ∧ s.born.length ≤ NG ∧ (s.first.map (·.count)).sum ≤ N) ∨ s.Disagree
section
variable [Inhabited π.kem.EK]
/-- The late game with its plain hook, as a host of the simulator's calls, over the two tables. -/
def lateHost : (x : (Late.In (kinds p π) ⊕ Late.Move (kinds p π)) ⊕ Side p π) → Late.State (kinds p π) →
    Tabs p π (Two (Two Late.In.Out fun _ => Late.Reply (kinds p π)) Side.Out x × Late.State (kinds p π))
  | .inl y, s => (fun r => (r.1, r.2.1)) <$> (Late.answer (format (p := p) (π := π) mat z.public) Γ H E plainHook ω y (s, ())).via fun
      | .inl e => e.elim
      | .inr a => late a
  | .inr y, s => (·, s) <$> side y
/-- The simulator and the late game below it. -/
def simHost (x : In p π ⊕ Move p π) (u : Mem p π × Late.State (kinds p π)) :
    Tabs p π (Two In.Out (fun _ => Sent p π) x × Mem p π × Late.State (kinds p π)) :=
  (fun y => (y.1.1, y.1.2, y.2)) <$> (respond z enc mat Γ H E x u.1).serve (lateHost z ω mat Γ H E) u.2
/-- The chance of a win of the simulator over the late game, on given seeds and draws, and over them. -/
def simAt (NG N : ℕ) (𝒜 : Adversary p π) : ℝ≥0∞ :=
  mean (lazy law₂ ((𝒜 z.public).serve (simHost z ω enc mat Γ H E) (.empty, lateStart)) fun _ => none) fun y =>
    Common.ind (LateWins H E NG N y.1 y.2.2)
def simWins (NG N : ℕ) (𝒜 : Adversary p π) : ℝ := (mean (Env.closed.law (seeds (n := p.N) π)) fun z =>
  mean (unif (Late.Draws (kinds p π))) fun ω => Common.ind (Function.Injective ω.2) * simAt z ω enc mat Γ H E NG N 𝒜).toReal
end

/-! ## The relation -/
/-- What a claim of the late game says as a digest of game 3, by a node of the list `l`. The kind of a statement is not kept below. -/
def Says (l : Log p π) (sid d : Digest) : Late.Claim (kinds p π) → Prop
  | .vouch V => ∃ k, (.statement k sid V 0, d) ∈ l ∧ k ≠ 7
  | .shares V b => ∃ k v, (.statement k sid V b, d) ∈ l ∧ (.body v, b) ∈ l
  | .vote => (.statement 7 sid 0 0, d) ∈ l
/-- The process's own caller approved the message for its record and key, or enough members did, where corrupt ones count. -/
def Backed (ap : List (Party p × Digest × (Rho × Vec 6 Fq) × Bytes)) (x : Proc p π) (msg : Bytes) : Prop :=
  (∀ n, x.duty.job ≠ .keygen n) → (x.party, x.duty.committee, (x.duty.key.1, x.duty.key.2.1), msg) ∈ ap ∨
    x.duty.who.com.T ≤ #(p.C ∩ x.duty.who.com.members) +
      #{j ∈ x.duty.who.com.members | (j, x.duty.committee, (x.duty.key.1, x.duty.key.2.1), msg) ∈ ap}
/-- The public key that a task names. -/
def keyOf (d : Duty p π) : Option (Rho × Vec 6 Fq) := match d.job with | .keygen _ => none | _ => some (d.key.1, d.key.2.1)
/-- Process `x` of game 3 and process `y` of the late game at the same number. -/
structure Twins (l : Log p π) (s : Late.State (kinds p π)) (x : Proc p π) (y : Late.Proc (kinds p π)) : Prop where
  party : y.party = x.party
  job : y.job = job' x.duty
  hello : y.hello = (x.nonce, x.spare.1)
  share : s.share y = x.s1
  named : y.named = keyOf x.duty
  line : ∀ a ∈ y.job.name, ∃ k ∈ s.stored y.party a, y.line = some k.line ∧ k.line.com = x.duty.who.com ∧
    k.line.root.name = x.duty.root ∧ (k.line.Fit ↔ x.duty.fit)
  batch : y.batch = x.batch.map fun b => (b.sid, b.M)
  own : y.own = x.own.map fun h => head' h.1
  seen : y.seen.map (fun W => (W.D, W.rest, W.V)) = x.seen.map fun V => (V.D, V.rest, V.V)
  halted : y.halted = x.halted
  points : y.points = x.points
  said : List.Forall₂ (fun d a => ∃ b ∈ x.batch, Says l b.sid d a.1) x.said y.said
  views : ∀ a ∈ y.said, a.2 <+: y.seen.elim [] (·.rest)
  gave : ∀ {n} a, x.duty.job = .reshare a n → ∀ b ∈ x.batch, ∀ V e, .shares V e ∈ y.said.map (·.1) → (s.gift x.party b.sid V).isSome
/-- A stored share of game 3 and the share of the late game with its path. -/
structure Paired (k : Held p π × Vec 5 Fq) (k' : Late.Share (kinds p π)) : Prop where
  party : k'.party = k.1.party
  name : k'.line.name = k.1.name
  key : k'.line.key = (k.1.rho, k.1.t)
  s1 : k'.s1 = k.2
  com : k'.line.com = k.1.record.com
  root : k'.line.root.name = k.1.root
  fit : k'.line.Fit ↔ k.1.fit
/-- A first opening of game 3 and of the late game, made in the batch of one of the processes `L`. -/
structure Marked (L : List (Proc p π)) (k : Mark) (k' : Late.Mark (kinds p π)) : Prop where
  sid : k'.sid = k.sid
  V : k'.V = k.V
  count : k'.count = k.count
  job : ∃ x ∈ L, x.batch.map (·.sid) = some k.sid ∧ k.job = x.duty.job ∧ k'.job = job' x.duty
  breaks : ∀ c a old, k'.job = .reshare c a → k'.line = some old →
    old.root.name = k.root ∧ (old.Fit → ¬ ((kinds p π).next c).Fit → k.breaks)
/-- The shares for honest newcomers in the vector `v` of the giver `x`, as game 3 notes them. -/
def sent (x : Proc p π) (v : List Fq) : ℕ → π.kem.CT → Vec 5 Fq := fun j ct => byNumber x.duty.next.com (fun l (k : Fin (5 * 256)) =>
  if l ∉ p.C ∧ Links z ct (x.duty.next.keys l) then (slice v l).getD k 0 else 0) j
/-- A vector that the late game keeps was sent by a process of a resharing, and game 3 has noted it. -/
def Handed (m : Mem p π) (g : (Party p × Digest × Digest) × List Fq) : Prop :=
  ∃ x, Dealer m.state g.1.2.1 g.1.1 x ∧ (∃ a n, x.duty.job = .reshare a n) ∧ Told x ∧ m.gifts (g.1.2.1, x.num x.party) = sent z x g.2
/-- Game 3 in `u`, and the simulator's memory over the late game in `v`, on the tables `T`. The shadow keeps all of the
typed state but the shares and rows that honest parties hold. The streams that the adversary may read are the same, and those
of game 3 follow the polynomials drawn at the start. -/
structure Rel (u : Mem p π × Log p π) (v : Mem p π × Late.State (kinds p π)) : Prop where
  state : v.1.state = { u.1.state with procs := v.1.state.procs, disk := v.1.state.disk, first := v.1.state.first }
  shadows : List.Forall₂ (fun x x' => x' = { x with s1 := x'.s1, mine := x'.mine, points := x'.points }) u.1.state.procs v.1.state.procs
  shares : v.1.state.disk.map (·.1) = u.1.state.disk.map (·.1)
  book : v.1.book = u.1.book
  dealt : v.1.dealt = u.1.dealt
  opened : v.1.opened = u.1.opened
  blank : v.1.gifts = 0
  shown : ∀ a l, u.1.Shown a.1 a.2 l → (v.1.streams a).1 = (u.1.streams a).1 ∧ (v.1.streams a).2 l = (u.1.streams a).2 l
  streams : ∀ (n : ℕ) x, u.1.state.procs[n]? = some x → ∀ b ∈ x.batch, u.1.streams (b.sid, x.num x.party) =
    (x.duty.rows b.M, byList x.duty.who.com b.M fun l t =>
      x.duty.who.com.at (trim (x.duty.rows b.M) (Reshare.dealt ω.1 x.duty.who.com n) t) l - v.1.items (b.sid, x.num x.party) l t)
  length : v.2.procs.length = u.1.state.procs.length
  procs : ∀ (n : ℕ) x, u.1.state.procs[n]? = some x → ∃ y, v.2.procs[n]? = some y ∧ Twins u.2 v.2 x y
  disk : List.Forall₂ Paired u.1.state.disk v.2.disk
  first : List.Forall₂ (Marked u.1.state.procs) u.1.state.first v.2.first
  gifts : ∀ g ∈ v.2.gifts, Handed z u.1 g
  pads : ∀ (n : ℕ) x y, u.1.state.procs[n]? = some x → v.2.procs[n]? = some y → ∀ b ∈ x.batch, ∀ V ∈ x.seen, ∀ i ∈ V.D, i ∈ p.C →
    y.pads i = padKey T z (nth ω.2) ((3 : Stage) = 3) u.1 x b.sid i
  disclosed : ∀ a ∈ u.1.opened, (a.2, a.1) ∈ v.2.disclosed
  backed : ∀ x ∈ u.1.state.procs, ∀ V ∈ x.seen, ∀ msg, .message msg ∈ V.rest → Backed u.1.state.approved x msg
  filled : ∀ (n : ℕ) x x', u.1.state.procs[n]? = some x → v.1.state.procs[n]? = some x' → ∀ b ∈ x.batch, ∀ h ∈ x.own,
    let a := (b.sid, x.num x.party); let r := x.duty.rows b.M; let c := x.duty.who.com; let σ := coefficients c (listed b.M) x.party h.1.sums
    gaps r c (listed b.M) x.party (v.1.items a) = v.1.items a ∧ x'.mine = filler c σ x.party ∧
      (a ∉ u.1.opened → (v.1.streams a).1 = r ∧ ∀ l ∉ p.C, (b.M l).isSome → (v.1.streams a).2 (x.num l) = some (filler c σ l - v.1.items a l))
/-- The same reply and related states, or game 3 has stopped. -/
def Alike {α : Type} (r : α × Mem p π × Log p π) (r' : α × Mem p π × Late.State (kinds p π)) : Prop :=
  (Clash r.2.2 ∨ Touch z r.2.1.book) ∨ r.1 = r'.1 ∧ Rel T z ω r.2 r'.2
/-- One call from related states, where game 3 has not stopped and is sound. The same draws give the same reply and related
states, unless game 3 stops. -/
def Mirrors [Inhabited π.kem.EK] (x : In p π ⊕ Move p π) : Prop := ∀ u v, ¬ Clash u.2 → ¬ Touch z u.1.book →
  Sound T z (nth ω.2) ((3 : Stage) = 3) enc u.1 u.2 → Rel T z ω u v →
  Coupled (Alike T z ω) 1 0 (fixed T (host 3 z ω enc mat Γ H E x u)) (fixed T (simHost z ω enc mat Γ H E x v))

/-- The two runs start related. -/
theorem rel_start : Rel T z ω (.empty, []) (.empty, lateStart) := by
  refine ⟨rfl, .nil, rfl, rfl, rfl, rfl, rfl, fun _ _ _ => ⟨rfl, rfl⟩, ?_, rfl, ?_, .nil, .nil, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [Mem.empty, lateStart]

/-! ## The steps, by move -/
/-- The setting of each step. -/
def Along (P : (p : Setup) → (π : Primitives) → [Inhabited π.kem.EK] → Table p π → Seeds p.N π → Late.Draws (kinds p π) → (Use × Digest → Bytes) →
    (Rho → Vec 6 Fq → List Fq) → Suite → (Bytes → Out) → (Rho → Mat) → Prop) : Prop :=
  ∀ p π [Inhabited π.kem.EK] T z ω enc mat (Γ : Suite) (_ : Γ.Good) H E, Fair p π enc → Apart z → Function.Injective ω.2 →
    P p π T z ω enc mat Γ H E
/-- The moves that the simulator plays on its shadow alone, with no move of the late game. -/
def Move.Quiet : Move p π → Prop
  | .draw .. | .answer .. | .attest .. | .approve .. | .endorse .. | .certify .. | .status _ => True
  | _ => False
namespace Step
/-- A read of the oracle by the adversary. -/
def Reads : Prop := Along fun p _ _ T z ω enc mat Γ H E => ∀ x : In p _, Mirrors T z ω enc mat Γ H E (.inl x)
/-- Moves of the shadow alone. -/
def Quiet : Prop := Along fun _ _ _ T z ω enc mat Γ H E => ∀ mv, Move.Quiet mv → Mirrors T z ω enc mat Γ H E (.inr mv)
def Start : Prop := Along fun _ _ _ T z ω enc mat Γ H E => ∀ i job c links, Mirrors T z ω enc mat Γ H E (.inr (.start i job c links))
def Receive : Prop := Along fun _ _ _ T z ω enc mat Γ H E => ∀ j who key c links sid V gifts n,
  Mirrors T z ω enc mat Γ H E (.inr (.receive j who key c links sid V gifts n))
def Deal : Prop := Along fun _ _ _ T z ω enc mat Γ H E => ∀ n M a o, Mirrors T z ω enc mat Γ H E (.inr (.deal n M a o))
def Test : Prop := Along fun _ _ _ T z ω enc mat Γ H E => ∀ n D h w s a, Mirrors T z ω enc mat Γ H E (.inr (.test n D h w s a))
def Parts : Prop := Along fun _ _ _ T z ω enc mat Γ H E => ∀ n g, Mirrors T z ω enc mat Γ H E (.inr (.parts n g))
def Sums : Prop := Along fun _ _ _ T z ω enc mat Γ H E => ∀ n o, Mirrors T z ω enc mat Γ H E (.inr (.sums n o))
def Coin : Prop := Along fun _ _ _ T z ω enc mat Γ H E => ∀ n, Mirrors T z ω enc mat Γ H E (.inr (.coin n))
def Vouch : Prop := Along fun _ _ _ T z ω enc mat Γ H E => ∀ n, Mirrors T z ω enc mat Γ H E (.inr (.vouch n))
def Pass : Prop := Along fun _ _ _ T z ω enc mat Γ H E => ∀ n τ, Mirrors T z ω enc mat Γ H E (.inr (.pass n τ))
def Release : Prop := Along fun _ _ _ T z ω enc mat Γ H E => ∀ n, Mirrors T z ω enc mat Γ H E (.inr (.release n))
def Take : Prop := Along fun _ _ _ T z ω enc mat Γ H E => ∀ n P τ, Mirrors T z ω enc mat Γ H E (.inr (.take n P τ))
def Message : Prop := Along fun _ _ _ T z ω enc mat Γ H E => ∀ n m a, Mirrors T z ω enc mat Γ H E (.inr (.message n m a))
def Vote : Prop := Along fun _ _ _ T z ω enc mat Γ H E => ∀ n, Mirrors T z ω enc mat Γ H E (.inr (.vote n))
def Disclose : Prop := Along fun _ _ _ T z ω enc mat Γ H E => ∀ n τ, Mirrors T z ω enc mat Γ H E (.inr (.disclose n τ))
/-- A win of game 3 from related states is a win of the late game. -/
def Ends : Prop := Along fun _ _ _ T z ω enc _ _ H E => ∀ (NG N : ℕ) y u v, Sound T z (nth ω.2) ((3 : Stage) = 3) enc u.1 u.2 →
  Rel T z ω u v → Wins 3 z H E NG N y u → LateWins H E NG N y v.2
/-- The late game under the simulator is one run of the simulator's host over both tables. -/
def Flattens : Prop := ∀ (p : Setup) (π : Primitives) [Inhabited π.kem.EK] enc mat (Γ : Suite) (_ : Γ.Good) H E (𝒜 : Adversary p π) (NG N : ℕ),
  simWins enc mat Γ H E NG N 𝒜 ≤ Env.closed.Pr do
    let z ← seeds π
    Late.game (format mat z.public) Γ H E NG N (simulator z enc mat Γ H E 𝒜)
end Step
end Gyre.Records.Typed.Lifted

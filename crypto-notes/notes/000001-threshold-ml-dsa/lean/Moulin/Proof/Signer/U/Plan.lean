import Moulin.Proof.Chain.Plan
import Moulin.Proof.Signer.U.Spec
open Common
noncomputable section
namespace Moulin.Proof.Firm
open Classical Finset Function Shared.Games Common Moulin.Proof.Box Moulin.Proof.Chain
open Shared.Gauss (Chal Key selfTarget)
open Common (Game Layer Gains Nothing)
variable (C : Caps)

def single (m : Form) : Game Unit Call.Reply Plea := .on Ora.law (pure ((), [], fun _ => []))
  (listing (answer (one C) (ideal C m)) fun x v _ => logged x v) fun o s => verdict o (passing s.1) s.2
def start : Common.P (Mat × Pair × State) := do
  let A ← sample (unif Mat); let s ← sample keyLaw; pure (A, s, State.start A (Common.image A s))
def host (m : Mode) (x : Ask) (σ : Pair × State) : Common.P (x.Reply × Pair × State) :=
  (fun y => (y.1, σ.1, y.2)) <$> reply (code C m σ.1) x σ.2
def Guard (good : Bool) (σ : Pair × State) : Prop := ∀ n ∈ σ.2.named, Passes n.1.row σ.1 ∧ (good → Good n.1 σ.2.A)
def added : (x : Ask) → x.Reply → Log → Log
  | .use u, some v, l => ⟨u, v⟩ :: l
  | _, _, l => l
def ending (o : Claim) (s : State) (l : Log) : Common.P Bool := s.named.elim (pure false) fun n => do
  let won ← o.1.elim (pure false) (wins (Proof.Chain.read s.set) n.1.row (s.pk n.2) l)
  pure (won || decide (∃ g ∈ o.2, Finds s.A s.T g))
def core : Game Mat Ask.Reply Claim := .on (fun _ : Bytes => unif Out) ((fun y => (y.1, y.2, [])) <$> start)
  (listing (host C .real) fun x v _ => added x v) fun o s => (· && decide (Guard false s.1)) <$> ending o s.1.2 s.2
def Splits : Prop := ∀ C B, (firm C).chance B ≤ ∑ κ ∈ range C.keys, (firm (one C)).chance ((toOne C κ).run B)
def Tests : Prop := ∀ C B, (firm (one C)).chance B ≤ (single C .tested).chance B
def Moves : Prop := ∀ C B (a : ℝ), 1 < a → a ≤ 2 ^ 16 → (single C .tested).chance B ≤
  eTable + psibar a ^ ((1 + C.resharings) / a) * (single C .moved).chance B ^ (1 - 1 / a)
def Plants : Prop := ∀ C B, (single C .moved).chance B ≤ (core C).chance ((toCore C).run B)

def told (m : Mode) (good : Bool) : Game Mat Ask.Reply Bool := .on (fun _ : Bytes => unif Out) start (host C m)
  fun b σ => pure (b && σ.2.named.isSome && decide (Guard good σ))
structure Book where (A : Mat) (named : Option (Class × PK × Vec 6 Fq)) (picks : Picks) (done : List (ℕ × Fin 4))
abbrev Up := Prog (Ask ⊕ Empty) (Two Ask.Reply Nothing)
def ask (y : Bytes) : Up Out := call (Sum.inl (Ask.f y))
def judge : Layer Mat Ask.Reply Claim Mat Ask.Reply Bool where
  σ := Book
  Z := Empty
  V := Nothing
  ν e := e.elim
  first A := pure (A, ⟨A, none, [], []⟩)
  host
    | .f y, b => .ask (.inl (.f y)) fun v => .ret (v, b)
    | .opens cls rho, b => .ask (.inl (.opens cls rho)) fun
      | some T => .ret (some T, { b with named := some (cls, ⟨rho, b.A, high T⟩, T) })
      | none => .ret (none, b)
    | .use (.commit no i m aw sh), b => match b.named with
      | some (cls, pk, _) => digest ask pk m >>= fun mu => .ask (.inl (.use (.commit no i m aw sh))) fun
        | some w => (fun p => (some w, { b with
            picks := (p.map fun p => ((no, i), picked b.A mu (digits w aw sh) p)).toList ++ b.picks })) <$>
            pickOffset cls.row ask b.A mu (digits w aw sh)
        | none => .ret (none, b)
      | none => .ask (.inl (.use (.commit no i m aw sh))) fun v => .ret (v, b)
    | .use (.release no i), b => .ask (.inl (.use (.release no i))) fun
      | some z => .ret (some z, { b with done := (no, i) :: b.done })
      | none => .ret (none, b)
    | .use u, b => .ask (.inl (.use u)) fun v => .ret (v, b)
  last o b := b.named.elim (pure false) fun n => do
    let x ← o.1.elim (pure none) (spots ask n.2.1)
    pure (decide ((∃ y ∈ x, (∀ e ∈ b.picks, e.2 = y.1 → e.1 ∉ b.done) ∨ y.2) ∨ ∃ g ∈ o.2, Finds b.A n.2.2 g))
def pleaded (o : Claim) (s : State × Picks) : Common.P Bool := s.1.named.elim (pure false) fun n => do
  let x ← both s.1.set (s.1.pk n.2) o
  pure (decide ((∃ y ∈ x, New s.1.tries s.2 y.1 ∨ y.2) ∨ ∃ g ∈ o.2, Finds s.1.A s.1.T g))
def kept : Game Mat Ask.Reply Claim := .on (fun _ : Bytes => unif Out) ((fun y => (y.1, y.2, [])) <$> start)
  (listing (host C .set) fun x v σ => noted x v σ.2) fun o s => (· && decide (Guard true s.1)) <$> pleaded o (s.1.2, s.2)
def Judges : Prop := ∀ C B, (core C).chance B ≤ (told C .real false).chance (judge.run B)
def Guards : Prop := ∀ C B, (told C .real false).chance B ≤ (told C .real true).chance B + eMatrix
def Dithers : Prop := ∀ C B, (told C .real true).chance B ≤ dithered ^ (4 * C.blocks) * (told C .split true).chance B
def Tilts : Prop := ∀ C L B, TheoremG L → Mixes → let N : ℕ := min C.blocks C.opens
  (told C .split true).chance B ≤
    (L.s0 ^ N * L.σ ^ C.opens) ^ (1 / 512 : ℝ) * (told C .sim true).chance B ^ (511 / 512 : ℝ) + N * L.eps
def Sets : Prop := ∀ C B (v : Gains), v.Bounds Ask.isOra B → let n := 34 * C.opens + 6
  Near ((told C .sim true).chance B) ((told C .set true).chance B) (v.freshX 1 n C.opens eCell) (v.freshE 1 n C.opens eCell)
def Backs : Prop := ∀ C B, (told C .set true).chance (judge.run B) ≤ (kept C).chance B
def Counts : Prop := (∃ ans, judge.Reads Ask.isOra Ask.isOra (fun _ => ()) ans id) ∧
  judge.Steps Ask.isOra (onBelow Ask.isOra) (fun _ => True) 34

def plain (k : Mat → PMF (Vec 6 Fq)) (last : Claim → State × Picks → Common.P Bool) : Game Mat Ask.Reply Claim :=
  .on (fun _ : Bytes => unif Out) (do let A ← sample (unif Mat); let T ← sample (k A); pure (A, State.start A T, []))
    (listing (reply (early C)) noted) last
def unseen (o : Claim) (s : State × Picks) : Common.P Bool := s.1.named.elim (pure false) fun n =>
  (fun x => decide (∃ y ∈ x, ¬ Hidden s.1.tries s.2 y.1)) <$> both s.1.set (s.1.pk n.2) o
variable {Q : Type} (hash : Bytes → Prog Q (fun _ => Out) Out) (fresh : Side → Prog Q (fun _ => Out) Out)
def sampled (o : Claim) (s : State × Marks) : Prog Q (fun _ => Out) Bool := s.1.named.elim (pure false) fun n =>
  (fun x => decide (∃ y ∈ x, s.1.set y.1 = none ∨ s.2 y.1 ≠ none)) <$>
    o.1.elim (pure none) (spots (look hash s.1.set) (s.1.pk n.2))
def rounds : Game Mat Ask.Reply Claim := .on (fun _ : Q => unif Out)
  (do let A ← sample (unif Mat); let T ← sample (unif (Vec 6 Fq)); pure (A, State.start A T, fun _ => none))
  (looping C hash fresh) (sampled hash)
def drawn : Game Mat Ask.Reply Claim := rounds C call fun _ => sample (unif Out)
def tabled : Game Mat Ask.Reply Claim := rounds C (Q := Bytes ⊕ Side) (fun y => call (Sum.inl y)) fun a => call (Sum.inr a)
def Swaps : Prop := ∀ C B, (kept C).chance B ≤
  swapped ^ C.opens * (500 / 131 * (plain C (fun A => keyLaw.map (Common.image A)) judged).chance B)
def Keys : Prop := ∀ C B, (plain C (fun A => keyLaw.map (Common.image A)) judged).chance B ≤
  (plain C (fun _ => unif _) judged).chance B + mlwe ((toKey C).run B)
def Parts : Prop := ∀ C B, (plain C (fun _ => unif _) judged).chance B ≤
  (plain C (fun _ => unif _) unseen).chance B + 131 / 500 * (Shared.GamesMoulin.Strong.msis ((toShort C).run B) + eKey)
def Loops : Prop := ∀ C B, (plain C (fun _ => unif _) unseen).chance B ≤ looped ^ C.opens * (drawn C).chance B
def Fresh : Prop := ∀ C B, C.opens ≤ 2 ^ 200 → (drawn C).chance B ≤ (tabled C).chance B
def Solves : Prop := ∀ C B, (tabled C).chance B ≤ selfTarget ((toSis C).run B) + 1 / 2 ^ 256
end Moulin.Proof.Firm

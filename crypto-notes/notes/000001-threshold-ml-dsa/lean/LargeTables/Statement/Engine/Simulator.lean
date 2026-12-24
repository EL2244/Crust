import LargeTables.Statement.Engine.Ideal
import SeedEngine.Statement.Simulator

/-! # The engine for large groups: the simulator and the theorem

**The simulator runs the code of the honest parties on hidden streams of its own.** It takes zero for the private values of parties outside C', and for each
given wire the polynomial with zero slots through the points of C'. When one of its parties passes, it names its own values as shifts and its own points
of C'. It hands calls of the hash on, sets no value of it, reads no call of the environment and does not rewind, and it works as the honest parties do,
once the table is read entry by entry.
Realizes is Theorem 6 of proofs/seed-engine-large.md under (P1) to (P4), for the class of programs in Program.

**Against proofs/seed-engine-large.md.** Its simulator sends uniform values and moves the last message of Blind. This one does not, and the term for a batch is
5 ∑ 1/k where Theorem 6 has 4. A ring in which the setting names further rows, used or not, adds 28/k for each call, which Theorem 6 does not pay. One set-up, and any keys as inputs of names. All holders send each place by values. A chosen wire is dealt in one step (layout 2).
The layouts 1, 2, 3, 5 and 8 are instances, layout 4 is covered for rows that read wires with the rows of their domain, layout 6 is a case of the second step in Wedge
that no claim shows to exist, and layout 7 is not covered. Names count the inputs on which an honest party starts. Steps stand
for the five tests of a run, and each call counts as many fields as there are holders. The terms for notes and lucky calls read the calls alone.

**The specified engine is no instance.** It hashes salts, the plan, the
points under the MAC of a list and the name of a list, calls the chain on empty replies, takes layouts 6 and 7 and further rows on given wires and casts,
and stops at 16 nodes where Meets has 15.

**Limits.** All holders send in each round, so one silent holder stops a batch. A supply with no list, in which each holder reads its own key alone, also has the
property Shifts. Among two or more holders a batch passes on it only by luck, which is not proved. The work of the simulator is not counted.

**Not covered.** Owned wires and the words of echoes, inputs, open, covered, loose and sum places, claims, ties and the link, programs that are not sealed,
public replies, forms (a) to (d), the end of the packed file, the wedge on columns and keys of four or more (the file Wedge has keys of three on points), the remark on a second set C⁺,
addresses, PRF terms and the set-up, adaptive corruption, quantum calls and copied memory. -/
noncomputable section
namespace LargeTables
open Finset Function Classical Common SeedEngine

namespace Setting
variable {G : Setting} (C C' : Finset G.H)
variable (G) in
/-- The runs, the run of each party on a name, and the points of C' that were named for outputs, by last digest. -/
structure Sim where
  parties : G.Parties
  run : G.Dg → G.H → ℕ := 0
  named : G.Dg → Option G.Vectors := fun _ => none
/-- The state of a run that has begun. -/
def Run.state : G.Run → Option G.Live | .unused => none | .live L | .stopped L | .passed L => some L
namespace Sim
variable (s : G.Sim)
/-- The points of the honest parties on a name. -/
def points (rid : G.Dg) (j : G.H) : G.Pts :=
  ((s.parties.runs j (s.run rid j)).state.map fun L => L.points (s.parties.table C C' L.prog) j).getD 0
/-- The values of the polynomials through these points: slots of wires, and the parities of lifts. -/
def shift (P : G.Program) (rid : G.Dg) : G.Vals := let y := s.points C C' rid
  (fun ρ x => (P.shape ρ x).values Cᶜ (y · ρ (.prog x)), fun ρ l a => (G.kind G.bit).out ((G.kind G.bit).extend Cᶜ
    (fun j => (G.down ρ l).red (y j ρ (.seed l) + y j ρ (.root l))) ((G.kind G.bit).slots.a a)))
/-- Their points at all holders. -/
def vectors (rid : G.Dg) : G.Vectors := fun ρ x l => (G.kind ρ).extend Cᶜ (s.points C C' rid · ρ (.prog x)) ((G.kind ρ).pts.x l)
/-- The point of i on a given wire: zero slots, and the points of C'. -/
def given (P : G.Program) (t : G.Store) (i : G.H) (ρ : G.Rg) (x : G.Wire ρ) : G.P ρ :=
  (G.kind ρ).fill (P.shape ρ x).used C' 0 (fun l => (P.given l t
    (fun g ρ' x' => (s.named g).map fun y => ((P.shape ρ x).used, y ρ' x' l)) ρ x).getD 0) i
end Sim

/-- A program over the hash, on the side of the adversary. -/
def hashed {α : Type} (p : G.Code α) : Prog G.Both (Both.Ans G) α := p.via fun z => call (Sum.inr (Adv.hash z))
/-- **The ideal world's answer to a call.** Stored wires and private values go to the functionality, results come from it, and the state of the simulator reads
the points and private values of C' that the functionality shows, and nothing else
of them. -/
def front (X : G.Profile) : (c : G.Call) → G.Sim → Prog G.Both (Both.Ans G) (Call.Ans G c × G.Sim) :=
  let user (c : G.User) : Prog G.Both (Both.Ans G) (User.Ans G c) := call (Sum.inl c)
  let adv (c : G.Adv) : Prog G.Both (Both.Ans G) (Adv.Ans G c) := call (Sum.inr c)
  fun
  | .hash z, s => (·, s) <$> adv (.hash z)
  | .fix k, s => (fun _ => ((), { s with parties := s.parties.fix k })) <$> adv .ready
  | .store ρ l y, s => (·, s) <$> user (.store ρ l y)
  | .draw i, s => (·, s) <$> user (.draw i)
  | .start i x priv, s => do
    match ← user (.start i x priv), X x with
    | some (rid, n), some y =>
      let shown : G.Priv ← adv (.chosen i n); let t : G.Store ← adv .points
      let o := s.parties.begin C C' i n { prog := y.prog, rid, priv := shown, given := s.given C' y.prog t i }
      pure (some (rid, o.1), { s with parties := o.2, run := update s.run rid (update (s.run rid) i n) })
    | _, _ => pure (none, s)
  | .reply i n e, s => do
    let o ← hashed (s.parties.reply C C' i n e); let s' := { s with parties := o.2 }
    match s.parties.runs i n, o.2.runs i n with
    | .live _, .passed L => do
      adv (.pass i n (L.seen.map (·.1)) (s'.shift C C' L.prog L.rid) (s'.vectors C C' L.rid))
      pure (o.1, { s' with named := update s.named L.now (some ((s.named L.now).getD (s'.vectors C C' L.rid))) })
    | _, _ => pure (o.1, s')
  | .result i n, s => (·, s) <$> user (.result i n)
/-- The simulator draws its hidden streams and serves the environment. -/
def simulated (X : G.Profile) {α : Type} (A : Prog G.Call (Call.Ans G) α) : Prog G.Both (Both.Ans G) α := do
  let t ← sample (unif G.Table)
  Prod.fst <$> A.serve (front C C' X) { parties := { hid := t } }

/-! ## The bound -/
/-- The counts of an environment: calls of the hash, steps of honest parties (starts and replies), salts and names. -/
structure Counts where (hashes steps salts names : ℕ)
/-- The input of a start that the party takes. -/
def Call.taken : (c : G.Call) → Call.Ans G c → Option G.Name | .start _ x _, some _ => some x | _, _ => none
def Counts.Bound (N : Counts) {α : Type} (A : Prog G.Call (Call.Ans G) α) : Prop :=
  A.Calls (fun | .hash _ => true | _ => false) N.hashes ∧ A.Calls (fun | .start .. | .reply .. => true | _ => false) N.steps ∧
  A.Calls (fun | .draw _ => true | _ => false) N.salts ∧ SeedEngine.Setting.Few Call.taken N.names A ∅
/-- All calls of the hash. A step makes one at most. -/
def Counts.calls (N : Counts) : ℕ := N.hashes + N.steps
/-- Q_h: the calls, the digests and salts in them, and the salts that are drawn. -/
def Counts.all (N : Counts) (G : Setting) : ℕ := (1 + Fintype.card G.H) * N.calls + N.salts
/-- The sum of 1/k over the rings in which further rows have names. -/
def spare (G : Setting) : ℝ := ∑ ρ with Nonempty (G.Further ρ), 1 / (residues (G.Λ ρ) : ℝ)
/-- ε_large, for a bound η on ∑ 1/k over the rings of a program. Each step tests one sum at most. The last term pays for further rows. -/
def bound (G : Setting) (N : Counts) (η : ℝ) : ℝ :=
  3 * (N.all G : ℝ) ^ 2 / Fintype.card G.Dg + (N.calls + N.steps) / Fintype.card G.Mac + N.calls * (14 * η) + N.names * (5 * η) + N.calls * (28 * G.spare)
/-- All programs of the profile meet the rules, their supplies have the property for C', and η bounds their rings. -/
def Profile.Ok (X : G.Profile) (η : ℝ) : Prop := ∀ x y, X x = some y → y.prog.Good ∧ y.prog.Shifts C' ∧ y.prog.load ≤ η
end Setting

/-- **Theorem 6, for sealed programs on dealt words.** The engine and the simulator over the functionality lie within ε_large for every environment with
counted calls. -/
def Realizes : Prop := ∀ (G : Setting) (C C' : Finset G.H) (X : G.Profile) (η : ℝ), G.Ok → C ⊆ C' → #C' = G.f → X.Ok C' η → 0 ≤ η →
  ∀ (α : Type) (A : Prog G.Call (Setting.Call.Ans G) α) (N : Setting.Counts), N.Bound A →
    statDist ((Setting.real C C' X).law A) ((Setting.func C C' X).law (Setting.simulated C C' X A)) ≤ G.bound N η
/-- **In numbers,** among up to 256 holders, with digests of 64 bytes, MACs of 32, and two check rings with 2^256 residues beside one with q^11, and names for further rows
in at most one ring, which has 2^256 residues or more. At 2^128 calls (steps
among them), salts and names the bound is under 2^-120, and at 2^64 under 2^-183. -/
def EngineNumbers : Prop := ∀ (G : Setting) (N : Setting.Counts), Fintype.card G.H ≤ 256 → Fintype.card G.Dg = 2 ^ 512 → Fintype.card G.Mac = 2 ^ 256 →
  G.spare ≤ 1 / 2 ^ 256 → let η : ℝ := 2 / 2 ^ 256 + 1 / 8380417 ^ 11
  (N.calls ≤ 2 ^ 128 → N.salts ≤ 2 ^ 128 → N.names ≤ 2 ^ 128 → G.bound N η ≤ 1 / 2 ^ 120) ∧
  (N.calls ≤ 2 ^ 64 → N.salts ≤ 2 ^ 64 → N.names ≤ 2 ^ 64 → G.bound N η ≤ 1 / 2 ^ 183)

end LargeTables

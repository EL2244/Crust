import SeedEngine.Statement.Ideal

/-! # The engine on seeds: what the functionality promises

Claims on the functionality alone. Any program makes calls on both sides, so it stands for the honest parties, the simulator and
the environment together. The claims read the *log*, the list of all calls with their answers, and no inner state. They hold on
each log that can occur. They are promises on what results hold. What is shown, noted and hidden is in `Statement.Secrecy`. -/
noncomputable section
namespace SeedEngine
open Finset Function Classical Common

namespace Setting
variable (G : Setting) [G.Chosen]

/-- Calls with their answers, the newest first. -/
abbrev Log := List ((c : G.Both) × Both.Ans G c)

variable {G}

/-- The program, run to its end. The result is the log. -/
def logged {α : Type} (A : Prog G.Both (Both.Ans G) α) : Prog G.Both (Both.Ans G) G.Log :=
  Prod.snd <$> A.serve (fun c (l : G.Log) => (fun a => (a, ⟨c, a⟩ :: l)) <$> call c) []

namespace Log
variable (l : G.Log)

/-- The log can occur with some program. -/
def Occurs (X : G.Profile) (M : G.Program → G.Matching) : Prop :=
  ∃ (α : Type) (A : Prog G.Both (Both.Ans G) α), l ∈ ((func X M).law (logged A)).support

/-- Party `i` joined with the input `x` and the private values `a`, and got the name `rid` and the run `n`. -/
def Started (i : G.H) (n : ℕ) (x : G.Name) (a : G.Priv) (rid : G.Dg) : Prop := ⟨.inl (.start i x a), some (rid, n)⟩ ∈ l

/-- The name `rid` was given for an input that holds the request `y`. -/
def Names (X : G.Profile) (rid : G.Dg) (y : G.Request) : Prop := ∃ i n x a, l.Started i n x a rid ∧ X.parse x = some y

/-- Party `i` read the result `out` of its run on the name `rid`. -/
def Passed (rid : G.Dg) (i : G.H) (out : G.Result) : Prop :=
  ∃ n x a, l.Started i n x a rid ∧ ⟨.inl (.result i n), some out⟩ ∈ l

/-- The adversary spoiled the name. -/
def Spoiled (rid : G.Dg) : Prop := ∃ a, ⟨.inr (.spoil rid), some a⟩ ∈ l
end Log

/-- The streams that the adversary named. Its first call counts. -/
def Log.fixed : G.Log → Option (G.Program → G.Dg → G.Sets → G.Stream)
  | [] => none
  | ⟨.inr (.fix k), _⟩ :: l => some ((fixed l).getD k)
  | _ :: l => fixed l

/-- The replies `e` are a *true run* on the values `h` and the private values `x`: kept and open places have their true replies,
the inputs of all honest targets stand, and all claims, ties and public tests hold. -/
def Program.TrueRun (P : G.Program) (h : G.Hand) (x : G.H → G.Priv) (e : G.Replies) : Prop :=
  P.Values h ∧ (∀ p, P.Checked p → e p = P.truth h x e p) ∧
  (∀ j ∈ P.targets, j ∉ G.corrupt → P.allowed j (x j) ∧ P.Stands h x e j) ∧
  (∀ c, P.Holds h e c) ∧ (P.Linked → P.gap h e = 0) ∧ ∀ r, 1 ≤ r → r ≤ P.depth → P.test r (P.pub (P.before (r + 1) e))

/-- What `i` holds of an output with the value `v` and the points `y`. -/
def Output.heldBy {s : G.S} (u : G.Output (G.kind s)) (rid : G.Dg) (v : (G.kind s).P) (y : G.H → (G.kind s).P) (i : G.H) :
    G.Held s :=
  ⟨u.tag.map fun a => ⟨rid, a, u.wire.slot, u.knows⟩, y i, if i ∈ u.knows then some v else none⟩

variable (G) in
/-- A reading of a log: the names that have passed, and for each its digest, values, replies and points of outputs. -/
structure Reading where
  done : Set G.Dg
  digest : G.Dg → G.Dg
  hand : G.Dg → G.Hand
  run : G.Dg → G.Replies
  pts : G.Dg → G.Outs

/-- The value of a wire of the batch. -/
def Reading.value (R : G.Reading) (rid : G.Dg) (P : G.Program) {k : Kind G.H G.σ} (w : G.Wire k) : k.P :=
  P.wire w none (R.hand rid) (R.run rid)

/-- The reading explains the log. -/
structure Reading.Explains (R : G.Reading) (X : G.Profile) (l : G.Log) : Prop where
  /-- Each result holds the digest, the public values and the outputs of its name. -/
  results : ∀ rid y i out, l.Names X rid y → l.Passed rid i out → rid ∈ R.done ∧ out.digest = R.digest rid ∧
    (∃ got, out.shown = y.prog.showing i (R.run rid) got) ∧
    ∀ s o, out.held s o = (y.prog.out s o).map fun u => u.heldBy rid (R.value rid y.prog u.wire) (R.pts rid s o) i
  /-- The points of an output lie on one polynomial of degree `f` with the value of its wire. -/
  shares : ∀ rid ∈ R.done, ∀ y, l.Names X rid y → ∀ s o u, y.prog.out s o = some u → R.value rid y.prog u.wire ∈ (G.kind s).W ∧
    (G.kind s).pts.Shares ((G.kind s).slot u.wire.slot) Set.univ G.f (R.pts rid s o) (R.value rid y.prog u.wire)
  /-- The replies are a true run on the private values that the parties handed in. -/
  true : ∀ rid ∈ R.done, ∀ y, l.Names X rid y →
    ∃ x, (∀ j n x' a, l.Started j n x' a rid → x j = a) ∧ y.prog.TrueRun (R.hand rid) x (R.run rid)
  /-- A carried wire has the value of the output at the address that the program names. The batch that the address names has
  passed, and its digest is the one in the request. -/
  carried : ∀ rid ∈ R.done, ∀ y, l.Names X rid y → ∀ s c a, y.prog.reads s c = some a →
    a.rid ∈ R.done ∧ R.digest a.rid = (y.source s c).1 ∧ ∃ y' u, l.Names X a.rid y' ∧ y'.prog.out s (y.source s c).2 = some u ∧
      u.tag = some a.tag ∧ u.wire.slot = a.slot ∧ u.knows = a.knows ∧ (R.hand rid).car s c = R.value a.rid y'.prog u.wire
  /-- A lasting wire has a value that was stored. -/
  lasting : ∀ rid ∈ R.done, ∀ y, l.Names X rid y → ∀ s n, y.prog.needs s n →
    ∃ z, ⟨.inl (.store s n ((R.hand rid).las s n) z), ()⟩ ∈ l
  /-- The streams of all sets but `C⁺` are the ones that the adversary named for the program. -/
  streams : ∀ rid y, l.Names X rid y → ∃ k, l.fixed = some k ∧ ∀ U, U ≠ G.plus → (R.hand rid).t U = k y.prog rid U
  /-- What a party reads out are the values on these streams. A late read is answered only on a name that has passed. -/
  reads : ∀ i n x a rid y (late : Bool) r, l.Started i n x a rid → X.parse x = some y → ⟨.inl (.peek i n late), some r⟩ ∈ l →
    (late → rid ∈ R.done) ∧ r = (if late then y.prog.late else y.prog.early) i (Program.held i (R.hand rid).t)

end Setting
open Setting

/-- **One request for a name.** All that join a name are honest and hold one input, and a party joins a name once. -/
def OneRequest : Prop := ∀ (G : Setting) [G.Chosen] (X : G.Profile) (M : G.Program → G.Matching) (l : G.Log), l.Occurs X M →
  ∀ rid i n x a j m x' a', l.Started i n x a rid → l.Started j m x' a' rid →
    i ∉ G.corrupt ∧ x = x' ∧ (i = j → n = m ∧ a = a')

/-- **All have joined.** A target passes only if all honest targets have joined the name. -/
def AllJoin : Prop := ∀ (G : Setting) [G.Chosen] (X : G.Profile) (M : G.Program → G.Matching) (l : G.Log), l.Occurs X M →
  ∀ rid y i out, l.Names X rid y → l.Passed rid i out → ∀ j ∈ y.prog.targets, j ∉ G.corrupt → ∃ n x a, l.Started j n x a rid

/-- **One digest.** Two results hold one digest exactly if they belong to one name. -/
def OneDigest : Prop := ∀ (G : Setting) [G.Chosen] (X : G.Profile) (M : G.Program → G.Matching) (l : G.Log), l.Occurs X M →
  ∀ rid i out rid' j out', l.Passed rid i out → l.Passed rid' j out' → (out.digest = out'.digest ↔ rid = rid')

/-- **No pass beside a spoil.** If a name was spoiled, no result on it is read, before or after. -/
def SpoilEnds : Prop := ∀ (G : Setting) [G.Chosen] (X : G.Profile) (M : G.Program → G.Matching) (l : G.Log), l.Occurs X M →
  ∀ rid i out, l.Spoiled rid → ¬ l.Passed rid i out

/-- **A sealed program is never spoiled.** -/
def SealedStays : Prop := ∀ (G : Setting) [G.Chosen] (X : G.Profile) (M : G.Program → G.Matching) (l : G.Log), l.Occurs X M →
  ∀ rid y, l.Names X rid y → y.prog.Sealed → ¬ l.Spoiled rid

/-- **One sharing.** Let `C ⊆ C⁺`, and let all programs have their shape. For each output there are one value and one polynomial of
degree `f`, so that each result on the name holds its point, and the value if the party knows it. All results show the same
values at places with no private reply. -/
def OneSharing : Prop := ∀ (G : Setting) [G.Chosen], G.corrupt ⊆ G.plus.1 → ∀ (X : G.Profile) (M : G.Program → G.Matching),
  (∀ x y, X.parse x = some y → y.prog.Shape X) → ∀ l : G.Log, l.Occurs X M → ∀ rid y, l.Names X rid y →
    (∀ s o u, y.prog.out s o = some u → ∃ v ∈ (G.kind s).W, ∃ z,
      (G.kind s).pts.Shares ((G.kind s).slot u.wire.slot) Set.univ G.f z v ∧
      ∀ i out, l.Passed rid i out → out.held s o = some (u.heldBy rid v z i)) ∧
    ∀ i out j out', l.Passed rid i out → l.Passed rid j out' → ∀ p, y.prog.target p = none → out.shown p = out'.shown p

/-- **Results are those of true runs, carried wires are the ones at their addresses, and parties read out values of these runs.**
Under the same premises each log has a reading that explains it. The claim names some stream of `C⁺` for each name, and no
distribution of it. -/
def Computes : Prop := ∀ (G : Setting) [G.Chosen], G.corrupt ⊆ G.plus.1 → ∀ (X : G.Profile) (M : G.Program → G.Matching),
  (∀ x y, X.parse x = some y → y.prog.Shape X) → ∀ l : G.Log, l.Occurs X M → ∃ R : G.Reading, R.Explains X l

end SeedEngine

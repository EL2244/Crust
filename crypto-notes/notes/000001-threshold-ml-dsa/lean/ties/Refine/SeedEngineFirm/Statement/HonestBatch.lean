import Refine.SeedEngineFirm.Statement.Mirror
import Refine.SeedEngineFirm.Statement.Safe
/-! # The two parts of a point of a batch add up

These claims read no code. A party of a batch keeps one set of keys and takes any replies. A reply erases the masks that it moves, so mirrors
are described by the calls that lead to them. -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest
open Aeneas Aeneas.Std Rust seed_engine Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine.program hiding Ring Unit

variable (aes : Cipher) (k : keys.Keys)
/-- One call of send, take or finish leads from x to y. -/
def Steps (x y : Member) : Prop := (∃ o, x.send aes k = .ok (o, y)) ∨ ∃ b : Slice U8,
  (∃ o, x.take aes k (bytes b.val) = .ok (o, y)) ∨ ∃ o, x.finish (bytes b.val) = .ok (o, y)
/-- The states of a party of a batch on the keys k, whose caller does not call settle. -/
inductive Batched : Member → Prop
  | start c s q (held : Slice U8) P (coins : Array U8 64#usize) x out : FirmOk P → Manned P.terms c → q.body.val.length < 2 ^ 32 →
      Member.start aes k c s q (bytes held.val) P (bytes coins.val) = .ok (x, out) → Batched x
  | step x y : Batched x → Steps aes k x y → Batched y
  | gift x y : Batched x → Gift x.toParty y → Batched (x.on y)
  | «open» x : Batched x → Batched x.openBatch.2
/-- The link enters values on shown wires alone. Programs keep this rule, and FirmOk does not hold it. -/
def Entered (P : Plan) : Prop := ∀ d ∈ dealers P, ∀ u ∈ d.sums.val, (node P u.nu_bits.val).op = .Shown ∧ (node P u.quotients.val).op = .Shown
/-- The mirrors of the holder and the shadows that calls other than probe reach on the batch x. Public vectors and values on sets are those of
x in all lanes, and a given wire takes its part once. -/
inductive Reflects (x : Member) : Glass → Prop
  | holder : Reflects x (.holder x.plan)
  | shadow u : (∀ p, (u p).There → u p = x.mem.publics p) → Reflects x (.onReplies x.plan u)
  | picks g p l : Reflects x g → p < x.plan.publics.val.length → x.mem.publics p = .lanes l → Reflects x (g.setPublic p (.lanes l))
  | «show» g p : Reflects x g → p < x.plan.publics.val.length →
      Reflects x (g.setPublic (p + if g.shadow then 0 else x.plan.publics.val.length) (x.mem.publics p))
  | enter g w U : Reflects x g → (node x.plan w).op = .OfSet U → Reflects x (g.setValue w (x.mem.values w))
  | give g w v : Reflects x g → (node x.plan w).op = .Given → ¬ (g.mem.points w).There → Reflects x (g.setPoint w v)
  | form g keys names wanted : Reflects x g → (g.shadow = false → keys = some k ∧ names = [x.rid]) →
      Reflects x (g.form aes keys names wanted).2
/-- If the three vectors are there, the first two add up to the third. -/
def Adds (a b c : Vec) : Prop := a.There → b.There → c.There → a.add b = c

/-- **The two parts of a point add up.** If they do so on given wires, they do so on all wires, and the values of drawn wires agree. -/
def BatchPartsAdd : Prop := Words64 → ∀ aes k x g h, Either k → Batched aes k x → Entered x.plan → Reflects aes k x g → Reflects aes k x h →
  g.shadow = false → h.shadow = true → (∃ M, IsMirror M g) → (∃ M, IsMirror M h) →
  let At (w : ℕ) := Adds (g.mem.points w) (h.mem.points w) (x.mem.points w)
  (∀ w < x.plan.nodes.val.length, (node x.plan w).op = .Given → At w) → ∀ w < x.plan.nodes.val.length, At w ∧
    (IsDrawn x.plan w → (g.mem.points w).There → ((x.mem.points w).There → g.mem.points w = x.mem.points w) ∧
      ((x.mem.values w).There → g.mem.values w = x.mem.values w))
/-- **So do the lanes that some calls of probe ask for** in any mirror g. On a drawn wire they are the lanes of the party, in points and in known
values. Other wires stay. -/
def ProbedAdds : Prop := Words64 → ∀ aes k x (g : Glass) (calls : List (List (ℕ × ℕ))), Either k → Batched aes k x → Entered x.plan →
  g.plan = x.plan → let P := x.plan; let z := (calls.foldl (·.probed · (allDrawn aes P k [x.rid])) g).mem
  (∀ w, (∀ i, (w, i) ∉ calls.flatten) → z.points w = g.mem.points w ∧ z.values w = g.mem.values w) ∧
  ∀ w i, (w, i) ∈ calls.flatten → w < P.nodes.val.length → i < (node P w).count.val →
    (node P w).ring = .Residue ∨ (node P w).ring = .Short → IsDrawn P (maskOr P w) → let lane := lanesOf i 1
    (∀ h, Reflects aes k x h → h.shadow = true → (∃ M, IsMirror M h) → (h.mem.points w).There → (x.mem.points w).There →
      (lane (z.points w)).add (lane (h.mem.points w)) = lane (x.mem.points w)) ∧
    (IsDrawn P w → ((x.mem.points w).There → lane (z.points w) = lane (x.mem.points w)) ∧
      ((x.mem.values w).There → lane (z.values w) = lane (x.mem.values w)))
/-- **A step keeps** plan, name and public vectors. Unless it stops the party, it keeps given points and values on sets of the caller's wires. -/
def BatchKeeps : Prop := ∀ aes k x y, Either k → Batched aes k x → Entered x.plan → Steps aes k x y → y.plan = x.plan ∧ y.rid = x.rid ∧
  (∀ p < x.plan.publics.val.length, (x.mem.publics p).There ∨ (shown x.plan p).given → y.mem.publics p = x.mem.publics p) ∧
  (y.stage ≠ .Stopped → ∀ w < x.plan.own_wires.val, ((node x.plan w).op = .Given → y.mem.points w = x.mem.points w) ∧
    ∀ U, (node x.plan w).op = .OfSet U → y.mem.values w = x.mem.values w)

end Refine.SeedEngineFirm.Honest

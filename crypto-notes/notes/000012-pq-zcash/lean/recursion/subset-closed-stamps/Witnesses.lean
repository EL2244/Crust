import StampDerivationSoundness
import StampStepTracing
import FeeLadderBinding
import PoolBalanceInvariant
/-! Instances that meet the hypotheses, and variants for which the conclusions fail. -/
namespace StampWitness

section Stamps
open Prune

/-- A hash into one byte. It has collisions, but none on the inputs used below. -/
def H : Inp Nat Nat Nat → Nat
  | .leaf x => (7 * x + 1) % 256
  | .node a b => (11 * a + 29 * b + 2) % 256
  | .toll t a => (13 * t + 17 * a + 3) % 256

def pair : PT Nat Nat Nat := .node (.leaf 1) (.leaf 2)
/-- join 1 and 2, add the toll 9, join 3 -/
def full : PT Nat Nat Nat := .node (.toll 9 pair) (.leaf 3)
/-- trim leaf 2 -/
def trimmed : PT Nat Nat Nat := .node (.toll 9 (.leaf 1)) (.leaf 3)
/-- cut leaf 3 -/
def opening : PT Nat Nat Nat := .node (.toll 9 (.leaf 1)) (.cut (H (.leaf 3)))

def witnessed (x : Nat) : Prop := x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4
def base (U : PT Nat Nat Nat) : Prop := ∃ x, U = .leaf x ∧ witnessed x
/-- statement 4 may be upgraded to statement 3 -/
def up (x y : Nat) : Prop := x = 4 ∧ y = 3

/-- all five rules, the last line first -/
def lines : List (Rule Nat Nat Nat) :=
  [.trim full trimmed, .join (root H (.toll 9 pair)) (H (.leaf 3)), .upg 4 3, .use (.leaf 4),
    .toll 9 (root H pair), .join (H (.leaf 1)) (H (.leaf 2)), .use (.leaf 2), .use (.leaf 1)]

theorem H_collides : Collision H (fun _ => True) :=
  ⟨.leaf 0, .leaf 256, trivial, trivial, by simp, by decide⟩

theorem no_collision : ¬ Collision H (· ∈ inputs H opening ++ lines.flatMap (Rule.ins H)) :=
  fun ⟨a, b, ha, hb, ne, e⟩ => ne ((by decide : ∀ a ∈ inputs H opening ++ lines.flatMap (Rule.ins H),
    ∀ b ∈ inputs H opening ++ lines.flatMap (Rule.ins H), H a = H b → a = b) a ha b hb e)

theorem derivation : Lines H base up lines :=
  ⟨.inL _ (.inToll _ (.left _ _)), by decide, trivial, by decide, ⟨rfl, rfl⟩, by decide,
    ⟨⟨4, rfl, by simp [witnessed]⟩, trivial⟩, by decide, trivial, by decide, trivial, by decide,
    ⟨⟨2, rfl, by simp [witnessed]⟩, trivial⟩, by decide, ⟨⟨1, rfl, by simp [witnessed]⟩, trivial⟩, by decide, trivial⟩

/-- On this instance the theorem yields its second alternative. -/
theorem opened_leaves_witnessed : ∀ π x, Occ opening π x → witnessed x :=
  (witness_preserved witnessed (fun _ _ h _ => by simp [witnessed, h.2]) lines derivation opening
    (by decide)).resolve_left no_collision

/-- With a collision, an opening can show a leaf that has no witness. -/
theorem collision_forges : root H (.leaf 257) ∈ lines.map (Rule.out H) ∧ ¬ witnessed 257 :=
  ⟨by decide, by simp [witnessed]⟩

/-- A leaf that has lost a toll has no origin, and neither has a new leaf. -/
theorem no_origin : ¬ Origin (· = (.toll 9 (.leaf 1) : PT Nat Nat Nat)) up [] 1 ∧
    ¬ Origin (· = (.toll 9 (.leaf 1) : PT Nat Nat Nat)) up [.toll 9] 2 := by
  constructor <;> rintro ⟨_, π, x, rfl, o, st, sf⟩ <;> rcases o with _ | _ | _ | o <;> cases o
  · simp [tolls] at sf
  · rcases st with _ | ⟨_, u⟩
    exact absurd u.2 (by decide)

/-- A trim may keep either child, at any depth. -/
theorem trims (a b c : PT Nat Nat Nat) : Trim (.node a b) a ∧ Trim (.node a b) b ∧
    Trim (.node (.node a b) c) (.node b c) ∧ Trim (.node c (.toll 9 (.node a b))) (.node c (.toll 9 b)) :=
  ⟨.left _ _, .right _ _, .inL _ (.right _ _), .inR _ (.inToll _ (.right _ _))⟩

end Stamps

section Step
open Trace

def G : Inp Nat Nat Nat → Nat
  | .leaf x => (7 * x + 1) % 256
  | .node a b => (11 * a + 29 * b + 2) % 256
  | .toll t a => (13 * t + 17 * a + 3) % 256

/-- the inputs of the step: leaf 4, and the node of leaves 1 and 2 under the toll 5 -/
def old : Nat := G (.toll 5 (G (.node (G (.leaf 1)) (G (.leaf 2)))))
def isIn (r : Nat) : Prop := r = old ∨ r = G (.leaf 4)
/-- drop leaf 2 on the left and keep leaf 3 as a cut -/
def mark : MT Nat Nat Nat := .node (.toll 5 (.keep0 (.leaf 1) (.cut (G (.leaf 2))))) (.cut (G (.leaf 3)))
/-- use, use, upgrade 4 to 3, join, trim, and the toll 9 of this level; the last line first -/
def stepLines : List (Rule Nat Nat Nat) :=
  [.toll 9 (mark.dn G), .trim mark, .join old (G (.leaf 3)), .upg 4 3, .use (G (.leaf 4)), .use old]
def path : Path Nat Nat Nat := .toll 9 (.L (.toll 5 (.leaf 1)) (G (.leaf 3)))
def hashed (i : Inp Nat Nat Nat) : Prop := i ∈ path.ins G ++ stepLines.flatMap (Rule.ins G)

theorem step_valid : Lines G isIn (· = 9) (· == 3) up stepLines :=
  ⟨rfl, by decide, trivial, by decide, trivial, by decide, ⟨rfl, rfl, rfl, rfl⟩, by decide,
    .inr rfl, by decide, .inl rfl, by decide, trivial⟩

theorem step_inj : InjOn G hashed := fun a b ha hb =>
  (by decide : ∀ a ∈ path.ins G ++ stepLines.flatMap (Rule.ins G),
    ∀ b ∈ path.ins G ++ stepLines.flatMap (Rule.ins G), G a = G b → a = b) a ha b hb

/-- The root of the path stands on a line derived by all five rules, so the hypotheses of Trace.step_inj hold together. -/
theorem step_line : InjOn G hashed ∧ path.ok G hashed ∧ Line G hashed isIn (· = 9) (· == 3) up (path.rt G) :=
  ⟨step_inj, path.ok_of fun _ => List.mem_append_left _,
    Lines.line stepLines step_valid (fun _ => List.mem_append_right _) _ (by decide)⟩

/-- On this instance Trace.step yields its second alternative. -/
theorem step_traces : Concl G hashed isIn (· = 9) (· == 3) up 1 [9, 5] :=
  (step stepLines step_valid path (by decide)).resolve_left
    fun ⟨a, b, ha, hb, ne, e⟩ => ne (step_inj a b ha hb e)

/-- Here every path that Trace.untrim can return meets its bound on depth with equality. -/
theorem depth_grows : let P : Path Nat Nat Nat := .leaf 1; let Q : MT Nat Nat Nat := .keep0 (.leaf 1) (.cut 0)
    P.rt G = Q.dn G ∧ ¬ Collision G (· ∈ P.ins G ++ Q.ins G) ∧
      ∀ P' : Path Nat Nat Nat, P'.ok G (· ∈ P.ins G ++ Q.ins G) → P'.rt G = Q.up G → P'.dep = P.dep + Q.dep := by
  intro P Q
  have inj : InjOn G (· ∈ P.ins G ++ Q.ins G) := fun a b ha hb =>
    (by decide : ∀ a ∈ P.ins G ++ Q.ins G, ∀ b ∈ P.ins G ++ Q.ins G, G a = G b → a = b) a ha b hb
  refine ⟨rfl, fun ⟨a, b, ha, hb, ne, e⟩ => ne (inj a b ha hb e), fun P' o e => ?_⟩
  rcases inv_node (a := G (.leaf 1)) (b := 0) inj (by decide) o e with ⟨p, rfl, e, o⟩ | ⟨p, rfl, e, o⟩
  · cases inv_leaf (x := 1) inj (by decide) o e; rfl
  · exfalso
    have : ∀ i ∈ P.ins G ++ Q.ins G, G i ≠ 0 := by decide
    cases p <;> first | exact this _ o e | exact this _ o.1 e

/-- The conclusion fails for a list without the old toll, for a toll of another level, and for a new leaf. -/
theorem step_refuses : ¬ Concl G hashed isIn (· = 9) (· == 3) up 1 [9] ∧
    ¬ Concl G hashed isIn (· = 9) (· == 3) up 1 [8, 5] ∧
    ¬ Concl G hashed isIn (· = 9) (· == 3) up 7 [9, 5] := by
  have key : ∀ P : Path Nat Nat Nat, P.ok G hashed → isIn (P.rt G) →
      (P.lf = 1 ∧ P.tl = [5]) ∨ (P.lf = 4 ∧ P.tl = []) := by
    intro P o i
    rcases i with e | e
    · obtain ⟨p, rfl, e, o⟩ := inv_toll step_inj (by unfold hashed; decide) o e
      rcases inv_node step_inj (by unfold hashed; decide) o e with ⟨p, rfl, e, o⟩ | ⟨p, rfl, e, o⟩
      · cases inv_leaf step_inj (by unfold hashed; decide) o e; exact .inl ⟨rfl, rfl⟩
      · exfalso
        have : ∀ i ∈ path.ins G ++ stepLines.flatMap (Rule.ins G), G i ≠ G (.leaf 2) := by decide
        cases p <;> first | exact this _ o e | exact this _ o.1 e
    · cases inv_leaf step_inj (by unfold hashed; decide) o e; exact .inr ⟨rfl, rfl⟩
  refine ⟨?_, ?_, ?_⟩ <;> rintro ⟨P, pre, o, i, l, lv, c⟩ <;>
    rcases key P o i with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a] at c <;> rw [b] at l
  · have := congrArg List.getLast? l; simp at this
  · simp at c
  · have : pre = [8] := (List.append_cancel_right (bs := [5]) (l.symm.trans rfl))
    exact absurd (lv 8 (by simp [this])) (by decide)
  · simp at c
  · simp at c
  · simp at c

/-- A marked node reads as a node before the trim, and as the kept child after it. -/
theorem marks (a b : Nat) : (MT.keep0 (.cut a) (.cut b)).up G = G (.node a b) ∧ (MT.keep0 (.cut a) (.cut b)).dn G = a ∧
    (MT.keep1 (.cut a) (.cut b)).up G = G (.node a b) ∧ (MT.keep1 (.cut a) (.cut b)).dn G = b :=
  ⟨rfl, rfl, rfl, rfl⟩

end Step

section Ladder
open Ladder

def L : Inp Nat Nat → Nat
  | .lad j w => (5 * j + 3 * w + 1) % 256
  | .eff k c => (7 * k + 11 * c + 2) % 256

/-- On a chain with cap 4 under a one-byte hash, the link of level 2 is accepted without a collision. -/
theorem ladder_instance : down L 2 (rung L 2 2 (L (.eff 4 1))) = down L 4 (L (.eff 4 1)) ∧
    ¬ Collision L (· ∈ Inp.eff 4 1 :: (ins L 4 (L (.eff 4 1)) ++ ins L 2 (rung L 2 2 (L (.eff 4 1))))) :=
  ⟨by decide, fun ⟨a, b, ha, hb, ne, e⟩ => ne ((by decide :
    ∀ a ∈ Inp.eff 4 1 :: (ins L 4 (L (.eff 4 1)) ++ ins L 2 (rung L 2 2 (L (.eff 4 1)))),
    ∀ b ∈ Inp.eff 4 1 :: (ins L 4 (L (.eff 4 1)) ++ ins L 2 (rung L 2 2 (L (.eff 4 1)))),
      L a = L b → a = b) a ha b hb e)⟩

/-- A hash that ignores the tag of the start: it is read as a link at level k. -/
def untagged : Inp Nat Nat → Nat
  | .lad j w => Nat.pair j w
  | .eff k c => Nat.pair k c

/-- Without separate tags, level k + 1 is accepted on a chain with cap k. -/
theorem tags_needed (k c : Nat) : down untagged (k + 1) c = down untagged k (untagged (.eff k c)) :=
  rfl

end Ladder

section Pool
open PoolBalance

def val : Nat → Vec Unit := fun p _ => [4900, 3000, 1700, 8].getD p 0
/-- 5,000 enter the pool, and the fee of 100 comes out of the change -/
def shield : Tx Unit := ⟨[⟨[none], 0, 5000, 100, [], fun _ => -5000, 0⟩], []⟩
/-- pay 3,000 at a fee of 200, with a toll of 8 -/
def pay : Tx Unit := ⟨[⟨[some 0], 2, 1900, 200, [(1, (), 3000)], 0, 0⟩], [(3, 8)]⟩

theorem reachable : Reach () val (apply () (apply () ⟨∅, ∅, 0⟩ shield) pay) := by
  refine .step (.step .init ?_) ?_ <;> constructor <;>
    simp [shield, pay, apply, Tx.real, Tx.new, Part.real, Part.new, Part.net, slotVal, amt, val,
      funext_iff]

theorem pool_value : (apply () (apply () ⟨∅, ∅, 0⟩ shield) pay).pool () = 4708 := by
  simp [shield, pay, apply, amt]

/-- A fee above the change leaves a note of negative value, and the other note exceeds the pool. -/
theorem fee_cap_needed :
    let t : Tx Unit := ⟨[⟨[none], 0, 0, 100, [(1, (), 50)], fun _ => -50, 0⟩], []⟩
    let v : Nat → Vec Unit := fun p _ => [-100, 50].getD p 0
    (t.parts.map (Part.net () v)).sum = 0 ∧ (apply () ⟨∅, ∅, 0⟩ t).pool () < v 1 () := by
  simp [apply, Part.net, slotVal, amt, funext_iff]

end Pool

#print axioms opened_leaves_witnessed
#print axioms no_origin
#print axioms step_line
#print axioms step_traces
#print axioms step_refuses
#print axioms ladder_instance
#print axioms reachable
end StampWitness

/-! Pruned trees: a collision among the hashed inputs, or every active leaf has an origin. -/
namespace Prune
variable {X T D : Type}

inductive Inp (X T D : Type) where
  | leaf (x : X) | node (a b : D) | toll (t : T) (a : D)
  deriving DecidableEq

inductive PT (X T D : Type) where
  | leaf (x : X) | node (l r : PT X T D) | toll (t : T) (a : PT X T D) | cut (h : D)

def root (H : Inp X T D → D) : PT X T D → D
  | .leaf x => H (.leaf x)
  | .node l r => H (.node (root H l) (root H r))
  | .toll t a => H (.toll t (root H a))
  | .cut h => h

/-- the hash inputs evaluated when computing the root -/
def inputs (H : Inp X T D → D) : PT X T D → List (Inp X T D)
  | .leaf x => [.leaf x]
  | .node l r => .node (root H l) (root H r) :: (inputs H l ++ inputs H r)
  | .toll t a => .toll t (root H a) :: inputs H a
  | .cut _ => []

def Full : PT X T D → Prop
  | .leaf _ => True
  | .node l r => Full l ∧ Full r
  | .toll _ a => Full a
  | .cut _ => False

def InjOn (H : Inp X T D → D) (S : Inp X T D → Prop) : Prop :=
  ∀ a b, S a → S b → H a = H b → a = b

def Within (H : Inp X T D → D) (S : Inp X T D → Prop) (P : PT X T D) : Prop :=
  ∀ i, i ∈ inputs H P → S i

inductive Prunes (H : Inp X T D → D) : PT X T D → PT X T D → Prop
  | cut (U) : Prunes H (.cut (root H U)) U
  | leaf (x) : Prunes H (.leaf x) (.leaf x)
  | node {a b c d} : Prunes H a c → Prunes H b d → Prunes H (.node a b) (.node c d)
  | toll (t) {a c} : Prunes H a c → Prunes H (.toll t a) (.toll t c)

inductive Step (T : Type) where | L | R | toll (t : T)

/-- leaf x occurs (actively) at address π; the address records the tolls above it -/
inductive Occ : PT X T D → List (Step T) → X → Prop
  | leaf (x) : Occ (.leaf x) [] x
  | L {a b π x} : Occ a π x → Occ (.node a b) (.L :: π) x
  | R {a b π x} : Occ b π x → Occ (.node a b) (.R :: π) x
  | toll {t a π x} : Occ a π x → Occ (.toll t a) (.toll t :: π) x

def tolls : List (Step T) → List T
  | [] => []
  | .toll t :: π => t :: tolls π
  | .L :: π => tolls π
  | .R :: π => tolls π

variable {H : Inp X T D → D} {S : Inp X T D → Prop}

theorem within_node {a b : PT X T D} : Within H S (.node a b) ↔
    S (.node (root H a) (root H b)) ∧ Within H S a ∧ Within H S b := by
  simp only [Within, inputs, List.mem_cons, List.mem_append]
  constructor
  · intro h
    exact ⟨h _ (Or.inl rfl), fun i hi => h i (Or.inr (Or.inl hi)), fun i hi => h i (Or.inr (Or.inr hi))⟩
  · rintro ⟨h, ha, hb⟩ i (rfl | hi | hi)
    · exact h
    · exact ha i hi
    · exact hb i hi

theorem within_toll {t : T} {a : PT X T D} : Within H S (.toll t a) ↔
    S (.toll t (root H a)) ∧ Within H S a := by
  simp only [Within, inputs, List.mem_cons]
  constructor
  · intro h
    exact ⟨h _ (Or.inl rfl), fun i hi => h i (Or.inr hi)⟩
  · rintro ⟨h, ha⟩ i (rfl | hi)
    · exact h
    · exact ha i hi

theorem within_leaf {x : X} : Within H S (.leaf x) ↔ S (.leaf x) := by
  simp [Within, inputs]

theorem Prunes.root_eq {P U : PT X T D} (h : Prunes H P U) : root H P = root H U := by
  induction h <;> simp_all [root]

theorem Prunes.occ {P U : PT X T D} (h : Prunes H P U) : ∀ {π x}, Occ P π x → Occ U π x := by
  induction h with
  | cut U => intro π x o; cases o
  | leaf x => intro π x o; exact o
  | node _ _ ih1 ih2 =>
    intro π x o
    cases o with
    | L o => exact .L (ih1 o)
    | R o => exact .R (ih2 o)
  | toll t _ ih =>
    intro π x o
    cases o with
    | toll o => exact .toll (ih o)

theorem prunes_of_root (inj : InjOn H S) : ∀ (P U : PT X T D), Full U → Within H S P →
    Within H S U → root H P = root H U → Prunes H P U := by
  intro P
  induction P with
  | cut h => intro U _ _ _ e; simp only [root] at e; subst e; exact .cut U
  | leaf x =>
    intro U f wp wu e
    have s := within_leaf.1 wp
    cases U with
    | cut h => exact f.elim
    | leaf y => cases inj _ _ s (within_leaf.1 wu) e; exact .leaf x
    | node c d => cases inj _ _ s (within_node.1 wu).1 e
    | toll t c => cases inj _ _ s (within_toll.1 wu).1 e
  | node a b iha ihb =>
    intro U f wp wu e
    obtain ⟨s, wa, wb⟩ := within_node.1 wp
    cases U with
    | cut h => exact f.elim
    | leaf y => cases inj _ _ s (within_leaf.1 wu) e
    | node c d =>
      obtain ⟨s', wc, wd⟩ := within_node.1 wu
      have q := inj _ _ s s' e
      injection q with q1 q2
      exact .node (iha c f.1 wa wc q1) (ihb d f.2 wb wd q2)
    | toll t c => cases inj _ _ s (within_toll.1 wu).1 e
  | toll t a ih =>
    intro U f wp wu e
    obtain ⟨s, wa⟩ := within_toll.1 wp
    cases U with
    | cut h => exact f.elim
    | leaf y => cases inj _ _ s (within_leaf.1 wu) e
    | node c d => cases inj _ _ s (within_node.1 wu).1 e
    | toll t' c =>
      obtain ⟨s', wc⟩ := within_toll.1 wu
      have q := inj _ _ s s' e
      injection q with q1 q2
      subst q1
      exact .toll t (ih c f wa wc q2)

def Collision (H : Inp X T D → D) (S : Inp X T D → Prop) : Prop :=
  ∃ a b, S a ∧ S b ∧ a ≠ b ∧ H a = H b

theorem coll_or_inj (H : Inp X T D → D) (S : Inp X T D → Prop) : Collision H S ∨ InjOn H S := by
  by_cases h : Collision H S
  · exact .inl h
  · refine .inr fun a b sa sb e => Classical.byContradiction fun ne => h ⟨a, b, sa, sb, ne, e⟩

/-- A collision among the inputs hashed in the two trees, or every active leaf of P
is a leaf of U at the same address (hence under the same tolls). -/
theorem collOrLeaf (H : Inp X T D → D) (P U : PT X T D) (f : Full U) (e : root H P = root H U) :
    Collision H (fun i => i ∈ inputs H P ++ inputs H U) ∨
    (Prunes H P U ∧ ∀ π x, Occ P π x → Occ U π x) := by
  rcases coll_or_inj H (fun i => i ∈ inputs H P ++ inputs H U) with c | inj
  · exact .inl c
  · have p := prunes_of_root inj P U f (fun i hi => List.mem_append_left _ hi)
      (fun i hi => List.mem_append_right _ hi) e
    exact .inr ⟨p, fun _ _ o => p.occ o⟩

inductive Trim : PT X T D → PT X T D → Prop
  | left (a b) : Trim (.node a b) a
  | right (a b) : Trim (.node a b) b
  | inL {a a'} (b) : Trim a a' → Trim (.node a b) (.node a' b)
  | inR (a) {b b'} : Trim b b' → Trim (.node a b) (.node a b')
  | inToll (t) {a a'} : Trim a a' → Trim (.toll t a) (.toll t a')

theorem Trim.full {U U' : PT X T D} (h : Trim U U') : Full U → Full U' := by
  induction h <;> simp_all [Full]

/-- Trim keeps the toll list of every surviving leaf -/
theorem Trim.occ {U U' : PT X T D} (h : Trim U U') :
    ∀ {π x}, Occ U' π x → ∃ π', Occ U π' x ∧ tolls π' = tolls π := by
  induction h with
  | left a b => intro π x o; exact ⟨_, .L o, rfl⟩
  | right a b => intro π x o; exact ⟨_, .R o, rfl⟩
  | inL b _ ih =>
    intro π x o
    cases o with
    | L o => obtain ⟨π', o', e⟩ := ih o; exact ⟨_, .L o', e⟩
    | R o => exact ⟨_, .R o, rfl⟩
  | inR a _ ih =>
    intro π x o
    cases o with
    | L o => exact ⟨_, .L o, rfl⟩
    | R o => obtain ⟨π', o', e⟩ := ih o; exact ⟨_, .R o', e⟩
  | inToll t _ ih =>
    intro π x o
    cases o with
    | toll o => obtain ⟨π', o', e⟩ := ih o; exact ⟨_, .toll o', by simp [tolls, e]⟩

theorem trim_lift {P P' : PT X T D} (h : Trim P P') : ∀ {U}, Prunes H P U → Within H S P' →
    Within H S U → ∃ U', Trim U U' ∧ Prunes H P' U' ∧ Within H S U' := by
  induction h with
  | left a b =>
    intro U p _ wu
    cases p with
    | node p1 p2 => exact ⟨_, .left _ _, p1, (within_node.1 wu).2.1⟩
  | right a b =>
    intro U p _ wu
    cases p with
    | node p1 p2 => exact ⟨_, .right _ _, p2, (within_node.1 wu).2.2⟩
  | inL b _ ih =>
    intro U p wp wu
    cases p with
    | node p1 p2 =>
      obtain ⟨s, wa, _⟩ := within_node.1 wp
      obtain ⟨_, wc, wd⟩ := within_node.1 wu
      obtain ⟨c', t, p', w⟩ := ih p1 wa wc
      exact ⟨_, .inL _ t, .node p' p2,
        within_node.2 ⟨by rw [← p'.root_eq, ← p2.root_eq]; exact s, w, wd⟩⟩
  | inR a _ ih =>
    intro U p wp wu
    cases p with
    | node p1 p2 =>
      obtain ⟨s, _, wb⟩ := within_node.1 wp
      obtain ⟨_, wc, wd⟩ := within_node.1 wu
      obtain ⟨c', t, p', w⟩ := ih p2 wb wd
      exact ⟨_, .inR _ t, .node p1 p',
        within_node.2 ⟨by rw [← p'.root_eq, ← p1.root_eq]; exact s, wc, w⟩⟩
  | inToll t _ ih =>
    intro U p wp wu
    cases p with
    | toll _ p1 =>
      obtain ⟨s, wa⟩ := within_toll.1 wp
      obtain ⟨_, wc⟩ := within_toll.1 wu
      obtain ⟨c', t', p', w⟩ := ih p1 wa wc
      exact ⟨_, .inToll _ t', .toll _ p',
        within_toll.2 ⟨by rw [← p'.root_eq]; exact s, w⟩⟩

/-- Derivations on digests. S contains every hash input the derivation evaluates.
Base = the (full) trees behind the input stamps; Up = the signature upgrade of a bare leaf. -/
inductive Der (H : Inp X T D → D) (S : Inp X T D → Prop) (Base : PT X T D → Prop)
    (Up : X → X → Prop) : D → Prop
  | use {U} : Base U → Full U → Within H S U → Der H S Base Up (root H U)
  | join {a b} : Der H S Base Up a → Der H S Base Up b → S (.node a b) →
      Der H S Base Up (H (.node a b))
  | toll {a} (t) : Der H S Base Up a → S (.toll t a) → Der H S Base Up (H (.toll t a))
  | trim {P P'} : Der H S Base Up (root H P) → Trim P P' → Within H S P → Within H S P' →
      Der H S Base Up (root H P')
  | upg {x y} : Der H S Base Up (H (.leaf x)) → Up x y → S (.leaf x) → S (.leaf y) →
      Der H S Base Up (H (.leaf y))

inductive Star (Up : X → X → Prop) : X → X → Prop
  | refl (x) : Star Up x x
  | tail {x y z} : Star Up x y → Up y z → Star Up x z

/-- every leaf has an origin in a base tree, all of whose tolls are still above it -/
def Origin (Base : PT X T D → Prop) (Up : X → X → Prop) (π : List (Step T)) (x : X) : Prop :=
  ∃ U0 π0 x0, Base U0 ∧ Occ U0 π0 x0 ∧ Star Up x0 x ∧ (tolls π0) <:+ (tolls π)

theorem der_tree {Base Up} (inj : InjOn H S) {ρ : D} (d : Der H S Base Up ρ) :
    ∃ U, Full U ∧ Within H S U ∧ root H U = ρ ∧ ∀ π x, Occ U π x → Origin Base Up π x := by
  induction d with
  | use b f w => exact ⟨_, f, w, rfl, fun π x o => ⟨_, π, x, b, o, .refl x, List.suffix_refl _⟩⟩
  | join _ _ s ih1 ih2 =>
    obtain ⟨A, fa, wa, rfl, oa⟩ := ih1
    obtain ⟨B, fb, wb, rfl, ob⟩ := ih2
    refine ⟨.node A B, ⟨fa, fb⟩, within_node.2 ⟨s, wa, wb⟩, rfl, fun π x o => ?_⟩
    cases o with
    | L o => have h := oa _ _ o; exact h
    | R o => have h := ob _ _ o; exact h
  | toll t _ s ih =>
    obtain ⟨A, fa, wa, rfl, oa⟩ := ih
    refine ⟨.toll t A, fa, within_toll.2 ⟨s, wa⟩, rfl, fun π x o => ?_⟩
    cases o with
    | toll o =>
      obtain ⟨U0, π0, x0, b, o0, st, sf⟩ := oa _ _ o
      exact ⟨U0, π0, x0, b, o0, st, sf.trans (List.suffix_cons _ _)⟩
  | trim _ tr wp wp' ih =>
    obtain ⟨A, fa, wa, e, oa⟩ := ih
    have p := prunes_of_root inj _ A fa wp wa e.symm
    obtain ⟨A', t', p', w'⟩ := trim_lift tr p wp' wa
    refine ⟨A', t'.full fa, w', p'.root_eq.symm, fun π x o => ?_⟩
    obtain ⟨π', o', e'⟩ := t'.occ o
    obtain ⟨U0, π0, x0, b, o0, st, sf⟩ := oa _ _ o'
    exact ⟨U0, π0, x0, b, o0, st, e' ▸ sf⟩
  | @upg x y _ up sx sy ih =>
    obtain ⟨A, fa, wa, e, oa⟩ := ih
    have p := prunes_of_root inj (.leaf x) A fa (within_leaf.2 sx) wa e.symm
    obtain ⟨U0, π0, x0, b, o0, st, sf⟩ := oa _ _ (p.occ (.leaf x))
    refine ⟨.leaf y, trivial, within_leaf.2 sy, rfl, fun π z o => ?_⟩
    cases o
    exact ⟨U0, π0, x0, b, o0, st.tail up, sf⟩

/-! A derivation as data: a list of lines, and the list of the inputs that are hashed. -/
inductive Rule (X T D : Type) where
  | use (U : PT X T D) | join (a b : D) | toll (t : T) (a : D) | trim (P P' : PT X T D) | upg (x y : X)

variable (H) in
/-- the digest on the line -/
def Rule.out : Rule X T D → D
  | .use U => root H U | .join a b => H (.node a b) | .toll t a => H (.toll t a) | .trim _ P' => root H P'
  | .upg _ y => H (.leaf y)

variable (H) in
/-- the digests that must stand on earlier lines -/
def Rule.needs : Rule X T D → List D
  | .use _ => [] | .join a b => [a, b] | .toll _ a => [a] | .trim P _ => [root H P] | .upg x _ => [H (.leaf x)]

variable (H) in
def Rule.ins : Rule X T D → List (Inp X T D)
  | .use U => inputs H U | .join a b => [.node a b] | .toll t a => [.toll t a]
  | .trim P P' => inputs H P ++ inputs H P' | .upg x y => [.leaf x, .leaf y]

def Rule.side (Base : PT X T D → Prop) (Up : X → X → Prop) : Rule X T D → Prop
  | .use U => Base U ∧ Full U | .join _ _ => True | .toll _ _ => True | .trim P P' => Trim P P'
  | .upg x y => Up x y

variable (H) in
/-- a valid list of lines, the last line first -/
def Lines (Base : PT X T D → Prop) (Up : X → X → Prop) : List (Rule X T D) → Prop
  | [] => True
  | r :: ls => r.side Base Up ∧ (∀ g ∈ r.needs H, g ∈ ls.map (Rule.out H)) ∧ Lines Base Up ls

theorem Lines.der {Base Up} : ∀ ls : List (Rule X T D), Lines H Base Up ls →
    (∀ i ∈ ls.flatMap (Rule.ins H), S i) → ∀ g ∈ ls.map (Rule.out H), Der H S Base Up g
  | [], _, _, _, m => by simp at m
  | r :: ls, ⟨s, n, v⟩, h, g, m => by
    have ih := Lines.der ls v fun i hi => h i (List.mem_append_right _ hi)
    have h0 : ∀ i ∈ r.ins H, S i := fun i hi => h i (List.mem_append_left _ hi)
    rcases List.mem_cons.1 m with rfl | m
    · cases r with
      | use U => exact .use s.1 s.2 h0
      | join a b =>
        exact .join (ih _ (n a (by simp [Rule.needs]))) (ih _ (n b (by simp [Rule.needs])))
          (h0 _ (by simp [Rule.ins]))
      | toll t a => exact .toll t (ih _ (n _ (List.mem_singleton_self _))) (h0 _ (by simp [Rule.ins]))
      | trim P P' =>
        exact .trim (ih _ (n _ (List.mem_singleton_self _))) s
          (fun i hi => h0 i (List.mem_append_left _ hi)) (fun i hi => h0 i (List.mem_append_right _ hi))
      | upg x y =>
        exact .upg (ih _ (n _ (List.mem_singleton_self _))) s
          (h0 _ (by simp [Rule.ins])) (h0 _ (by simp [Rule.ins]))
    · exact ih g m

/-- Two of the inputs hashed for the opening and the lines collide, or every active leaf has an origin
whose tolls persist. -/
theorem origin_persists {Base Up} (ls : List (Rule X T D)) (v : Lines H Base Up ls) (P : PT X T D)
    (e : root H P ∈ ls.map (Rule.out H)) :
    Collision H (· ∈ inputs H P ++ ls.flatMap (Rule.ins H)) ∨ ∀ π x, Occ P π x → Origin Base Up π x := by
  refine (coll_or_inj H _).imp id fun inj π x oc => ?_
  obtain ⟨U, f, wu, e, o⟩ := der_tree inj (Lines.der ls v (fun _ => List.mem_append_right _) _ e)
  exact o π x ((prunes_of_root inj P U f (fun _ => List.mem_append_left _) wu e.symm).occ oc)

/-- Base trees are single leaves with a witness (W); W is preserved by each upgrade step. -/
theorem witness_preserved {Up} (W : X → Prop) (hUp : ∀ x y, Up x y → W x → W y) (ls : List (Rule X T D))
    (v : Lines H (fun U => ∃ x, U = .leaf x ∧ W x) Up ls) (P : PT X T D)
    (e : root H P ∈ ls.map (Rule.out H)) :
    Collision H (· ∈ inputs H P ++ ls.flatMap (Rule.ins H)) ∨ ∀ π x, Occ P π x → W x := by
  refine (origin_persists ls v P e).imp id fun h π x o => ?_
  obtain ⟨U0, π0, x0, ⟨y, rfl, wy⟩, o0, st, _⟩ := h π x o
  cases o0
  clear o
  induction st with
  | refl => exact wy
  | tail _ u ih => exact hUp _ _ u ih

#print axioms collOrLeaf
#print axioms origin_persists
#print axioms witness_preserved
end Prune

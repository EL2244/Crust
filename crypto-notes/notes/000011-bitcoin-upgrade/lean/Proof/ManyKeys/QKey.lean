import Proof.ManyKeys.Descent
import Proof.ManyKeys.Rare
/-! The games of the quantum proof, for one key. The past holds no queries. -/
open Sylvanite Classical ENNReal Function
noncomputable section
namespace Upgrade.ManyKeys.Key
open Scheme
variable {V : Type} {K : Key V}

def NoQ (s : K.Past) : Prop := ∀ i, ¬ Queried s i
/-- A choice from each set of answers. -/
abbrev Alt (K : Key V) := ∀ i : K.In, ∀ S : {S : Set (K.toScheme.Out i) // S.Nonempty}, S.1
instance [Finite V] : Finite K.Alt :=
  have (i : K.In) : Finite (K.toScheme.Out i) := by cases i <;> infer_instance
  inferInstance
instance : Nonempty K.Alt := ⟨fun _ S => ⟨_, S.2.some_mem⟩⟩

namespace Cells
variable (ω : K.Cells) (s : K.Past)

/-- After step 1, with the search still abandoned. -/
def ans₁ : ∀ c, K.Answer c
  | .signL m => answer ω.world s (.signL m)
  | c => ω.ansN s c

/-- After step 2. -/
def hide : ∀ c, K.Answer c
  | .query (.hash t x) => ω.table (.hash t x)
  | .query (.hashL r b) =>
      if h : ∃ m, b = K.bind .hashL ω.roots m ∧ r = ω.rl m ∧ slotL s m ≠ none then ω.dl h.choose else ω.look (.hashL r b)
  | .query (.hashF r p b) =>
      if h : ∃ m, b = K.bind .hashF ω.roots m ∧ r = ω.rf p m ∧ SlotF s p m then ω.df p h.choose else ω.bg (.hashF r p b)
  | .query i => ω.bg i
  | c => ω.hidden s c
def ans₂ (c : K.Call) : K.Answer c := if Demanded s then answer ω.world s c else ω.hide s c
def GuessAt : K.In → Prop
  | .prf z a => z = ω.seed (K.seedV a)
  | .prfL z _ _ => z = ω.seed K.seedL
  | .prfF z _ _ => z = ω.seed K.seedF
  | .hashL r b => ∃ m, b = K.bind .hashL ω.roots m ∧ slotL s m = none ∧ r = ω.rl m
  | .hashF r p b => ∃ m, b = K.bind .hashF ω.roots m ∧ ¬ SlotF s p m ∧ r = ω.rf p m
  | _ => False
def Guess (c : K.Call) : Prop := ¬ Demanded s ∧ ∃ i, c = .query i ∧ ω.GuessAt s i
def Rel₂ (x y : K.Cells) : Prop := (Demanded s → x = y) ∧ x.bg = y.bg ∧ x.v = y.v ∧ x.dl = y.dl ∧ x.row = y.row ∧ x.df = y.df ∧
  (∀ m, slotL s m ≠ none → x.rl m = y.rl m) ∧ ∀ p m, SlotF s p m → x.rf p m = y.rf p m
def ansD (c : K.Call) : K.Answer c := (swap s c (eff s ω)).ans₂ s c

variable [Nonempty K.Draw]
/-- The targets of an input. -/
def Target : ∀ i : K.In, Set (K.toScheme.Out i)
  | .hash t _ => {y | ω.Pub (K.out t) ∧ y = ω.val (K.out t)}
  | .ctr k _ _ => {y | ∃ c₀, ω.found k = some (some c₀, y)}
  | .hashL _ b => {d | (∃ m, b = K.bind .hashL ω.roots m) ∧ Covered ω.draw d}
  | .hashF _ p b => {d | (∃ m, b = K.bind .hashF ω.roots m) ∧ d = ω.tf p}
  | _ => ∅
def Own' (i : K.In) : Prop := ∃ k c, i = .ctr k (ω.msg k) c ∧ ω.Searched k c
/-- The cells with the background `g`. -/
def paint (g : ∀ i : K.In, K.toScheme.Out i) : K.Cells :=
  { ω with
    bg := fun i => match i with
      | .hashL r b => if ∃ m, b = K.bind .hashL ω.roots m then ω.bg (.hashL r b) else g (.hashL r b)
      | i => g i
    row := fun m r => g (.hashL r (K.bind .hashL ω.roots m)) }
/-- An answer that is no target changes places with a choice among those. -/
def mix (x : K.Cells × K.Alt) : K.Cells × K.Alt :=
  (x.1.paint fun i => if h : ¬ x.1.Own' i ∧ x.1.look i ∉ x.1.Target i then x.2 i ⟨(x.1.Target i)ᶜ, _, h.2⟩ else x.1.look i,
   fun i => if h : ¬ x.1.Own' i ∧ x.1.look i ∉ x.1.Target i then update (x.2 i) ⟨(x.1.Target i)ᶜ, _, h.2⟩ ⟨_, h.2⟩ else x.2 i)
/-- The rigged background. -/
def rig (x : K.Cells × K.Alt) (i : K.In) : K.toScheme.Out i :=
  if x.1.Own' i then x.1.bg i else
    x.2 i (if h : (x.1.Target i)ᶜ.Nonempty then ⟨_, h⟩ else ⟨Set.univ, x.1.bg i, trivial⟩)
/-- After step 3. -/
def rigged (x : K.Cells × K.Alt) (s : K.Past) : ∀ c, K.Answer c
  | .query (.hash t a) => if x.1.Honest t a ∧ ∀ i, x.1.Pub (K.ins t i) then x.1.val (K.out t) else rig x (.hash t a)
  | .query (.hashL r b) =>
      if h : ∃ j m, b = K.bind .hashL x.1.roots m ∧ r = x.1.rl m ∧ slotL s m = some j then x.1.tl h.choose else rig x (.hashL r b)
  | .query (.hashF r p b) =>
      if ∃ m, b = K.bind .hashF x.1.roots m ∧ r = x.1.rf p m ∧ SlotF s p m then x.1.tf p else rig x (.hashF r p b)
  | .query i => rig x i
  | c => x.1.ansI s c
def ans₃ (x : K.Cells × K.Alt) (s : K.Past) (c : K.Call) : K.Answer c :=
  if Demanded s then (mix x).1.ansD s c else rigged x s c
def Rel₃ (s : K.Past) (x y : K.Cells × K.Alt) : Prop := (Demanded s → x = y) ∧ x.2 = y.2 ∧ Sees s x.1 y.1
end Cells
end Upgrade.ManyKeys.Key

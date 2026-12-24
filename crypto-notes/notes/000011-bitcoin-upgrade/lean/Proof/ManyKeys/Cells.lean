import Proof.ManyKeys.Row
/-! The sample for one key, in independent cells, with the real oracles and the game after step 1. -/
open Sylvanite Classical ENNReal
noncomputable section
namespace Upgrade.ManyKeys.Key
open Scheme
variable {V : Type} (K : Key V)

/-- Usable, or any digest if none is. -/
def Us (d : K.DL) : Prop := K.Usable d ∨ ∀ d', ¬ K.Usable d'
theorem us_some : ∃ d, K.Us d := by
  by_cases h : ∃ d, K.Usable d
  exacts [h.imp fun _ => .inl, ⟨Classical.arbitrary _, .inr (not_exists.1 h)⟩]
instance : Nonempty {d // K.Us d} := nonempty_subtype.2 K.us_some
abbrev Old := Row K.tries K.RL K.Us
def Aux : Type := (Row.proj (n := K.tries) (R := K.RL) K.us_some).choose
def split : K.Old ≃ (K.RL × {d // K.Us d} × (K.RL → K.DL)) × K.Aux :=
  (Row.proj (n := K.tries) (R := K.RL) K.us_some).choose_spec.choose
theorem split_fst (x : K.Old) : (K.split x).1 = x.planted :=
  (Row.proj (n := K.tries) (R := K.RL) K.us_some).choose_spec.choose_spec x

@[ext] structure Cells where
  seed : K.Seed → V
  bg : ∀ i : K.In, K.toScheme.Out i
  v : K.Pos → V
  rl : K.Msg → K.RL
  dl : K.Msg → {d // K.Us d}
  row : K.Msg → K.RL → K.DL
  aux : K.Msg → K.Aux
  rf : K.KF → K.Msg → K.RF
  df : K.KF → K.Msg → K.DF
  tl : Fin K.limit → {d // K.Us d}
  tf : K.KF → K.DF

/-- No call so far was bad. -/
def Ok {K : Key V} (bad : K.Past → K.Call → Prop) : K.Past → Prop
  | [] => True
  | e :: s => Ok bad s ∧ ¬ bad s e.1

def weight {K : Key V} : K.Call → ℕ
  | .query _ => 1
  | _ => 0

namespace Cells
variable {K} (ω : K.Cells)
def old (m : K.Msg) : K.Old := K.split.symm ((ω.rl m, ω.dl m, ω.row m), ω.aux m)
def val (p : K.Pos) : V := match K.dfn p with
  | .const v => v
  | _ => ω.v p
def roots : V × V := (ω.val K.rootL, ω.val K.rootF)
def Honest (t : K.Tw) (x : Fin (K.ar t) → V) : Prop := K.Own t ∧ x = fun i => ω.val (K.ins t i)

def table : ∀ i : K.In, K.toScheme.Out i
  | .hash t x => if ω.Honest t x then ω.v (K.out t) else ω.bg (.hash t x)
  | .prf s a => if h : s = ω.seed (K.seedV a) ∧ ∃ p, K.dfn p = .prf a then ω.v h.2.choose else ω.bg (.prf s a)
  | .ctr k x c => ω.bg (.ctr k x c)
  | .prfL s b j => if h : s = ω.seed K.seedL ∧ ∃ m, b = K.bind .prfL ω.roots m then (ω.old h.2.choose).try' j
      else ω.bg (.prfL s b j)
  | .prfF s p b => if h : s = ω.seed K.seedF ∧ ∃ m, b = K.bind .prfF ω.roots m then ω.rf p h.2.choose
      else ω.bg (.prfF s p b)
  | .hashL r b => if h : ∃ m, b = K.bind .hashL ω.roots m then (ω.old h.choose).H r else ω.bg (.hashL r b)
  | .hashF r p b => if h : ∃ m, b = K.bind .hashF ω.roots m ∧ r = ω.rf p m then ω.df p h.choose else ω.bg (.hashF r p b)

def world : K.World := ⟨ω.seed, ω.table⟩

/-- The message hash after step 1. -/
def hashL (r : K.RL) (b : K.Str) : K.DL :=
  if h : ∃ m, b = K.bind .hashL ω.roots m then if r = ω.rl h.choose then ω.dl h.choose else ω.row h.choose r
  else ω.bg (.hashL r b)

/-- The answers after step 1, before a demand. -/
def hidden (s : K.Past) : ∀ c, K.Answer c
  | .query (.hashL r b) => ω.hashL r b
  | .signL m => if count s < K.limit then (finishL ω.world (ω.rl m) (ω.dl m), false) else (none, false)
  | c => answer ω.world s c
def ansN (s : K.Past) (c : K.Call) : K.Answer c := if Demanded s then answer ω.world s c else ω.hidden s c

/-- A query at a point that step 1 changes. -/
def Bad₁ (_ : K.Past) (c : K.Call) : Prop :=
  ∃ m, c = .query (.hashL (ω.old m).r' (K.bind .hashL ω.roots m)) ∧ ¬ K.Us ((ω.old m).H (ω.old m).r')

/-- The drawn digests. -/
def draw [h : Nonempty K.Draw] : K.Draw := fun j => ⟨ω.tl j, (ω.tl j).2.elim id fun n => (n _ (h.some j).2).elim⟩
end Cells

instance : Finite K.Aux := .of_injective (fun a => K.split.symm (Classical.arbitrary _, a)) fun a b k => by simpa using k
instance : Nonempty K.Aux := ⟨(K.split (Row.nonempty K.us_some).some).2⟩
instance [Finite V] : Finite K.Cells :=
  have (i : K.In) : Finite (K.toScheme.Out i) := by cases i <;> infer_instance
  .of_injective (fun ω => (ω.seed, ω.bg, ω.v, ω.rl, ω.dl, ω.row, ω.aux, ω.rf, ω.df, ω.tl, ω.tf))
    (by rintro ⟨⟩ ⟨⟩ ⟨⟩; rfl)
instance [Inhabited V] : Nonempty K.Cells :=
  have a {α : Type} [Nonempty α] : α := Classical.arbitrary α
  ⟨⟨default, (a : K.World).H, default, a, a, a, a, a, a, a, a⟩⟩

end Upgrade.ManyKeys.Key

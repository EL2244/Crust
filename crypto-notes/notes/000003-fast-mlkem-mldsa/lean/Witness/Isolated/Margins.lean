import Witness.Isolated.Clauses
/-! # Bounds and positions in the clauses on the public functions -/
namespace PQ.Isolated.Margins
open NistP.Edge Controls Api Api.Claims Keys
open Clauses (failing generate toFail refusing trace)
open Spec.Keccak (little)
set_option synthInstance.maxSize 100000

c_program code "narrow:cpu narrow:calls" "margins.c"

def all : Program := { Clauses.all with funcs := code.funcs ++ Clauses.all.funcs }

/-- The text with the function `fastpq_g` in the place of `f`. -/
def acting (f g : String) : Program := { all with funcs := (all.funcs.lookup ("fastpq_" ++ g)).toList.map (f, ·) ++ all.funcs }

variable {A : Arch} {B : Below} {cpu : Nat} {f : String} {μ : Meaning} {g g' : Sig} {args : List Val} {m m' : Mem} {v : Val} {l : List Event} {c : Case}

/-! ## Accesses and calls that are counted -/

theorem five_bytes : ¬PublicAt (x86 (acting make "five_bytes")) (over idle) 1 make making (toMake 1) := not_public trivial trivial same (by decide +kernel)
/-- The public key lies in the last object of the caller. -/
theorem peers : ¬PublicAt (x86 (acting generate "peers")) (over refusing) 1 generate failing
    { toFail with args := [.ptr (whole 1 64), .ptr (whole 0 64), .int 0] } := not_public trivial trivial same (by decide +kernel)
theorem exits : ¬RefusesAt (x86 (acting use "exits")) 1 0 := not_refuses (by decide) (by decide +kernel)

/-! ## A refusal beside a null pointer -/

abbrev beside : Sig := { a64 := false, params := [.buffer 64 64 [] [] [] false, .input 0], status := true }
def toRefuse : Case := ⟨#[block (.replicate 64 (.byte 0)), block []], [.ptr (whole 0 64), .ptr (whole 1 0)], [[]]⟩
def nulled : List Val := [.ptr (whole 0 64), .int 0]

abbrev RefusesNull (f : String) : Prop := Refuses (x86 all) (over idle) f beside on [[0, toRefuse.mem, toRefuse.args, nulled, 0]]

instance : Shown (RefusesNull f) := .among ((trace (ran (x86 all) (over idle) f nulled toRefuse.mem)).map fun l _ _ _ => l)

theorem accepts_null : ¬RefusesNull "fastpq_accepts_null" := fun ⟨_, k⟩ => by
  have v := valid_ok (P := below.P) (μ := { making with sig := beside, pre := fun _ => True }) (c := toRefuse) (by decide +kernel) trivial
  obtain ⟨r, -⟩ := k rfl v.2.1 ⟨rfl, fun | 0 => .inl rfl | 1 => .inr ⟨rfl, rfl⟩ | _ + 2 => .inl rfl⟩ ⟨_, rfl, by decide +kernel⟩ (by decide) (by decide +kernel)
  have h : (match ran (x86 all) (over idle) "fastpq_accepts_null" nulled toRefuse.mem with
    | .ends e .. => e = .ok [.int 1]
    | _ => false) = true := by decide +kernel
  rcases ran_of r with r | r <;> simp [r] at h

/-! ## The premise is about the selected target, whatever lies below `api.c` -/

/-- Only the functions with the given names return. -/
def some' (names : List String) : Outside := fun g a m => if g ∈ names then idle g a m else none

theorem serves_listed : (over (some' [f])).Serves f making :=
  let ⟨s, h⟩ := serves_making f
  ⟨s, fun m a i p q r t u => by
    obtain ⟨v, n, l, e, k⟩ := h m a i p q r t u
    obtain ⟨x, rfl⟩ := target e
    exact ⟨v, n, _, .outside rfl ((ite_eq_left (.head _)).trans x), k⟩⟩

instance {names} : Denied ((over (some' names)).Serves f { making with sig := making.sig }) :=
  ⟨f ∉ names, fun h ⟨_, k⟩ => by
    obtain ⟨a, b, c, d, e⟩ := valid_ok (P := below.P) (μ := making) (c := toMake 1) (by decide +kernel) trivial
    obtain ⟨_, _, _, r, -⟩ := k _ _ _ a b c d e
    exact nomatch (ite_eq_right (of_decide_eq_true h)).symm.trans (external r).1⟩
instance {φ : String → Prop} [∀ t, Denied (φ t)] : Denied (∀ t, φ t) := .among ["portable"]
instance {φ : Below → Prop} [∀ B, Shown (φ B)] : Shown (∃ B, φ B) := .among [over (some' [])]

theorem unsealed : ¬(Exposes (x86 (posed make "bare_tag")) (only make making) on
    [[over (some' [make ++ "_avx2"]), 1, make, making, making.sig, left]]) := fun k =>
  not_public (μ := making) (c := toMake 1) trivial trivial same (by decide +kernel) (.of (k (by decide) ⟨rfl, rfl⟩ (like_refl _) serves_listed))

/-! ## A prepared key as third argument and second input -/

/-- A copy of the key, which is not 5. The function may fail for the key 5. -/
abbrev third (f : String) : Use where
  f := f
  ν := { sig := { a64 := false, params := [.output 1, .input 1, .input 1], status := true }
         pre i := i[1]! ≠ [5], post i o := o[0]! = i[1]! ∧ little o[1]! = 1, fails i := i[1]! = [5] }
  j := 2
  i := 1
abbrev placed : Sig := { a64 := false, params := [.output 1, .input 1, .buffer 64 64 [] [] [] false], status := true }
def toGive : Case := ⟨#[block [.unset], block [.byte 5], block (kept 7)], [.ptr (whole 0 1), .ptr (whole 1 1), .ptr (whole 2 64)], [[5]]⟩

abbrev ThirdAt (f : String) : Prop :=
  StandsFor (x86 all) below (kept 7) [7] (third f) on [[placed, toGive.mem, toGive.args, toGive.ins, whole 2 64]]

def alignment : Param → Nat
  | .buffer _ a .. => a
  | _ => 0

instance : Denied (Like g g') where
  test := (g.params.zip g'.params).any fun x => !isFree x.1 && alignment x.2 != alignment x.1
  sound h k := by
    obtain ⟨x, hx, h⟩ := List.any_eq_true.1 h
    have := k.2.2 x hx
    split at this <;> simp_all

instance {φ : Val → Mem → List Event → Prop} [∀ v m' l, Shown (φ v m' l)] : Shown (∃ v m' l, Runs A B f args m v m' l ∧ φ v m' l) :=
  (Shown.among (φ := fun o : Outcome A B f args m => φ o.1.1 o.1.2.1 o.1.2.2) (outcomes A B f args m)).of fun ⟨o, e⟩ => ⟨_, _, _, o.2, e⟩

instance (f k n i o) : Decidable (((third f).at k n).post i o) := inferInstanceAs (Decidable (_ ∧ _))
instance (f k n i) : Decidable (((third f).at k n).fails i) := by dsimp only [Use.at]; infer_instance

theorem not_third (h : misses ((third "").at [7] 64) toGive (run (x86 all) f toGive.args toGive.mem) = true) : ¬ThirdAt f := fun s => by
  obtain ⟨_, _, _, r, g⟩ := s (like_refl _) (valid_ok (μ := (third "").at [7] 64) (c := toGive) (by decide +kernel) (show ([7] : Bytes) ≠ [5] by decide)) rfl (by decide +kernel)
  have g := done_of (μ := (third "").at [7] 64) (c := toGive) g
  rcases runs r with r | r <;> rw [r] at h
  · cases h
  · exact nomatch g.symm.trans ((Bool.not_eq_true' _).mp h)

theorem gives_message : ¬ThirdAt "fastpq_gives_message" := not_third (by decide +kernel)
theorem gives_nothing : ¬ThirdAt "fastpq_gives_nothing" := not_third (by decide +kernel)

/-! ## Answers to calls out of `api.c`

The instances unfold `Answers` and `Runs`, so they follow an edit to them. -/

instance : Shown (Answers B f args m v m' l) := by delta Answers; infer_instance
instance : Shown (∃ l, Answers B f args m v m' l) := .among [traces B f args m]

instance {w r} : Shown (Encloses A B cpu f w m args r l) := by
  delta Encloses; exact .six ([m, m.push (block [])].flatMap (cuts A B cpu f w · args r l))

/-- The runs under other answers, and under entry code that shows a call of the target. -/
def found (A : Arch) (B : Below) (cpu : Nat) (f : String) (args : List Val) (m : Mem) : List (Outcome A B f args m) := by
  let e := Event.call (f ++ "_" ++ A.target cpu) (args.drop 1)
  delta Outcome Api.Runs
  exact [traces B, fun g a n => if g ∈ enters then [e, e] else traces B g a n].flatMap (endings (variants (edges B)) · A.text f args m)

instance [∀ i, Denied (μ.pre i)] [∀ i o, Shown (μ.post i o)] [∀ i, Shown (μ.fails i)] : Shown (PublicAt A B cpu f μ c args) := by
  let a := first cpu (way μ.sig) ++ args
  have {V : Nat → Val} {φ : Nat → Mem → List Event → Prop} [∀ r m' l, Shown (φ r m' l)] : Shown (∃ r m' l, Runs A B f a c.mem (V r) m' l ∧ φ r m' l) :=
    (Shown.among (φ := fun o : Outcome A B f a c.mem => V 1 = o.1.1 ∧ φ 1 o.1.2.1 o.1.2.2) (found A B cpu f a c.mem)).of fun ⟨o, e, h⟩ => ⟨1, _, _, e ▸ o.2, h⟩
  delta PublicAt; exact .among ((found A B cpu f a c.mem).map fun o _ _ _ _ => o.1.2.2)

theorem inverts : ¬PublicAt (x86 (acting make "inverts")) (over idle) 1 make making (toMake 1) := not_public trivial trivial same (by decide +kernel)
theorem idles : ¬PublicAt (x86 joined) (over idle) 1 give giving (Isolated.toGive 1) := Isolated.idles
theorem no_call : ¬PublicAt (x86 (posed make "no_call")) (over idle) 1 make making (toMake 1) := not_public trivial trivial same (by decide +kernel)

/-- A target that returns only if `api.c` has made an object. -/
def needing : Outside := fun g a m => if m.size = 2 then idle g a m else none

theorem holds_local : ¬PublicAt (x86 (acting make "holds_local")) (over needing) 1 make making (toMake 1) := fun ⟨_, k⟩ => by
  obtain ⟨_, _, _, -, -, -, -, _, _, _, _, _, _, _, -, -, ev, -⟩ := k (valid_ok (c := toMake 1) (by decide +kernel) trivial) trivial same
  exact nomatch (ite_eq_right (by decide)).symm.trans (external ev).1

theorem twins : RefusesNull "fastpq_refuses_null" ∧ ThirdAt "fastpq_gives_key" ∧
    PublicAt (x86 (acting make "holds_local")) (over idle) 1 make making (toMake 1) ∧
    PublicAt (x86 all) (over (some' [make ++ "_avx2"])) 1 make making (toMake 1) := by shown

end PQ.Isolated.Margins

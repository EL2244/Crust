import Witness.Isolated.Dispatch
import Witness.Isolated.Keys
/-! # Further clauses on the public functions -/
namespace PQ.Isolated.Clauses
open NistP.Edge Controls Api Api.Claims Keys
open PQ.Top (word)
open Spec.Keccak (little)
set_option synthInstance.maxSize 100000

c_program code "narrow:cpu narrow:calls" "clauses.c"

def all : Program := { joined with funcs := code.funcs ++ joined.funcs }

/-- The text with the function `fastpq_g` in the place of `f`. -/
def acting (f g : String) : Program := { all with funcs := (all.funcs.lookup ("fastpq_" ++ g)).toList.map (f, ·) ++ all.funcs }

variable {A : Arch} {B : Below} {P : Program} {X : Outside} {Λ : Leak} {f : String} {args : List Val} {m m' : Mem} {v : Val} {l : List Event}

/-! ## A prepared key as second argument -/

/-- Always fails. -/
abbrev failing : Meaning where
  sig := { a64 := false, params := [.output 64, .scratch 64, .word true], status := true }
  pre _ := True
  post _ _ := False
  fails _ := True

def generate := "fastpq_mlkem512_keygen_prepared"
/-- The first argument holds zeros. -/
def toFail : Case :=
  ⟨#[block (.replicate 64 (.byte 0)), block (.replicate 64 (.byte 9))], [.ptr (whole 0 64), .ptr (whole 1 64), .int 0], [word 0]⟩
/-- A target that returns 0. -/
def refusing : Outside := fun _ _ m => some (.int 0, m)

theorem fills : ¬PublicAt (x86 (acting generate "fills")) (over refusing) 1 generate failing toFail := not_public trivial trivial same (by decide +kernel)

/-! ## Calls out of `api.c` -/

theorem enters : ¬RefusesAt (x86 (posed use "enters")) 1 0 := not_refuses (by decide) (by decide +kernel)

/-! ## Strings of other lengths -/

/-- A copy of the key, beside a string of any length. -/
abbrev beside (f : String) : Use :=
  ⟨f, { copying with sig := { copying.sig with params := [.output 1, .input 1, .free, .word true] }, pre := fun _ => True }, 1, 0⟩
abbrev oneByte : Sig := { a64 := false, params := [.output 1, .buffer 64 64 [] [] [] false, .input 1, .word true], status := true }
def toShowOne : Case :=
  ⟨(toShow (kept 7)).mem.push (block [.byte 5]), (toShow []).args ++ [.ptr (whole 2 1), .int 1], [[5], word 1]⟩

abbrev BesideAt (f : String) : Prop :=
  StandsFor (x86 all) below (kept 7) [7] (beside f) on [[oneByte, toShowOne.mem, toShowOne.args, toShowOne.ins, whole 1 64]]

instance {g g' : Sig} : Denied (g = g') := ⟨g.params.map isFree != g'.params.map isFree, fun h e => by simp [e] at h⟩

theorem if_empty : ¬BesideAt "fastpq_shows_if_empty" := fun s => by
  let μ : Meaning := { (beside "").at [7] 64 with sig := oneByte }
  obtain ⟨_, m, _, r, ⟨o, ⟨e, -⟩, c, -⟩ | ⟨-, e, -⟩, -⟩ := s ⟨rfl, rfl, by simp [Use.at, isFree, Param.free, Param.input, Param.output, kept]⟩
    (valid_ok (μ := μ) (c := toShowOne) (by decide +kernel) trivial) rfl (by decide +kernel)
  · have h : (match run (x86 all) "fastpq_shows_if_empty" toShowOne.args toShowOne.mem with
      | .ends (.ok [v]) _ m _ => (oneByte.outCells m toShowOne.args v).map Controls.contents = [[0], word 1]
      | _ => false) = true := by decide +kernel
    rcases runs r with r | r <;> rw [r] at h
    · cases h
    · rw [decide_eq_true_eq, show oneByte.outCells _ _ _ = _ from c, List.map_map] at h
      cases o with
      | nil => cases h
      | cons => exact absurd (((contents_cells _).symm.trans (List.cons.inj h).1).symm.trans e) (by decide)
  · cases e

theorem twins : PublicAt (x86 (acting generate "clears")) (over refusing) 1 generate failing toFail ∧ BesideAt "fastpq_shows_always" := by shown

/-! ## The run itself

The instances unfold `Runs`, so they follow an edit to it. -/

def value : Out → List Val | .ends (.ok e) .. => e | _ => []
def memory : Out → List Mem | .ends _ _ m _ => [m] | _ => []
def trace : Out → List (List Event) | .ends _ _ _ l => [l] | _ => []

section
variable {t : Task} {x y : Array Val} {e : End}
instance : Shown (∃ v, Ev P X Λ t x m (.ok [v]) y m' l) := .among (value (big P X Λ 60 t x m))
instance : Shown (∃ n, Ev P X Λ t x m e y n l) := .among (memory (big P X Λ 60 t x m))
instance : Shown (∃ l, Ev P X Λ t x m e y m' l) := .among (trace (big P X Λ 60 t x m))
instance : Shown (∃ n, Ev P X Λ t x n e y m' l) := .among [m']
end

/-- The run under the answers of `X` that pass the test for `Ψ`. -/
@[reducible] def answered {Ψ : Leak → String → List Val → Mem → Val → Mem → Prop} [a : ∀ Λ g x n w n', Shown (Ψ Λ g x n w n')]
    {E : Outside → Leak → Prop} [e : ∀ X Λ, Shown (E X Λ)] (X : Outside) (Λ : Leak) :
    Shown (∃ X Λ, (∀ g x n w n', X g x n = some (w, n') → Ψ Λ g x n w n') ∧ E X Λ) :=
  ⟨(e (fun g x n => (X g x n).filter fun r => (a Λ g x n r.1 r.2).test) Λ).test,
    fun h => ⟨_, Λ, fun _ _ _ _ _ k => (a ..).sound (Option.filter_eq_some_iff.1 k).2, (e ..).sound h⟩⟩

instance : Shown (Runs A B f args m v m' l) := by delta Api.Runs; exact answered (edges B) (traces B)

/-- `Refuses` on a key without tag. The search tries the trace of `g`, that of correct code and that of an external call. -/
abbrev RefusesOver (g : String) (B : Below) : Prop :=
  Refuses (x86 (posed use g)) B use «using».sig on [[0, (toUse 1 0 0).mem, (toUse 1 0 0).args, (toUse 1 0 0).args, 1]]

instance {g} : Shown (RefusesOver g B) :=
  let c := toUse 1 0 0
  .among ((trace (ran (x86 (posed use g)) B use c.args c.mem) ++ trace (ran (x86 joined) B use c.args c.mem) ++
    [traces B use c.args c.mem ++ [Event.call use c.args]]).map fun l _ _ _ => l)

theorem not_over {g} (h : (match ran (x86 (posed use g)) (over X Λ) use (toUse 1 0 0).args (toUse 1 0 0).mem with
    | .ends e _ m l => !(e = .ok [.int 0] && m = (toUse 1 0 0).mem && outer (x86 (posed use g)) 1 l = [.touch 0 0 4])
    | _ => false) = true) (n : ¬Known (x86 (posed use g)) 1) : ¬RefusesOver g (over X Λ) := fun ⟨_, k⟩ => by
  obtain ⟨a, b, c⟩ := Api.Claims.placed 1 (.inl rfl) 0
  obtain ⟨r, o⟩ := k a b same c (by decide) n
  have o : outer (x86 (posed use g)) 1 _ = [.touch 0 0 4] := o
  rcases ran_of r with r | r <;> simp [r, o] at h

theorem accepts : ¬RefusesOver "accepts" (over idle) := not_over (by decide +kernel) (by decide +kernel)
theorem spoils : ¬RefusesOver "spoils" (over idle) := not_over (by decide +kernel) (by decide +kernel)
theorem peeks : ¬RefusesOver "peeks" (over idle) := not_over (by decide +kernel) (by decide +kernel)
/-- An external function of the same name refuses the key. -/
theorem shadowed : ¬RefusesOver "accepts" (over refusing fun _ _ _ => [.touch 0 0 4]) := not_over (by decide +kernel) (by decide +kernel)

/-- `StandsFor` on one call. The search tries the final memory of correct code. -/
abbrev ShowsAt (f : String) : Prop :=
  StandsFor (x86 all) below (kept 7) [7] (Api.Claims.showing f) on [[sized f, (toShow (kept 7)).mem, (toShow []).args, (toShow []).ins, whole 1 64]]

instance {φ : Val → Mem → List Event → Prop} [∀ v m' l, Shown (φ v m' l)] : Shown (∃ v m' l, φ v m' l) :=
  let n := (memory (ran (x86 all) below "fastpq_show" (toShow []).args (toShow (kept 7)).mem)).headD #[]
  (Shown.among (φ := φ (.int 1) n) (["fastpq_show", "fastpq_presumes"].flatMap fun f => trace (ran (x86 all) below f (toShow []).args n))).of fun h => ⟨_, _, h⟩

theorem presumes : ¬ShowsAt "fastpq_presumes" := fun s => by
  have h : misses ((Api.Claims.showing "").at [7] 64) (toShow (kept 7)) (run (x86 all) "fastpq_presumes" (toShow []).args (toShow (kept 7)).mem) = true := by decide +kernel
  obtain ⟨_, _, _, r, g⟩ := s (like_refl _) (valid_ok (μ := (Api.Claims.showing "").at [7] 64) (c := toShow (kept 7)) (by decide +kernel) rfl) rfl (by decide +kernel)
  have g := done_of (μ := (Api.Claims.showing "").at [7] 64) (c := toShow (kept 7)) g
  rcases runs r with r | r <;> rw [r] at h
  · cases h
  · exact nomatch g.symm.trans ((Bool.not_eq_true' _).mp h)

theorem run_twins : RefusesOver "refuses_all" (over idle) ∧ ShowsAt "fastpq_show" := by shown

end PQ.Isolated.Clauses

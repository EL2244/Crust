import Gyre.Async.Proof.Runs.RunOpen
import Gyre.Async.Proof.Signing.SignsCore
import Gyre.Async.Witness.Keys.Ok
import Gyre.Async.Witness.Keys.Pure
/-! # The run from blank output to a key: shared definitions

This module defines the values of a witness run that starts from a blank output and ends with a key. The run is first
built with no corrupt party, on a committee of four members in each session. It is then carried over to the setup in
which party 3 is corrupt. The hash of FIPS 204, ExpandA, rho, the messages and the values that make the key are
parameters. Each other fresh value is 1, except in signing, where it is 1 or -1. Stream keys, offsets, pads and bytes
are 0. -/
open Common
noncomputable section
namespace Gyre.Async.Game.Wit
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.JoinRun Classical
open Gyre.Async.Base.Wit
open Gyre.Async.Base
open Gyre.Async.Game (K48)
open Gyre.Async.Wit48

/-- What the run leaves open: the hash of FIPS 204, ExpandA, the seed rho, the messages, and the slot values of key
generation, which are cube roots of 1. -/
class Pick where
  (H : Bytes → Common.Out) (Ex : Rho → Arith.Mat) (rho : Rho) (enc : ℕ → Bytes) (slot : ℕ → Fq)
  cube : ∀ i, slot i * (slot i * slot i) = 1
/-- The choice with zero hash, matrix, seed and key, and empty messages. -/
@[reducible] def Pick.zero : Pick := ⟨0, 0, 0, fun _ => [], fun _ => 1, fun _ => by simp⟩
/-- The public value of the run, `(com, 0, 0)`. It has the commitment `com` as its first component and 0 as its other two
components. -/
def pub0 : Public := (com, 0, 0)
variable [Pick]
def quiet : Setup K48 := { kgSetup with cor := fun _ => false, enc := Pick.enc }
/-- The public values of the run. The hash on ω gives rho everywhere. -/
def pubAt : Public := (com, fun _ => Pick.rho, Pick.Ex)
/-- The values s1, s2 and ω that key generation makes. -/
def material : Blank := ⟨fun c => Sg.coef Pick.slot c, fun c => Sg.coef Pick.slot (1280 + c), fun _ => 1⟩
/-- The key of the run. -/
def picked : Key := material.key pubAt
omit [Pick] in
/-- Each key in range is the key of some choice. -/
theorem pick_of (H Ex rho enc) {s1 : Vec 5 Fq} {s2 : Vec 6 Fq} (h1 : infNorm s1 ≤ 4) (h2 : infNorm s2 ≤ 4) :
    ∃ a c, @picked ⟨H, Ex, rho, enc, a, c⟩ = ⟨rho, Ex rho, (Ex rho).app s1 + s2⟩ := by
  have near {n} {v : Fin n → Fq} (h : infNorm v ≤ 4) (c) : ∃ m : ℤ, -4 ≤ m ∧ m ≤ 4 ∧ nth v c = m := by
    unfold nth
    split_ifs with k
    · obtain ⟨m, e, b⟩ := infNorm_le_iff_int.1 h ⟨c, k⟩
      exact ⟨m, (abs_le.1 b).1, (abs_le.1 b).2, e⟩
    · exact ⟨0, by simp⟩
  obtain ⟨a, c, e⟩ := Sg.roots_of (s := fun c => if c < 1280 then nth s1 c else nth s2 (c - 1280)) fun c => by
    split_ifs
    exacts [near h1 _, near h2 _]
  have e1 : (fun c => Sg.coef a c : Vec 5 Fq) = s1 := funext fun i => by rw [e, if_pos i.2, nth, dif_pos i.2]
  have e2 : (fun c => Sg.coef a (1280 + c) : Vec 6 Fq) = s2 := funext fun i => by
    rw [e, if_neg (by omega), Nat.add_sub_cancel_left, nth, dif_pos i.2]
  exact ⟨a, c, by rw [← e1, ← e2]; rfl⟩
/-- The fresh values of a session `s`. In a signing session they follow the pattern `pat`, whose values are 1 or -1. The
slots of a key generation hold the picked values. Each other fresh value is 1. -/
def fill (s : Sid ℕ U) (u : ℕ) : Fq :=
  if s.hd.kind = .sign then pat u else if s.hd.kind = .keygen ∧ u < 11280 ∧ u % 2 = 0 then Pick.slot (u / 2) else 1
/-- The value at each place in the run. A stream place of session `s` takes its value from `tab (fill s)`, so it holds
that session's fresh values. Every other place holds 0. -/
def ones : Place U → U
  | .stream s b i l κ u => tab (fill s) (.stream s b i l κ u)
  | _ => 0
omit [Pick] in
theorem tab_mem (W y c e) : tab W y c ∈ field K48 e := by
  unfold tab
  split
  exacts [(field K48 e).algebraMap_mem _, zero_mem _]
theorem ones_lies : Lies sidOf ones := fun x c => by
  unfold ones
  split
  exacts [tab_mem .., zero_mem _]
omit [Pick] in
theorem zero_lies : Lies (fun x : MulCall U => x.s) 0 := fun _ _ => zero_mem _
theorem quiet_dims : quiet.Dims := dims_of48 _ rfl
def ctx : Ctx Fq U ℕ := quiet.game pubAt Pick.H ones 0 0
structure Flat (s : Sid ℕ U) (D : Stmts ℕ U) : Prop where
  four : Four s
  committee : s.committee = r4
  target : s.hd.kind ≠ .sign → s.n' = 4
  counted : (Ctx.counted .none s 1 D).map (·.1) = [1, 2, 3, 4]
  len : D.length = 4
  fresh : ∀ u < 3 * ctx.circ.rows s [], ctx.wires .none s ⟨[D], [], none, []⟩ (ctx.truePt s 0)
    (Plan.wireAt (Plan.placeIn 1 3 u)) = algebraMap Fq U (fill s u)
def first (s : Sid ℕ U) (D : Stmts ℕ U) : List (Step × List U) :=
  [(.pre 0, padded s.f (trueVals ctx s ⟨[D], [], none, []⟩ (.pre 0) 0))]
def both (s : Sid ℕ U) (D : Stmts ℕ U) : List (Step × List U) :=
  first s D ++ [(.pre 1, padded s.f (trueVals ctx s ⟨[D], [], none, first s D⟩ (.pre 1) 0))]
structure Runs (s : Sid ℕ U) (D : Stmts ℕ U) (k : ℕ) (vals : List (Step × List U)) : Prop where
  reads : ctx.circ.reads s (ctx.shape .none s 1 D) (.pre k) = (List.range k).map .pre
  npre : k < ctx.circ.npre s (ctx.shape .none s 1 D)
  runs : ctx.circ.runs s (ctx.shape .none s 1 D) vals (.pre k) = true
  mode : ctx.circ.mode s (ctx.shape .none s 1 D) k = .mul
  ne : trueVals ctx s ⟨[D], [], none, vals⟩ (.pre k) 0 ≠ []
end Gyre.Async.Game.Wit

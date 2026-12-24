import Rime.Counted.Proof.Answers.Ctrl
import Rime.Counted.Proof.Answers.Top
import Rime.Counted.Proof.Library.AnsListCount
import Rime.Counted.Proof.Library.Answers.Run
import Rime.Counted.Proof.Plan
import Rime.Proof.KeyGeneration.ShellInvEval
import Rime.Proof.KeyGeneration.ShellRunGo
open Cost Rime.Counted.Library.Tables
noncomputable section
set_option linter.unusedVariables false
set_option exponentiation.threshold 7000
namespace Rime.Counted.Answers
open Classical Cost.Val Cost.Flat Rime.Keygen
open Rime
open Common (Bytes Vec Fq)
open Cost.Data (code)
open Rime.Counted.Library.Programs (tuple)

def pathC : List Bool → Code | [] => .id | b :: p => .comp (pathC p) (if b then .snd else .fst)
def stateC : Code := .comp .snd (.comp .snd (.comp .snd .snd))
def atC (p : List Bool) : Code := .comp (pathC p) stateC
def nth (j : ℕ) : List Bool := List.replicate j true ++ [false]
def place : ℕ → List Bool
  | 3 => [false, false] | 4 => [false, true, false] | 5 => [true, false, true] | 7 => [true, true, false, true, false]
  | 8 => [true, true, false, true, true, false] | 19 => nth 4 ++ [false] | 20 => nth 4 ++ [true, false] | 21 => nth 5 ++ [true]
  | i => if i < 14 then [true, true, false, true, true, true, false] ++ nth (i - 9) else [true, true, false, true, true, true, true] ++ nth (i - 14)
def base (up : Bool) : List Bool := if up then [false] else []
def Used (i : ℕ) : Prop := 3 ≤ i ∧ i ≤ 21 ∧ i ≠ 6
def atom (up : Bool) (i : ℕ) : Code := if i = 0 then .fst else if i = 1 then .comp .fst .snd else if i = 2 then .comp .fst (.comp .snd .snd)
  else if Used i then atC (base up ++ place i) else if i = 22 ∧ up then atC [true, false, false, true] else .num 0
abbrev getC (p : List Bool) : Code := ap .get (.comp (atC p) .fst) .snd
def readAt (up : Bool) (t : ℕ) : Code := if t = 0 then getC (base up ++ nth 3 ++ [true])
  else if t = 1 ∧ up then .comp (.ite (by' .low .id 1) .id (.num 0)) (getC [true, true, false, true]) else .num 0
def cx (up : Bool) : Cx := ⟨atom up, readAt up⟩
variable {x : Caps}
@[irreducible] def pb {n : ℕ} (b : B n) : ℕ := pack b.bytes
def bytesAt (n u : ℕ) : B n := Library.Tables.bytesOf (num u)
def parted (d : Keygen.Data x.G) (gid : Option Dig) (g y T : ℕ) : ℕ → ℕ
  | 0 => g | 1 => y | 2 => T | 3 => pb d.rho₀ | 4 => pb d.sid₀ | 5 => d.pid.elim 0 pb | 6 => 0 | 7 => d.toss.elim 0 fun z => pb z.1
  | 8 => d.toss.elim 0 fun z => pb z.2.1 | 19 => d.image.elim 0 fun _ => 1 | 20 => d.image.elim 0 fun z => pb z.1 | 21 => d.si.elim 0 pb
  | 22 => gid.elim 0 pb
  | i => if i < 14 then d.toss.elim 0 fun z => (List.ofFn z.2.2.1)[i - 9]?.elim 0 pb
      else if i < 19 then d.toss.elim 0 fun z => (List.ofFn z.2.2.2)[i - 14]?.elim 0 pb else 0
def setOf (x : Caps) (set : Core.Cover) (y : Bytes) : Option Bytes := if x.C.sort y = .f y then (set y).map B.bytes else none
def tabled (d : Keygen.Data x.G) (set : Core.Cover) : ℕ → ℕ → ℕ
  | 0, u => (d.shown.find? (·.2 = bytesAt 32 u)).elim 0 (·.1 + 1) | 1, u => (setOf x set (bytesAt 832 u).bytes).elim 0 fun y => 2 * pack y + 1 | _, _ => 0
def View (up : Bool) (d : Keygen.Data x.G) (gid : Option Dig) (set : Core.Cover) (v : Val) : Prop :=
  (∃ i, dataAt i d (v.get (base up))) ∧ if up then v.snd.fst.fst = code gid ∧ ∃ l, setAt x l set v.snd.snd.fst else gid = none ∧ set = fun _ => none
theorem code_pb {n : ℕ} (b : B n) : code b = num (pb b) := by unfold pb; rfl
theorem pb_size {n : ℕ} (b : B n) : (pb b).size = 8 * n + 1 := by rw [pb, size_pack, Encoding.bytes_length]
theorem code_bytesAt {n u : ℕ} (h : u < 2 ^ (8 * n)) : code (bytesAt n u) = num (u + 2 ^ (8 * n)) := by
  rw [Ans.code_digits, bytesAt, Ans.digits_of h]
theorem code_bytes {n : ℕ} (b : B n) : code b.bytes = code b := rfl
theorem get_append (v : Val) : ∀ p q, v.get (p ++ q) = (v.get p).get q := fun p q => by
  induction p generalizing v with | nil => rfl | cons b p ih => exact ih _
theorem zero_get : ∀ p, (num 0).get p = num 0 | [] => rfl | true :: p | false :: p => zero_get p
theorem get_nth {n : ℕ} : ∀ (l : List (B n)) j, (code l).get (nth j) = num (l[j]?.elim 0 pb)
  | [], _ => zero_get _ | b :: _, 0 => code_pb b | _ :: l, j + 1 => get_nth l j
theorem opt_size {α : Type} {o : Option α} {f : α → ℕ} {k : ℕ} (h : ∀ a, (f a).size ≤ k) : (o.elim 0 f).size ≤ k := by cases o; exacts [Nat.zero_le _, h _]
variable {d : Keygen.Data x.G} {gid : Option Dig} {set : Core.Cover} {g y T i w : ℕ} {up : Bool} {v : Val}
theorem parted_size (hg : g.size ≤ 512) (hy : y.size ≤ w) (hT : T.size ≤ 1) (i : ℕ) : (parted d gid g y T i).size ≤ ((parts w).aw i).1 := by
  have a {n} (b : B n) := (pb_size b).le
  unfold parted; split
  exacts [hg, hy, hT, a _, a _, opt_size a, Nat.zero_le _, opt_size fun _ => a _, opt_size fun _ => a _, opt_size fun _ => le_rfl, opt_size fun _ => a _,
    opt_size a, opt_size a, by
      have : ((parts w).aw i).1 = if i < 14 then 257 else 513 := by
        simp only [parts]; split <;> first | contradiction | (split_ifs <;> first | rfl | (simp only [imp_false] at *; omega))
      rw [this]; split_ifs; exacts [opt_size fun _ => opt_size a, opt_size fun _ => opt_size a, Nat.zero_le _]]
section
variable {α β : Type} [_root_.Cost.Data α] [_root_.Cost.Data β] {p : List Bool}
theorem opt_get (o : Option α) {f : α → ℕ} (h : ∀ a, (code a).get p = num (f a)) : (code o).get (true :: p) = num (o.elim 0 f) := by
  cases o; exacts [zero_get _, h _]
theorem opt_flag (o : Option α) : (code o).get [false] = num (o.elim 0 fun _ => 1) := by cases o <;> rfl
theorem fst_get (z : α × β) {w : Val} (h : (code z.1).get p = w) : (code z).get (false :: p) = w := h
theorem snd_get (z : α × β) {w : Val} (h : (code z.2).get p = w) : (code z).get (true :: p) = w := h
theorem fn_get {n m : ℕ} (f : Fin m → B n) (k : ℕ) : (code f).get (nth k) = num ((List.ofFn f)[k]?.elim 0 pb) := get_nth _ k
theorem tuple_get : ∀ (l : List Val) (k : ℕ), (tuple l).get (nth k ++ p) = (l.getD k (num 0)).get p
  | [], _ => (zero_get _).trans (zero_get _).symm | _ :: _, 0 => rfl | _ :: l, k + 1 => tuple_get l k
theorem pb_get {n : ℕ} (b : B n) : (code b).get [] = num (pb b) := code_pb b
end
theorem data_get {j : ℕ} {u : Val} (h : dataAt j d u) (hi : Used i) : u.get (place i) = num (parted d gid g y T i) := by
  obtain ⟨t, rfl, -⟩ := h
  have c (k) := (tuple_get [code (d.rho₀, d.sid₀, d.A₀), code d.pid, code d.toss, t, code d.image, code d.si, code (d.image.map (imageBytes x))] 2).trans
    (opt_get d.toss fun z => snd_get z (snd_get z.2 (fst_get z.2.2 (fn_get z.2.2.1 k))))
  have c' (k) := (tuple_get [code (d.rho₀, d.sid₀, d.A₀), code d.pid, code d.toss, t, code d.image, code d.si, code (d.image.map (imageBytes x))] 2).trans
    (opt_get d.toss fun z => snd_get z (snd_get z.2 (snd_get z.2.2 (fn_get z.2.2.2 k))))
  obtain ⟨h1, h2, h3⟩ := hi
  interval_cases i
  exacts [(tuple_get _ 0).trans (fst_get _ (pb_get _)), (tuple_get _ 0).trans (snd_get _ (fst_get _ (pb_get _))), (tuple_get _ 1).trans (opt_get _ pb_get),
    absurd rfl h3, (tuple_get _ 2).trans (opt_get _ fun z => fst_get z (pb_get _)), (tuple_get _ 2).trans (opt_get _ fun z => snd_get z (fst_get z.2 (pb_get _))),
    c 0, c 1, c 2, c 3, c 4, c' 0, c' 1, c' 2, c' 3, c' 4, (tuple_get _ 4).trans (opt_flag _), (tuple_get _ 4).trans (opt_get _ fun z => fst_get z (pb_get _)),
    (tuple_get _ 5).trans (opt_get _ pb_get)]
theorem place_le (hi : Used i) : (base up ++ place i).length ≤ 13 := by
  obtain ⟨h1, h2, h3⟩ := hi
  interval_cases i <;> cases up <;> decide
theorem part_get (h : View up d gid set v) (hi : Used i) : v.get (base up ++ place i) = num (parted d gid g y T i) := by
  obtain ⟨⟨j, h⟩, -⟩ := h; rw [get_append]; exact data_get h hi
theorem gid_get (h : View true d gid set v) : v.get [true, false, false, true] = num (parted d gid g y T 22) := by
  have : v.snd.fst.fst = code gid := h.2.1
  change v.snd.fst.fst.get [true] = _; rw [this]; exact opt_get gid pb_get
theorem part_zero (h : View up d gid set v) (h0 : i ≠ 0) (h1 : i ≠ 1) (h2 : i ≠ 2) (h3 : ¬ Used i) (h4 : ¬ (i = 22 ∧ up)) : parted d gid g y T i = 0 := by
  unfold Used at h3
  by_cases c : i = 22
  · subst c; cases up; exacts [by rw [show gid = none from h.2.1]; rfl, by simp at h4]
  · unfold parted; split <;> first | omega | (simp only [imp_false] at *; rw [if_neg (by omega), if_neg (by omega)]) | rfl

variable {E : Library} {j y₀ : ℕ}
theorem to_path : ∀ (p : List Bool) (v : Val), To E v (pathC p) (v.get p) (2 * p.length + 1)
  | [], _ => .now rfl
  | true :: p, v => ((To.now (c := .snd) (j := 1) rfl).comp (to_path p v.snd)).le (by simp only [List.length_cons]; omega)
  | false :: p, v => ((To.now (c := .fst) (j := 1) rfl).comp (to_path p v.fst)).le (by simp only [List.length_cons]; omega)
theorem to_at (p : List Bool) : To E (tailV g y T j y₀ v) (atC p) (v.get p) (2 * p.length + 9) :=
  ((To.now (c := stateC) (j := 7) rfl).comp (to_path p v)).le (by omega)
theorem to_get (p : List Bool) (k : ℕ) : To E (pair (tailV g y T j y₀ v) (num k)) (getC p) ((v.get p).get (num k).path) (2 * p.length + 2 * k.size + 16) :=
  ((to_fst.comp (to_at p)).get to_snd).le (by simp only [Val.size]; omega)
def partsRun : Wd := { parts 6657 with tk := fun t => if t = 0 then 600 else 15500 }
theorem view_reads (h : View up d gid set v) (hg : g.size ≤ 512) (hy : y.size ≤ 6657) (hT : T.size ≤ 1) :
    Reads E (cx up) partsRun keyBitsOf (parted d gid g y T) (tabled d set) (tailV g y T j y₀ v) := by
  refine ⟨fun i => ⟨?_, parted_size hg hy hT i⟩, fun t u hu => ?_⟩
  · change To E _ (atom up i) _ 48
    unfold atom; split_ifs with c0 c1 c2 c3 c4
    · subst c0; exact to_fst.le (by omega)
    · subst c1; exact (To.now (j := 3) rfl).le (by omega)
    · subst c2; exact (To.now (j := 5) rfl).le (by omega)
    · rw [← part_get h c3]; exact (to_at _).le (by have := place_le (up := up) c3; omega)
    · obtain ⟨rfl, rfl⟩ := c4; rw [← gid_get h]; exact (to_at _).le (by decide)
    · rw [part_zero h c0 c1 c2 c3 c4]; exact (To.lit 0).le (by decide)
  change To E _ (readAt up t) _ (if t = 0 then 600 else 15500) ∧ _ ≤ (parts 6657).tw t
  unfold readAt; split_ifs with c0 c1
  · subst c0
    obtain ⟨⟨_, t, e, ⟨tab, sh⟩, -⟩, -⟩ := h
    have : (u + 2 ^ keyBitsOf 0).size ≤ 257 := Nat.size_le.2 (by change u < 2 ^ 256 at hu; change u + 2 ^ 256 < _; omega)
    have hc : code (bytesAt 32 u) = num (u + 2 ^ keyBitsOf 0) := code_bytesAt (n := 32) hu
    generalize u + 2 ^ keyBitsOf 0 = m at *
    have k := to_get (E := E) (g := g) (y := y) (T := T) (j := j) (y₀ := y₀) (v := v) (base up ++ nth 3 ++ [true]) m
    have e' : (v.get (base up ++ nth 3 ++ [true])).get (num m).path = num (tabled d set 0 u) := by
      rw [List.append_assoc, get_append, e, ← hc]
      exact (sh _).trans (by rw [tabled]; cases List.find? _ d.shown <;> rfl)
    obtain ⟨i, e1, e2⟩ := tab.2.2.1 (num m)
    rw [e'] at k
    refine ⟨k.le (by cases up <;> simp only [base, nth] <;> simp <;> omega), ?_⟩
    rw [List.append_assoc, get_append, e] at e'
    exact (num.inj (e'.symm.trans e1)) ▸ e2
  · obtain ⟨rfl, rfl⟩ := c1
    obtain ⟨l, tab, sh⟩ := h.2.2
    have : (u + 2 ^ keyBitsOf 1).size ≤ 6657 := Nat.size_le.2 (by change u < 2 ^ 6656 at hu; change u + 2 ^ 6656 < _; omega)
    have hc : code (bytesAt 832 u).bytes = num (u + 2 ^ keyBitsOf 1) := (code_bytes _).trans (code_bytesAt (n := 832) hu)
    generalize u + 2 ^ keyBitsOf 1 = m at *
    have k := to_get (E := E) (g := g) (y := y) (T := T) (j := j) (y₀ := y₀) (v := v) [true, true, false, true] m
    obtain ⟨i, e1, e2⟩ := tab.2.2.1 (num m)
    have f := (sh (bytesAt 832 u).bytes).2
    rw [hc, e1] at f
    rw [show (v.get [true, true, false, true]).get _ = _ from e1] at k
    have test := (To.now (E := E) (v := num i) (c := .id) (j := 1) rfl).low (.lit 1)
    change To E _ _ (num ((setOf x set _).elim 0 _)) _ ∧ Nat.size ((setOf x set _).elim 0 _) ≤ 2050
    change Flags (setOf x set _) _ at f
    cases q : setOf x set (bytesAt 832 u).bytes with
    | none =>
      rw [q] at f; rw [pow_one, show i % 2 = 0 from f] at test
      exact ⟨(k.comp (test.no (.lit 0))).le (by simp only [Nat.size_one, Nat.size_zero, List.length_cons, List.length_nil]; omega), Nat.zero_le _⟩
    | some z =>
      rw [q] at f; obtain rfl : i = 2 * pack z + 1 := num.inj f
      exact ⟨(k.comp (test.yes (fun e => by have := num.inj e; omega) (.now (j := 1) rfl))).le
        (by simp only [Nat.size_one, List.length_cons, List.length_nil]; omega), e2⟩
  · have : tabled d set t u = 0 := by
      unfold tabled; split
      · exact absurd rfl c0
      · cases up; exacts [by rw [show set = _ from h.2.2]; simp [setOf], by simp at c1]
      · rfl
    rw [this]; exact ⟨(To.lit 0).le (by decide), Nat.zero_le _⟩
end Rime.Counted.Answers

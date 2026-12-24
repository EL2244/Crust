import Witness.Isolated.Dispatch
/-! # Faulty dispatch code for the rows of the tables of targets and for further clauses on the public functions -/
namespace PQ.Isolated
open NistP.Edge Controls Api Api.Claims
open PQ.Top (word)
open Spec.Keccak (little)
set_option synthInstance.maxSize 100000

c_program rows "narrow:cpu narrow:calls" "rows.c"

def all : Program := { joined with funcs := rows.funcs ++ joined.funcs }

/-- The text with the function `fastpq_g` in the place of `f`. -/
def acting (f g : String) : Program := { all with funcs := (all.funcs.lookup ("fastpq_" ++ g)).toList.map (f, ·) ++ all.funcs }

variable {A : Arch} {B : Below} {X : Outside} {Λ : Leak} {cpu : Nat} {f : String} {μ : Meaning} {args : List Val} {c c' : Case}

/-! ## The code of another row -/

theorem row_avx512y : ¬PublicAt (x86 (acting make "calls_avx512")) (over idle) 2 make making (toMake 1) := not_public trivial trivial same (by decide +kernel)
theorem row_avx512 : ¬PublicAt (x86 (acting make "calls_zen")) (over idle) 3 make making (toMake 1) := not_public trivial trivial same (by decide +kernel)
theorem row_zen : ¬PublicAt (x86 (acting make "calls_avx512")) (over idle) 7 make making (toMake 1) := not_public trivial trivial same (by decide +kernel)
theorem row_x86 : ¬PublicAt (x86 (acting make "other_exit")) (over idle) 0 make making (toMake 1) := not_public trivial trivial same (by decide +kernel)
theorem flags_x86 : ¬PublicAt (x86 (acting make "wide_exit")) (over idle) 0x101 make making (toMake 1) := not_public trivial trivial same (by decide +kernel)
theorem exit_avx512 : ¬PublicAt (x86 (acting make "leaves_zmm")) (over idle) 3 make making (toMake 1) := not_public trivial trivial same (by decide +kernel)
theorem exit_zen : ¬PublicAt (x86 (acting make "other_target")) (over idle) 7 make making (toMake 1) := not_public trivial trivial same (by decide +kernel)
theorem exit_x86 : ¬PublicAt (x86 (acting make "wide_exit")) (over idle) 0 make making (toMake 1) := not_public trivial trivial same (by decide +kernel)
theorem exit_flags : ¬PublicAt (x86 (acting make "other_exit")) (over idle) 0x101 make making (toMake 1) := not_public trivial trivial same (by decide +kernel)
theorem row_neon : ¬PublicAt (a64 (acting make "calls_v2")) (over idle) 4 make making (toMake 1) := not_public trivial trivial same (by decide +kernel)
theorem row_apple : ¬PublicAt (a64 (acting make "calls_v2")) (over idle) 6 make making (toMake 1) := not_public trivial trivial same (by decide +kernel)
theorem row_v2 : ¬PublicAt (a64 (acting make "calls_neon")) (over idle) 8 make making (toMake 1) := not_public trivial trivial same (by decide +kernel)
theorem row_a64 : ¬PublicAt (a64 (acting make "calls_neon")) (over idle) 0 make making (toMake 1) := not_public trivial trivial same (by decide +kernel)
theorem flags_a64 : ¬PublicAt (a64 (acting make "calls_portable")) (over idle) 0x104 make making (toMake 1) := not_public trivial trivial same (by decide +kernel)
theorem always_barrier : ¬PublicAt (a64 (acting make "always_barrier")) (over idle) 0x104 make making (toMake 1) := not_public trivial trivial same (by decide +kernel)
theorem always_dit : ¬PublicAt (a64 (acting make "keeps_dit")) (over idle) 4 make making (toMake 1) := not_public trivial trivial same (by decide +kernel)
theorem exit_dit : ¬PublicAt (a64 (acting make "no_dit")) (over idle) 4 make making (toMake 1) := not_public trivial trivial same (by decide +kernel)

/-! ## Arguments, values, accesses and their order -/

theorem flips_flag : ¬PublicAt (x86 (acting make "flips_flag")) (over idle) 0x101 make making (toMake 1) := not_public trivial trivial same (by decide +kernel)
theorem late_seal : ¬PublicAt (x86 (acting make "late_seal")) (over idle) 0 make making (toMake 1) := not_public trivial trivial same (by decide +kernel)
theorem wide_tag : ¬PublicAt (x86 (acting make "wide_tag")) (over idle) 1 make making (toMake 1) := not_public trivial trivial same (by decide +kernel)
theorem local_object : ¬PublicAt (x86 (acting make "local_object")) (over idle) 1 make making (toMake 1) := not_public trivial trivial same (by decide +kernel)
/-- The target clears the key, or writes the tag. -/
theorem wipes_tag : ¬PublicAt (x86 (acting make "wipes_tag")) (over (writing 0 (.replicate 64 0))) 1 make making (toMake 0) := not_public trivial trivial same (by decide +kernel)
theorem sealed_below : ¬PublicAt (x86 (acting make "no_tag")) (over (writing 0 [1, 0, 0, 128])) 1 make making (toMake 1) := not_public trivial trivial same (by decide +kernel)

theorem no_read : ¬PublicAt (x86 (acting use "no_read")) (over idle) 0x80000001 use «using» (toUse 1 128 0) := not_public trivial (tagged _ 0) same (by decide +kernel)
theorem late_check : ¬PublicAt (x86 (acting use "late_check")) (over idle) 0x80000001 use «using» (toUse 1 128 0) := not_public trivial (tagged _ 0) same (by decide +kernel)
theorem takes_cpu : ¬PublicAt (x86 (acting absorb "takes_cpu")) (over idle) 0 absorb absorbing toAbsorb := not_public rfl stated same (by decide +kernel)

/-- The second of two keys in one object. -/
def second : Case := { toUse 1 128 0 with mem := key ([2, 2].flatMap fun _ => (toUse 1 128 0).mem.read ⟨0, 0, 64, 0⟩ 64), args := [.ptr ⟨0, 0, 128, 64⟩] }

theorem reads_below : ¬PublicAt (x86 (acting use "reads_below")) (over idle) 0x80000001 use «using» second :=
  not_public trivial ⟨⟨_, rfl, by decide +kernel⟩, by decide +kernel⟩ same (by decide +kernel)

/-- The run returns another value than `Public` asks for. -/
theorem not_valued {v} (pre : μ.pre c.ins) (finds : Finds A cpu c.mem c.args (way μ.sig)) (h : (valid below.P μ.sig c &&
      match ran A (over X) f (first cpu (way μ.sig) ++ c.args) c.mem with | .ends e .. => e = .ok [v] | _ => false) = true)
    (no : ∀ r, v ≠ if μ.sig.status || way μ.sig matches .key _ then .int r else .unset) : ¬PublicAt A (over X) cpu f μ c := fun ⟨_, k⟩ => by
  rw [Bool.and_eq_true] at h
  obtain ⟨r, _, _, a, -⟩ := k (valid_ok h.1 pre) finds same
  rcases ran_of a with a | a <;> rw [a] at h
  · cases h.2
  · exact no r (List.cons.inj (Except.ok.inj (of_decide_eq_true h.2))).1.symm

theorem no_status : ¬PublicAt (x86 (acting use "no_status")) (over idle) 0x80000001 use «using» (toUse 1 128 0) :=
  not_valued (v := .unset) trivial (tagged _ 0) (by decide +kernel) fun _ => nofun
theorem returns_one : ¬PublicAt (x86 (acting absorb "returns_one")) (over idle) 0 absorb absorbing toAbsorb :=
  not_valued (v := .int 1) rfl stated (by decide +kernel) fun _ => nofun

/-! ## Entry and exit code that adds to the trace -/

/-- The entry code shows `l` and the exit code `l'`. -/
def adding (B : Below) (l l' : List Event) : Leak := fun g a m => if g ∈ enters then l else if g ∈ leaves then l' else traces B g a m

def added (A : Arch) (B : Below) (f : String) (args : List Val) (m : Mem) (l l' : List Event) : List (Outcome A B f args m) := by
  delta Outcome Api.Runs; exact endings [edges B] (adding B l l') A.text f args m

section
variable [∀ i, Denied (μ.pre i)] [∀ i o, Shown (μ.post i o)] [∀ i, Shown (μ.fails i)]

/-- A call of the target, or one more turn of a loop. -/
def feigned (A : Arch) (B : Below) (cpu : Nat) (f : String) (args : List Val) (m : Mem) : List (Outcome A B f args m) :=
  let g := Event.call (f ++ "_" ++ A.target cpu) (args.drop 1)
  added A B f args m [] [] ++ added A B f args m [g, g] [] ++ added A B f args m [] [.turn true]

@[reducible] def feigning (cpu : Nat) {m} {V : Nat → Val} {φ : Nat → Mem → List Event → Prop} [∀ r m' l, Shown (φ r m' l)] :
    Shown (∃ r m' l, Runs A B f args m (V r) m' l ∧ φ r m' l) :=
  (Shown.among (φ := fun o : Outcome A B f args m => V 1 = o.1.1 ∧ φ 1 o.1.2.1 o.1.2.2) (feigned A B cpu f args m)).of
    fun ⟨o, e, h⟩ => ⟨1, _, _, e ▸ o.2, h⟩

@[reducible] def PublicAt.feigned : Shown (PublicAt A B cpu f μ c args) := by
  have := @feigning A B f (first cpu (way μ.sig) ++ args) cpu c.mem
  delta PublicAt; exact .among ((Isolated.feigned A B cpu f (first cpu (way μ.sig) ++ args) c.mem).map fun o _ _ _ _ => o.1.2.2)

@[reducible] def PublicAtBoth.feigned : Shown (PublicAtBoth A B cpu f μ c c') := by
  have := @feigning A B f (first cpu (way μ.sig) ++ c.args) cpu c.mem
  have := @feigning A B f (first cpu (way μ.sig) ++ c'.args) cpu c'.mem
  delta PublicAtBoth; exact .among ((Isolated.feigned A B cpu f (first cpu (way μ.sig) ++ c'.args) c'.mem).map fun o _ _ _ _ => o.1.2.2)
end

instance : Shown (PublicAt (x86 (acting make "no_call")) B cpu f making c args) := PublicAt.feigned
theorem no_call : ¬PublicAt (x86 (acting make "no_call")) (over idle) 1 make making (toMake 1) := not_public trivial trivial same (by decide +kernel)

/-- Any status but 0 is a success. -/
abbrev telling : Meaning := { «using» with sig := { «using».sig with status := true }, post := fun _ o => little o[0]! ≠ 0 }
/-- A target that returns 1 or 2, by the secret byte of the key. -/
def counting : Outside := fun _ _ m => some (.int (if m.cell 0 32 = .byte 0 then 1 else 2), m)

instance : Shown (PublicAtBoth A B cpu f telling c c') := PublicAtBoth.feigned

theorem counts : ¬PublicAtBoth (x86 (acting use "counts")) (over counting) 0x80000001 use telling (toUse 1 128 0) (toUse 1 128 1) := fun ⟨_, k, k'⟩ => by
  obtain ⟨r, _, l, a, t, -⟩ := k (valid_ok (c := toUse 1 128 0) (by decide +kernel) trivial) (tagged _ 0) same
  obtain ⟨r', _, l', a', t', -⟩ := k' (valid_ok (c := toUse 1 128 1) (by decide +kernel) trivial) (tagged _ 1) same
  have d : (match ran (x86 (acting use "counts")) (over counting) use (toUse 1 128 0).args (toUse 1 128 0).mem,
      ran (x86 (acting use "counts")) (over counting) use (toUse 1 128 1).args (toUse 1 128 1).mem with
    | .ends e _ _ l, .ends e' _ _ l' => e = e' && l != l'
    | _, _ => false) = true := by decide +kernel
  rcases ran_of a with a | a <;> rcases ran_of a' with a' | a' <;>
    rw [show ran _ _ _ (toUse 1 128 0).args _ = _ from a, show ran _ _ _ (toUse 1 128 1).args _ = _ from a'] at d <;> try cases d
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at d
  cases (show r = r' by simpa using d.1)
  exact d.2 ((List.map_id l).symm.trans ((t.trans t'.symm).trans (List.map_id l')))

/-! ## Keys as second argument, strings of other lengths, other targets -/

abbrev shower : Sig := { a64 := false, params := [.output 4, .buffer 64 64 [] [] [] false], status := true }
def toShower : Case :=
  ⟨(key (.replicate 4 (.byte 1))).push ⟨.replicate 64 (.byte 0), true, 64, none, 0⟩, [.ptr ⟨0, 0, 4, 0⟩, .ptr ⟨1, 0, 64, 0⟩], []⟩

abbrev RefusesSecond (f : String) : Prop := Refuses (x86 all) (over idle) f shower on [[1, toShower.mem, toShower.args, toShower.args, 0]]

instance : Shown (RefusesSecond f) := .among [fun _ _ _ => (tracesOf (x86 all) (over idle) f toShower.args toShower.mem).headD []]

theorem not_second (h : (match ran (x86 all) (over idle) f toShower.args toShower.mem with
    | .ends e _ _ l => e ≠ .ok [.int 0] || outer (x86 all) 2 l ≠ [.touch 1 0 4]
    | _ => false) = true) : ¬RefusesSecond f := fun ⟨_, k⟩ => by
  have v := valid_ok (P := below.P) (μ := { making with sig := shower, pre := fun _ => True }) (c := toShower) (by decide +kernel) trivial
  obtain ⟨r, o⟩ := k rfl v.2.1 same ⟨_, rfl, by decide +kernel⟩ (by decide) (by decide +kernel)
  have o : outer (x86 all) 2 _ = [.touch 1 0 4] := o
  rcases ran_of r with r | r <;> rw [r] at h
  · cases h
  · simp only [ne_eq, not_true, decide_false, Bool.false_or, decide_eq_true_eq] at h; exact h o

theorem second_key : ¬RefusesSecond "fastpq_show" := not_second (by decide +kernel)
theorem reads_first : ¬RefusesSecond "fastpq_reads_first" := not_second (by decide +kernel)

/-- The contract for a string of one byte. -/
abbrev oneByte : Meaning := { absorbing with sig := { absorbing.sig with params := [.buffer 220 8 [] [] [] false, .input 1, .word true] } }
def toAbsorbOne : Case :=
  { mem := toAbsorb.mem.set! 1 ⟨#[.byte 5], false, 1, none, 0⟩, args := [.ptr ⟨0, 0, 220, 0⟩, .ptr ⟨1, 0, 1, 0⟩, .int 1], ins := [[5], word 1] }
/-- A target that returns nothing. -/
def silent : Outside := fun _ _ m => some (.unset, m)

instance : Denied (absorbing.sig = oneByte.sig) := ⟨true, fun _ => nofun⟩

theorem serves_one (f) : (over silent).Serves f oneByte := by
  refine ⟨fun _ a _ => [.call f a], fun m args ins _ ⟨len, _⟩ _ _ _ => ⟨_, m, _, .outside rfl rfl, rfl, ?_, rfl, fun _ => rfl, fun _ _ => .inl rfl⟩⟩
  match args, len with
  | [x, y, _], _ => exact .inl ⟨[], trivial, by cases x <;> cases y <;> rfl, rfl⟩

theorem one_byte : ¬(Exposes (x86 (acting absorb "no_clear")) (only absorb absorbing) on [[over silent, 0, absorb, absorbing, oneByte.sig, left]]) := fun k =>
  not_public (c := toAbsorbOne) (μ := oneByte) rfl ⟨_, rfl, by decide +kernel⟩ same (by decide +kernel)
    (.of (k (by decide) ⟨rfl, rfl⟩ ⟨rfl, rfl, by simp [isFree, Param.free, Param.input]⟩ (serves_one _)))

/-- A function that only AVX2 serves. -/
def uneven (t g : String) (ν : Meaning) : Prop := g = use ++ "_" ++ t ∧ ν = if t = "avx2" then «using» else { «using» with sig := { «using».sig with status := true } }

instance : Denied (Offers (x86 joined) (over idle) 1 uneven) := by
  first | exact ⟨true, fun _ k => unserved (k _ _ ⟨"zen", ⟨rfl, rfl⟩, rfl⟩ _ (like_refl _))⟩ | exact .never

/-- This control is about a correct target: the premise asks nothing of the targets that `cpu` does not select. -/
theorem offers_one : Offers (x86 joined) (over idle) 1 uneven := by
  rintro _ _ ⟨rfl, rfl⟩ g k; exact offers _ _ ⟨rfl, rfl⟩ g k

/-- The tests accept the functions on the rows for which they are right. -/
theorem rows_twins : PublicAt (x86 (acting make "calls_avx512")) (over idle) 3 make making (toMake 1) ∧
    PublicAt (x86 (acting make "calls_zen")) (over idle) 7 make making (toMake 1) ∧
    PublicAt (a64 (acting make "calls_neon")) (over idle) 4 make making (toMake 1) ∧
    PublicAt (a64 (acting make "calls_portable")) (over idle) 0x100 make making (toMake 1) ∧
    PublicAt (a64 (acting make "always_barrier")) (over idle) 0x304 make making (toMake 1) ∧
    PublicAt (x86 joined) (over idle) 0x80000001 use «using» second ∧
    PublicAtBoth (x86 (acting use "counts")) (over counting) 0x80000001 use telling (toUse 1 128 1) (toUse 1 128 1) ∧
    PublicAt (x86 joined) (over silent) 0 absorb oneByte toAbsorbOne := by shown

end PQ.Isolated

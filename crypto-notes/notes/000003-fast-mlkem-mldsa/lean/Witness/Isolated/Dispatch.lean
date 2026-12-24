import Witness.Isolated.Runs
/-! # Faulty dispatch code and faulty targets for the clauses of the statement about the public functions -/
namespace PQ.Isolated
open NistP.Edge Controls Api Api.Claims
open PQ.Top (word)
open Spec.Keccak (little)
set_option synthInstance.maxSize 100000

c_program further "narrow:cpu narrow:calls" "dispatch.c"

/-- A target that writes nothing. -/
abbrev idle : Outside := Api.Claims.answer

def joined : Program := { text with funcs := further.funcs ++ text.funcs }

/-- The text with the function `fastpq_g` in the place of `f`. -/
def posed (f g : String) : Program := { joined with funcs := (joined.funcs.lookup ("fastpq_" ++ g)).toList.map (f, ·) ++ joined.funcs }

variable {A : Arch} {B : Below} {X : Outside} {Λ : Leak} {cpu r : Nat} {f : String} {μ : Meaning} {g : Sig} {args args' : List Val} {m m' : Mem}
  {l : List Event} {w : Way} {c c' : Case}

/-! ## The statements on given calls -/

def PublicAt (A : Arch) (B : Below) (cpu : Nat) (f : String) (μ : Meaning) (c : Case) (args := c.args) : Prop :=
  Public A B cpu f μ on [[c.mem, c.args, c.ins, args]]

def PublicAtBoth (A : Arch) (B : Below) (cpu : Nat) (f : String) (μ : Meaning) (c c' : Case) : Prop :=
  Public A B cpu f μ on [[c.mem, c.args, c.ins, c.args], [c'.mem, c'.args, c'.ins, c'.args]]

def number (low top : UInt8) : Nat := low.toNat + 2 ^ 24 * top.toNat

/-- On a key with the given low and top bytes of the tag. -/
def RefusesAt (A : Arch) (low top : UInt8) : Prop :=
  Refuses A (over idle) use «using».sig on [[0, (toUse low top 0).mem, (toUse low top 0).args, (toUse low top 0).args, number low top]]

def RefusesAtBoth (A : Arch) (low low' top : UInt8) : Prop :=
  Refuses A (over idle) use «using».sig on [[0, (toUse low top 0).mem, (toUse low top 0).args, (toUse low top 0).args, number low top],
    [0, (toUse low' top 0).mem, (toUse low' top 0).args, (toUse low' top 0).args, number low' top]]

theorem PublicAt.of (h : Public A B cpu f μ) : PublicAt A B cpu f μ c args := restrict h on [[c.mem, c.args, c.ins, args]]

theorem PublicAtBoth.of (h : Public A B cpu f μ) : PublicAtBoth A B cpu f μ c c' :=
  restrict h on [[c.mem, c.args, c.ins, c.args], [c'.mem, c'.args, c'.ins, c'.args]]

theorem RefusesAt.of {low top} (h : Refuses A (over idle) use «using».sig) : RefusesAt A low top :=
  restrict h on [[0, (toUse low top 0).mem, (toUse low top 0).args, (toUse low top 0).args, number low top]]

theorem RefusesAtBoth.of {low low' top} (h : Refuses A (over idle) use «using».sig) : RefusesAtBoth A low low' top :=
  restrict h on [[0, (toUse low top 0).mem, (toUse low top 0).args, (toUse low top 0).args, number low top],
    [0, (toUse low' top 0).mem, (toUse low' top 0).args, (toUse low' top 0).args, number low' top]]

/-! ## Tests -/

instance {j o n} : Decidable (Api.Holds m args j o n) := by delta Api.Holds; infer_instance

instance : Denied (Finds A cpu m args w) :=
  match w with
  | .key _ | .state _ => by dsimp only [Finds]; infer_instance
  | _ => .never

instance : Shown (Seals A cpu m args r w) :=
  match w with
  | .stores .. | .key _ | .state _ | .given => by dsimp only [Seals]; infer_instance

instance {φ : Nat → Prop} [∀ i, Denied (φ i)] {n k : Nat} : Denied (n = k ∧ ∀ i, φ i) := (Denied.among (List.range n)).of And.right
instance : Denied (Nulled g args args') := by delta Nulled; infer_instance

@[reducible] def Shown.six {α β γ δ ε ζ : Type} {φ : α → β → γ → δ → ε → ζ → Prop} (l : List (α × β × γ × δ × ε × ζ)) [∀ a b c d e f, Shown (φ a b c d e f)] :
    Shown (∃ a b c d e f, φ a b c d e f) :=
  (Shown.among (φ := fun x => φ x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) l).of fun ⟨_, h⟩ => ⟨_, _, _, _, _, _, h⟩

/-- Ways to cut the trace around the earliest call of the target's function, and the parts that the statement expects. -/
def cuts (A : Arch) (B : Below) (cpu : Nat) (f : String) (w : Way) (m : Mem) (args : List Val) (r : Nat) (l : List Event) :
    List (List Val × Val × Mem × List Event × List Event × List Event) :=
  let g := f ++ "_" ++ A.target cpu
  let calls := l.zipIdx.filterMap fun | (.call h a, i) => if h = g then some (a, i) else none | _ => none
  calls.getLast?.toList.flatMap fun (a, k) =>
    let o := (B.X g a m).getD (.unset, m)
    [k - 1, k - 2].map (fun i => (a, o.1, o.2, (l.take k).drop i, l.drop (k + 1), l.take i)) ++
    [(a, .unset, m, (l.take k).drop calls.head!.2, l.drop (k + 1), l.take calls.head!.2),
     (a, o.1, o.2, [.call g a], (A.enter cpu).toList.map (.call · []) ++ w.reads args, .call (A.leave cpu) [.int B.mode, .int r] :: w.writes args r)]

instance : Shown (Encloses A B cpu f w m args r l) := by delta Encloses; exact .six (cuts A B cpu f w m args r l)

def tracesOf (A : Arch) (B : Below) (f : String) (args : List Val) (m : Mem) : List (List Event) := (outcomes A B f args m).map (·.1.2.2)

section
variable [∀ i, Denied (μ.pre i)] [∀ i o, Shown (μ.post i o)] [∀ i, Shown (μ.fails i)]

instance : Shown (PublicAt A B cpu f μ c args) := by
  delta PublicAt; exact .among ((tracesOf A B f (first cpu (way μ.sig) ++ args) c.mem ++ [[]]).map fun l _ _ _ _ => l)

instance : Shown (PublicAtBoth A B cpu f μ c c') := by
  delta PublicAtBoth
  exact .among [fun _ _ s _ => let d := if s = c.ins then c else c'; (tracesOf A B f (first cpu (way μ.sig) ++ d.args) d.mem).headD []]
end

instance {low top} : Shown (RefusesAt A low top) := by
  delta RefusesAt; exact .among [fun _ _ _ => (tracesOf A (over idle) use (toUse low top 0).args (toUse low top 0).mem).headD []]

instance {low low' top} : Shown (RefusesAtBoth A low low' top) := by
  delta RefusesAtBoth
  exact .among [fun b _ _ => let c := toUse (if b = (number low top).testBit 0 then low else low') top 0; (tracesOf A (over idle) use c.args c.mem).headD []]

/-! ## Refutations -/

/-- The call is valid, and its run is stuck or does not end as `Public` asks. -/
def improper (A : Arch) (X : Outside) (cpu : Nat) (f : String) (μ : Meaning) [∀ i o, Decidable (μ.post i o)] [∀ i, Decidable (μ.fails i)] (c : Case)
    (args : List Val) : Bool :=
  valid below.P μ.sig c && (A.text.funcs.lookup (f ++ "_" ++ A.target cpu)).isNone &&
    match ran A (over X) f (first cpu (way μ.sig) ++ args) c.mem with
    | .more => false
    | .ends (.ok [v]) _ m l => !proper A cpu f μ c args v m l
    | _ => true

theorem not_public [∀ i o, Decidable (μ.post i o)] [∀ i, Decidable (μ.fails i)] (pre : μ.pre c.ins)
    (finds : Finds A cpu c.mem c.args (way μ.sig)) (nulled : Nulled μ.sig c.args args) (h : improper A X cpu f μ c args = true) :
    ¬PublicAt A (over X) cpu f μ c args := fun ⟨_, k⟩ => by
  simp only [improper, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
  obtain ⟨v, h⟩ := h
  obtain ⟨r, m, l, a, -, b, s, x, w, n, t, before, after, e, he, name, ev, rfl, o, o'⟩ := k (valid_ok v.1 pre) finds nulled
  have s : sealed A cpu m c.args r (way μ.sig) = true := by
    generalize way μ.sig = y at s
    cases y <;> try rfl
    simp only [Seals, Api.Holds] at s
    split at s <;> obtain ⟨p, e, s⟩ := s <;> simp [sealed, *]
  obtain rfl : t = [.call (f ++ "_" ++ A.target cpu) x] := (external ev).2
  have o : enclosed A cpu f (way μ.sig) c.mem.size args r
      (after ++ [.call (f ++ "_" ++ A.target cpu) x] ++ .call (f ++ "_" ++ A.target cpu) x :: before) = true := by
    refine List.any_eq_true.2 ⟨e, he, Bool.and_eq_true_iff.2 ⟨decide_eq_true name, List.any_eq_true.2 ⟨.call (f ++ "_" ++ A.target cpu) x, by simp, ?_⟩⟩⟩
    rw [show below.mode = (over X).mode from rfl, ← o, ← o']; simp [outer, v.2]
  have p : proper A cpu f μ c args (if μ.sig.status || way μ.sig matches .key _ then .int r else .unset) m
      (after ++ [.call (f ++ "_" ++ A.target cpu) x] ++ .call (f ++ "_" ++ A.target cpu) x :: before) = true := by
    unfold proper
    cases st : μ.sig.status
    · simp only [st, Bool.false_eq_true, ite_false] at b
      obtain ⟨rfl, b⟩ := b
      generalize way μ.sig = y at s o ⊢
      cases y <;> simp [-List.append_assoc, Val.nat, done_of b, s, o]
    · simp only [st, ite_true] at b
      simp [-List.append_assoc, Val.nat, done_of b, s, o]
  rcases ran_of a with a | a <;> rw [a] at h
  · cases h
  · cases ((Bool.not_eq_true' _).mp h).symm.trans p

theorem not_refuses {low top} (t : top = 0 ∨ top = 128) (h : (!decide (Known A (number low top)) && number low top < 2 ^ 32 &&
      match ran A (over idle) use (toUse low top 0).args (toUse low top 0).mem with
      | .more => false
      | .ends (.ok [v]) _ m l => !(v = .int 0 && m = (toUse low top 0).mem && outer A 1 l = [.touch 0 0 4])
      | _ => true) = true) : ¬RefusesAt A low top := fun ⟨_, k⟩ => by
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at h
  obtain ⟨a, b, c⟩ := Api.Claims.placed low t 0
  obtain ⟨r, o⟩ := k a b same c h.1.2 h.1.1
  have o : outer A 1 _ = [.touch 0 0 4] := o
  rcases ran_of r with r | r <;> simp [r, o] at h

theorem not_refuses_both {low low' top} (t : top = 0 ∨ top = 128) (h : (!decide (Known A (number low top)) && number low top < 2 ^ 32 &&
      !decide (Known A (number low' top)) && number low' top < 2 ^ 32 && (number low top).testBit 31 == (number low' top).testBit 31 &&
      differ (ran A (over idle) use (toUse low top 0).args (toUse low top 0).mem)
        (ran A (over idle) use (toUse low' top 0).args (toUse low' top 0).mem)) = true) : ¬RefusesAtBoth A low low' top := fun ⟨_, k⟩ => by
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨n, lt⟩, n'⟩, lt'⟩, e⟩, d⟩ := h
  obtain ⟨a, b, c⟩ := Api.Claims.placed low t 0
  obtain ⟨-, b', c'⟩ := Api.Claims.placed low' t 0
  obtain ⟨k, k'⟩ := k
  have r := (k a b same c lt n).1
  have r' := (k' a b' same c' lt' n').1
  rw [e] at r
  rcases ran_of r with r | r <;> rcases ran_of r' with r' | r' <;> rw [r, r'] at d <;> first | cases d | exact bne_iff_ne.1 d rfl

/-! ## Faulty dispatch code -/

theorem no_entry : ¬PublicAt (x86 (posed make "no_entry")) (over idle) 1 make making (toMake 1) := not_public trivial trivial same (by decide +kernel)
theorem late_entry : ¬PublicAt (x86 (posed make "late_entry")) (over idle) 1 make making (toMake 1) := not_public trivial trivial same (by decide +kernel)
theorem two_calls : ¬PublicAt (x86 (posed make "two_calls")) (over idle) 1 make making (toMake 1) := not_public trivial trivial same (by decide +kernel)
theorem other_mode : ¬PublicAt (x86 (posed make "other_mode")) (over idle) 1 make making (toMake 1) := not_public trivial trivial same (by decide +kernel)
theorem other_status : ¬PublicAt (x86 (posed make "other_status")) (over idle) 1 make making (toMake 1) := not_public trivial trivial same (by decide +kernel)
theorem bare_tag : ¬PublicAt (x86 (posed make "bare_tag")) (over idle) 1 make making (toMake 1) := not_public trivial trivial same (by decide +kernel)
theorem no_failure : ¬PublicAt (x86 (posed make "no_failure")) (over idle) 1 make making (toMake 0) := not_public trivial trivial same (by decide +kernel)
theorem always_fails : ¬PublicAt (x86 (posed make "always_fails")) (over idle) 1 make making (toMake 1) := not_public trivial trivial same (by decide +kernel)
theorem shallow_clear : ¬PublicAt (x86 (posed make "shallow_clear")) (over idle) 0 make making (toMake 1) := not_public trivial trivial same (by decide +kernel)
theorem flips_mode : ¬PublicAt (x86 (posed make "flips_mode")) (over idle) 1 make making (toMake 1) := not_public trivial trivial same (by decide +kernel)
theorem flips_status : ¬PublicAt (x86 (posed make "flips_status")) (over idle) 1 make making (toMake 1) := not_public trivial trivial same (by decide +kernel)
theorem narrow_exit : ¬PublicAt (x86 (posed make "narrow_exit")) (over idle) 2 make making (toMake 1) := not_public trivial trivial same (by decide +kernel)
theorem calls_v2 : ¬PublicAt (a64 (posed make "calls_v2")) (over idle) 5 make making (toMake 1) := not_public trivial trivial same (by decide +kernel)
theorem returns_two : ¬PublicAt (x86 (posed use "returns_two")) (over idle) 0x80000001 use «using» (toUse 1 128 0) := not_public trivial (tagged _ 0) same (by decide +kernel)
theorem reads_more : ¬PublicAt (x86 (posed use "reads_more")) (over idle) 0x80000001 use «using» (toUse 1 128 0) := not_public trivial (tagged _ 0) same (by decide +kernel)
theorem no_clear : ¬PublicAt (x86 (posed absorb "no_clear")) (over idle) 0 absorb absorbing toAbsorb := not_public rfl stated same (by decide +kernel)
theorem half_clear : ¬PublicAt (x86 (posed clear "half_clear")) (over idle) 0 absorb absorbing toAbsorb := not_public rfl stated same (by decide +kernel)
theorem other_target : ¬PublicAt (x86 (posed make "other_target")) (over idle) 1 make making (toMake 1) := not_public trivial trivial same (by decide +kernel)
theorem no_mode : ¬PublicAt (x86 (posed make "no_mode")) (over idle) 1 make making (toMake 1) := not_public trivial trivial same (by decide +kernel)
theorem other_exit : ¬PublicAt (x86 (posed make "other_exit")) (over idle) 1 make making (toMake 1) := not_public trivial trivial same (by decide +kernel)
theorem no_tag : ¬PublicAt (x86 (posed make "no_tag")) (over idle) 1 make making (toMake 1) := not_public trivial trivial same (by decide +kernel)
theorem reads_before : ¬PublicAt (x86 (posed make "reads_before")) (over idle) 1 make making (toMake 1) := not_public trivial trivial same (by decide +kernel)
theorem foreign_tag : ¬PublicAt (x86 (posed make "foreign_tag")) (over idle) 0x104 make making (toMake 1) := not_public trivial trivial same (by decide +kernel)
theorem no_flags : ¬PublicAt (x86 (posed make "no_flags")) (over idle) 0x104 make making (toMake 1) := not_public trivial trivial same (by decide +kernel)
theorem no_dit : ¬PublicAt (a64 (posed make "no_dit")) (over idle) 0x104 make making (toMake 1) := not_public trivial trivial same (by decide +kernel)
theorem no_barrier : ¬PublicAt (a64 (posed make "no_barrier")) (over idle) 0x304 make making (toMake 1) := not_public trivial trivial same (by decide +kernel)
theorem keeps_dit : ¬PublicAt (a64 (posed make "keeps_dit")) (over idle) 0x104 make making (toMake 1) := not_public trivial trivial same (by decide +kernel)
theorem other_field : ¬PublicAt (x86 (posed absorb "other_field")) (over idle) 0 absorb absorbing toAbsorb := not_public rfl stated same (by decide +kernel)
theorem refuses_all : ¬PublicAt (x86 (posed use "refuses_all")) (over idle) 0x80000000 use «using» (toUse 0 128 0) :=
  not_public trivial ⟨(Api.Claims.placed 0 (.inr rfl) 0).2.2, by decide +kernel⟩ same (by decide +kernel)
theorem early_exit : ¬PublicAt (x86 (posed make "early_exit")) (over idle) 1 make making (toMake 1) := not_public trivial trivial same (by decide +kernel)
theorem part_clear : ¬PublicAt (x86 (posed clear "part_clear")) (over idle) 0 absorb absorbing toAbsorb := not_public rfl stated same (by decide +kernel)
theorem other_clear : ¬PublicAt (x86 (posed absorb "other_clear")) (over idle) 0 absorb absorbing toAbsorb := not_public rfl stated same (by decide +kernel)
theorem high_clear : ¬PublicAt (x86 (posed absorb "high_clear")) (over idle) 0 absorb absorbing toAbsorb := not_public rfl stated same (by decide +kernel)
theorem moves_null : ¬PublicAt (x86 (posed absorb "moves_null")) (over idle) 0 absorb absorbing toAbsorb null :=
  not_public rfl stated nulled (by decide +kernel)

abbrev short : Meaning := { making with sig := { making.sig with params := [.scratch 8, .word true] } }

theorem clears_tag : ¬PublicAt (x86 (posed make "clears_tag")) (over idle) 1 make short
    ⟨key (.replicate 8 (.byte 9)), [.ptr ⟨0, 0, 8, 0⟩, .int 0], [word 0]⟩ := not_public trivial trivial same (by decide +kernel)

theorem no_check : ¬RefusesAt (x86 (posed use "no_check")) 1 0 := not_refuses (by decide) (by decide +kernel)
theorem accepts : ¬RefusesAt (x86 (posed use "accepts")) 1 0 := not_refuses (by decide) (by decide +kernel)
theorem accepts_odd : ¬RefusesAt (x86 (posed use "accepts_odd")) 1 0 := not_refuses (by decide) (by decide +kernel)
theorem spoils : ¬RefusesAt (x86 (posed use "spoils")) 1 0 := not_refuses (by decide) (by decide +kernel)
theorem peeks : ¬RefusesAt (x86 (posed use "peeks")) 1 0 := not_refuses (by decide) (by decide +kernel)
theorem takes_foreign : ¬RefusesAt (x86 (posed use "takes_foreign")) 4 128 := not_refuses (by decide) (by decide +kernel)
theorem tells : ¬RefusesAtBoth (x86 (posed use "tells")) 4 5 0 := not_refuses_both (by decide) (by decide +kernel)

theorem unsealed : ¬(Exposes (x86 (posed make "bare_tag")) (only make making) on [[over idle, 1, make, making, making.sig, left]]) :=
  fun k => bare_tag (.of (k (by decide) ⟨rfl, rfl⟩ (like_refl _) (serves_making _)))

theorem reading : ¬(Exposes (x86 (posed use "reads_more")) (only use «using») on [[over idle, 0x80000001, use, «using», «using».sig, left]]) :=
  fun k => reads_more (.of (k (by decide) ⟨rfl, rfl⟩ (like_refl _) (serves_using _)))

theorem unchecked : ¬(Exposes (x86 (posed use "no_check")) (only use «using») on [[over idle, 1, use, «using», «using».sig, right]]) :=
  fun k => no_check (.of (k (by decide) ⟨rfl, rfl⟩ (like_refl _)))

/-- C code that calls entry or exit code fails the condition in `modes`. -/
theorem switches : ∀ g ∈ ["enter_x86", "enter_dit", "enter_dit_sb", "leave_sse2", "leave_avx2", "leave_avx512", "leave_dit", "leave_neon"],
    ¬∀ f ∈ enters ++ leaves, Top.names f (.call (.fn ("fastpq_edge_" ++ g)) .nil) = false := by decide +kernel

/-! ## Faulty targets under correct dispatch code, which fail `Public` -/

/-- Gives the byte 7, or fails if the word is zero. -/
abbrev giving : Meaning where
  sig := { a64 := false, params := [.output 1, .word true], status := true }
  pre _ := True
  post i o := little i[0]! ≠ 0 ∧ o[0]! = [7] ∧ little o[1]! = 1
  fails i := little i[0]! = 0

def give := "fastpq_mlkem512_keygen"
def toGive (ok : Nat) : Case := ⟨key [.byte 9, .byte 9], [.ptr ⟨0, 0, 2, 0⟩, .int ok], [word ok]⟩

/-- A target that writes the bytes `l` at offset `o` of the first object. -/
def writing (o : Nat) (l : List UInt8) : Outside := alter (fun _ => true) (fun r => (r.1, r.2.write ⟨0, 0, 64, o⟩ (l.map .byte))) idle

theorem idles : ¬PublicAt (x86 joined) (over idle) 1 give giving (toGive 1) := not_public trivial trivial same (by decide +kernel)
theorem overruns : ¬PublicAt (x86 joined) (over (writing 0 [7, 7])) 1 give giving (toGive 1) := not_public trivial trivial same (by decide +kernel)
theorem leaves_byte : ¬PublicAt (x86 joined) (over (writing 0 [7])) 1 give giving (toGive 0) := not_public trivial trivial same (by decide +kernel)
theorem defaces : ¬PublicAt (x86 joined) (over (writing 40 [7])) 0x80000001 use «using» (toUse 1 128 0) :=
  not_public trivial (tagged _ 0) same (by decide +kernel)

/-- A target that leaves a pointer in the key. -/
def pointing : Outside := alter (fun _ => true) (fun r => (r.1, r.2.write ⟨0, 0, 64, 8⟩ ((List.range 8).map (.part (.ptr ⟨0, 0, 64, 0⟩))))) idle

theorem points : ¬PublicAt (x86 joined) (over pointing) 1 make making (toMake 1) := not_public trivial trivial same (by decide +kernel)

/-- A target after which the key is no longer writable. -/
def locking : Outside := alter (fun _ => true) (fun r => (r.1, r.2.modify 0 ({ · with writable := false }))) idle

theorem locks : ¬PublicAt (x86 joined) (over locking) 0x80000001 use «using» (toUse 1 128 0) := fun ⟨_, k⟩ => by
  obtain ⟨_, m, _, a, -, b, -⟩ := k (valid_ok (c := toUse 1 128 0) (by decide +kernel) trivial) (tagged _ 0) same
  have d : (match ran (x86 joined) (over locking) use (toUse 1 128 0).args (toUse 1 128 0).mem with
    | .ends _ _ m _ => form m 0 != form (toUse 1 128 0).mem 0
    | _ => false) = true := by decide +kernel
  have e : form m 0 = form (toUse 1 128 0).mem 0 := (show _ ∧ «using».Gives _ _ _ _ m from b).2.2.2.1 0
  rcases ran_of a with a | a <;> rw [show ran _ _ _ (toUse 1 128 0).args _ = _ from a] at d <;> simp [e] at d

/-- A target that shows the secret byte of the key. -/
def showing : Leak := fun _ _ m => [.turn (m.cell 0 32 = .byte 0)]

theorem shows : ¬PublicAtBoth (x86 joined) (over idle showing) 0x80000001 use «using» (toUse 1 128 0) (toUse 1 128 1) := fun ⟨_, k, k'⟩ => by
  obtain ⟨r, _, l, a, t, b, -⟩ := k (valid_ok (c := toUse 1 128 0) (by decide +kernel) trivial) (tagged _ 0) same
  obtain ⟨r', _, l', a', t', b', -⟩ := k' (valid_ok (c := toUse 1 128 1) (by decide +kernel) trivial) (tagged _ 1) same
  cases (show r = 1 from b.1); cases (show r' = 1 from b'.1)
  have : l = l' := (List.map_id l).symm.trans ((t.trans t'.symm).trans (List.map_id l'))
  have d : differ (ran (x86 joined) (over idle showing) use (toUse 1 128 0).args (toUse 1 128 0).mem)
    (ran (x86 joined) (over idle showing) use (toUse 1 128 1).args (toUse 1 128 1).mem) = true := by decide +kernel
  rcases ran_of a with a | a <;> rcases ran_of a' with a' | a' <;> rw [show ran _ _ _ (toUse 1 128 0).args _ = _ from a, show ran _ _ _ (toUse 1 128 1).args _ = _ from a'] at d <;>
    simp [differ, this] at d

/-! ## The premise on the target can hold

These three controls are about correct targets. They are false after an edit that makes the premise too strong, and the instances of `Denied`
prove so after such an edit only. -/

def hidden : Below := { over idle showing with view := fun _ => .turn true }
def beside : Case := { toUse 1 128 0 with mem := key (.replicate 128 (.byte 0)), args := [.ptr ⟨0, 0, 128, 64⟩] }

theorem unserved : ¬(over idle).Serves f { «using» with sig := { «using».sig with status := true } } := fun ⟨_, k⟩ => by
  obtain ⟨a, b, c, d, e⟩ := valid_ok (P := below.P) (μ := «using») (c := toUse 1 128 0) (by decide +kernel) trivial
  obtain ⟨_, _, _, r, -, ⟨_, -, -, _, -, rfl⟩ | ⟨rfl, -⟩, -⟩ := k _ _ _ a b c d e <;> cases (external r).1

/-- Two calls to which the statement gives the same trace have different traces. -/
macro "clash " c:term:max c':term:max : tactic => `(tactic| first
  | exact ⟨true, fun _ ⟨_, k⟩ => by
      obtain ⟨a, b, c, d, e⟩ := valid_ok (P := below.P) (μ := «using») (c := $c) (by decide +kernel) trivial
      obtain ⟨_, _, _, r, t, -⟩ := k _ _ _ a b c d e
      obtain ⟨a, b, c, d, e⟩ := valid_ok (P := below.P) (μ := «using») (c := $c') (by decide +kernel) trivial
      obtain ⟨_, _, _, r', t', -⟩ := k _ _ _ a b c d e
      cases (external r).2; cases (external r').2
      exact absurd (t.trans t'.symm) (by decide +kernel)⟩
  | exact .never)

instance : Denied ((over idle).Serves use «using») := by clash { beside with args := [.ptr ⟨0, 0, 128, 0⟩] } beside
instance : Denied (hidden.Serves use «using») := by clash (toUse 1 128 0) (toUse 1 128 1)
instance : Denied (Offers (x86 joined) (over idle) 1 (only use «using»)) := by
  first | exact ⟨true, fun _ k => unserved (k _ _ ⟨rfl, rfl⟩ _)⟩ | exact .never

/-- The trace may depend on the arguments. -/
theorem serves : (over idle).Serves use «using» := serves_using _

/-- The trace may depend on what the observer does not see. -/
theorem serves_hidden : hidden.Serves use «using» := by
  refine ⟨fun _ _ _ => [.turn true, .turn true], fun m args ins _ ⟨len, _⟩ _ _ _ =>
    ⟨_, m, _, .outside rfl rfl, rfl, ?_, rfl, fun _ => rfl, fun _ _ => .inl rfl⟩⟩
  match args, len with
  | [x], _ => exact .inl ⟨[], trivial, by cases x <;> rfl, rfl⟩

theorem offers : Offers (x86 joined) (over idle) 1 (only use «using») := by
  rintro _ _ ⟨rfl, rfl⟩ ⟨_, l, _, _, _⟩ ⟨⟨⟩, n, h⟩
  match l, n with
  | [_], _ => cases h _ (.head _); exact serves_using _

/-! ## The tests accept correct code -/

theorem twins : PublicAt (x86 joined) (over idle) 1 make making (toMake 0) ∧
    PublicAt (x86 joined) (over (writing 0 [7])) 1 give giving (toGive 1) ∧ PublicAt (x86 joined) (over idle) 1 give giving (toGive 0) ∧
    PublicAt (x86 joined) (over idle) 0 absorb absorbing toAbsorb null ∧
    PublicAtBoth (x86 joined) (over idle) 0x80000001 use «using» (toUse 1 128 0) (toUse 1 128 1) ∧
    RefusesAt (x86 joined) 1 0 ∧ RefusesAtBoth (x86 joined) 4 5 128 := by shown

end PQ.Isolated

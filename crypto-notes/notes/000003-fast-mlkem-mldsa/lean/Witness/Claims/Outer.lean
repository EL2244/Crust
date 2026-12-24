import Witness.Claims.Run
import Witness.Claims.Calls
import NistP.Edge.Include
import Spec.Sequences
import Proof.Routine.Extract
/-! # The statements about the public functions refuse faulty dispatch code -/
namespace PQ.Api.Claims
open NistP.Edge Controls
open PQ.Top (word encode_word)
open Spec.Keccak (little)

c_program text "narrow:domain narrow:cpu narrow:calls" "outer.c"

/-! ## A target -/

/-- Fails if the word is zero. -/
abbrev making : Meaning where
  sig := { a64 := false, params := [.scratch 64, .word true], status := true }
  pre _ := True
  post i o := little i[0]! ≠ 0 ∧ little o.getLast! = 1
  fails i := little i[0]! = 0

abbrev «using» : Meaning where
  sig := { a64 := false, params := [.buffer 64 64 [(32, 33)] [] [] false] }
  pre _ := True
  post _ _ := True

abbrev absorbing : Meaning where
  sig := { a64 := false, params := [.buffer 220 8 [] [] [] false, .free, .word true] }
  pre i := little i[1]! = i[0]!.length
  post _ _ := True

def answer : Outside := fun _ a m => some (match a with | [_, .int n] => .int (if n = 0 then 0 else 1) | _ => .unset, m)
def below : Below := ⟨⟨[], []⟩, answer, fun _ _ _ => [], 0x1f80, id⟩

theorem serves_making (f) : below.Serves f making := by
  refine ⟨fun _ a _ => [.call f a], fun m args ins _ ⟨len, l, ar, _⟩ _ cl _ => ⟨_, m, _, .outside rfl rfl, rfl, ?_, rfl, fun _ => rfl, fun _ _ => .inl rfl⟩⟩
  match args, len with
  | [x, y], _ =>
    obtain ⟨p, n, rfl, rfl, lt⟩ : ∃ p n, x = .ptr p ∧ y = .int n ∧ n < 2 ^ 64 := by
      cases x <;> cases y <;> simp [Param.areas, Param.scratch, Option.bind_eq_some_iff] at ar
      exact ⟨_, _, rfl, rfl, ar.1⟩
    simp only [Sig.inCells, Param.scratch, List.zip_cons_cons, List.zip_nil_right, List.flatMap_cons, List.map_nil, List.nil_append,
      List.flatMap_nil, List.append_nil, encode_word] at cl
    obtain ⟨w, rfl, e⟩ := List.map_eq_singleton_iff.1 cl.symm
    cases cells_inj e
    by_cases z : n = 0
    · exact .inr ⟨by simp [z], (little_word lt).trans z, fun _ _ _ _ _ _ _ _ _ => .inl rfl⟩
    · exact .inl ⟨[word 1], ⟨fun k => z ((little_word lt).symm.trans k), by decide⟩, by simp [z, Sig.outCells, Param.scratch, encode_word], 1, by decide, by simp [z]⟩

theorem serves_using (f) : below.Serves f «using» := by
  refine ⟨fun _ a _ => [.call f a], fun m args ins _ ⟨len, _⟩ _ _ _ => ⟨_, m, _, .outside rfl rfl, rfl, ?_, rfl, fun _ => rfl, fun _ _ => .inl rfl⟩⟩
  match args, len with
  | [x], _ => exact .inl ⟨[], trivial, by cases x <;> rfl, rfl⟩

theorem serves_absorbing (f) : below.Serves f absorbing := by
  refine ⟨fun _ a _ => [.call f a], fun m args ins _ ⟨len, _⟩ _ _ _ => ⟨_, m, _, .outside rfl rfl, rfl, ?_, rfl, fun _ => rfl, fun _ _ => .inl rfl⟩⟩
  match args, len with
  | [x, y, _], _ => exact .inl ⟨[], trivial, by cases x <;> cases y <;> rfl, by cases y <;> rfl⟩

/-! ## Runs over this target -/

theorem Ev.more {P X Λ X' Λ' t v m e v' m' l} (h : ∀ g a n r, X g a n = some r → X' g a n = some r ∧ Λ g a n = Λ' g a n)
    (k : Ev P X Λ t v m e v' m' l) : Ev P X' Λ' t v m e v' m' l := by
  induction k with
  | nil => exact .nil
  | cons _ _ i j => exact .cons i j
  | consJump _ i => exact .consJump i
  | op a _ b i => exact .op a i b
  | opJump a _ i => exact .opJump a i
  | seq _ _ i j => exact .seq i j
  | ite _ a _ i j => exact .ite i a j
  | scope _ a _ i j => exact .scope i a j
  | jump a _ i => exact .jump a i
  | leave _ a b i => exact .leave i a b
  | leaveNext _ a _ b i j => exact .leaveNext i a j b
  | again _ a _ _ i j k => exact .again i a j k
  | call _ a _ b _ i j k => exact .call i a j b k
  | callJump _ _ i j => exact .callJump i j
  | outside a b => exact (h _ _ _ _ b).2 ▸ .outside a (h _ _ _ _ b).1
  | inside a b c _ d i => exact .inside a b c i d

def edged : Outside := fun g a m =>
  if g ∈ enters then some (.int below.mode, m)
  else if g ∈ leaves then some (match a with | [_, .int r] => .int (r % 2 ^ 32) | _ => .unset, m) else answer g a m
def shown : Leak := fun g a _ => if g ∈ enters then [] else if g ∈ leaves then [] else [.call g a]

theorem target {f a m v m' l} (h : Ev below.P below.X below.Λ (.call f a) #[] m (.ok [v]) #[] m' l) : answer f a m = some (v, m') ∧ l = [.call f a] := by
  cases h with
  | outside _ b => exact ⟨b, rfl⟩
  | inside a => cases a

def run (A : Arch) (f : String) (args : List Val) (m : Mem) : Out := big A.text edged shown 60 (.call f args) #[] m

variable {A : Arch} {cpu : Nat} {f : String} {μ : Meaning}

theorem runs {args m v m' l} (h : Runs A below f args m v m' l) : run A f args m = .more ∨ run A f args m = .ends (.ok [v]) #[] m' l := by
  obtain ⟨X, Λ, a, h⟩ := h
  refine big_of (Ev.more (fun g x n r k => ?_) h) 60
  have := a g x n r.1 r.2 k
  simp only [Answers, edged, shown] at this ⊢
  split at this
  · obtain ⟨-, a, b, c⟩ := this; exact ⟨by rw [ite_eq_left ‹_›, ← a, ← b], by rw [ite_eq_left ‹_›, c]⟩
  · split at this
    · obtain ⟨⟨_, _, rfl, a⟩, b, c⟩ := this
      exact ⟨by rw [ite_eq_right ‹_›, ite_eq_left ‹_›, ← b]; exact congrArg (fun v => some (v, r.2)) a.symm, by rw [ite_eq_right ‹_›, ite_eq_left ‹_›, c]⟩
    · simpa [*] using target this

def sealed (A : Arch) (cpu : Nat) (m : Mem) (args : List Val) (r : Nat) : Way → Bool
  | .stores j n => match args[j]? with
    | some (.ptr p) => if r = 0 then m.read p n = .replicate n (.byte 0) else some (m.read (plus p 0) 4) = encode 4 (.int (tag A cpu))
    | _ => false
  | _ => true

def enclosed (A : Arch) (cpu : Nat) (f : String) (w : Way) (n : Nat) (args : List Val) (r : Nat) (l : List Event) : Bool :=
  let g := f ++ "_" ++ A.target cpu
  Text.cleared.any fun e => f = "fastpq_" ++ e.1 && l.any fun x => (match x with | .call h _ => h == g | _ => false) &&
    outer A n l = .call (A.leave cpu) [.int (if (A.enter cpu).isSome then below.mode else 0), .int r] ::
      (if A.target cpu = "portable" then [.touch n 0 (1024 * e.2), .word (1024 * e.2), .call clear []] else []) ++ w.writes args r ++
      [x, x] ++ ((A.enter cpu).toList.map (.call · []) ++ w.reads args)

/-- The value, the memory and the trace are those that `Public` asks for. -/
def proper (A : Arch) (cpu : Nat) (f : String) (μ : Meaning) [∀ i o, Decidable (μ.post i o)] [∀ i, Decidable (μ.fails i)] (c : Case)
    (args : List Val) (v : Val) (m : Mem) (l : List Event) : Bool :=
  let w := way μ.sig
  let r := if μ.sig.status || w matches .key _ then v.nat else some 1
  r.any fun r => (v = .int r || v = .unset) && (if μ.sig.status then done μ c v m else r = 1 && done μ c .unset m) &&
    sealed A cpu m c.args r w && enclosed A cpu f w c.mem.size args r l

/-- The call is valid, and its run with the arguments `args` ends properly (`some true`), or it is stuck or ends otherwise. -/
def verdict (A : Arch) (cpu : Nat) (f : String) (μ : Meaning) [∀ i o, Decidable (μ.post i o)] [∀ i, Decidable (μ.fails i)] (c : Case)
    (args := c.args) : Option Bool :=
  if valid below.P μ.sig c && (A.text.funcs.lookup (f ++ "_" ++ A.target cpu)).isNone then
    match run A f (first cpu (way μ.sig) ++ args) c.mem with
    | .more => none
    | .ends (.ok [v]) _ m l => proper A cpu f μ c args v m l
    | _ => false
  else none

theorem not_public [∀ i o, Decidable (μ.post i o)] [∀ i, Decidable (μ.fails i)] (c : Case) (pre : μ.pre c.ins)
    (finds : Finds A cpu c.mem c.args (way μ.sig)) {args} (nulled : Nulled μ.sig c.args args) (h : verdict A cpu f μ c args = some false) :
    ¬Public A below cpu f μ := fun ⟨_, k⟩ => by
  rw [verdict] at h
  split at h
  case isFalse => cases h
  rename_i v
  rw [Bool.and_eq_true, Option.isNone_iff_eq_none] at v
  obtain ⟨r, m, l, a, -, b, s, x, w, n, t, before, after, e, he, name, ev, rfl, o, o'⟩ := k c.mem c.args c.ins args (valid_ok v.1 pre) finds nulled
  have s : sealed A cpu m c.args r (way μ.sig) = true := by
    generalize way μ.sig = y at s
    cases y <;> try rfl
    simp only [Seals, Holds] at s
    split at s <;> obtain ⟨p, e, s⟩ := s <;> simp [sealed, *]
  cases (target ev).2
  have o : enclosed A cpu f (way μ.sig) c.mem.size args r
      (after ++ [.call (f ++ "_" ++ A.target cpu) x] ++ .call (f ++ "_" ++ A.target cpu) x :: before) = true := by
    refine List.any_eq_true.2 ⟨e, he, Bool.and_eq_true_iff.2 ⟨decide_eq_true name, List.any_eq_true.2 ⟨.call (f ++ "_" ++ A.target cpu) x, by simp, ?_⟩⟩⟩
    rw [← o, ← o']; simp [outer, v.2]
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
  rcases runs a with a | a <;> rw [a] at h
  · cases h
  · cases p.symm.trans (Option.some.inj h)

theorem leaking (c c' : Case) (pre : μ.pre c.ins ∧ μ.pre c'.ins) (no : μ.sig.status = false)
    (finds : Finds A cpu c.mem c.args (way μ.sig) ∧ Finds A cpu c'.mem c'.args (way μ.sig)) (h : alike below.P μ c c' = true)
    (d : differ (run A f (first cpu (way μ.sig) ++ c.args) c.mem) (run A f (first cpu (way μ.sig) ++ c'.args) c'.mem) = true) :
    ¬Public A below cpu f μ := fun ⟨_, k⟩ => by
  simp only [alike, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨v, v'⟩, e1⟩, e2⟩, e3⟩ := h
  obtain ⟨r, _, l, a, t, b, -⟩ := k _ _ _ _ (valid_ok v pre.1) finds.1 ⟨rfl, fun _ => .inl rfl⟩
  obtain ⟨r', _, l', a', t', b', -⟩ := k _ _ _ _ (valid_ok v' pre.2) finds.2 ⟨rfl, fun _ => .inl rfl⟩
  simp only [no, Bool.false_eq_true, ite_false] at b b'
  have : l = l' := by simpa [below] using (t.trans (by rw [e1, e2, e3, b.1, ← b'.1])).trans t'.symm
  rcases runs a with a | a <;> rcases runs a' with a' | a' <;> rw [a, a'] at d <;> simp [differ, this] at d

/-! ## Faults -/

def key (l : List Cell) : Mem := #[⟨l.toArray, true, 64, none, 0⟩]
def toMake (ok : Nat) : Case := ⟨key (.replicate 64 (.byte 9)), [.ptr ⟨0, 0, 64, 0⟩, .int ok], [word ok]⟩
/-- A key with the given low and top bytes of the tag and the given secret. -/
def toUse (low top s : UInt8) : Case :=
  ⟨key ([.byte low, .byte 0, .byte 0, .byte top] ++ .replicate 60 (.byte s)), [.ptr ⟨0, 0, 64, 0⟩], [[s.toBitVec]]⟩
/-- A state for the portable target and the empty string. -/
def toAbsorb : Case :=
  ⟨(key (.replicate 200 (.byte 9) ++ .replicate 20 (.byte 0))).push ⟨#[], false, 1, none, 0⟩, [.ptr ⟨0, 0, 220, 0⟩, .ptr ⟨1, 0, 0, 0⟩, .int 0], [[], word 0]⟩
def null : List Val := [.ptr ⟨0, 0, 220, 0⟩, .int 0, .int 0]

def make := "fastpq_mlkem512_prepare_ek"
def use := "fastpq_mlkem512_decaps_prepared"
def absorb := "fastpq_sha3_absorb"

/-- The text with the function `fastpq_g` in the place of `f`. -/
def posing (f g : String) : Program := { text with funcs := (text.funcs.lookup ("fastpq_" ++ g)).toList.map (f, ·) ++ text.funcs }

/-- The function `f` as the only function of an interface. -/
def only (f : String) (μ : Meaning) (t g : String) (ν : Meaning) : Prop := g = f ++ "_" ++ t ∧ ν = μ

theorem unexposed (hc : cpu < 2 ^ 32) (s : ∀ g, below.Serves g μ) (h : ¬Public A below cpu f μ ∨ ¬Refuses A below f μ.sig) :
    ¬Exposes A (only f μ) := fun k =>
  have := k below cpu f μ μ.sig hc ⟨rfl, rfl⟩ (like_refl _)
  h.elim (· (this.1 (s _))) (· this.2)

theorem same {g : Sig} {a} : Nulled g a a := ⟨rfl, fun _ => .inl rfl⟩

theorem making_faults : ∀ e ∈ [("no_entry", 1), ("no_mode", 1), ("late_entry", 1), ("other_target", 1), ("no_call", 1), ("two_calls", 1),
    ("no_exit", 0), ("early_exit", 1), ("other_exit", 1), ("other_mode", 1), ("other_status", 1), ("no_tag", 1), ("bare_tag", 1), ("early_tag", 1),
    ("no_clearing", 0), ("other_filling", 0), ("no_failure", 0), ("reads_before", 1), ("reads_after", 1), ("local_object", 1)],
    ¬Exposes (x86 (posing make e.1)) (only make making) :=
  fun e h => unexposed (cpu := 1) (by decide) serves_making (.inl (not_public (toMake e.2) trivial trivial same (by revert e; decide +kernel)))

theorem tag_faults : ∀ g ∈ ["foreign_tag", "no_flags"], ¬Exposes (x86 (posing make g)) (only make making) :=
  fun g h => unexposed (cpu := 0x104) (by decide) serves_making (.inl (not_public (toMake 1) trivial trivial same (by revert g; decide +kernel)))

theorem arm_faults : ∀ e ∈ [("no_dit", 0x104), ("no_barrier", 0x304), ("keeps_dit", 0x104)], ¬Exposes (a64 (posing make e.1)) (only make making) :=
  fun e h => unexposed (cpu := e.2) (by revert e; decide) serves_making
    (.inl (not_public (toMake 1) trivial trivial same (by revert e; decide +kernel)))

theorem unlisted : ¬Exposes (x86 text) (only "fastpq_unlisted" making) :=
  unexposed (cpu := 1) (by decide) serves_making (.inl (not_public (toMake 1) trivial trivial same (by decide +kernel)))

theorem tagged (t s) : Finds (x86 t) 0x80000001 (toUse 1 128 s).mem (toUse 1 128 s).args (way «using».sig) :=
  ⟨⟨_, rfl, rfl⟩, by decide, fun k => absurd k (by simp [x86])⟩

theorem branches : ¬Exposes (x86 (posing use "branches")) (only use «using») :=
  unexposed (cpu := 0x80000001) (by decide) serves_using (.inl (leaking (toUse 1 128 0) (toUse 1 128 1) ⟨trivial, trivial⟩ rfl
    ⟨tagged _ 0, tagged _ 1⟩ (by decide +kernel) (by decide +kernel)))

theorem using_faults : ∀ g ∈ ["reads_more", "late_check", "returns_two"], ¬Public (x86 (posing use g)) below 0x80000001 use «using» :=
  fun g h => not_public (toUse 1 128 0) trivial (tagged _ 0) same (by revert g; decide +kernel)

instance {c} : Decidable (Known A c) := by unfold Known; infer_instance

theorem placed (low : UInt8) {top : UInt8} (h : top = 0 ∨ top = 128) (s) : let c := toUse low top s
    way «using».sig = .key 0 ∧ «using».sig.Fits c.mem c.args ∧ Holds c.mem c.args 0 0 (low.toNat + 2 ^ 24 * top.toNat) :=
  ⟨rfl, ⟨rfl, _, rfl, by simp [toUse, key, Mem.ok, widen, Block.aligned], by simp⟩, _, rfl, by
    show some [Cell.byte low, .byte 0, .byte 0, .byte top] = _
    obtain ⟨low⟩ := low; rcases h with rfl | rfl <;> revert low <;> decide +kernel⟩

theorem portable_fault : ¬Public (x86 (posing use "refuses_all")) below 0x80000000 use «using» :=
  not_public (toUse 0 128 0) trivial ⟨(placed 0 (.inr rfl) 0).2.2, by decide +kernel⟩ same (by decide +kernel)

theorem refusal (h : Refuses A below f «using».sig) {top : UInt8} (t : top = 0 ∨ top = 128) : ∃ l, ∀ (low : UInt8) s,
    ¬Known A (low.toNat + 2 ^ 24 * top.toNat) → let c := toUse low top s
    outer A 1 l = [.touch 0 0 4] ∧ (run A f c.args c.mem = .more ∨ run A f c.args c.mem = .ends (.ok [.int 0]) #[] c.mem l) :=
  let ⟨shown, h⟩ := h
  ⟨shown (top == 128) 1 [.ptr ⟨0, 0, 64, 0⟩], fun low s no => by
    have ⟨a, b, c⟩ := placed low t s
    have bit : (low.toNat + 2 ^ 24 * top.toNat).testBit 31 = (top == 128) ∧ low.toNat + 2 ^ 24 * top.toNat < 2 ^ 32 := by
      clear a b c no; obtain ⟨low⟩ := low; rcases t with rfl | rfl <;> revert low <;> decide +kernel
    have k := h 0 _ _ _ _ a b same c bit.2 no
    rw [bit.1] at k
    exact ⟨k.2, runs k.1⟩⟩

/-- The last key names a target for AArch64. -/
theorem refusing_faults : ∀ e ∈ (["no_check", "accepts", "enters", "peeks", "spoils"].map (·, (1 : UInt8), (0 : UInt8))) ++ [("takes_foreign", 4, 128)],
    ¬Exposes (x86 (posing use e.1)) (only use «using») :=
  fun e h => unexposed (cpu := 1) (by decide) serves_using (.inr fun k => by
    obtain ⟨l, q⟩ := refusal k (top := e.2.2) (by clear k; revert e; decide +kernel)
    obtain ⟨o, r⟩ := q e.2.1 0 (by clear k q; revert e; decide +kernel)
    have : (match run (x86 (posing use e.1)) use (toUse e.2.1 e.2.2 0).args (toUse e.2.1 e.2.2 0).mem with
      | .more => false
      | .ends (.ok [v]) _ m l => !(v = .int 0 && m = (toUse e.2.1 e.2.2 0).mem && outer (x86 (posing use e.1)) 1 l = [.touch 0 0 4])
      | _ => true) = true := by clear o r q k; revert e; decide +kernel
    rcases r with r | r <;> simp [r, o] at this)

/-- A branch on the low byte of a tag that is refused. -/
theorem tells : ∀ e ∈ [("tells", (0 : UInt8)), ("tells_foreign", 128)], ¬Refuses (x86 (posing use e.1)) below use «using».sig := fun e h k => by
  obtain ⟨l, r⟩ := refusal k (top := e.2) (by clear k; revert e; decide +kernel)
  have : differ (run (x86 (posing use e.1)) use (toUse 4 e.2 0).args (toUse 4 e.2 0).mem)
    (run (x86 (posing use e.1)) use (toUse 5 e.2 0).args (toUse 5 e.2 0).mem) = true := by clear r k; revert e; decide +kernel
  rcases (r 4 0 (by clear r k this; revert e; decide +kernel)).2 with a | a <;>
    rcases (r 5 0 (by clear r k this a; revert e; decide +kernel)).2 with b | b <;> simp [a, b, differ] at this

theorem stated : Finds A 0 toAbsorb.mem toAbsorb.args (way absorbing.sig) := ⟨_, rfl, by decide +kernel⟩
theorem nulled : Nulled absorbing.sig toAbsorb.args null := ⟨rfl, fun | 0 | 2 | _ + 3 => .inl rfl | 1 => .inr ⟨rfl, rfl⟩⟩

theorem portable_faults : ∀ e ∈ (["no_clear", "less_clear", "early_clear", "late_clear", "high_clear", "own_clear", "other_field"].map (absorb, ·)) ++
    [(clear, "half_clear"), (clear, "part_clear")], ¬Exposes (x86 (posing e.1 e.2)) (only absorb absorbing) :=
  fun e h => unexposed (cpu := 0) (by decide) serves_absorbing (.inl (not_public toAbsorb rfl stated same (by revert e; decide +kernel)))

/-- Arithmetic on the pointer to an empty string passes unless the pointer is null. -/
theorem moves_null : verdict (x86 (posing absorb "moves_null")) 0 absorb absorbing toAbsorb = some true ∧
    ¬Public (x86 (posing absorb "moves_null")) below 0 absorb absorbing :=
  ⟨by decide +kernel, not_public toAbsorb rfl stated nulled (by decide +kernel)⟩

/-- The values of `cpu` in `fastpq.h`, and the code that they select. -/
theorem tables : (List.range 9).map (fun c => ((x86 text).target c, (x86 text).leave c, (a64 text).target c)) =
    [("portable", "sse2", "portable"), ("avx2", "avx2", "portable"), ("avx512y", "avx512", "portable"), ("avx512", "avx512", "portable"),
     ("portable", "sse2", "neon"), ("portable", "sse2", "sha3"), ("portable", "sse2", "apple"), ("zen", "avx512", "portable"),
     ("portable", "sse2", "v2")].map (fun e => (e.1, "fastpq_edge_leave_" ++ e.2.1, e.2.2)) ∧
    ∀ A ∈ [x86 text, a64 text], ∀ c ∈ [0, 1, 2, 0x100, 0x300], (∀ f ∈ A.enter c, f ∈ enters) ∧ A.leave c ∈ leaves := by decide +kernel

/-! ## Their twins -/

/-- The calls above end properly. -/
theorem twins : verdict (x86 text) 1 make making (toMake 0) = some true ∧ verdict (x86 text) 1 make making (toMake 1) = some true ∧
    verdict (x86 text) 0x104 make making (toMake 1) = some true ∧ verdict (x86 text) 0x80000000 use «using» (toUse 0 128 0) = some true ∧
    verdict (x86 text) 0x80000001 use «using» (toUse 1 128 0) = some true ∧ verdict (x86 text) 0 absorb absorbing toAbsorb = some true ∧
    verdict (x86 text) 0 absorb absorbing toAbsorb null = some true ∧
    verdict (a64 (posing make "no_barrier")) 0x104 make making (toMake 1) = some true := by decide +kernel

/-! ## Initialization -/

instance (k i o) : Decidable ((Sha3.starting k).post i o) := inferInstanceAs (Decidable (_ = _))
instance (k i) : Decidable ((Sha3.starting k).fails i) := inferInstanceAs (Decidable False)

theorem init_faults : ∀ f ∈ ["fastpq_other_rate", "fastpq_other_suffix", "fastpq_no_cpu", "fastpq_old_state", "fastpq_high_cpu"], ∀ X Λ, ¬Steady text X Λ f (Sha3.starting (136, 6)) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro _ (rfl | rfl | rfl | rfl | rfl) X Λ <;>
    exact missed ⟨key (.replicate 256 (.byte 9)), [.int 0x1000001, .ptr ⟨0, 0, 256, 0⟩], [word 0x1000001]⟩
      (show little (word 0x1000001) < _ by decide) (by kernel_rfl)

end PQ.Api.Claims

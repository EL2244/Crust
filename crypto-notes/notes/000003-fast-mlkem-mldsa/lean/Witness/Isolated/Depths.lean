import Witness.Isolated.Executions
import Witness.Claims.Run
import Witness.Top.Frames
import Proof.Routine.Extract
/-! # The count of the stack of C refuses programs that exceed a bound by one part of the count -/
set_option synthInstance.maxSize 100000
namespace PQ.Isolated.Depths
open NistP.Edge Frames Controls

/-- `n` bytes for the functions of the program, and `o f` for the others. -/
def depth (P : Program) (o : String → Nat) (n : Nat) (f : String) : Nat := if (P.funcs.lookup f).isSome then n else o f

theorem covers {P : Program} {o n} (h : ∀ e ∈ P.funcs, o e.1 ≤ n) (f) : o f ≤ depth P o n f := by
  unfold depth
  split
  · obtain ⟨F, e⟩ := Option.isSome_iff_exists.1 ‹_›
    obtain ⟨_, _, q, _⟩ := List.lookup_eq_some_iff.1 e
    exact h (f, F) (by simp [q])
  · exact Nat.le_refl _

instance {P o n} : Shown (∀ f, o f ≤ depth P o n f) := .of covers

instance {P o t l} : Shown (Below P o t l) :=
  let sizes := 0 :: l.flatMap fun e => [1024 * e.2, 2048 * e.2]
  .or (@Shown.of (∃ n, _) _ (by delta Fits; exact .among sizes) fun ⟨n, h⟩ => ⟨depth P o n, h⟩)
    (@Shown.of (∃ n, _) _ (by delta Fits; exact .among sizes) fun ⟨n, h⟩ => ⟨depth P (fun _ => 0) n, h⟩)

instance {P X Λ t v m v'} : Shown (∃ e m' l, Ev P X Λ t v m e v' m' l) :=
  ⟨match big P X Λ 60 t v m with | .ends _ w _ _ => w = v' | _ => false, fun h => by
    split at h
    · cases of_decide_eq_true h; exact ⟨_, _, _, of_big ‹_›⟩
    · cases h⟩

def caller : Program := one (.scope 1 (.num 500) 1 (.call (.fn "g") .nil))
def answering : Outside := fun _ _ m => some (.unset, m)

theorem shallow : Below caller (fun _ => 528) "t" [("f", 2)] :=
  ⟨fun f => if f = "fastpq_f_t" then 1061 else 528, ⟨fun f => by dsimp only; split <;> omega, by decide +kernel⟩, by decide +kernel⟩

theorem deep : ¬Below caller (fun _ => 528) "t" [("f", 1)] := Frames.deep

def object : Code := .scope 1 (.num 1000) 1 .unset

/-- A large object in any operand, alignment, variables and either function of a choice count. -/
theorem counted : ∀ P ∈ [Code.seq object .unset, .seq .unset object, .ite object .unset .unset, .ite .unset object .unset, .ite .unset .unset object,
    .apart object .unset .unset .unset, .apart .unset object .unset .unset, .apart .unset .unset object .unset, .apart .unset .unset .unset object,
    .ret object, .call (.fn "h") (.arg object .nil), .call (.ite object (.fn "h") (.fn "h")) .nil, .call (.ite .unset (.fn "h") (.fn "h")) (.arg object .nil),
    .call (.ite .unset (.fn "g") (.fn "h")) .nil, .call (.ite .unset (.fn "h") (.fn "g")) .nil, .scope 1 (.num 900) 128 .unset,
    .scope 1 (.num 500) 1 (.scope 1 (.num 500) 1 .unset)].map one ++ [⟨[("fastpq_f_t", ⟨1, 127, .unset⟩)], []⟩],
    ¬Below P (fun f => if f = "g" then 1000 else 0) "t" [("f", 1)] := by
  simp only [List.map, List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  and_intros <;> intro ⟨d, h, k⟩ <;> obtain ⟨n, e, l⟩ := h.2 _ (List.mem_singleton_self _) <;>
    have a : d "fastpq_f_t" ≤ 1024 := (k _ (List.mem_singleton_self _)).2 <;> have : 1000 ≤ d "g" := h.1 "g" <;> cases e <;> simp only at l <;> omega

theorem unbounded : ∀ c ∈ [Code.alloca (.num 8), .scope 1 (.get 0) 1 .unset, .call (.get 0) .nil, .set 1 (.fn "g"), .set 1 (.alloca (.num 8))],
    ¬Below (one c) (fun _ => 0) "t" [("f", 1)] := by
  intro c m ⟨d, h, _⟩
  obtain ⟨n, e, -⟩ := h.2 _ (List.mem_singleton_self _)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl <;> cases e

theorem recursive : ¬Below ⟨[("fastpq_f_t", ⟨0, 0, .call (.fn "fastpq_f_t") .nil⟩)], []⟩ (fun _ => 0) "t" [("f", 1)] := fun ⟨_, h, _⟩ => by
  obtain ⟨n, e, l⟩ := h.2 _ (List.mem_singleton_self _)
  cases e; simp only at l; omega

theorem second : ¬Below ⟨[("fastpq_f_t", ⟨0, 0, .unset⟩), ("fastpq_g_t", ⟨0, 0, .alloca (.num 8)⟩)], []⟩ (fun _ => 0) "t" [("f", 1), ("g", 1)] :=
  fun ⟨_, h, _⟩ => nomatch h.2 _ (.tail _ (.head _))

theorem missing : ¬Below (one .unset) (fun _ => 528) "t" [("g", 1)] := Frames.missing

/-- An object of the promised size leaves no room for the call. -/
theorem promised : ∀ e ∈ [("sha3_absorb", 33), ("mlkem1024_decaps", 33), ("mldsa_mu", 144)],
    ¬Below ⟨[("fastpq_" ++ e.1 ++ "_t", ⟨0, 2, .scope 1 (.num (1024 * e.2)) 1 .unset⟩)], []⟩ (fun _ => 528) "t" ([(e.1, 0)].map Frames.promised) := by
  intro x m ⟨d, h, k⟩
  obtain ⟨n, e, l⟩ := h.2 _ (List.mem_singleton_self _)
  have a := (k _ (List.mem_singleton_self _)).2
  have : (Frames.promised (x.1, 0)).2 = x.2 := by clear a l e k h; revert x; decide +kernel
  have a : d ("fastpq_" ++ x.1 ++ "_t") ≤ 1024 * (Frames.promised (x.1, 0)).2 := by rw [String.append_assoc (s₁ := _ ++ _)] at a; exact a
  cases e
  simp only at l
  omega

/-- The call runs, also with 1028 bytes for the object and the routine, but not with one byte less. -/
theorem capped_calls : let call (X : Outside) := ∃ e m l, Ev caller X (fun _ _ _ => []) (.call "fastpq_f_t" [.int 0]) #[] #[] e #[] m l
    call answering ∧ call (Frames.capped answering (fun _ => 528) 1028) ∧ ¬call (Frames.capped answering (fun _ => 528) 1027) :=
  ⟨⟨.ok [.unset], #[], [.call "g" [], .word 500, .call "fastpq_f_t" []], of_big (n := 9) (by kernel_rfl)⟩,
   ⟨.ok [.unset], #[], [.call "g" [], .word 500, .call "fastpq_f_t" []], of_big (n := 9) (by kernel_rfl)⟩, fun ⟨_, _, _, h⟩ => by
    have e : big caller (Frames.capped answering (fun _ => 528) 1027) (fun _ _ _ => []) 9 (.call "fastpq_f_t" [.int 0]) #[] #[] = .stuck := by kernel_rfl
    rcases big_of h 9 with k | k <;> cases e.symm.trans k⟩

theorem capped : ¬∃ e m l, Ev caller (Frames.capped answering (fun _ => 528) 1027) (fun _ _ _ => []) (.call "fastpq_f_t" [.int 0]) #[] #[] e #[] m l :=
  capped_calls.2.2

/-- Two objects of 250 bytes in the place of one of 500. -/
theorem capped_twice : ¬∃ e m l, Ev (one (.scope 1 (.num 250) 1 (.scope 1 (.num 250) 1 (.call (.fn "g") .nil)))) (Frames.capped answering (fun _ => 528) 1027)
    (fun _ _ _ => []) (.call "fastpq_f_t" [.int 0]) #[] #[] e #[] m l := fun ⟨_, _, _, h⟩ => by
  rcases big_of h 9 with k | k <;> exact absurd k (by rw [show big _ _ _ 9 _ _ _ = Out.stuck by kernel_rfl]; nofun)

/-- An object of 1000 bytes around `c`. -/
def around (c : Code) : Code := .scope 1 (.num 1000) 1 c

/-- The object in each operand of each form of code. No function is called while it exists. -/
def places : List Code :=
  let (o, p, t) := (around, Code.get 0, Top.u64)
  let q := Code.step 1 t p (.num 4)
  let (n, h) := (Code.num 1, Code.fn "h")
  [o n, .scope 1 (.num 500) 1 (.scope 1 (.num 500) 1 n), .scope 1 (o (.num 0)) 1 n, .set 1 (o n), .cast t t (o n), .load 1 (o p), .alloca (o n), .ret (o n),
   .bin .add t (o n) n, .bin .add t n (o n), .step 1 t (o p) n, .step 1 t p (o n), .narrow (o p) n, .narrow p (o n), .store 1 (o p) n, .store 1 p (o n),
   .seq (o n) n, .seq n (o n), .loop (o .brk) n, .loop n (o .brk), .call (.ite (o n) h h) .nil, .call h (.arg (o n) .nil), .call h (.arg n (.arg (o n) .nil)),
   .copy false (o p) q n, .copy false p (o q) n, .copy false p q (o n), .fill (o p) n n, .fill p (o n) n, .fill p n (o n),
   .ite (o n) n n, .ite n (o n) n, .ite (.num 0) n (o n), .apart (o p) n q n, .apart p (o n) q n, .apart p n (o q) n, .apart p n q (o n)]

/-- A call on a buffer of 8 bytes, with probes and a cap of `n` bytes. -/
def Probed (n : Nat) (c : Code) : Prop := ∃ e m l, Ev (probed "g" (one c)) (gauged "g" answering (fun _ => 528) n) (fun _ _ _ => [])
  (.call "fastpq_f_t" [.ptr ⟨0, 0, 8, 0⟩]) #[] #[⟨.replicate 8 (.byte 0), true, 1, none, 0⟩] e #[] m l

theorem room : ∀ c ∈ places, Probed 1008 c := by delta Probed; shown

theorem probed : ∀ c ∈ places, ¬∃ e m l, Ev (Frames.probed "g" (one c)) (gauged "g" answering (fun _ => 528) 1007) (fun _ _ _ => [])
    (.call "fastpq_f_t" [.ptr ⟨0, 0, 8, 0⟩]) #[] #[⟨.replicate 8 (.byte 0), true, 1, none, 0⟩] e #[] m l := fun c m ⟨_, _, _, h⟩ => by
  have e : places.all (fun c => match big (Frames.probed "g" (one c)) (gauged "g" answering (fun _ => 528) 1007) (fun _ _ _ => []) 20
      (.call "fastpq_f_t" [.ptr ⟨0, 0, 8, 0⟩]) #[] #[⟨.replicate 8 (.byte 0), true, 1, none, 0⟩] with | .stuck => true | _ => false) = true := by decide +kernel
  have := List.all_eq_true.1 e c m
  rcases big_of h 20 with k | k <;> simp [k] at this

def nested : Program := ⟨[("fastpq_f_t", ⟨1, 2, .scope 1 (.num 500) 1 (.call (.fn "k") .nil)⟩), ("k", ⟨0, 2, object⟩)], []⟩

/-- The objects of a function and of the function that it calls add up. -/
theorem nested_room : ∃ e m l, Ev (Frames.probed "g" nested) (gauged "g" answering (fun _ => 528) 1500) (fun _ _ _ => [])
    (.call "fastpq_f_t" [.int 0]) #[] #[] e #[] m l := by shown

theorem callee : ¬∃ e m l, Ev (Frames.probed "g" nested) (gauged "g" answering (fun _ => 528) 1499) (fun _ _ _ => [])
    (.call "fastpq_f_t" [.int 0]) #[] #[] e #[] m l := fun ⟨_, _, _, h⟩ => by
  have e : big (Frames.probed "g" nested) (gauged "g" answering (fun _ => 528) 1499) (fun _ _ _ => []) 16 (.call "fastpq_f_t" [.int 0]) #[] #[] = .stuck := by
    kernel_rfl
  rcases big_of h 16 with k | k <;> cases e.symm.trans k

/-- Other external functions keep their needs. -/
theorem gauged_calls : ¬∃ e m l, Ev (Frames.probed "p" caller) (gauged "p" answering (fun _ => 528) 1027) (fun _ _ _ => [])
    (.call "fastpq_f_t" [.int 0]) #[] #[] e #[] m l := fun ⟨_, _, _, h⟩ => by
  have e : big (Frames.probed "p" caller) (gauged "p" answering (fun _ => 528) 1027) (fun _ _ _ => []) 12 (.call "fastpq_f_t" [.int 0]) #[] #[] = .stuck := by
    kernel_rfl
  rcases big_of h 12 with k | k <;> cases e.symm.trans k

end PQ.Isolated.Depths

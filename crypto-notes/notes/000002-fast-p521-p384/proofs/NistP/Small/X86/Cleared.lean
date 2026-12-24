import NistP.Small.X86.Met
import Isa.Include
import NistP.Kernel.For.Small
import NistP.Kernel.Parts
/-! # SecretOver holds of a small function and is false of it with one fault

The functions of cleared.S clear slots and registers and add one to a word.  The first meets SecretOver; for each with a fault, two calls, on words 0xfd and 0, break a clause. -/
namespace NistP.Small.X86.Cleared
open Isa Isa.Core Isa.X86 Isa.Sym Met
set_option maxRecDepth 100000
set_option Elab.async false
x86_program prog "cleared.S"
program_tables prog

def toy (e : ℕ) : Call := { prog := [], consts := [], tables := 1, in0 := 8, out := 8, secret := true, entry := e, stack := 24 }
/-- out = in0 + 1, status 0 -/
def spec (x z : List W) : Prop := z.getD 0 0 = 0 ∧ z.getD 1 0 = x.getD 1 0 + 1
/-- Table and input hold b; the memory holds 9 and zeros; the return address and the saved registers follow. -/
def ins (b : W) : List W := b :: b :: 0x1f80 :: (9 :: .replicate 7704 0 ++ [2 ^ 32, 3, 5, 12, 13, 14, 15])
def st (e : ℕ) (b : W) : State := stateAt prog (toy e) (ins b) fun _ => 7
def u0 : ℕ → Loc → W := fun _ _ => 0
def probes : List W := (List.range 24).map (addr spot 0) ++ (List.range 8).map (addr spot 2) ++ (List.range' 4096 8).map (addr spot 2)
def safeB (e : Isa.Core.Event) : Bool := e.size == 0 || ((toy 0).regions sysV 0).any fun r => let o := (e.addr - spot r.base).toNat; r.lo ≤ o && o + e.size ≤ r.hi && (!e.isStore || r.w)

def seen (l : List Isa.Core.Event) : List (List ℕ) := l.map fun v => v.rip.toNat :: v.addr.toNat :: v.leaks.map (·.toNat)

/-- The clauses that two calls keep after n steps: return, saved registers, result, regions, trace, registers, memory, a slot that is zero. -/
def parts (e n : ℕ) : List Bool :=
  match Isa.Core.run (envAt prog) n u0 (st e 0xfd), Isa.Core.run (envAt prog) n u0 (st e 0) with
  | some (s, a), some (t, b) => [s.rip == 2 ^ 32, sysV.saved.all (fun l : ℕ => s.reg l == .ofNat 64 l), s.reg 0 == 0 && (List.range 8).all (fun j => s.mem (addr spot 6 j) == byteOf [0xfe] j),
      a.all safeB, seen a == seen b, (List.range 288).all (fun l => l == 0 || s.reg l == t.reg l), probes.all (fun a => s.mem a == t.mem a), (List.range 8).all fun j => s.mem (addr spot 2 j) == 0]
  | _, _ => [false]

theorem mem_st (e b) : (st e b).mem = (st 0 b).mem := by
  have : held (toy e) = held (toy 0) := by funext b k; unfold held; split <;> rfl
  funext a
  simp only [st, stateAt, content, this]

theorem sub_addr {β : ℕ → W} {b o} (h : o < 2 ^ 64) : (addr β b o - β b).toNat = o := by
  rw [addr, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; omega

theorem probed : ∀ a ∈ probes, (st 0 0xfd).mem a = (st 0 0).mem a ∧ ∀ o < 8, a ≠ addr spot 6 o := fun a ha => by
  have := List.all_eq_true.1 (by decide +kernel : probes.all (fun a => (st 0 0xfd).mem a == (st 0 0).mem a && (List.range 8).all (a != addr spot 6 ·)) = true) a ha
  simpa only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, bne_iff_ne] using this

theorem needs {e w} (h : SecretOver (envAt prog) prog sysV (toy e) 0 spec w) : ∃ n, (parts e n).all id = true := by
  obtain ⟨c, o, h⟩ := h.two rfl nofun
  have md : moderate prog (toy e) = true := show moderate prog (toy 0) = true by decide +kernel
  obtain ⟨-, L, -, P⟩ := premises md o (ins 0xfd) fun _ => 7
  obtain ⟨-, -, -, Q⟩ := premises md o (ins 0) fun _ => 7
  have same (i) (hi : 2 ≤ i) : (ins 0xfd).getD i 0 = (ins 0).getD i 0 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
    rfl
  have nA : (toy e).nArg = 7708 := show (toy 0).nArg = 7708 by decide +kernel
  have aC : 2 ≤ (toy e).atControl := show 2 ≤ (toy 0).atControl by decide +kernel
  have nD : prog.data.length = 0 := rfl
  have all : c.all prog = (toy 0).regions sysV 0 := by
    simp only [Call.opens, Bool.and_eq_true, beq_iff_eq] at o
    rw [Contract.all, o.1.1.1.2]; rfl
  obtain ⟨n, s, t, tr, r1, r2, rip, safe, saved, ⟨z, ⟨z0, z1⟩, res⟩, regs, mem, zero⟩ := h spot _ _ (st e 0xfd) (st e 0) u0 u0 (L _) (L _) P Q
    (funext fun l => by unfold st stateAt; dsimp only; split <;> first | exact same _ (by first | exact aC | (rw [nA]; omega)) | rfl) rfl
    (fun i hi => same i (by rcases hi with q | rfl; exacts [by omega, aC]))
  refine ⟨n, ?_⟩
  simp only [parts, r1, r2, List.all_cons, List.all_nil, id, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true, and_true, true_and, List.mem_range]
  rw [all] at safe res zero
  rw [nD] at res mem zero
  rw [nA] at rip saved
  refine ⟨rip.trans (show (ins 0xfd).getD 7708 0 = 2 ^ 32 by decide +kernel), fun l hl => ?_, ⟨?_, fun j hj => ?_⟩, fun v hv => ?_, fun l _ => ?_, fun a ha => ?_, fun j hj => ?_⟩
  · have k : ∀ l ∈ sysV.saved, ∃ a ∈ sysV.saved.zipIdx, a.1 = l ∧ (ins 0xfd).getD (7708 + 1 + a.2) 0 = .ofNat 64 l := by decide +kernel
    obtain ⟨a, m, rfl, q⟩ := k l hl
    exact (saved a m).trans q
  · exact Eq.trans (res (.reg 0, 0) (.head _)) z0
  · obtain ⟨w, a, b⟩ := res (.cell 6 0, 1) (show _ ∈ ((toy 0).outs sysV 0).zipIdx by decide +kernel)
    have := b ⟨6, 0, 8, true⟩ (by decide +kernel) j hj ⟨rfl, Nat.zero_le _, by simpa using hj⟩
    rw [show w = 0xfe from Eq.trans a z1] at this
    simpa using this
  · rcases safe v hv with q | ⟨r, m, o, q1, q2, q3, q4⟩
    · simp only [safeB, q, beq_self_eq_true, Bool.true_or]
    · have : r.hi < 2 ^ 64 := (by decide +kernel : ∀ r ∈ (toy 0).regions sysV 0, r.hi < 2 ^ 64) r m
      have d : (v.addr - spot r.base).toNat = o := by rw [q3]; exact sub_addr (by omega)
      simp only [safeB, Bool.or_eq_true, List.any_eq_true]
      refine .inr ⟨r, m, ?_⟩
      simp only [d, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true']
      exact ⟨⟨q1, q2⟩, by cases q : v.isStore; exacts [.inl rfl, .inr (q4 q)]⟩
  · by_cases q : l = 0
    exacts [.inl q, .inr (regs l q)]
  · have k := probed
    rcases mem a with q | q | ⟨o, lt, q⟩
    · exact q
    · rw [q.1, q.2, mem_st e, mem_st e]; exact (k a ha).1
    · exact absurd q ((k a ha).2 o (by rw [show cellsOf (toy e).out = 1 from show cellsOf 8 = 1 by decide] at lt; omega))
  · obtain ⟨w, rfl, b⟩ := zero (.cell 2 0) (List.mem_append_left _ (List.mem_map.2 ⟨0, List.mem_append_left _ (List.mem_range.2 (by decide)), rfl⟩))
    have := b ⟨2, 0, 8 * memoryWords, true⟩ (by decide +kernel) j hj ⟨rfl, Nat.zero_le _, by simp only [memoryWords]; omega⟩
    simpa [byteOf] using this

theorem run_none {v : Env} : ∀ {k u s}, Isa.Core.run v k u s = none → ∀ j, Isa.Core.run v (k + j) u s = none
  | 0, _, _, h, _ => by simp [Isa.Core.run] at h
  | k + 1, u, s, h, j => by
    rw [Nat.add_right_comm]
    simp only [Isa.Core.run] at h ⊢
    cases e : Isa.Core.step v (u 0) s with
    | none => rfl
    | some r =>
      obtain ⟨s', ev⟩ := r
      simp only [e] at h ⊢
      cases f : Isa.Core.run v k (fun t => u (t + 1)) s' with
      | none => rw [run_none f j]
      | some q => simp [f] at h

/-- The call is not at the return address within k steps. -/
def away : ℕ → State → Bool
  | 0, _ => true
  | k + 1, s => s.rip != 2 ^ 32 && match Isa.Core.step (envAt prog) (u0 0) s with | none => true | some r => away k r.1

theorem away_sound : ∀ {k n s t tr}, away k s = true → n < k → Isa.Core.run (envAt prog) n u0 s = some (t, tr) → t.rip ≠ 2 ^ 32
  | k + 1, 0, s, t, tr, h, _, r => by
    simp only [away, Bool.and_eq_true, bne_iff_ne] at h
    simp only [Isa.Core.run, Option.some.injEq, Prod.mk.injEq] at r
    exact r.1 ▸ h.1
  | k + 1, n + 1, s, t, tr, h, l, r => by
    simp only [away, Bool.and_eq_true] at h
    simp only [Isa.Core.run] at r
    cases e : Isa.Core.step (envAt prog) (u0 0) s with
    | none => simp [e] at r
    | some q =>
      obtain ⟨s', ev⟩ := q
      simp only [e] at r h
      cases f : Isa.Core.run (envAt prog) n (fun t => u0 (t + 1)) s' with
      | none => simp [f] at r
      | some y =>
        simp only [f, Option.some.injEq, Prod.mk.injEq] at r
        exact r.1 ▸ away_sound (tr := y.2) h.2 (by omega) f

/-- The call returns after n steps at the earliest and ends there; then clause k fails. -/
def refuted (n k e : ℕ) : Bool := away n (st e 0xfd) && (Isa.Core.run (envAt prog) (n + 1) u0 (st e 0xfd)).isNone && (parts e n)[k]? == some false

theorem fails {n i e w} (h : refuted n i e = true) : ¬ SecretOver (envAt prog) prog sysV (toy e) 0 spec w := fun k => by
  obtain ⟨m, hm⟩ := needs k
  simp only [refuted, Bool.and_eq_true, Option.isNone_iff_eq_none, beq_iff_eq] at h
  rcases Nat.lt_trichotomy m n with c | rfl | c
  · unfold parts at hm
    split at hm
    · rename_i r _
      simp only [List.all_cons, id, Bool.and_eq_true, beq_iff_eq] at hm
      exact away_sound h.1.1 c r hm.1
    · simp at hm
  · cases List.all_eq_true.1 hm _ (List.mem_of_getElem? h.2)
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt c)
    unfold parts at hm; simp only [run_none h.1.2 j] at hm; simp at hm

/-- The faults, each with its steps and a clause that fails after them. -/
def faults : List (String × ℕ × ℕ) := [("no_result", 102, 2), ("wrong_result", 106, 2), ("secret_branch", 109, 4), ("plain_load", 105, 4), ("secret_index", 110, 4), ("secret_prefetch", 107, 4), ("table_branch", 112, 4), ("left_in_register", 106, 5), ("left_in_flags", 107, 5), ("left_in_vector", 107, 5), ("left_in_slot", 107, 6), ("left_in_field", 107, 6), ("left_on_stack", 107, 6), ("left_in_status", 106, 2), ("rbx_changed", 107, 1), ("store_to_input", 107, 3), ("store_to_tables", 107, 3), ("read_past_input", 108, 3), ("store_below_stack", 107, 3), ("slot_not_zero", 107, 7), ("no_return", 1, 0), ("not_cleared", 17, 7)]

def sum : Fn := ⟨7708, [.op .add (.n 1) (.c 1) (.c 0)], [.c 0, .n 7708]⟩
def accepted (e : ℕ) : Bool := prog.forSecrets e && (check2 prog ((toy e).job sysV 0 0 []) 6 [4, 5] 93 13).any fun r =>
  r.2 == sum && (toy e).opens sysV 0 r.1 && (toy e).returns sysV 0 r.1 && (toy e).wipes sysV 0 0 r.1 && zeroed (scratch sysV false) r.1 && zeroed (scratch sysV true) r.1

theorem sum_eval (F x) : spec x (sum.eval F x) := by
  have a := sum.nodes_sat F x (by decide)
  have b := sum.nodes_in F x 1 (by decide)
  unfold Fn.eval
  generalize sum.nodes F.fn x = σ at a b ⊢
  exact ⟨rfl, (show σ 7708 = σ 1 + 1 from a.1).trans (congrArg (· + 1) b)⟩

theorem holds {e} (h : accepted e = true) (w) : SecretOver (envAt prog) prog sysV (toy e) 0 spec w := by
  simp only [accepted, Bool.and_eq_true, Option.any_eq_true, beq_iff_eq] at h
  obtain ⟨fs, ⟨c, f⟩, k, ⟨⟨⟨⟨rfl, o⟩, r⟩, y⟩, z0⟩, z1⟩ := h
  have md : moderate prog (toy 0) = true := by decide +kernel
  have v := check2_sound (F := ⟨fun _ _ => [], fun _ _ => True⟩) (Met.loaded md) k (fun _ h => nomatch h) fun x s hs => by cases List.mem_singleton.1 hs; trivial
  exact ⟨c, _, v, o, r, y, by cases w; exacts [z0, z1], fs, sum_eval _⟩

theorem passes : accepted 0 = true := by kernel_decide
theorem caught : ∀ f ∈ faults, (prog.labels.lookup f.1).any (refuted f.2.1 f.2.2) = true := by decide +kernel

/-- STATUS: control: SecretOver holds of a small function, and is false of 22 that differ from it in one fault apiece. -/
theorem contrast : (∃ e, prog.labels.lookup "all_right" = some e ∧ ∀ w, SecretOver (envAt prog) prog sysV (toy e) 0 spec w) ∧
    ∀ f ∈ faults, ∃ e, prog.labels.lookup f.1 = some e ∧ ∀ w, ¬ SecretOver (envAt prog) prog sysV (toy e) 0 spec w :=
  ⟨⟨0, by decide +kernel, holds passes⟩, fun f hf =>
    let ⟨e, a, b⟩ := (Option.any_eq_true ..).1 (caught f hf)
    ⟨e, a, fun _ => fails b⟩⟩
end NistP.Small.X86.Cleared

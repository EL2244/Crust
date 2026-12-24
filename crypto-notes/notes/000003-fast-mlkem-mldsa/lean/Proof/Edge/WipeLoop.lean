import TCB.Modes
import Proof.Routine.Statement
import Isa.AbiLemmas
import Isa.Sym.ValidLemmas
/-! # A loop that clears one line per iteration, for any number of lines -/
namespace PQ.Edge
open Isa
open Isa.Core
open Isa.X86

/-- The signature of `wipe` on `64 n` bytes. -/
def wipe (a64 : Bool) (n : Nat) : Sig := { a64, params := [.output (64 * n) 64, .const (64 * n)], mx := false }

def Wipes (p : Program) (name : String) (a64 : Bool) : Prop :=
  ∀ n, 0 < n → n ≤ 2 ^ 26 → Routine p name (wipe a64 n) (fun _ => True) fun _ y => y = List.replicate (8 * n) 0

/-- The registers of the loop: `zeros` hold zero, `flags` are overwritten. -/
structure Loop where
  a64 : Bool
  entry : Nat
  more : Nat
  zeros : List Loc
  flags : List Loc

namespace Loop
variable (L : Loop)

def g : Sig := wipe L.a64 1
def ptr : Loc := L.g.arg 0
def count : Loc := L.g.arg 1
def zeroed : List (Place × Val) := L.zeros.map fun l => (.reg l, .c 0)
def line : List (Place × Val) := (List.range 8).map fun k => (.cell 1 k, .c 0)
def lost : List (Place × Val) := L.flags.map fun l => (.reg l, .any)
def stack : List Region := if L.a64 then [] else [⟨0, 0, 8, false⟩]

def head : Contract := ⟨L.entry, [], [], [], L.zeroed, .code L.more, []⟩

def body : Contract :=
  ⟨L.more, [⟨1, 0, 64, true⟩], [(1, 64, 0)], (.reg L.ptr, .ptr 1 0) :: (.reg L.count, .inp 0) :: L.zeroed,
    (.reg L.count, .out 0) :: (.reg L.ptr, .ptr 1 64) :: L.zeroed ++ L.lost ++ line, .code L.more, [0]⟩

def last : Contract :=
  ⟨L.more, L.stack ++ [⟨1, 0, 64, true⟩], [(0, 16, if L.a64 then 0 else 8), (1, 64, 0)],
    (.reg L.g.sp, .ptr 0 0) :: (L.g.link 0, .inp 0) :: (.reg L.ptr, .ptr 1 0) :: (.reg L.count, .c 64) :: L.zeroed,
    (.reg L.g.sp, .ptr 0 (if L.a64 then 0 else 8)) :: (.reg L.ptr, .any) :: (.reg L.count, .any) ::
      ((if L.a64 then [(.reg A64.link, .any)] else []) ++ L.zeroed ++ L.lost ++ line), .inp 0, []⟩

def changed : List Loc := L.ptr :: L.count :: L.zeros ++ L.flags

/-- The registers that the loop changes are not callee-saved. -/
def free : Bool :=
  L.changed.all fun l => l < Loc.count && !(L.g.sp :: A64.link :: L.g.saved ++ L.g.fixed ++ [Loc.mxcsr]).contains l

end Loop

def at1 (β : Nat → W) (a : W) : Nat → W := fun b => if b = 1 then a else β b

theorem byte_zero (j : Nat) : byteOf [0] j = 0 := by
  unfold byteOf
  rcases h : j / 8 with _ | k <;> simp

theorem line_zero {env β rs x y} {s : State} (hr : (⟨1, 0, 64, true⟩ : Region) ∈ rs)
    (h : ∀ e ∈ Loop.line, Place.Is env β rs x y s e) {o} (ho : o < 64) : s.mem (addr β 1 o) = 0 := by
  obtain ⟨w, hw, hc⟩ := h (.cell 1 (o / 8), .c 0) (List.mem_map.2 ⟨o / 8, List.mem_range.2 (by omega), rfl⟩)
  have := hc _ hr (o % 8) (Nat.mod_lt _ (by decide)) ⟨rfl, Nat.zero_le _, by simp only; omega⟩
  rw [show 8 * (o / 8) + o % 8 = o by omega, show w = 0 from hw, byte_zero] at this
  exact this

/-- What the loop has done after `n` lines from `β 1` on. -/
structure Done (L : Loop) (β : Nat → W) (n : Nat) (ret : W) (s s' : State) (tr : List Event) : Prop where
  rip : s'.rip = ret
  sp : s'.reg L.g.sp = β 0 + (if L.a64 then 0 else 8)
  regs : ∀ l, l ∉ L.g.sp :: A64.link :: L.changed → s'.reg l = s.reg l
  link : L.a64 = false → s'.reg A64.link = s.reg A64.link
  zero : ∀ o, o < 64 * n → s'.mem (addr β 1 o) = 0
  mem : ∀ a, s'.mem a = s.mem a ∨ ∃ o, o < 64 * n ∧ a = addr β 1 o
  safe : ∀ e ∈ tr, Event.Safe β (L.stack ++ [⟨1, 0, 64 * n, true⟩]) e

theorem addr_next (β : Nat → W) (o : Nat) : addr (at1 β (β 1 + 64)) 1 o = addr β 1 (64 + o) := by
  simp [addr, at1, BitVec.ofNat_add, BitVec.add_assoc]

theorem Loop.mem_stack {L : Loop} {r} (h : r ∈ L.stack) : L.a64 = false ∧ r = ⟨0, 0, 8, false⟩ := by
  unfold Loop.stack at h; split at h <;> simp_all

theorem Loop.turns {env p} (L : Loop) (nd : p.data = []) (free : L.free = true)
    (hb : Valid env p L.body (fun x => [x.getD 0 0 - 64]) fun x => x.getD 0 0 ≠ 64)
    (hl : Valid env p L.last (fun _ => []) fun _ => True) :
    ∃ T : Nat → (Nat → W) → List Event, ∀ n β s u ret, (β 1).toNat + 64 * (n + 1) ≤ 2 ^ 64 → n < 2 ^ 26 → (β 1).toNat % 64 = 0 →
      (β 0).toNat % 16 = (if L.a64 then 0 else 8) →
      (∀ r ∈ L.stack, (β 0).toNat + 8 ≤ 2 ^ 64 ∧ ((β 1).toNat + 64 * (n + 1) ≤ (β 0).toNat ∨ (β 0).toNat + 8 ≤ (β 1).toNat)) →
      s.rip = env.sym (.code L.more) → s.reg L.g.sp = β 0 → s.reg L.ptr = β 1 → s.reg L.count = BitVec.ofNat 64 (64 * (n + 1)) →
      (∀ l ∈ L.zeros, s.reg l = 0) → Place.Is env β L.stack [ret] [] s (L.g.link 0, .inp 0) →
      ∃ k s', run env k u s = some (s', T n β) ∧ Done L β (n + 1) ret s s' (T n β) := by
  obtain ⟨Tb, hb⟩ := hb
  obtain ⟨Tl, hl⟩ := hl
  have all : ∀ c : Contract, c.all p = c.regions := fun c => by simp [Contract.all, nd, dataRegions]
  have data : ∀ β m, DataIn p β m := fun β m j d h => by simp [nd] at h
  have zeroed : ∀ {β rs x y} {s : State}, (∀ l ∈ L.zeros, s.reg l = 0) → ∀ e ∈ L.zeroed, Place.Is env β rs x y s e := by
    intro β rs x y s hz e he
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 he
    exact hz l hl
  have notIn : ∀ {l v}, (Place.reg l, v) ∈ L.zeroed ++ L.lost ++ line → l ∈ L.zeros ++ L.flags := by
    intro l v h
    simp only [Loop.zeroed, Loop.lost, line, List.mem_append, List.mem_map, Prod.mk.injEq] at h ⊢
    rcases h with (⟨a, h, e, _⟩ | ⟨a, h, e, _⟩) | ⟨a, _, e, _⟩ <;> cases e <;> simp [h]
  refine ⟨fun n => Nat.rec (fun β => Tl β []) (fun n T β => Tb β [BitVec.ofNat 64 (64 * (n + 2))] ++ T (at1 β (β 1 + 64))) n, ?_⟩
  intro n
  induction n with
  | zero =>
    intro β s u ret h1 _ h2 h3 h4 rip sp ptr cnt hz lk
    refine (hl β [ret] s u
      ⟨fun j d h => by simp [nd] at h, fun r hr => ?_, fun a ha => ?_, fun r hr r' hr' w ne => ?_⟩ ⟨rip, data _ _, fun e he => ?_⟩ trivial).elim
      fun k ⟨s', r, post, safe⟩ => ?_
    rotate_right
    · rw [all] at safe
      have pl := post.places; rw [all] at pl
      refine ⟨k, s', r, post.rip, pl _ (List.mem_cons_self ..), fun l hl => post.regs l fun v hv => ?_,
        fun h => post.regs _ fun v hv => ?_, fun o ho => ?_, fun a => ?_, safe⟩
      · simp only [Loop.last, List.mem_cons, Prod.mk.injEq, Place.reg.injEq, List.append_assoc, List.mem_append (s := ite _ _ _)] at hv
        simp only [Loop.changed, List.mem_cons, List.cons_append, not_or] at hl
        rcases hv with hv | hv | hv | hv | hv
        · exact hl.1 hv.1
        · exact hl.2.2.1 hv.1
        · exact hl.2.2.2.1 hv.1
        · split at hv <;> simp at hv; exact hl.2.1 hv.1
        · exact hl.2.2.2.2 (notIn (List.append_assoc .. ▸ hv))
      · have fr : A64.link ∉ L.changed := fun hc => by simpa using (List.all_eq_true.1 free _ hc)
        simp only [Loop.changed, List.mem_cons, List.cons_append, not_or] at fr
        simp only [Loop.last, List.mem_cons, Prod.mk.injEq, Place.reg.injEq, h, Bool.false_eq_true, ite_false, List.nil_append] at hv
        rcases hv with hv | hv | hv | hv
        · exact absurd hv.1 (by simp [Loop.g, wipe, Sig.sp, h]; decide)
        · exact fr.1 hv.1
        · exact fr.2.1 hv.1
        · exact fr.2.2 (notIn hv)
      · exact line_zero (List.mem_append_right _ (List.mem_cons_self ..)) (fun e he => pl e (by simp [Loop.last, he])) ho
      · rcases post.mem a with h | ⟨r, hr, w, o, has, ea, _⟩
        · exact .inl h
        · rcases List.mem_append.1 hr with hr | hr
          · rw [(Loop.mem_stack hr).2] at w; cases w
          · cases List.mem_singleton.1 hr; exact .inr ⟨o, has.2.2, ea⟩
    · rw [all] at hr
      rcases List.mem_append.1 hr with hr | hr
      · have := (h4 r hr).1; rw [(Loop.mem_stack hr).2]; exact this
      · cases List.mem_singleton.1 hr; exact h1
    · simp only [Loop.last, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact h3
      · exact h2
    · rw [all] at hr hr'
      rcases List.mem_append.1 hr with hr | hr
      · rw [(Loop.mem_stack hr).2] at w; cases w
      · cases List.mem_singleton.1 hr
        rcases List.mem_append.1 hr' with hr' | hr'
        · have := (h4 r' hr').2; rw [(Loop.mem_stack hr').2]; simp only; omega
        · cases List.mem_singleton.1 hr'; exact absurd rfl ne
    · simp only [Loop.last, List.mem_cons] at he
      rcases he with rfl | rfl | rfl | rfl | he
      · simpa [Place.Is, Val.Is] using sp
      · rw [all]
        cases h : L.a64
        · simp only [Loop.g, wipe, Sig.link, h, Place.Is, Bool.false_eq_true, ite_false] at lk ⊢
          obtain ⟨w, e, c⟩ := lk
          refine ⟨w, e, fun r hr j hj has => ?_⟩
          rcases List.mem_append.1 hr with hr | hr
          · exact c r hr j hj has
          · cases List.mem_singleton.1 hr; cases has.1
        · simpa only [Loop.g, wipe, Sig.link, h, Place.Is, ite_true] using lk
      · simpa [Place.Is, Val.Is] using ptr
      · exact cnt
      · exact zeroed hz e he
  | succ n ih =>
    intro β s u ret h1 hn h2 h3 h4 rip sp ptr cnt hz lk
    refine (hb β [BitVec.ofNat 64 (64 * (n + 2))] s u
      ⟨fun j d h => by simp [nd] at h, fun r hr => ?_, fun a ha => ?_, fun r hr r' hr' w ne => ?_⟩ ⟨rip, data _ _, fun e he => ?_⟩ ?_).elim
      fun k ⟨s1, r1, post, safe⟩ => ?_
    rotate_right
    · rw [all] at safe
      have pl := post.places; rw [all] at pl
      have keep : ∀ l, l ∉ L.changed → s1.reg l = s.reg l := fun l hl => post.regs l fun v hv => by
        simp only [Loop.body, List.cons_append, List.mem_cons, Prod.mk.injEq, Place.reg.injEq] at hv
        simp only [Loop.changed, List.mem_cons, List.cons_append, not_or] at hl
        rcases hv with hv | hv | hv
        · exact hl.2.1 hv.1
        · exact hl.1 hv.1
        · exact hl.2.2 (notIn hv)
      have mem1 : ∀ a, s1.mem a = s.mem a ∨ ∃ o, o < 64 ∧ a = addr β 1 o := fun a => by
        rcases post.mem a with h | ⟨r, hr, _, o, has, ea, _⟩
        · exact .inl h
        · cases List.mem_singleton.1 hr; exact .inr ⟨o, has.2.2, ea⟩
      have nx : (β 1 + 64).toNat = (β 1).toNat + 64 := by rw [BitVec.toNat_add]; simp; omega
      have b0 : at1 β (β 1 + 64) 0 = β 0 := rfl
      have b1 : at1 β (β 1 + 64) 1 = β 1 + 64 := rfl
      have fr : ∀ l ∈ L.g.sp :: A64.link :: L.g.saved, l ∉ L.changed := fun l hl hc => by
        have := List.all_eq_true.1 free _ hc
        simp only [List.mem_cons] at hl
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not, List.cons_append, List.mem_cons,
          List.mem_append] at this
        exact this.2 (by rcases hl with h | h | h <;> simp [h])
      obtain ⟨k2, s2, r2, D⟩ := ih (at1 β (β 1 + 64)) s1 (fun t => u (t + k)) ret (by rw [b1, nx]; omega) (by omega)
        (by rw [b1, nx]; omega) h3 (fun r hr => by have := h4 r hr; rw [b0, b1, nx]; omega) post.rip
        ((keep _ (fr _ (by simp))).trans sp) (pl _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
        (by
          have : s1.reg L.count = BitVec.ofNat 64 (64 * (n + 2)) - 64 := pl _ (List.mem_cons_self ..)
          rw [this, show 64 * (n + 2) = 64 * (n + 1) + 64 by omega, BitVec.ofNat_add]; exact BitVec.add_sub_cancel ..)
        (fun l hl => pl (.reg l, .c 0) (by simp [Loop.body, Loop.zeroed, hl]))
        (by
          cases h : L.a64
          · simp only [Loop.g, wipe, Sig.link, h, Place.Is, Bool.false_eq_true, ite_false] at lk ⊢
            obtain ⟨w, e, c⟩ := lk
            refine ⟨w, e, fun r hr j hj has => ?_⟩
            rw [← c r hr j hj has]
            have := h4 r hr
            rcases mem1 (addr β 0 (8 * (0 / 8) + j)) with e | ⟨o, ho, e⟩
            · exact e
            · have := congrArg BitVec.toNat e
              rw [addr_val (by omega), addr_val (by omega)] at this; omega
          · simp only [Loop.g, wipe, Sig.link, h, Place.Is, ite_true] at lk ⊢
            exact (keep _ (fr _ (by simp))).trans lk)
      refine ⟨k + k2, s2, Abi.run_append env k k2 u s s1 s2 _ _ r1 r2, D.rip, D.sp, fun l hl => ?_,
        fun h => (D.link h).trans (keep _ (fr _ (by simp))), fun o ho => ?_, fun a => ?_, fun e he => ?_⟩
      · exact (D.regs l hl).trans (keep l fun hc => hl (by simp [hc]))
      · by_cases c : o < 64
        · rcases D.mem (addr β 1 o) with e | ⟨o', ho', e⟩
          · rw [e]; exact line_zero (List.mem_cons_self ..) (fun e he => pl e (by simp [Loop.body, he])) c
          · rw [e]; exact D.zero o' ho'
        · have := D.zero (o - 64) (by omega)
          rwa [addr_next, show 64 + (o - 64) = o by omega] at this
      · rcases D.mem a with e | ⟨o, ho, e⟩
        · rcases mem1 a with e1 | ⟨o, ho, e1⟩
          · exact .inl (e.trans e1)
          · exact .inr ⟨o, by omega, e1⟩
        · exact .inr ⟨64 + o, by omega, addr_next β o ▸ e⟩
      · rcases List.mem_append.1 he with he | he
        · rcases safe e he with z | ⟨r, hr, o, a1, a2, a3, _⟩
          · exact .inl z
          · cases List.mem_singleton.1 hr
            exact .inr ⟨_, List.mem_append_right _ (List.mem_cons_self ..), o, a1, by simp only at a2 ⊢; omega, a3, fun _ => rfl⟩
        · rcases D.safe e he with z | ⟨r, hr, o, a1, a2, a3, a4⟩
          · exact .inl z
          · rcases List.mem_append.1 hr with hr | hr
            · refine .inr ⟨r, List.mem_append_left _ hr, o, a1, a2, ?_, a4⟩
              rw [(Loop.mem_stack hr).2] at a3 ⊢; exact a3
            · cases List.mem_singleton.1 hr
              exact .inr ⟨_, List.mem_append_right _ (List.mem_cons_self ..), 64 + o, Nat.zero_le _, by simp only at a2 ⊢; omega,
                addr_next β o ▸ a3, fun _ => rfl⟩
    · rw [all] at hr; cases List.mem_singleton.1 hr; simp only; omega
    · cases List.mem_singleton.1 ha; exact h2
    · rw [all] at hr hr'; cases List.mem_singleton.1 hr; cases List.mem_singleton.1 hr'; exact absurd rfl ne
    · simp only [Loop.body, List.mem_cons] at he
      rcases he with rfl | rfl | he
      · simpa [Place.Is, Val.Is] using ptr
      · exact cnt
      · exact zeroed hz e he
    · intro e
      have := congrArg BitVec.toNat e
      simp at this; omega

theorem mem_outs {a64 n} {e : Place × Val} (h : e ∈ ((wipe a64 n).outs 0).zipIdx.map fun e => (e.1, Val.out e.2)) :
    ∃ k, k < 8 * n ∧ e = (.cell 1 k, .out k) := by
  obtain ⟨⟨pl, k⟩, h', rfl⟩ := List.mem_map.1 h
  replace h := List.mem_zipIdx_iff_getElem?.1 h'
  simp only [Sig.outs, wipe, Param.output, List.zipIdx, List.flatMap_cons, List.flatMap_nil, Span.cells, List.append_nil,
    Bool.false_eq_true, ite_false, List.getElem?_map, Option.map_eq_some_iff] at h
  obtain ⟨j, hj, rfl⟩ := h
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 hj
  simp only [List.length_range'] at lt
  exact ⟨k, by omega, by simp⟩

theorem outs_mem {a64 n k} (h : k < 8 * n) :
    (Place.cell 1 k, Val.out k) ∈ ((wipe a64 n).outs 0).zipIdx.map fun e => (e.1, Val.out e.2) := by
  refine List.mem_map.2 ⟨(.cell 1 k, k), List.mem_zipIdx_iff_getElem?.2 ?_, rfl⟩
  have : k < (64 * n + 7) / 8 := by omega
  simp [Sig.outs, wipe, Param.output, List.zipIdx, Span.cells, this]

theorem Loop.wipes {p name} (L : Loop) (nd : p.data = []) (free : L.free = true) (label : p.labels.lookup name = some L.entry)
    (h : ∀ env, Loaded env p → Valid env p L.head (fun _ => []) (fun _ => True) ∧
      Valid env p L.body (fun x => [x.getD 0 0 - 64]) (fun x => x.getD 0 0 ≠ 64) ∧ Valid env p L.last (fun _ => []) fun _ => True)
    (apart : L.ptr ∉ L.zeros ∧ L.count ∉ L.zeros) :
    Wipes p name L.a64 := by
  intro n n0 hn
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine ⟨L.entry, fun _ => List.replicate (8 * (n + 1)) 0, label,
    fun _ _ => rfl, fun env hl => ?_⟩
  obtain ⟨⟨Th, hh⟩, hb, hl⟩ := h env hl
  obtain ⟨T, hT⟩ := L.turns nd free hb hl
  have all : ∀ c : Contract, c.all p = c.regions := fun c => by simp [Contract.all, nd, dataRegions]
  have fr : ∀ l ∈ L.changed, l < Loc.count ∧ l ∉ L.g.sp :: A64.link :: L.g.saved ++ L.g.fixed ++ [Loc.mxcsr] := fun l hc => by
    simpa only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not, decide_eq_true_eq] using
      List.all_eq_true.1 free _ hc
  have rs : (wipe L.a64 (n + 1)).regions 0 = L.stack ++ [⟨1, 0, 64 * (n + 1), true⟩] := by
    cases h : L.a64 <;> simp [Sig.regions, wipe, Param.output, Loop.stack, h, List.zipIdx]
  rw [nd, List.length_nil]
  refine ⟨fun β _ => Th β [] ++ T n β, fun β x s u Y pre _ => ?_⟩
  have pl := pre.places
  have nw := Y.nowrap
  have sep := Y.sep
  rw [all] at pl nw sep
  simp only [Sig.contract, rs] at pl nw sep
  obtain ⟨k, s1, r1, post, safe⟩ := hh β [] s u ⟨Y.data, fun r hr => by simp [all, Loop.head] at hr, fun a ha => by simp [Loop.head] at ha,
    fun r hr => by simp [all, Loop.head] at hr⟩ ⟨pre.rip, pre.data, fun e he => by simp [Loop.head] at he⟩ trivial
  have keep : ∀ l, l ∉ L.zeros → s1.reg l = s.reg l := fun l hl => post.regs l fun v hv => by
    obtain ⟨a, h, e⟩ := List.mem_map.1 hv
    cases e; exact hl h
  have keep' : ∀ l, l ∉ L.changed → s1.reg l = s.reg l := fun l hl => keep l fun hz => hl (by simp [Loop.changed, hz])
  have same : s1.mem = s.mem := funext fun a => (post.mem a).resolve_right fun ⟨r, hr, _⟩ => by simp [Loop.head] at hr
  have line : (⟨1, 0, 64 * (n + 1), true⟩ : Region) ∈ L.stack ++ [⟨1, 0, 64 * (n + 1), true⟩] := by simp
  have nsp : L.g.sp ∉ L.changed := fun c => (fr _ c).2 (by simp)
  have nlk : A64.link ∉ L.changed := fun c => (fr _ c).2 (by simp)
  obtain ⟨k2, s2, r2, D⟩ := hT n β s1 (fun t => u (t + k)) (x.getD (L.g.size + L.g.saved.length) 0) (nw _ line) (by omega)
    (Y.align (1, 64, 0) (by simp [Sig.contract, Sig.aligns, wipe, Param.output, List.zipIdx]))
    (by have := Y.align _ (List.mem_cons_self ..); cases h : L.a64 <;> simpa [wipe, h] using this)
    (fun r hr => by
      have a := nw r (List.mem_append_left _ hr)
      have b := sep _ line r (List.mem_append_left _ hr) rfl (by rw [(Loop.mem_stack hr).2]; exact Nat.one_ne_zero)
      rw [(Loop.mem_stack hr).2] at a b; exact ⟨a, by simpa using b⟩)
    post.rip ((keep' _ nsp).trans ((pl _ (List.mem_cons_self ..)).trans (BitVec.add_zero _)))
    ((keep _ apart.1).trans (by
      simpa [Place.Is, Val.Is] using pl (.reg L.ptr, .ptr 1 0) (by simp [Sig.pointers, wipe, Param.output, List.zipIdx, Loop.ptr, Loop.g, Sig.arg])))
    ((keep _ apart.2).trans (pl (.reg L.count, .c (BitVec.ofNat 64 (64 * (n + 1))))
      (by simp [Sig.pointers, wipe, Param.output, List.zipIdx, Loop.count, Loop.g, Sig.arg])))
    (fun l hl => post.places (.reg l, .c 0) (List.mem_map.2 ⟨l, hl, rfl⟩))
    (by
      have := pl _ (List.mem_append_right _ (List.mem_cons_self ..))
      cases h : L.a64
      · simp only [Loop.g, wipe, Sig.link, h, Place.Is, Bool.false_eq_true, ite_false] at this ⊢
        obtain ⟨w, e, c⟩ := this
        exact ⟨w, e, same ▸ fun r hr => c r (List.mem_append_left _ hr)⟩
      · simp only [Loop.g, wipe, Sig.link, h, Place.Is, ite_true] at this ⊢
        exact (keep' _ nlk).trans this)
  have old : ∀ l, l ∉ L.g.sp :: A64.link :: L.changed → s2.reg l = s.reg l := fun l hl =>
    (D.regs l hl).trans (keep' l fun c => hl (by simp [c]))
  refine ⟨k + k2, s2, Abi.run_append env k k2 u s s1 s2 _ _ r1 r2, ⟨D.rip, fun e he => ?_, fun l hl => ?_, fun a => ?_⟩, fun e he => ?_⟩
  · rw [all]
    rcases List.mem_append.1 he with he | he
    · obtain ⟨j, hj, rfl⟩ := mem_outs he
      refine ⟨0, by simp [Val.Is, List.getD_eq_getElem?_getD, hj], fun r _ i hi _ => ?_⟩
      rw [byte_zero]; exact D.zero _ (by omega)
    · simp only [Sig.rest, List.cons_append, List.mem_cons, List.mem_append, List.mem_map] at he
      rcases he with rfl | ((he | he) | ⟨l, _, rfl⟩) | ⟨q, hq, rfl⟩
      · have := D.sp
        cases h : L.a64 <;> simpa [Place.Is, Val.Is, wipe, Loop.g, Sig.sp, h] using this
      · simp [Sig.control, wipe] at he
      · have was := pl e (by simp [he])
        obtain ⟨⟨l, i⟩, hl, rfl⟩ := List.mem_map.1 he
        have hl : l ∈ L.g.saved := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 hl)
        refine (old l fun c => ?_).trans was
        rcases List.mem_cons.1 c with c | c
        · revert hl; rw [c]; cases h : L.a64 <;> simp only [Loop.g, wipe, Sig.sp, Sig.saved, h] <;> decide
        rcases List.mem_cons.1 c with c | c
        · revert hl; rw [c]; cases h : L.a64 <;> simp only [Loop.g, wipe, Sig.saved, h] <;> decide
        · exact (fr _ c).2 (by simp [hl])
      · trivial
      · simp [Sig.junk, wipe, Param.output, List.zipIdx, Span.cells] at hq
  · have any : ∀ l, l < Loc.count → l ∉ L.g.sp :: L.g.saved ++ L.g.fixed ++ [Loc.mxcsr] →
        (Place.reg l, Val.any) ∈ ((wipe L.a64 (n + 1)).contract 0 L.entry).post := fun l lt c => by
      refine List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨l, List.mem_filter.2 ⟨List.mem_range.2 lt, ?_⟩, rfl⟩)))
      simp only [List.cons_append, List.mem_cons, List.mem_append, not_or] at c
      have c1 : l ≠ (wipe L.a64 (n + 1)).sp := c.1
      have c2 : l ∉ (wipe L.a64 (n + 1)).saved := c.2.1.1
      have c3 : l ∉ (wipe L.a64 (n + 1)).fixed := c.2.1.2
      simp [c1, c2, c3, c.2.2.1, show (wipe L.a64 (n + 1)).status = false from rfl]
    refine old l fun c => ?_
    rcases List.mem_cons.1 c with rfl | c
    · exact hl _ (List.mem_append_right _ (List.mem_cons_self ..))
    rcases List.mem_cons.1 c with rfl | c
    · exact hl _ (any _ (by decide) (by cases h : L.a64 <;> simp only [Loop.g, wipe, Sig.sp, Sig.saved, Sig.fixed, h] <;> decide))
    · exact hl _ (any l (fr l c).1 fun d => (fr l c).2 (by simp only [List.cons_append, List.mem_cons] at d ⊢; rcases d with d | d; exact .inl d; exact .inr (.inr d)))
  · rcases D.mem a with e | ⟨o, ho, e⟩
    · exact .inl (same ▸ e)
    · exact .inr ⟨_, rs ▸ line, rfl, o, ⟨rfl, Nat.zero_le _, ho⟩, e, _, List.mem_append_left _ (outs_mem (by omega))⟩
  · rw [all]
    rcases List.mem_append.1 he with he | he
    · exact (safe e he).imp_right fun ⟨r, hr, _⟩ => by simp [all, Loop.head] at hr
    · have := D.safe e he
      rw [← rs] at this; exact this

end PQ.Edge

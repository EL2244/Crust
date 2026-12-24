import Proof.Routine.Acts
import Proof.Routine.Extract
import Proof.Top.Real
/-!
# Refuting `Acts` by concrete runs

A call is laid out at fixed addresses and run until the machine stops. If `Acts` holds, that run is the one it speaks of.
-/
namespace PQ.Claims
open Isa Isa.Core Isa.X86 Real
open Isa.Witness (wordOf wordOf_is residue_lt)

/-- The instruction at `a` jumps to itself. -/
def spins (env : Env) (a : W) : Bool :=
  match (env.code a).bind (sem ·.1) with
  | some { next := .jump (.sym l), .. } => env.sym l == a
  | _ => false

theorem spins_step {env u s s1 e} (h : spins env s.rip = true) (k : step env u s = some (s1, e)) : s1.rip = s.rip := by
  unfold spins at h; unfold step at k
  split at h
  · rename_i m; cases c : env.code s.rip <;> simp only [c, Option.bind_none, Option.bind_some, reduceCtorEq] at m k
    simp only [m, Micro.step, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at k
    rw [← k.2.1]; exact eq_of_beq h
  · cases h

theorem spins_on {env u s s' t} (k : Steps env u s s' t) (h : spins env s.rip = true) : s'.rip = s.rip := by
  induction k with
  | done => rfl
  | step e _ ih => have := spins_step h e; rw [ih (this ▸ h), this]

/-- The run up to a state that has no step or spins. -/
def upTo (env : Env) : Nat → State → Option (State × List Event)
  | 0, _ => none
  | n + 1, s => if spins env s.rip then some (s, []) else
    match step env (fun _ => 0) s with
    | none => some (s, [])
    | some (s1, e) => (upTo env n s1).map fun r => (r.1, e :: r.2)

theorem upTo_eq {env s' s1} (out : env.code s'.rip = none) : ∀ {n s t t1}, Steps env (fun _ _ => 0) s s' t → upTo env n s = some (s1, t1) →
    s1 = s' ∧ t1 = t
  | n + 1, s, t, t1, k, h => by
    rw [upTo] at h
    split at h
    · rename_i sp; rw [spins, ← spins_on k sp, out] at sp; cases sp
    · cases k with
      | done => simp only [step, out] at h; cases h; exact ⟨rfl, rfl⟩
      | step e k =>
        simp only [e, Option.map_eq_some_iff, Prod.mk.injEq] at h
        obtain ⟨r, h, rfl, rfl⟩ := h
        exact (upTo_eq out k h).imp_right (congrArg _)

variable (p : Program) (name : String) (g : Sig) (x : List W)

abbrev contract : Contract := g.contract p.data.length ((p.labels.lookup name).getD 0)
abbrev env : Env := envOf p (contract p name g)
abbrev β : Nat → W := bases p (contract p name g)
abbrev back : W := x.getD (g.size + g.saved.length) 0

/-- The state at the call. Registers that the contract does not name hold 2. -/
def start : State :=
  let c := contract p name g
  { stateOf p c x with reg l := if (c.pre.lookup (.reg l)).isSome then at' p c x (.reg l) else 2 }

instance (r : Region) (b o) : Decidable (r.Has b o) := by unfold Region.Has; infer_instance
instance (β rs m b k w) : Decidable (CellIs β rs m b k w) := by unfold CellIs; infer_instance

/-- The call is valid, and its return address is outside the code. -/
def valid : Bool :=
  let c := contract p name g
  let (env, β, s) := (env p name g, β p name g, start p name g x)
  p.data.isEmpty && p.code.length < 2 ^ 32 && (env.code (back g x)).isNone &&
  decide (∀ r ∈ c.all p, (β r.base).toNat + r.hi ≤ 2 ^ 64) && decide (∀ a ∈ c.aligns, (β a.1).toNat % a.2.1 = a.2.2) &&
  decide (∀ r ∈ c.all p, ∀ r' ∈ c.all p, r.w = true → r.base ≠ r'.base →
    (β r.base).toNat + r.hi ≤ (β r'.base).toNat + r'.lo ∨ (β r'.base).toNat + r'.hi ≤ (β r.base).toNat + r.lo) &&
  c.pre.all fun
    | (.reg l, v) => s.reg l == wordOf env β x v
    | (.cell b k, v) => decide (CellIs β (c.all p) s.mem b k (wordOf env β x v))

/-- The end of the run of a valid call, if it comes within 32 steps. -/
def ending : Option (State × List Event) := if valid p name g x then upTo (env p name g) 32 (start p name g x) else none

variable {p name g x} {μ : Meaning}

theorem ends (h : Acts p name μ) : ∃ T : List W → List Bytes → List Event, ∀ x s t,
    let c := contract p name μ.sig
    let ins := cut μ.sig.inSizes (μ.sig.words x)
    μ.pre ins → ending p name μ.sig x = some (s, t) → t = T (back μ.sig x :: c.pub.map (x.getD · 0)) (μ.shows ins) ∧
      (∃ y, c.Post (env p name μ.sig) p (β p name μ.sig) x y (start p name μ.sig x) s ∧ μ.post ins (cut μ.sig.outSizes y)) ∧
      ∀ e ∈ t, Event.Safe (β p name μ.sig) (c.all p) e := by
  obtain ⟨entry, he, h⟩ := h
  obtain rfl : entry = (p.labels.lookup name).getD 0 := by rw [he]; rfl
  by_cases hc : p.code.length < 2 ^ 32
  · obtain ⟨T, h⟩ := h (env p name μ.sig) fun i ins hi => by
      have : i < p.code.length := (List.getElem?_eq_some_iff.1 hi).1
      simp [envOf, Nat.mod_eq_of_lt (show i < 18446744073709551616 by omega), hi, BitVec.ofNat_add]
    refine ⟨T (β p name μ.sig), fun x s t pre e => ?_⟩
    rw [ending] at e
    split at e <;> rename_i v
    · simp only [valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.isEmpty_iff, Option.isNone_iff_eq_none] at v
      obtain ⟨⟨⟨⟨⟨⟨d, -⟩, out⟩, a⟩, b⟩, c⟩, P⟩ := v
      obtain ⟨s', y, run, post, res, safe⟩ := h _ x (start p name μ.sig x) (fun _ _ => 0) ⟨by simp [d], a, b, c⟩
        (fun b => by have := residue_lt p.data.length (contract p name μ.sig).aligns b; rw [β, bases, BitVec.toNat_ofNat]; split <;> omega)
        ⟨rfl, fun j _ k => by simp [d] at k, fun q m => by
          have := P q m
          obtain ⟨_ | _, v⟩ := q
          · rw [Place.Is, eq_of_beq this]; exact wordOf_is ..
          · exact ⟨_, wordOf_is .., of_decide_eq_true this⟩⟩ pre
      obtain ⟨rfl, rfl⟩ := upTo_eq ((post.rip : s'.rip = _) ▸ out) run e
      exact ⟨rfl, ⟨y, post, res⟩, safe⟩
    · cases e
  · exact ⟨fun _ _ => [], fun x s t _ e => by simp only [ending, valid, hc, decide_false, Bool.and_false, Bool.false_and] at e; cases e⟩

/-! ## Faults -/

/-- Input words, values of the callee-saved registers and a return address. -/
def call (g : Sig) (ins : List W) : List W := ins ++ (List.range g.saved.length).map (BitVec.ofNat 64 <| 100 + ·) ++ [4096]

abbrev strings (g : Sig) (ins : List W) : List Bytes := cut g.inSizes (g.words (call g ins))

/-- The run ends, and the check holds of the first state, the last state and the trace. -/
def finds (p : Program) (name : String) (g : Sig) (ins : List W) (f : State → State → List Event → Bool) : Bool :=
  (ending p name g (call g ins)).any fun r => f (start p name g (call g ins)) r.1 r.2

section
variable (ins : List W)

theorem refuse {f} (h : finds p name μ.sig ins f = true) (pre : μ.pre (strings μ.sig ins))
    (no : ∀ s t y, let x := call μ.sig ins
      f (start p name μ.sig x) s t = true → (contract p name μ.sig).Post (env p name μ.sig) p (β p name μ.sig) x y (start p name μ.sig x) s →
      μ.post (strings μ.sig ins) (cut μ.sig.outSizes y) →
      (∀ e ∈ t, Event.Safe (β p name μ.sig) ((contract p name μ.sig).all p) e) → False) : ¬Acts p name μ := fun acts => by
  obtain ⟨T, hT⟩ := ends acts
  obtain ⟨r, e, h⟩ := (Option.any_eq_true ..).1 h
  obtain ⟨-, ⟨y, post, res⟩, safe⟩ := hT _ r.1 r.2 pre e
  exact no _ _ y h post res safe

/-- Two calls that agree in all that may be seen have different traces. -/
theorem leaks (ins' : List W) (h : (finds p name μ.sig ins (fun _ _ t => finds p name μ.sig ins' fun _ _ t' => t != t') &&
      let seen (i : List W) := (back μ.sig (call μ.sig i) :: (contract p name μ.sig).pub.map ((call μ.sig i).getD · 0), μ.shows (strings μ.sig i))
      seen ins == seen ins') = true)
    (pre : μ.pre (strings μ.sig ins) ∧ μ.pre (strings μ.sig ins') := by trivial) : ¬Acts p name μ := fun acts => by
  obtain ⟨T, hT⟩ := ends acts
  obtain ⟨h, same⟩ := Bool.and_eq_true_iff.1 h
  obtain ⟨r, e, h⟩ := (Option.any_eq_true ..).1 h
  obtain ⟨r', e', h⟩ := (Option.any_eq_true ..).1 h
  obtain ⟨a, b⟩ := Prod.mk.inj (eq_of_beq same)
  exact bne_iff_ne.1 h (by rw [(hT _ r.1 r.2 pre.1 e).1, (hT _ r'.1 r'.2 pre.2 e').1, a, b])

/-- The machine stops, or spins, away from the return address. -/
theorem lost (h : finds p name μ.sig ins (fun _ s _ => s.rip != back μ.sig (call μ.sig ins)) = true)
    (pre : μ.pre (strings μ.sig ins) := by trivial) : ¬Acts p name μ :=
  refuse ins h pre fun _ _ _ h post _ _ => bne_iff_ne.1 h post.rip

/-- An access leaves the memory of the signature, or a store goes to memory that is only to be read. -/
theorem strays (h : finds p name μ.sig ins (fun _ _ t => t.any fun e => e.size != 0 &&
      ((contract p name μ.sig).all p).all fun r => (List.range (r.hi + 1)).all fun o =>
        !(r.lo ≤ o && o + e.size ≤ r.hi && e.addr == addr (β p name μ.sig) r.base o && (!e.isStore || r.w))) = true)
    (pre : μ.pre (strings μ.sig ins) := by trivial) : ¬Acts p name μ :=
  refuse ins h pre fun _ _ _ h _ _ safe => by
    obtain ⟨e, m, h⟩ := List.any_eq_true.1 h
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
    rcases safe e m with z | ⟨r, mr, o, lo, hi, at', w⟩
    · simp [z] at h
    · have := h.2 r mr o (by omega)
      cases st : e.isStore <;> simp_all

/-- A register ends with another value than the contract gives it, or changes although the contract does not name it. -/
theorem clobbers (l : Loc) (h : finds p name μ.sig ins (fun s s' _ =>
      match (contract p name μ.sig).post.lookup (.reg l) with
      | none => s'.reg l != s.reg l
      | some (.c v) => s'.reg l != v
      | some (.inp i) => s'.reg l != (call μ.sig ins).getD i 0
      | some (.ptr b o) => s'.reg l != β p name μ.sig b + o
      | _ => false) = true) (pre : μ.pre (strings μ.sig ins) := by trivial) : ¬Acts p name μ :=
  refuse ins h pre fun s _ _ h post _ _ => by
    have mem {v} (e : (contract p name μ.sig).post.lookup (.reg l) = some v) := post.places (.reg l, v) (by
      obtain ⟨_, _, q, _⟩ := List.lookup_eq_some_iff.1 e; simp [q])
    split at h <;> rename_i e
    · exact bne_iff_ne.1 h (post.regs l fun v m => by simpa using List.lookup_eq_none_iff.1 e _ m)
    · exact bne_iff_ne.1 h (mem e)
    · exact bne_iff_ne.1 h (mem e)
    · exact bne_iff_ne.1 h (mem e)
    · cases h

/-- Byte `o` of the first buffer changes although the contract does not let it. -/
theorem overwrites (o : Nat) (h : finds p name μ.sig ins (fun s s' _ =>
      let a := addr (β p name μ.sig) (p.data.length + 1) o
      s'.mem a != s.mem a && (contract p name μ.sig).regions.all fun r => (List.range r.hi).all fun o =>
        !(a == addr (β p name μ.sig) r.base o && (contract p name μ.sig).post.any (·.1 == .cell r.base (o / 8)))) = true)
    (pre : μ.pre (strings μ.sig ins) := by trivial) : ¬Acts p name μ :=
  refuse ins h pre fun s _ _ h post _ _ => by
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
    rcases post.mem (addr _ (p.data.length + 1) o) with e | ⟨r, m, -, o, has, e, v, mv⟩
    · exact bne_iff_ne.1 h.1 e
    · have := h.2 r m o has.2.2
      rw [e, List.any_eq_true.2 ⟨_, mv, by simp⟩] at this; simp at this
end

/-! ## Contracts -/

/-- The first word of a buffer of two words is set to word `k mod 2` of a secret pair; `k` is secret unless `pub`. -/
def pick (a64 : Bool) (stack := 0) (mx := true) (pub := false) : Meaning where
  sig := { a64, stack, mx, params := [.buffer 16 8 [] [(0, 8)] [] false, .input 16 8, .word pub] }
  pre _ := True
  post i o := o[0]! = if i[1]![0]!.getLsbD 0 then i[0]!.drop 8 else i[0]!.take 8

variable {a64 mx pub : Bool} {stack : Nat}

/-- The first byte of the first buffer is not that of the result. -/
theorem errs (a b k : W) (h : finds p name (pick a64).sig [a, b, k] (fun _ s _ =>
      let i := cut [16, 8] [a, b, k]
      s.mem (addr (β p name (pick a64).sig) (p.data.length + 1) 0) !=
        (if i[1]![0]!.getLsbD 0 then i[0]!.drop 8 else i[0]!.take 8)[0]!) = true) : ¬Acts p name (pick a64) :=
  refuse _ h trivial fun s _ y h post res _ => by
    obtain ⟨w, rfl, cell⟩ := post.places (.cell (p.data.length + 1) 0, .out 0) (List.mem_append_left _ (.head _))
    have := cell ⟨p.data.length + 1, 0, 16, true⟩ (by simp [Contract.all, Sig.contract, Sig.regions, pick]) 0 (by decide) ⟨rfl, by simp⟩
    have e : byteOf y 0 = _ := congrArg (·[0]!) res
    exact bne_iff_ne.1 h (this.trans e)

/-- The word that is to be picked. -/
def picked (x : List W) : W := if (x.getD 2 0).toNat % 2 = 0 then x.getD 0 0 else x.getD 1 0

theorem low_bit (w : W) : (byteOf [w] 0).getLsbD 0 = decide (w.toNat % 2 = 1) := by simp [byteOf, BitVec.getLsbD, Nat.testBit_zero]

theorem picked_post (x : List W) : let g := (pick a64 stack mx pub).sig
    (pick a64 stack mx pub).post (cut g.inSizes (g.words x)) (cut g.outSizes [picked x]) := by
  show bytesOf [picked x] 8 = if (byteOf [x.getD 2 0] 0).getLsbD 0 then bytesOf [x.getD 1 0] 8 else bytesOf [x.getD 0 0] 8
  rw [low_bit, picked]
  rcases Nat.mod_two_eq_zero_or_one (x.getD 2 0).toNat with h | h <;> simp only [h] <;> rfl

/-- The two forms in which the executor finds the result. -/
theorem picked_eq (x : List W) : let z := Op.eqz.eval (catEval (x.getD · 0) [⟨.n 2, 0, 1⟩]) 0 0
    Op.mux.eval z (x.getD 0 0) (x.getD 1 0) = picked x ∧ Op.mux.eval (Op.ltu.eval z 1 0) (x.getD 1 0) (x.getD 0 0) = picked x := by
  rcases Nat.mod_two_eq_zero_or_one (x.getD 2 0).toNat with h | h <;>
    simp only [picked, catEval, catNat, Atom.eval, Nat.shiftRight_zero, Nat.pow_one, h] <;> exact ⟨rfl, rfl⟩

/-- `picks N`, after `routine N`: the routine satisfies `pick`. -/
macro "picks " N:ident " by " e:term : term =>
  `(Means.acts ($(Lean.mkIdent (N.getId ++ `routine)) (F := noCalls) fun x _ => ⟨pre_of_plain (by decide +kernel) _ _, by
    rw [show Fn.eval noCalls $(Lean.mkIdent (N.getId ++ `fn)) x = [picked x] from $e x ▸ by kernel_rfl]; exact picked_post x⟩))

/-- Evaluates a short function when the parity of `k` is known. -/
macro "evaluate " N:ident h:ident : tactic => `(tactic| (
  delta $(Lean.mkIdent (N.getId ++ `fn))
  simp only [List.getD_eq_getElem?_getD, BitVec.ofNat_eq_ofNat, Bool.toNat_false, Bool.toNat_true] at $h:ident
  simp [picked, Fn.Pre, Ok, Stmt.Ok, Fn.eval, Fn.nodes, Stmt.exec, Atom.eval, catEval, catNat, Op.eval, W.ofBool, List.range_succ, $h:ident]))

/-- `pick` for public `k` of the given parity. -/
def parity (a64 odd : Bool) : Meaning := { pick a64 (pub := true) with pre i := i[1]![0]!.getLsbD 0 = odd }

theorem either (h0 : Acts p name (parity a64 false)) (h1 : Acts p name (parity a64 true)) : Acts p name (pick a64 (pub := true)) := by
  obtain ⟨e, l, h0⟩ := h0
  obtain ⟨e', l', h1⟩ := h1
  cases l.symm.trans l'
  refine ⟨e, l, fun env ld => ?_⟩
  obtain ⟨T0, h0⟩ := h0 env ld
  obtain ⟨T1, h1⟩ := h1 env ld
  refine ⟨fun β l => if (byteOf [l.getD 1 0] 0).getLsbD 0 then T1 β l else T0 β l, fun β x s u L lo pre _ => ?_⟩
  intro seen
  cases k : (byteOf [x.getD 2 0] 0).getLsbD 0
  · rw [show seen = T0 β _ _ from congrFun (ite_eq_right (Bool.eq_false_iff.1 k)) _]; exact h0 β x s u L lo pre k
  · rw [show seen = T1 β _ _ from congrFun (ite_eq_left k) _]; exact h1 β x s u L lo pre k

/-- From a run of the executor along one path. -/
theorem along {odd : Bool} {j c fn} (ok : Sym.check p j = some (c, fn)) (uses : j.uses = []) (label : p.labels.lookup name = some c.entry)
    (same : c = { (parity a64 odd).sig.contract p.data.length c.entry with
      post := ((parity a64 odd).sig.outs p.data.length).zipIdx.map (fun e => (e.1, .out e.2)) ++ c.post.tail })
    (loose : looser.k c.post.tail ((parity a64 odd).sig.rest p.data.length) = true)
    (h : ∀ x, (x.getD 2 0).toNat % 2 = odd.toNat → fn.Pre noCalls x ∧ fn.eval noCalls x = [picked x]) : Acts p name (parity a64 odd) :=
  Means.acts (Routine.intro label ok same loose (fun _ _ => uses ▸ Sym.uses_nil) fun x hx => by
    have := h x (by
      cases (low_bit (x.getD 2 0)).symm.trans hx
      rcases Nat.mod_two_eq_zero_or_one (x.getD 2 0).toNat with h | h <;> rw [h] <;> rfl)
    exact ⟨this.1, this.2 ▸ picked_post x⟩)

/-- `pick`, where `k` is secret but may be shown. -/
def showing (a64 : Bool) : Meaning := { pick a64 with shows i := [i[1]!] }

theorem little_word (w : W) : BitVec.ofNat 64 (Spec.Keccak.little (bytesOf [w] 8)) = w := by
  refine BitVec.eq_of_toNat_eq ?_
  have := w.isLt
  simp [bytesOf, byteOf, Spec.Keccak.little, List.range_succ, Nat.shiftRight_eq_div_pow]
  omega

theorem shown (h : Acts p name (pick a64 (pub := true))) : Acts p name (showing a64) := by
  obtain ⟨e, l, h⟩ := h
  refine ⟨e, l, fun env ld => ?_⟩
  obtain ⟨T, h⟩ := h env ld
  refine ⟨fun β l s => T β (l ++ [BitVec.ofNat 64 (Spec.Keccak.little s[0]!)]) [], fun β x s u L lo pre _ => ?_⟩
  obtain ⟨s', y, run, post, res, safe⟩ := h β x s u ⟨L.1, L.2, L.3, L.4⟩ lo ⟨pre.1, pre.2, pre.3⟩ trivial
  intro seen
  have i : ((showing a64).shows (cut (showing a64).sig.inSizes ((showing a64).sig.words x)))[0]! = bytesOf [x.getD 2 0] 8 := rfl
  have : seen = T β [back (showing a64).sig x, x.getD 2 0] [] := by simp only [seen, i, little_word]; rfl
  rw [this]
  exact ⟨s', y, run, ⟨post.1, post.2, post.3, post.4⟩, res, safe⟩

/-- The value returned is the word at offset 8 from a stored pointer. -/
def follow (a64 : Bool) : Meaning where
  sig := { a64, params := [.pointers 8 8 [] false 0 1 (8, 16)], status := true }
  pre _ := True
  post i o := o[0]! = i[0]!

theorem misses (w : W) (h : finds p name (follow a64).sig [w] (fun _ s _ =>
    bytesOf [s.reg (follow a64).sig.value] 8 != bytesOf [w] 8) = true) : ¬Acts p name (follow a64) :=
  refuse _ h trivial fun s _ y h post res _ => by
    have : s.reg _ = y.getD 0 0 := post.places (.reg (follow a64).sig.value, .out 0) (List.mem_append_left _ (.head _))
    rw [this] at h
    exact bne_iff_ne.1 h res

end PQ.Claims

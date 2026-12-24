import Witness.Start

/-!
# Small faulty programs

A call of a few instructions, which the kernel runs on the machine of note 000015. The code is at 0,
the stack pointer is 64 and the return address is 256, where no instruction decodes. The byte at
512 is `v`, and memory and registers are zero elsewhere.
-/

namespace FrodoAsm.Witness.Faulty

open Isa.Core Caller
open Isa (W stepM runM)

def image (code : List Byte) (v : Byte) : Mem := fun a =>
  if a = 65 then 1 else if a = 256 then 6 else if a = 512 then v else code.getD a.toNat 0

def tiny (p : Cpu) (code : List Byte) (args : List W) (v : Byte) : State where
  rip := 0
  reg l :=
    if l = p.sp then 64 else if p.link = some l then 256 else ((p.args.zip args).lookup l).getD 0
  mem := image code v

instance {p mc args pc sp ra s} : Decidable (Call p mc args pc sp ra s) :=
  decidable_of_iff (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
    ⟨fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩, fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩⟩

variable {p : Cpu} {c : Convention} {code : List Byte} {args : List W} {v w : Byte} {s : State}
  {n k : Nat} {rr ws : List Region} {sp a : W}

/-- The run of `n` steps in which undefined results are zero. -/
def go (p : Cpu) (n : Nat) (s : State) := runM p.fetch watched n (fun _ _ => 0) s

/-- The runs of fewer than `k` steps that are at the return address. -/
def endings (p : Cpu) (k : Nat) (s : State) : List (State × List Event) :=
  ((List.range k).filterMap (go p · s)).filter (·.1.rip == 256)

theorem stuck {fetch o u} (h : runM fetch o k u s = none) (hn : k ≤ n) :
    runM fetch o n u s = none := by
  induction k generalizing n u s with
  | zero => cases h
  | succ k ih =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    unfold runM at h ⊢
    split
    · rfl
    next e =>
      rw [e] at h
      dsimp only at h
      split at h
      next e' => rw [ih e' (by omega)]
      · cases h

theorem ending {Q} (h : Returns p ws sp 256 Q s) (hk : (go p k s).isNone) :
    ∃ x ∈ endings p k s, x.1.reg p.sp = sp + p.pop ∧ (∀ l ∈ p.kept, x.1.reg l = s.reg l) ∧
      agrees_outside ws s.mem x.1.mem ∧ Q x.1 x.2 := by
  obtain ⟨n, t, es, run, rip, rest⟩ := h fun _ _ => 0
  refine ⟨(t, es), List.mem_filter.2 ⟨List.mem_filterMap.2 ⟨n, List.mem_range.2 ?_, run⟩,
    beq_iff_eq.2 rip⟩, rest⟩
  refine Nat.lt_of_not_le fun hn => ?_
  rw [stuck (Option.isNone_iff_eq_none.1 hk) hn] at run
  cases run

/-- The call from `s` stops within `k` steps, it comes to the return address, and `f` holds
whenever it is there. -/
def shows (p : Cpu) (k : Nat) (s : State) (f : State → List Event → Bool) : Bool :=
  (go p k s).isNone && !(endings p k s).isEmpty && (endings p k s).all fun x => f x.1 x.2

theorem not_returns {Q} (k : Nat) (f : State → List Event → Bool) (h : shows p k s f)
    (hf : ∀ t es, f t es → t.reg p.sp = sp + p.pop → (∀ l ∈ p.kept, t.reg l = s.reg l) →
      agrees_outside ws s.mem t.mem → ¬Q t es) : ¬Returns p ws sp 256 Q s := fun hr => by
  simp only [shows, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨x, hx, a, b, d, e⟩ := ending hr h.1.1
  exact hf _ _ (h.2 x hx) a b d e

/-- The call stops within `k` steps and never is at the return address. -/
theorem lost {Q} (k : Nat) (h : (go p k s).isNone ∧ (endings p k s).isEmpty) :
    ¬Returns p ws sp 256 Q s := fun hr => by
  obtain ⟨x, hx, -⟩ := ending hr h.1
  rw [List.isEmpty_iff.1 h.2] at hx
  cases hx

/-- Two calls that differ in the byte at 512 return with different events. -/
def leaks (p : Cpu) (code : List Byte) (args : List W) (k : Nat) (v w : Byte) : Bool :=
  decide (Call p code args 0 64 256 (tiny p code args v)) &&
    decide (Call p code args 0 64 256 (tiny p code args w)) &&
    shows p k (tiny p code args v) fun _ a => shows p k (tiny p code args w) fun _ b => a != b

theorem not_call_safe (hc : Serves c p) (h : leaks p code args k v w) (evs) :
    ¬call_safe c code 0 64 256 args rr ws evs := fun hs => by
  simp only [leaks, Bool.and_eq_true, decide_eq_true_eq] at h
  refine not_returns k _ h.2 (fun _ a ha _ _ _ e => ?_) (returns_of_safe hc hs h.1.1)
  refine not_returns k _ ha (fun _ b hb _ _ _ e' => ?_) (returns_of_safe hc hs h.1.2)
  exact bne_iff_ne.1 hb (e.1.trans e'.1.symm)

/-- A jump to itself never returns. -/
theorem spins {Q} {i nx t} (h0 : s.rip = a)
    (hi : ((p.fetch s.mem).seenBy watched).code a = some (i, nx))
    (hm : sem i = some { next := .jump t })
    (ht : t.eval ((p.fetch s.mem).seenBy watched).sym nx s.reg (fun _ => 0) = a)
    (ha : a ≠ 256 := by decide) :
    ¬Returns p ws sp 256 Q s := fun hr => by
  obtain ⟨n, t, es, run, rip, -⟩ := hr fun _ _ => 0
  obtain ⟨reg, mem, a⟩ := s
  dsimp only at h0 hi ht
  subst h0
  have one (u) : ∃ e, stepM p.fetch watched u ⟨reg, mem, a⟩ = some (⟨reg, mem, a⟩, e) := by
    simp only [stepM, step, hi, hm, Micro.step]
    rw [ht]
    exact ⟨_, rfl⟩
  generalize (fun _ _ => 0 : Nat → Loc → W) = u at run
  induction n generalizing u es with
  | zero => cases run; exact ha rip
  | succ n ih =>
    obtain ⟨e, he⟩ := one (u 0)
    unfold runM at run
    rw [he] at run
    dsimp only at run
    split at run
    · cases run
    next r => cases run; exact ih _ _ r

/-- Byte `i` of an access is in no region of the list. -/
theorem not_inbounds {es : List Event} (e : Event) (he : e ∈ es) (i : Nat) (hi : i < e.size)
    (h : ∀ r ∈ if e.isStore then ws else rr, ∀ j, j < r.2 →
      e.addr + N i ≠ r.1 + N j) : ¬inbounds es rr ws := fun hb =>
  let ⟨r, hr, hc⟩ := hb e he (by omega)
  let ⟨j, hj, e⟩ := hc i hi
  h r hr j hj e

end FrodoAsm.Witness.Faulty

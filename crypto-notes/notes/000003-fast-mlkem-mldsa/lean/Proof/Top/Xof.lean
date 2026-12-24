import Proof.Top.SpongeSound
import Proof.Math.DsaSample
/-! # The output of SHAKE as a string of atoms -/
namespace PQ.Top
open Isa.Sym PQ.Spec PQ.Spec.Keccak PQ.Math.Dsa
variable [Perm]

variable {X : Type} [DecidableEq X]

/-- The given number of blocks, from state a on. -/
def St.blocks (rate : Nat) : Nat → Str → St (KN ⊕ X) → Str × St (KN ⊕ X)
  | 0, _, S => ([], S)
  | 1, a, S => (a.take rate, S)
  | n + 1, a, S => let x := S.absorb a []; let y := St.blocks rate n x.1 x.2; (a.take rate ++ y.1, y.2)

def St.squeeze (S : St (KN ⊕ X)) (rate : Nat) (a : Str) (n : Nat) : Str × St (KN ⊕ X) :=
  let x := St.blocks rate ((n + rate - 1) / rate) a S; ((x.1.take n).norm, x.2)

def padS (rate : Nat) (m : Str) : Str :=
  let z := rate - 1 - m.len % rate
  if z = 0 then m ++ [.const 0x9f 1] else m ++ [.const 0x1f 1] ++ [.const 0 (z - 1)] ++ [.const 0x80 1]

/-- The first n bytes of SHAKE of m. -/
def St.xof (S : St (KN ⊕ X)) (rate : Nat) (m : Str) (n : Nat) : Str × St (KN ⊕ X) :=
  let p := padS rate m
  let k := p.len / rate
  let x := S.chain nothing ((List.range k).map fun i => (p.part (rate * i) rate).norm)
  x.2.squeeze rate ((nothing :: x.1).getD k []) n

variable {D : Sem X} {τ : List Bytes} {S : St (KN ⊕ X)}

omit [Perm] in
theorem take_state {a : State} {rate : Nat} (h : rate ≤ 200) : (stateBytes a).take rate = take (byte a) rate := by
  refine List.ext_getElem (by simp [length_stateBytes, take, h]) fun i h1 h2 => ?_
  have hi : i < rate := by simpa [take] using h2
  have := congrArg (·[i % 8]?) (part_flatten8 (l := (List.range 25).map fun i => b8 (a.getD i 0)) (by simp) (i / 8))
  have m : i % 8 < 8 := Nat.mod_lt _ (by decide)
  have d : i / 8 < 25 := by omega
  simp only [List.getElem?_take, m, ite_true, List.getElem?_drop, Nat.div_add_mod] at this
  rw [List.getElem_take, ← Option.some_inj, ← List.getElem?_eq_getElem, stateBytes_eq, this]
  simp [take, d, b8, word, m, byte]

theorem absorb_nil {a : State} (h : a.length = 25) : absorbBlock a [] = permute a := by
  have : lanes [] = List.replicate 25 0 := by decide +kernel
  rw [absorbBlock, this, xor_zero h]

theorem Inv.blocks {rate : Nat} (hr : rate ≤ 200) : ∀ (n : Nat) {a : Str} {x : State} {S : St (KN ⊕ X)} {τ}, Inv D.sponge τ S →
    x.length = 25 → Mt τ a (stateBytes x) →
    ∃ ρ, Inv D.sponge (τ ++ ρ) (St.blocks rate n a S).2 ∧ Mt (τ ++ ρ) (St.blocks rate n a S).1 (Keccak.blocks rate n x)
  | 0, _, _, _, _, h, _, _ => ⟨[], by simpa [St.blocks] using h, .nil⟩
  | 1, _, _, _, _, h, _, m => ⟨[], by simpa [St.blocks] using h, by simpa [St.blocks, Keccak.blocks, take_state hr] using m.take rate⟩
  | n + 2, _, x, _, _, h, l, m => by
    obtain ⟨ρ, h1, m1⟩ := h.absorb l m .nil
    rw [absorb_nil l] at m1
    obtain ⟨ρ', h2, m2⟩ := Inv.blocks hr (n + 1) h1 (length_permute _) m1
    refine ⟨ρ ++ ρ', by rwa [← List.append_assoc], ?_⟩
    rw [← List.append_assoc, Keccak.blocks, ← take_state hr]
    exact (((m.take rate).mono _).mono _).append m2

theorem Inv.squeeze {rate : Nat} (h0 : 0 < rate) (hr : rate ≤ 200) (h : Inv D.sponge τ S) {a x} (l : x.length = 25)
    (m : Mt τ a (stateBytes x)) (n : Nat) :
    ∃ ρ, Inv D.sponge (τ ++ ρ) (S.squeeze rate a n).2 ∧ Mt (τ ++ ρ) (S.squeeze rate a n).1 (take (Keccak.squeeze rate x) n) := by
  obtain ⟨ρ, h1, m1⟩ := h.blocks hr ((n + rate - 1) / rate) l m
  refine ⟨ρ, h1, ?_⟩
  have := (m1.take n).norm
  have le : n ≤ rate * ((n + rate - 1) / rate) := by
    have := Nat.div_add_mod (n + rate - 1) rate
    have := Nat.mod_lt (n + rate - 1) h0
    omega
  rwa [blocks_eq h0, take, ← List.map_take, List.take_range, Nat.min_eq_left le] at this

omit [Perm] in
theorem Mt.pad {m : Str} {b : Bytes} (h : Mt τ m b) (rate : Nat) : Mt τ (padS rate m) (Keccak.pad rate 0x1f b) := by
  simp only [padS, Keccak.pad, h.length]
  split
  · exact h.append (Mt.const 0x9f 1)
  · refine ((h.append (Mt.const 0x1f 1)).append ?_).append (Mt.const 0x80 1)
    simpa [List.map_const'] using Mt.const (τ := τ) 0 (rate - 1 - m.len % rate - 1)

theorem Inv.xof {rate : Nat} (h0 : 0 < rate) (hr : rate ≤ 200) (h : Inv D.sponge τ S) {m b} (hm : Mt τ m b) (n : Nat) :
    ∃ ρ, Inv D.sponge (τ ++ ρ) (S.xof rate m n).2 ∧ Mt (τ ++ ρ) (S.xof rate m n).1 (take (sponge rate 0x1f b) n) := by
  have p := hm.pad rate
  have z : Mt τ nothing (stateBytes Keccak.zero) := by
    rw [show stateBytes Keccak.zero = List.replicate 200 0 by decide +kernel, ← bytes_nothing (τ := τ)]; exact .of rfl rfl
  obtain ⟨ρ, h1, k⟩ := h.chain (by decide) z (Mts.map (l := List.range ((padS rate m).len / rate))
    (f := fun i => ((padS rate m).part (rate * i) rate).norm) fun i _ => (p.part (rate * i) rate).norm)
  have k := k ((padS rate m).len / rate) (by simp)
  rw [List.take_of_length_le (by simp), List.foldl_map] at k
  have e : (List.range ((padS rate m).len / rate)).foldl (fun x y => absorbBlock x (((pad rate 31 b).drop (rate * y)).take rate))
      Keccak.zero = Keccak.absorb rate (Keccak.pad rate 0x1f b) := by rw [Keccak.absorb, p.length]
  rw [e] at k
  have l : (Keccak.absorb rate (Keccak.pad rate 0x1f b)).length = 25 := by
    rw [Keccak.absorb]; generalize (Keccak.pad rate 0x1f b).length / rate = c
    cases c with
    | zero => rfl
    | succ c => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, absorbBlock]; exact length_permute _
  obtain ⟨ρ', h2, m2⟩ := h1.squeeze h0 hr l k n
  rw [List.append_assoc] at h2 m2
  simp only [St.xof]
  rw [sponge]
  exact ⟨_, h2, m2⟩

end PQ.Top

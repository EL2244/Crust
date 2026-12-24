import Isa.RealizableSound
/-! # The precondition of a contract is satisfiable at addresses below 2^64 - 2^32 -/
namespace PQ.Real
open Isa Isa.Core Isa.X86 Isa.Sym
open Isa.Witness (realizable realizableParts residue wordOf wordOf_is residue_lt distinct_spec lookup_of_distinct)

def bases (p : Program) (c : Contract) (b : Nat) : W :=
  BitVec.ofNat 64 (if b < 2 ^ 29 then 2 ^ 33 * (b + 1) + residue p.data.length c.aligns b else 0)

def envOf (p : Program) (c : Contract) : Env :=
  ⟨fun a => (p.code[a.toNat]?).map (·, a + 1), fun | .code i => BitVec.ofNat 64 i | .data j => bases p c j⟩

def at' (p : Program) (c : Contract) (x : List W) (pl : Place) : W :=
  wordOf (envOf p c) (bases p c) x ((c.pre.lookup pl).getD .any)

def memOf (p : Program) (c : Contract) (x : List W) : Mem := fun a =>
  let b := a.toNat / 2 ^ 33 - 1
  let o := a.toNat - (bases p c b).toNat
  if b < p.data.length then byteOf (p.data.getD b default).words o else byteOf [at' p c x (.cell b (o / 8))] (o % 8)

def stateOf (p : Program) (c : Contract) (x : List W) : State :=
  ⟨fun l => at' p c x (.reg l), memOf p c x, BitVec.ofNat 64 c.entry⟩

def low (p : Program) (c : Contract) : Bool :=
  p.data.length < 2 ^ 29 && c.regions.all (·.base < 2 ^ 29) && c.aligns.all (·.1 < 2 ^ 29)

theorem met {p : Program} {c : Contract} (h : realizable p c = true) (lo : low p c = true) :
    ∃ env β, Loaded env p ∧ Layout env p c β ∧ (∀ b, (β b).toNat < 2 ^ 64 - 2 ^ 32) ∧ ∀ x, ∃ s, c.Pre env p β x s := by
  simp only [realizable, realizableParts, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h
  simp only [low, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at lo
  obtain ⟨⟨⟨⟨⟨⟨hc, hd⟩, hD⟩, hr⟩, ha⟩, hp⟩, hn⟩ := h
  have base : ∀ b, b < 2 ^ 29 → (bases p c b).toNat = 2 ^ 33 * (b + 1) + residue p.data.length c.aligns b := fun b hb => by
    have := residue_lt p.data.length c.aligns b
    rw [bases, BitVec.toNat_ofNat, ite_eq_left hb]; omega
  have data : ∀ j d, p.data[j]? = some d → j < p.data.length ∧ 2 ^ 33 % d.align = 0 ∧ d.size ≤ 2 ^ 32 := fun j d e =>
    ⟨(List.getElem?_eq_some_iff.1 e).1, hD d (List.mem_of_getElem? e)⟩
  have small : ∀ r ∈ c.all p, r.base < 2 ^ 29 ∧ r.hi ≤ 2 ^ 32 := fun r m => by
    rcases List.mem_append.1 m with m | m
    · obtain ⟨i, d, e, rfl⟩ := Sym.dataRegions_mem m
      have := data i d e
      exact ⟨by show 0 + i < _; omega, this.2.2⟩
    · exact ⟨lo.1.2 r m, (hr r m).2⟩
  have spot : ∀ b o, b < 2 ^ 29 → o < 2 ^ 32 →
      (addr (bases p c) b o).toNat / 2 ^ 33 - 1 = b ∧ (addr (bases p c) b o).toNat - (bases p c b).toNat = o := fun b o hb ho => by
    have := residue_lt p.data.length c.aligns b
    rw [addr, BitVec.toNat_add, base b hb, BitVec.toNat_ofNat]; omega
  have multiple : ∀ m b r, 2 ^ 33 % m = 0 → (2 ^ 33 * (b + 1) + r) % m = r % m := fun m b r e => by
    obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero e
    rw [ht, Nat.mul_assoc, Nat.mul_add_mod]
  refine ⟨envOf p c, bases p c, fun i ins hi => ?_, ⟨fun j d e => ⟨rfl, ?_⟩, fun r m => ?_, fun a m => ?_, fun r m r' m' _ ne => ?_⟩, fun b => ?_,
    fun x => ⟨stateOf p c x, rfl, fun j d e o ho => ?_, fun e m => ?_⟩⟩
  · have : i < p.code.length := (List.getElem?_eq_some_iff.1 hi).1
    simp [envOf, Nat.mod_eq_of_lt (show i < 18446744073709551616 by omega), hi, BitVec.ofNat_add]
  · have := data j d e
    rw [base j (by omega), multiple _ _ _ this.2.1, Isa.Witness.residue, ite_eq_left this.1, Nat.zero_mod]
  · have := residue_lt p.data.length c.aligns r.base
    have := small r m
    rw [base _ this.1]; omega
  · obtain ⟨⟨a1, a2⟩, a3⟩ := ha a m
    rw [base _ (lo.2 a m), multiple _ _ _ a2, a3]
  · have := residue_lt p.data.length c.aligns r.base
    have := residue_lt p.data.length c.aligns r'.base
    have s1 := small r m
    have s2 := small r' m'
    rw [base _ s1.1, base _ s2.1]; omega
  · have := residue_lt p.data.length c.aligns b
    rw [bases, BitVec.toNat_ofNat]; split <;> omega
  · have k := data j d e
    have := spot j o (by omega) (by omega)
    show memOf p c x _ = _
    simp only [memOf, this.1, this.2, ite_eq_left k.1, List.getD_eq_getElem?_getD, e, Option.getD_some]
  · have look := lookup_of_distinct (distinct_spec hn).2 m
    obtain ⟨pl, v⟩ := e
    cases pl with
    | reg l =>
      show v.Is _ _ x [] (at' p c x (.reg l))
      rw [at', look]; exact wordOf_is ..
    | cell b k =>
      refine ⟨_, wordOf_is _ _ x v, fun r mr j hj has => ?_⟩
      have nb : p.data.length ≤ b := by simpa using hp _ (List.mem_map_of_mem m)
      have s := small r mr
      obtain ⟨rfl, -, lt⟩ := has
      have := spot r.base (8 * k + j) s.1 (by omega)
      show memOf p c x _ = _
      simp only [memOf, this.1, this.2, ite_eq_right (Nat.not_lt.2 nb)]
      rw [show (8 * k + j) / 8 = k by omega, show (8 * k + j) % 8 = j by omega, at', look]; rfl

end PQ.Real

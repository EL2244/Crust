import SharedTrial.FastScan
/-! What Twin asks of the hash: the masks of two keys on one entry agree in their high bits. -/
namespace LedgerRules.ChainCircuits
open List PS
theorem xor_cancel (a m m' : Nat) : a ^^^ m ^^^ (a ^^^ m') = m ^^^ m' := by
  rw [Nat.xor_comm a m, Nat.xor_assoc, ← Nat.xor_assoc a, Nat.xor_self, Nat.zero_xor]
theorem xor_small {a m m' n : Nat} (h : a ^^^ m < 2 ^ n) (h' : a ^^^ m' < 2 ^ n) : m ^^^ m' < 2 ^ n :=
  xor_cancel a m m' ▸ Nat.xor_lt_two_pow h h'
theorem chunks_ne {α} {C : Nat} (hC : 0 < C) {e : List α} : ∀ {k} {l : List α}, k * C ≤ l.length → e ∈ chunks C k l → e ≠ []
  | 0, _, _, h => nomatch h
  | k + 1, l, n, h => by
    rw [Nat.succ_mul] at n
    rcases mem_cons.1 h with rfl | h
    · exact ne_nil_of_length_pos (by rw [length_take]; omega)
    · exact chunks_ne hC (by rw [length_drop]; omega) h
variable {W : Type} [DecidableEq W] (o : Ops W)
theorem PS.entry_ne {X : PS W} {memo m e} (a : m ∈ X.parse o memo) (c : e ∈ m.2) : e ≠ [] := by
  unfold parse at a
  split at a
  · split at a
    · cases a; exact chunks_ne (by unfold wide; omega) (Nat.div_mul_le_self _ _) c
    · cases a
  · cases a
/-- half i of the mask F_k(0) -/
def maskOf (un : W → Nat) (k : W) (i : Nat) : Nat := un (pad o 0 0 [k]) / 2 ^ (128 * i) % 2 ^ 128
/-- the entry key k = H(G(mu, ad, j), H(g), H(ct)) that the key ik computes in the first stage -/
def PD.stageKey (X : PD W) (ad : W) (e : List W) (ik : W) : W := let d := X.raw (X.sd o ik) ad (X.ct o e)
  pad o 5 0 [X.kdf d.2 ad d.1 (zero o), o.H DomainTagNumber.se [X.s.key o ik 4 d.1], o.H DomainTagNumber.sc (X.s.ct e)]
/-- the entry key k = H(K, H(ek), H(ct)) of the eight-key memo, from the unchecked K -/
def PS.stageKey (X : PS W) (D : W × W → List W → W) (e : List W) (y : W × Nat) : W := let s := X.dk o y.1 y.2
  pad o 5 0 [D s (X.ct e), o.H DomainTagNumber.se (X.ek s), o.H DomainTagNumber.sc (X.ct e)]
variable {o} {P : Par} {iks : List W} {b : Body W} {ik : W}
/-- one-key memo: the masks of the position agree in their top 116 bits -/
theorem PD.twin_masks {X : PD W} (hn : b.pairs.length ≤ 2 ^ 12) (h : X.Twin o P iks b ik) : ∃ m ∈ X.s.parse o b.memo, ∃ e ∈ m.2, ∃ y ∈ iks, y ≠ ik ∧
    (X.dec o P ik (X.lab o b.toHd) (X.ct o e)).isSome = true ∧
    maskOf o X.un (X.stageKey o (X.lab o b.toHd) e ik) 1 ^^^ maskOf o X.un (X.stageKey o (X.lab o b.toHd) e y) 1 < 2 ^ 12 := by
  obtain ⟨m, a, e, c, y, u, n, v, p, q⟩ := h
  refine ⟨m, a, e, c, y, u, n, v, ?_⟩
  obtain ⟨x, l, rfl⟩ := exists_cons_of_ne_nil (entry_ne o a c)
  simp only [PD.pre, Bool.and_eq_true, decide_eq_true_eq] at p q
  exact xor_small (a := X.un x / 2 ^ 128) (Nat.lt_of_lt_of_le p.2 hn) (Nat.lt_of_lt_of_le q.2 hn)
/-- eight-key memo: the masks agree in 116 bits of one half and 8 of the other -/
theorem PS.twin_masks {X : PS W} {D} (hn : b.pairs.length ≤ 2 ^ 12) (h : X.Twin o D iks b ik) : ∃ m ∈ X.parse o b.memo, ∃ e ∈ m.2, ∃ i ∈ range X.g, ∃ y ∈ X.keys iks,
    y ≠ (ik, i) ∧ X.re (X.dk o ik i) (X.ct e) = true ∧ maskOf o X.un (X.stageKey o D e (ik, i)) 1 ^^^ maskOf o X.un (X.stageKey o D e y) 1 < 2 ^ 12 ∧
      maskOf o X.un (X.stageKey o D e (ik, i)) 0 ^^^ maskOf o X.un (X.stageKey o D e y) 0 < 2 ^ 120 := by
  obtain ⟨m, a, e, c, i, r, y, u, n, v, p, q⟩ := h
  refine ⟨m, a, e, c, i, r, y, u, n, v, ?_⟩
  obtain ⟨x, l, rfl⟩ := exists_cons_of_ne_nil (entry_ne o a c)
  simp only [PS.pre, has, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at p q
  refine ⟨xor_small (a := X.un x / 2 ^ 128) (Nat.lt_of_lt_of_le p.2 hn) (Nat.lt_of_lt_of_le q.2 hn), ?_⟩
  have e : (X.un x % 2 ^ 128 ^^^ maskOf o X.un (X.stageKey o D (x :: l) (ik, i)) 0) / 2 ^ 120
      = (X.un x % 2 ^ 128 ^^^ maskOf o X.un (X.stageKey o D (x :: l) y) 0) / 2 ^ 120 := p.1.trans q.1.symm
  have z := congrArg (· ^^^ (X.un x % 2 ^ 128 ^^^ maskOf o X.un (X.stageKey o D (x :: l) y) 0) / 2 ^ 120) e
  simp only [Nat.xor_self, ← Nat.xor_div_two_pow] at z
  rw [xor_cancel] at z
  exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos 120)).1 z
end LedgerRules.ChainCircuits
#print axioms LedgerRules.ChainCircuits.PD.twin_masks
#print axioms LedgerRules.ChainCircuits.PS.twin_masks

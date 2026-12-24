import RecursiveGate.KeyBinds
/-! Kept matrices: a node that reads images M and gets the fixed key has read the circuit files, or a collision is named. -/
namespace RecursiveGate
open LedgerRules.BackendDecider
variable (k : ByteArray) (S : Array Sp) (M : ℕ → ByteArray)
/-- the message of the key when the image of id i is read from M i (the kept matrix file of id i less its first word); the circuit files in S are not read -/
def msgK : Ws := (#[1] : Ws) ++ ka ++ wW k ++ (par (fun s => #[s.id, s.r0, s.r1, s.ch, s.ib].map (·.toUInt64) ++ hsh (M s.id)) S).flatten
variable {k S M}
theorem kept_binds (h : regOk k S = true) (e : b2 0x6765727170 (msgK k S M) = regKeyWide k S) : (∀ s ∈ S, unimg s.id (M s.id) = (s.e, s.b, nar k)) ∨ Clash (b2 0x6765727170) (msgK k S M) (msg k S) ∨
    ∃ s ∈ S, Clash hsh (M s.id) (img k (wW k) s) := by
  by_contra n; simp only [not_or, not_exists, Clash, not_and, not_imp_not] at n
  refine n.1 fun s m => ?_
  obtain ⟨i, u, rfl⟩ := Array.getElem_of_mem m
  have q := (flat_par (n := 9) (by omega) (fun _ => by simp [hsh_size]) (fun _ => by simp [row, hsh_size]) (Array.append_inj_right (n.2.1 e) rfl)).2 i u u
  rw [n.2.2 _ m (Array.append_inj_right q rfl)]; exact (fileOk_sp ((regOk_sp h).2.1 _ m)).1
#print axioms kept_binds
end RecursiveGate

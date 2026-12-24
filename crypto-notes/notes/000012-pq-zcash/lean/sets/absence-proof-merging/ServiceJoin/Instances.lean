import ServiceJoin.ServedInstance
import ServiceJoin.GlueCompleteness
/-! Closed instances on the chain of served, each with one list of hash calls: on free terms and on BLAKE3. -/
namespace LedgerRules.ChainCircuits.Jn
open Safe PrunedWindows CachedHistory
local notation "P4" => Par.stdFour
local notation "nf" k:max w:max => finOf (val free) Par.stdFour true (Term.seed k) w
local notation "chain" => oneSpend free (nf 4 0) (nf 4 1) (103 * 4096 + 511)

/-- The hypotheses of Der.tr and Val.sem hold on one list D. The derived cache sits at an anchor of the chain, and its tree holds a claim of absence over all 103 epochs for each of four notes. -/
theorem derived_free : Gap.Ord free.lt ∧ Safe.NumInj free ∧ Ends free ∧ ∃ D as a0 a t,
    Der free P4 true 13 5 D (hc free (cr a0 a t)) ∧ cr a0 a t ∈ D ∧ Can free P4 as a ∧ NC free.H (zero free) D ∧
    RecursiveRows.Ctx free P4 13 8 5 D chain as ∧ (∀ j < 4, Under free 5 D (un 0 103 (.seed j)) t) ∧
    Val free P4 true 13 5 D a 103 (born0 .seed 4) := by
  obtain ⟨ho, hn, en, as, a, c, D, e⟩ := served_free 0
  obtain ⟨nc, x, -, v, -⟩ := e D (List.Subset.refl _)
  have ⟨_, _, a0, t, b, m, u⟩ := v
  refine ⟨ho, hn, en, D, as, a0, a, t, b.der, m, c, nc, x, fun j l => ?_, v.toVal⟩
  obtain ⟨lo, le, y⟩ := u ⟨[.seed j], [0], [true], []⟩ (List.mem_map.2 ⟨j, List.mem_range.2 l, rfl⟩) rfl
  cases UInt64.le_zero_iff.1 le; exact y

/-- The service's cache of four segments has a derivation within the circuits' sizes that reads no key. -/
theorem sized_free : ∃ D i a0 a, DerB free P4 true 13 5 D 4095 0 98 65 112 i 0 (hc free (cr a0 a (segments free .seed))) ∧
    NC free.H (zero free) D := by
  obtain ⟨-, -, -, as, a, -, D, e⟩ := served_free 0
  obtain ⟨nc, -, ⟨i, -, a0, b⟩, -⟩ := e D (List.Subset.refl _)
  exact ⟨D, i, a0, a, b, nc⟩

/-- A service run of 98 rows: the nullifiers of an unspent note against the trees of epochs 0, …, 97. -/
theorem run_free : let g := fun w => nf 0 (.ofNat w)
    ∃ D, SrvR free 13 D 0 (zero free) 98 (chQuad free false (setOf P4 false chain) 98) (dig free (zero free) g 98) ∧
      NC free.H (zero free) D := by
  intro g
  have ⟨ho, _, en, _⟩ := served_free 0
  obtain ⟨D, e⟩ := srv_live (d := 13) (s := zero free) (g := g) (files := setOf P4 false chain) (lo := 0) ho
    (fun y => by rw [oneSpend_set]; split <;> simp) 97 fun w _ _ =>
    ⟨by
      rw [oneSpend_set]; split
      · intro q; have q := List.mem_singleton.1 q
        injection q with _ q; injection q with q; injection q; omega
      · nofun, (en _).1 nofun, (en _).2 nofun⟩
  exact ⟨D, e D (List.Subset.refl _), nc_sym _ D⟩

/-- keys as 256-bit words -/
def key (j : Nat) : W4 := ⟨.ofNat j, 0, 0, 0⟩
/-- The BLAKE3 nullifiers of keys 0, …, 3 in epochs 0, …, 102 differ from the spent one and lie between the ends. -/
theorem keys_free : let o := opsB 1 .z; let g := fun j => finOf (val o) P4 true (key j)
    ∀ j < 4, ∀ w < 103, g j (.ofNat w) ≠ g 4 0 ∧ o.lt (zero o) (g j (.ofNat w)) = true ∧ o.lt (g j (.ofNat w)) (oneQuad (val o)) = true := by
  decide +kernel
/-- The hypotheses of DerB.gate and ValB.gate hold with BLAKE3: the served cache, and Spend on eight ports of which four are in use. -/
theorem served_bytes : let o := opsB 1 .z; let ports : Rows W4 := born0 key 4 ++ .replicate 4 ⟨[], [], [false], []⟩
    Par.stdFour.Ok ∧ ports.length = 8 ∧ (∀ k ≤ 8, cw (val o) (emp o) k = emp o k) ∧ ∃ D as a, Can o P4 as a ∧
      (∃ i a0, DerB o P4 true 13 5 D 4095 0 98 65 112 i 0 (hc o (cr a0 a (segments o key)))) ∧
      ValB o P4 true 13 5 D 4095 0 98 65 112 a 103 ports := by
  intro o ports
  have r := (CompiledCircuits.instB 1 .z).real
  obtain ⟨as, a, c, D, e⟩ := served (o := o) ⟨lt_irr 1 .z, lt_tr 1 .z, lt_tot 1 .z⟩ 0 key (key 4) keys_free
  obtain ⟨-, ⟨i, -, b⟩, j, k, a0, t, x, y, z⟩ := e D (List.Subset.refl _)
  refine ⟨stdFour_ok, rfl, fun k _ => (r.num (encW (emp o k))).trans (r.de _), D, as, a, c, ⟨i, b⟩, j, k, a0, t, x, y, fun p m u => z p ?_ u⟩
  refine (List.mem_append.1 m).resolve_right fun q => ?_
  cases List.eq_of_mem_replicate q; cases u
end LedgerRules.ChainCircuits.Jn
#print axioms LedgerRules.ChainCircuits.Jn.derived_free
#print axioms LedgerRules.ChainCircuits.Jn.sized_free
#print axioms LedgerRules.ChainCircuits.Jn.run_free
#print axioms LedgerRules.ChainCircuits.Jn.served_bytes

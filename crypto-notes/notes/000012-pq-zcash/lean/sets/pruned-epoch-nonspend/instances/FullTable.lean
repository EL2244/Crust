import LedgerRules.QuadSlotGames
import LedgerRules.ChildJoinForm
import LedgerRules.ChildEndBytes
/-! An instance of the capacity theorem on real hashes: after 1,023 epochs, four notes of epoch 0 fill a table of 4,096 rows. -/
set_option maxRecDepth 100000
set_option linter.deprecated false
namespace LedgerRules.ChainCircuits.FullTable
open Safe PrunedWindows

def chid : W4 := ⟨1, 2, 3, 4⟩
abbrev o : Ops W4 := opsQuad 1 chid chid
/-- four actions in a group, epochs of 4,096 blocks and lag 512 -/
def P : Par := { Par.stdFour with lag := 512 }
theorem P_ok : P.Ok := by constructor <;> first | (intro _; rfl) | decide
abbrev H : Hist := hQuad P false true 13 8 4096
def key (j : Nat) : W4 := ⟨.ofNat j, 0, 0, 0⟩
/-- Block 0 shows the pair (5, 6), and n empty blocks follow. -/
def blocks (n : Nat) : List (View W4) := ⟨[(0, key 5, key 6)], .z⟩ :: .replicate n ⟨[], .z⟩

theorem run_snoc {vs s v} (r : Run o P H vs s) (f : Fits P H vs.length v) (n : (shown v.pairs).Nodup)
    (h : ∀ x ∈ shown v.pairs, x ∉ shown (acts vs)) : ∃ s, Run o P H (vs ++ [v]) s :=
  ((hQuad_law o P_ok (two := false) nofun 13 8 4096 (opsQuad_ord ..) (opsQuad_num _ _ _ _) (opsQuad_split _ _ _ _ P_ok) (by decide) (by decide)).live r f n h).elim
    fun s e => ⟨s, .snoc r f e⟩
theorem run_blocks : ∀ n, n + 1 < 2^32 → ∃ s, Run o P H (blocks n) s
  | 0, l => run_snoc (vs := []) .nil ⟨l, by decide, by simp⟩ (by simp [shown, dated]) nofun
  | n+1, l => by
    obtain ⟨s, r⟩ := run_blocks n (by omega)
    have := run_snoc (v := ⟨[], .z⟩) r ⟨by rw [blocks, List.length_cons, List.length_replicate]; exact l, by decide, nofun⟩ .nil nofun
    rwa [blocks, List.cons_append, ← List.replicate_succ'] at this

/-- The second limb of each nullifier of note j is neither 0 nor all ones. -/
def plain (j : Nat) : Bool := (List.range 1023).all fun w => let g := (finB (kaB 1 chid (key j)) (.ofNat w)).b; g != 0 && g != 0 - 1
/-- the same test on the 256 numbers from 256 i on -/
def plainPart (j i : Nat) : Bool := (List.range 256).all fun w => let g := (finB (kaB 1 chid (key j)) (.ofNat (256 * i + w))).b; g != 0 && g != 0 - 1
theorem plain_of {j} (h : ∀ i ∈ [0, 1, 2, 3], plainPart j i = true) : plain j = true := List.all_eq_true.2 fun w m => by
  have := List.mem_range.1 m
  have := List.all_eq_true.1 (h (w / 256) (by simp; omega)) (w % 256) (List.mem_range.2 (by omega))
  rwa [Nat.div_add_mod] at this
macro "by_parts" : tactic => `(tactic| (refine plain_of ?_; simp only [List.forall_mem_cons]; refine ⟨?_, ?_, ?_, ?_, nofun⟩ <;> decide +kernel))
theorem plain0 : plain 0 = true := by by_parts
theorem plain1 : plain 1 = true := by by_parts
theorem plain2 : plain 2 = true := by by_parts
theorem plain3 : plain 3 = true := by by_parts

def notes : Ps W4 := [(true, key 0, 0), (true, key 1, 0), (true, key 2, 0), (true, key 3, 0)]
theorem owes : ∀ y ∈ notes.zipIdx, owesQuad 1023 y.1 = true := by decide
/-- The table of 4,092 reads meets the child's constraints, under the chain's record, and V's tests pass on all four ports. -/
theorem full_table (nonce) : let vs := blocks (1023 * 4096 + 512); ∃ s, Run o P H vs s ∧ P.x vs.length = 1023 ∧
    let L := ChildWeights.mkTab o false (setOf P false vs) chid QuadByteHash.p12 nonce 4096 1023 notes
    L.R = 4096 ∧ L.Holds ∧ L.HoldsK ∧ ChildWeights.w4 L.X 0 = H.root o s ∧ ∀ y ∈ notes.zipIdx, ChildWeights.Duty L o (H.root o s) 1023 (y.1, some y.2) := by
  intro vs
  obtain ⟨s, r⟩ : ∃ s, Run o P H vs s := run_blocks (1023 * 4096 + 512) (by omega)
  have x : P.x vs.length = 1023 := by unfold vs; rw [blocks, List.length_cons, List.length_replicate]; decide
  have sh : shown (acts vs) = [(0, key 5), (1, key 6)] := by
    simp only [vs, blocks, acts, List.flatMap_cons, List.flatMap_replicate, List.flatten_replicate_nil]; rfl
  have nf : ∀ j, plain j = true → ∀ w, w < 1023 → (w, nfAt o P (key j) w) ∉ shown (acts vs) ∧ nfAt o P (key j) w ≠ zero o ∧
      nfAt o P (key j) w ≠ oneQuad (val o) := fun j p w l => by
    have e : nfAt o P (key j) w = finB (kaB 1 chid (key j)) (.ofNat w) :=
      (opsQuad_split 1 chid chid _ P_ok (key j) _).symm.trans ((opsQuad_wired 1 chid chid _).4 ..)
    have p := List.all_eq_true.1 p w (List.mem_range.2 l)
    simp only [Bool.and_eq_true, bne_iff_ne] at p
    rw [sh, e, show zero o = ⟨0, 0, 0, 0⟩ from pk_eq 1 chid 0 0 0 0, show oneQuad (val o) = ⟨0-1, 0-1, 0-1, 0-1⟩ from pk_eq 1 chid _ _ _ _]
    refine ⟨fun q => ?_, fun q => p.1 (congrArg (·.b) q), fun q => p.2 (congrArg (·.b) q)⟩
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at q
    exact q.elim (fun q => p.1 (congrArg (·.b) q.2)) fun q => p.1 (congrArg (·.b) q.2)
  have := ChildWeights.cap_table 1 chid chid QuadByteHash.p12 nonce 4095 P_ok false (by simp only [hQuad]; decide) (ps := notes) r
    (fun v q => (List.mem_cons.1 q).elim (· ▸ by decide) fun q => List.eq_of_mem_replicate q ▸ Nat.zero_le _) rfl (by rw [x]; decide)
  rw [x] at this; simp only [Bool.toNat_false, Nat.sub_zero] at this
  have := this (by
    simp only [notes, List.forall_mem_cons]
    exact ⟨fun _ => nf 0 plain0, fun _ => nf 1 plain1, fun _ => nf 2 plain2, fun _ => nf 3 plain3, nofun⟩)
  refine ⟨s, r, x, this.1, ChildWeights.holds_of_bits this.2.1 fun j _ => ?_, this.2.1, this.2.2.1, fun y q => ?_⟩
  · show ChildWeights.portX .. = 0 ∨ ChildWeights.portX .. = 1
    rw [ChildWeights.portX, if_neg (by omega), if_neg (by omega)]
    simp only [show ¬ (11 + 6 * j) % 6 < 4 by omega, show ¬ (11 + 6 * j) % 6 = 4 by omega, if_false, ChildWeights.bU]
    split <;> simp
  have u := this.2.2.2 y q
  rwa [if_pos (owes y q)] at u
end LedgerRules.ChainCircuits.FullTable
#print axioms LedgerRules.ChainCircuits.FullTable.full_table

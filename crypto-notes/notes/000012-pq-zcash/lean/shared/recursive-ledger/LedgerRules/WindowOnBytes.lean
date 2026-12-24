import LedgerRules.LinearBreaks
import LedgerRules.QuadSlotDuties
import LedgerRules.QuadSlotBytes
/-! The window lemma for the hashes on bytes, and the length of the list of the epoch trees' calls. -/
namespace LedgerRules.ChainCircuits
open Safe
/-- The window lemma with the split nullifier hash of the byte instance: a port's key is kaB mk, a read tests finB (kaB mk) j,
    and that word is the nullifier. No hypothesis on the hash is left but a clean list D. -/
theorem hQuad_once_bytes (net : UInt64) (chid pk : W4) (Kp : List U → W4) {P : Par} (hP : P.Ok) {d m K : Nat} :
    let o := opsQuadK net chid pk Kp; let Hs := hQuad P false true d m K
    (∀ mk, kaOf (val o) true mk = kaB net chid mk) ∧ (∀ mk j, finB (kaB net chid mk) j = Hs.Nf (val o) mk j) ∧
    ∀ {D vs s}, Run o P Hs vs s → NC o.H (zero o) D → filesCQuad o false (setOf P false vs) (P.x vs.length) ⊆ D →
    (actsT vs).Pairwise fun g g' => ∀ mk (b : U) n sn ps rows, Shows o Hs mk g.2 → Shows o Hs mk g'.2 →
      (∃ n1 ≤ g.1, P.x n1 = g.2.1 ∧ b.toNat ≤ (n1 - 1) / P.E) → n ≤ vs.length → P.x n = g'.2.1 → Run o P Hs (vs.take n) sn →
      (true, mk, b) ∈ ps → ps.length = P.C → rowsC o d (rows.drop (m + P.C)) ⊆ D → ¬ HistOk o P Hs sn g'.2.1 ps rows :=
  ⟨opsQuad_ka net chid pk Kp,
   fun mk j => by
    have e := opsQuad_split net chid pk Kp hP mk j
    rw [(opsQuad_wired net chid pk Kp).fin, opsQuad_ka] at e
    exact e,
   fun r nc fc => hQuad_once _ (two := false) hP nofun (opsQuad_ord net chid pk Kp) (opsQuad_num net chid pk Kp)
    (opsQuad_split net chid pk Kp hP) r nc fc⟩
end LedgerRules.ChainCircuits

namespace LedgerRules.Safe
open LedgerRules.ChainCircuits List Fam
theorem sum_at (k c : Nat) : ∀ n, ((range n).map fun w => if k = w then c else 0).sum = if k < n then c else 0
  | 0 => by simp
  | n + 1 => by
    rw [range_succ, map_append, sum_append, sum_at k c n]
    simp only [map_cons, map_nil, sum_cons, sum_nil]
    split <;> split <;> split <;> omega
theorem sum_le_two {f g h : Nat → Nat} (e : ∀ w, f w ≤ g w + h w) : ∀ l : List Nat, (l.map f).sum ≤ (l.map g).sum + (l.map h).sum
  | [] => Nat.le_refl _
  | w :: l => by have := e w; have := sum_le_two e l; simp only [map_cons, sum_cons]; omega
/-- an action files one word, in the set of its block's epoch -/
theorem setOf_sum {W : Type} (P : Par) (vs : List (View W)) (n : Nat) :
    ((range n).map fun w => (ChainCircuits.setOf P false vs w).length).sum ≤ (vs.map (·.pairs.length)).sum := by
  have k : ∀ l : List (View W × Nat), ((range n).map fun w => (l.flatMap fun (v, t) => v.pairs.filterMap fun g =>
      if !false ∧ t / P.E ≠ w then none else if g.1 = w then some g.2.1 else if g.1 + 1 = w then some g.2.2 else none).length).sum ≤
      (l.map (·.1.pairs.length)).sum := fun l => by
    induction l with
    | nil => induction range n <;> simp_all
    | cons x l ih =>
      obtain ⟨v, t⟩ := x
      refine Nat.le_trans (sum_le_two (g := fun w => if t / P.E = w then v.pairs.length else 0) (fun w => ?_) _) (Nat.add_le_add ?_ ih)
      · rw [flatMap_cons, length_append]
        refine Nat.add_le_add_right ?_ _
        by_cases q : t / P.E = w
        · rw [if_pos q]; exact length_filterMap_le _ _
        · simp [q]
      · rw [sum_at]; split <;> simp
  have e : (vs.zipIdx.map (·.1.pairs.length)) = vs.map (·.pairs.length) := by
    rw [show (fun x : View W × Nat => x.1.pairs.length) = (fun v : View W => v.pairs.length) ∘ Prod.fst from rfl, ← map_map, zipIdx_map_fst]
  simpa only [ChainCircuits.setOf, length_reverse, e] using k vs.zipIdx
/-- the epoch trees' calls lie in a list of at most one call an action and two an epoch -/
theorem clear2_len {net chid pk Kp P a v} (k : DialOk P v) (ch) :
    let o := opsQuadK net chid pk Kp; let vs := viewsM o P (ch.map (mb o)); let D := filesCQuad o false (setOf P false vs) (P.x vs.length)
    clear2 (famQ net chid pk Kp a k) ch ⊆ D ∧ D.length ≤ (vs.map (·.pairs.length)).sum + P.x vs.length * 2 :=
  ⟨clear2_lin k ch, Nat.le_trans (filesCQuad_len _ _ _) (Nat.add_le_add_right (setOf_sum _ _ _) _)⟩
end LedgerRules.Safe
#print axioms LedgerRules.ChainCircuits.hQuad_once_bytes
#print axioms LedgerRules.Safe.clear2_len

import Sylvanite.Proof.Math.Quantum.ThinRed
import Sylvanite.Proof.Math.Quantum.ThinSmall
/-! What the counts of `Thin.Uses` mean for the algorithm. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite
open Quantum Seeding Bridge Cost
open Sylvanite.Comp hiding pure

theorem Cost.length_le {X α : Type} {RX : X → Type} (G : ∀ x : X, RX x) {c : Upper X RX α} {n : ℕ}
    (h : c.Cost wEntry n)
    {t : Tabs} {m : ℕ} (h₁ : t.pub.length ≤ m) (h₂ : t.saved.length ≤ m) :
    ∀ o ∈ (c.run (semG G) t).support, o.2.pub.length ≤ m + n := by
  induction h generalizing t m with
  | pure a n => intro o ho; obtain rfl : o = (a, t) := by simpa using ho
                exact h₁.trans (Nat.le_add_right _ _)
  | sample p k n _ ih =>
    intro o ho
    obtain ⟨b, -, ho⟩ := (PMF.mem_support_bind_iff _ _ _).1 ho
    exact ih b h₁ h₂ o ho
  | query x k n _ ih =>
    intro o ho
    obtain ⟨r, hr, ho⟩ := (PMF.mem_support_bind_iff _ _ _).1 ho
    have : List.length r.2.pub ≤ m + wEntry x ∧ List.length r.2.saved ≤ m + wEntry x := by
      clear ih ho
      rcases x with (_ | _ | b | b | _ | _ | _) | _ <;>
        simp only [semG, sem, PMF.mem_support_map_iff, PMF.mem_support_pure_iff, wEntry] at hr ⊢
      case inl.hash =>
        obtain ⟨u, hu, rfl⟩ := hr
        rcases mem_support_ro _ hu with ⟨-, e⟩ | ⟨-, -, e⟩ <;> simp only [e, List.length_cons] <;> omega
      case inl.word => obtain ⟨u, -, rfl⟩ := hr; exact ⟨h₁, h₂⟩
      case inl.priv => obtain ⟨u, -, rfl⟩ := hr; constructor <;> dsimp only <;> omega
      all_goals subst hr; constructor <;> simp only [List.length_cons] <;> omega
    exact (ih _ this.1 this.2 o ho).trans (by omega)

namespace Final
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {U : Thin C N} {M : Reg Bytes}
  {K₁ K₂ : Type} [LinearOrder K₁] [LinearOrder K₂] (κ₁ : (carve U.β U.E).dom M ↪ K₁) (κ₂ : M.D ↪ K₂)

theorem Thin.play_qbound {B : U.Forger M} {n}
    (h : ∀ k, (U.body B k).Cost (Sum.elim (fun _ => 0) fun _ => 1) n) (T) :
    (redPrf (U.play κ₁ κ₂ T B)).QBound n := by
  refine .sample _ _ _ fun o => .sample _ _ _ ?_
  rintro ⟨_ | k, t⟩
  · exact .pure _ _
  refine Cost.subst (fun _ => Cost.ask _) (cost_den (fun e => e.elim) ?_)
  exact (Carve.cost_algo _ _ _ _ 0 (fun _ => 1) ((h k).mono_weight fun x => by
    rcases x with _ | _ <;> simp) _ _ _).mono_weight (by rintro ((_ | _) | _) <;> exact le_rfl)

/-- The PRF is asked at most `syms` times. The table of strings starts with at most `size` entries, and no
operation looks up more than `ops` digests or `size + ops` strings. Besides the `n` instruments
of the forger there are at most `5 ops` operations. -/
theorem Thin.Uses.runs {B : U.Forger M} {size T ops e syms} (h : U.Uses B size T ops e syms) (m) :
    (redPrf (U.play κ₁ κ₂ m B)).QBound syms ∧
    ∀ A mat, ∀ o ∈ ((U.start A mat).run (semG fun _ => 0) {}).support, o.2.pub.length ≤ size ∧ ∀ k,
      ((carve U.β U.E).ops ((carve U.β U.E).dom_dom M) (U.body B k)).Tables ops ∧
      (Quantum.ops (CProg.runS (M := M.on _) κ₁ (2 * m + 1) ((carve U.β U.E).ops
        ((carve U.β U.E).dom_dom M) (U.body B k))) o.2.pub).Tables (size + ops) ∧
      ∀ n, (U.body B k).Cost (fun | .inl (.inl (.inl (.act _))) => 1 | _ => 0) n →
        ((carve U.β U.E).algo ((carve U.β U.E).dom_dom M) κ₁ κ₂ (2 * m + 1) (2 * m + 1)
          (U.body B k) o.2.pub).Cost (Sum.elim (fun _ => 1) fun _ => 0) (n + 5 * ops) := by
  refine ⟨Thin.play_qbound κ₁ κ₂ h.syms m, fun A mat o ho => ?_⟩
  have l : o.2.pub.length ≤ size := by
    simpa using Cost.length_le _ (h.start A mat) (t := {}) (m := 0) le_rfl le_rfl o ho
  refine ⟨l, fun k => ⟨Carve.tables_inner _ _ ((h.ops k).mono_weight fun x => by
      rcases x with (((_ | _) | _) | _) | _ <;> exact le_rfl), ?_, fun n hn => Carve.cost_algo _ _ _ _ 1
    (fun _ => 0) ((hn.add ((h.ops k).smul 5)).mono_weight fun x => ?_) _ _ _⟩⟩
  · refine (Carve.tables_outer _ _ ((h.ops k).mono_weight fun x => by
      rcases x with (((_ | _) | _) | _) | _ <;> exact le_rfl) κ₁ _ _).mono_weight ?_
    rintro (x | _)
    · show (if x.table ≤ _ then 0 else 1) ≤ if x.table ≤ _ then 0 else 1
      split_ifs <;> omega
    · exact le_rfl
  · rcases x with (((_ | _) | _) | _) | _ <;> simp [opCount]

/-- The two lists take at most `(2 m + 1)(2 a + digestBits + 1090)` qubits when the register queries at most
`2 ^ a` strings and digests have `digestBits` bits. -/
theorem Thin.qubits (κ₂ : M.D ↪ K₂) {a m : ℕ} (ha : M.D.card ≤ 2 ^ a)
    (hD : Fintype.card U.E.D ≤ 2 ^ num(digestBits)) :
    Nat.card (Reg.withList (M := Reg.withList (M := M.on _) (fun _ => U.E.D) κ₁ (2 * m + 1) M.D)
      (RB Bytes Block) κ₂ (2 * m + 1) (∅ : Finset Empty)).W ≤
      Fintype.card M.W * 2 ^ ((2 * m + 1) * (2 * a + num(digestBits + 1090))) := by
  have w : Fintype.card Word = 2 ^ 64 := by
    rw [Fintype.card_congr BitVec.equivFin.toEquiv, Fintype.card_fin]
  rw [@Nat.card_eq_fintype_card _ (Reg.fin _)]
  refine (card_lists (M := M) (R := RB Bytes Block) κ₁ κ₂ (a₁ := a) (b₂ := 1088) (le_trans (Finset.card_biUnion_le.trans ?_) ha) hD ha
    fun _ => ?_).trans (le_of_eq (congrArg (_ * 2 ^ ·) (by ring)))
  · refine (Finset.sum_le_card_nsmul _ _ 1 fun b _ => ?_).trans (by simp)
    cases (carve U.β U.E).src b <;> simp
  · refine le_of_eq ((Fintype.card_congr (Equiv.refl (Fin 17 → Word))).trans ?_)
    rw [Fintype.card_fun, w, Fintype.card_fin, ← pow_mul]

end Final
end Sylvanite

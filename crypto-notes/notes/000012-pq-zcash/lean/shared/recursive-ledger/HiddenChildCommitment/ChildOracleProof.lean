import HiddenChildCommitment.PlainReplay
import HiddenChildCommitment.BuiltCommitment
/-! The child's oracle proof at the built field and shape, and the lower step with its two premises: MCA and Follows. -/
namespace CompiledCircuits.IndexedVerifierText
open TowerField TowerProofs Classical Finset IP AgreeCount OracleLayers
open TowerProofs.CellExtract
noncomputable def dE (m : List K) (i : ℕ) : FF := iF ⟨m.getD (3 * i) 0, m.getD (3 * i + 1) 0, m.getD (3 * i + 2) 0⟩
/-- point i is read under the mask μ -/
def rpM (jm : ℕ) (μ : K) (u : Sh) (i : ℕ) : ℕ := (i % 2 ^ u.d &&& (μ ^^^ .ofNat 64 (2 ^ u.d - 2 ^ jm)).toNat) + 2 ^ u.d * (i / 2 ^ u.d)
variable (R : Rl FF (List K)) (l : List Sh) (s : Sh) (n jm mi : ℕ)
noncomputable def L0 (x : List K) := AgreeCount.lv s (dec0 n) (rpM jm (x.getD mi 0) s)
noncomputable def VH : IOP (List K) Cell (List K) (List K) := R.V dE chE fun x => top ptE dE chE (l.map fun u => AgreeCount.lv u (dec3 u.nr) (rpM jm (x.getD mi 0) u)) (L0 s n jm mi x) 0 TF
/-- a table near the first tree meets the rows -/
def Near (U : List (Tab (List K))) (x : List K) : Prop := ∃ u ∈ U[0]?, ∃ f, (L0 s n jm mi x).Cand ptE s.R ((L0 s n jm mi x).orc [u] 0) f ∧ R.Rows x (R.W f)
variable {R l s} (h : R.Num) (k : R.cd = cd ∧ s.m + s.R = 10 + R.o ∧ R.o ≤ 20) (c : cert l s) (m : ∀ u ∈ s :: l, MCA ptE (u.t * 2 ^ u.d) u.k u.a u.B)
include h k c m
/-- VH is safe at error 1/2^140, given MCA -/
theorem VH_safe : (VH R l s n jm mi).Safe (1 / 2 ^ 140) (Near R s n jm mi) [] := by
  have o : ∀ x u, ∃ P : Finset (ℕ → FF), #P ≤ s.L ∧ ∀ f, f ∈ P ↔ (L0 s n jm mi x).Cand ptE s.R ((L0 s n jm mi x).orc [u] 0) f := fun x u => by
    have := chain_ok (rpM jm (x.getD mi 0)) l s (dec0 n) c m; cases l <;> exact AgreeCount.Lv.list this.2.1 this.1 _ _
  choose P p1 p2 using o
  have j : s.L ≤ 2 ^ 20 := by cases l <;> exact c.1.1.trans (by norm_num)
  refine IOP.Safe.mono le_rfl (fun _ x _ ⟨u, a, f, b, r⟩ => ⟨u, a, f, (p2 x u f).1 b, r⟩) (Rl.V_safe dE h (δ := 1 / 2 ^ 160) (L := 2 ^ 20) (ch_le ?_)
    (by norm_num) (by positivity) P (fun x u => (p1 x u).trans j) fun x u ez wt v y => pcs_safe _ dE c m rfl fun f b => by rw [k.2.1, ← k.1]; exact y f ((p2 x u f).2 b))
  rw [card_FF, div_le_iff₀ (by positivity)]
  exact (Nat.cast_le.2 (Nat.mul_le_mul_right 3 (Nat.pow_le_pow_right two_pos (show R.o + 8 ≤ 28 by omega)))).trans (by norm_num)
/-- V's rows => the child's rows. Error ρ·(Q/2^140 + Q^2/2^257), with ρ = BlakeCipher.ρ. -/
theorem child_cert {t T cap find mp A} (pc : List ℕ) (ck : check t T cap find mp = true) (i : t.mi < 8)
    (hA : ∀ (Lg : Leaf.Calls) (c : Cf) w, (∀ u lf k p q lo hi, Lg u lf k p q lo hi → c u lf k p q = (lo, hi)) → Tb Lg T cap w → (∀ r ∈ t.rows, r.Holds (w ∘ mp.c)) → A (w ∘ mp.c)) (H2 : Follows pc t A (VH R l s n jm mi))
    {γ : Type} {Q : ℕ} (q : Q ≤ 2 ^ 131) (P : OP _ (Rows.In × Cell) γ) (hQ : ∀ ω, (P.calls (bun.ideal.ans ω)).length ≤ Q) :
    bun.ideal.Pr (fun ω => ¬ Down t A (fun σ U => Near R s n jm mi U (pc.map σ)) T cap mp (bun.ideal.log ω P ∅)) ≤ BlakeCipher.ρ * (Q * (1 / 2 ^ 140) + 1 / 2 * Q ^ 2 / 2 ^ 256) :=
  child_end pc ck i hA (VH_safe n jm mi h k c m) H2 (by norm_num) q P hQ
#print axioms child_cert
end CompiledCircuits.IndexedVerifierText

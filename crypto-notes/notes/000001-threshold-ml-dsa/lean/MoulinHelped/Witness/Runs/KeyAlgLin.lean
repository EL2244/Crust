import MoulinHelped.Proof.AlgSpread
import MoulinHelped.Witness.Runs.KeyAlgFit3
open MoulinMajority MoulinMajority.Check
noncomputable section
namespace MoulinHelped.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common

def rowsRawL (g : Weights) : Vals →ₗ[Twin] Vals where
  toFun x := fun l => ∑ k, (((g (.ofNat 21 l) k).val : ℤ) - 128) • x k + x (1280 + l)
  map_add' x y := by
    funext l
    simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
    abel
  map_smul' a x := by
    funext l
    simp only [Pi.smul_apply, RingHom.id_apply, smul_add, Finset.smul_sum, smul_comm a]

theorem rowsOn_eq (g : Weights) (x : Vals) : rowsOn g x = cutL (21, 21) (rowsRawL g x) := rfl

def movedL : Vals × Vals →ₗ[Twin] Vals where
  toFun p := fun k => ((cat (1280, 0) p.1 p.2 k).1, (p.2 k).2)
  map_add' p q := by funext k; simp only [cat, Prod.fst_add, Prod.snd_add, Pi.add_apply]; ext <;> split_ifs <;> simp
  map_smul' a p := by
    funext k; simp only [cat, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, RingHom.id_apply]; ext <;> split_ifs <;> simp

theorem moved_eq (o : OutputShares) : movedValues o = movedL (o .key, o .tieMask) := rfl

theorem curve_pair {f : ℕ} (A B : ℕ → Vals) (e : ℕ) : (curve f A e, curve f B e) = curve f (fun m => (A m, B m)) e := by
  simp only [curve]; ext <;> simp [Prod.fst_sum, Prod.snd_sum]

open Moulin.Proof.Box (Ora X) in
theorem fit_three_curve {G : Setup} (g : Oracles) (t : Task G) (D₀ : Transcript G) (S : Finset (Party G)) (own : Party G → OutputShares)
    {c1 : ℕ → Vals} {oa : Party G → ℕ → Vals}
    (h1 : ∀ i, fit G.point t.parties t.f (heardAt g t S own (keyQ t D₀) 1 i).2 = some c1)
    (ha : ∀ i, fit G.point t.parties t.f (heardAt g t S own (keyQ t D₀) 2 i).2 = some (oa i))
    {Y Bc K Mb : ℕ → Vals} (hY : ∀ i ∈ t.parties, oa i 0 = curve t.f Y (G.point i))
    (hB : ∀ i ∈ t.parties, own i .testBits = curve t.f Bc (G.point i)) (hK : ∀ i ∈ t.parties, own i .key = curve t.f K (G.point i))
    (hMb : ∀ i ∈ t.parties, own i .tieMask = curve t.f Mb (G.point i)) (j : Party G) :
    ∃ c3, fit G.point t.parties t.f (heardAt g t S own (keyQ t D₀) 3 j).2 = some c3 := by
  refine fit_of_curve (c := fun k => cat (ceilDiv 1536 (t.f + 1), ceilDiv 0 (t.f + 1))
    (Y k) (cat (2, 0) (Bc k) (cutL (21, 21) (rowsRawL (g (Ora.tie (D₀.reply 1).sid fun l => (c1 0 l).1)) (movedL (K k, Mb k))))))
    fun i hi => ?_
  rw [heard_three g t D₀ S own h1 ha j i hi, hY i hi, hB i hi, moved_eq, hK i hi, hMb i hi, curve_pair, map_curve movedL,
    rowsOn_eq, map_curve (rowsRawL _), map_curve (cutL _), cat_curve, cat_curve]
end MoulinHelped.Witness

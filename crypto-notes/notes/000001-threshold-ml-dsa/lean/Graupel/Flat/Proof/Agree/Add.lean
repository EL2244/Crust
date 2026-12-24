import Graupel.Flat.Proof.Agree.Defs
import Common.Tools.Ring
/-! # Flat Graupel, from pads to sums: each sum is the sum of the honest signers' values -/
noncomputable section
namespace Graupel.Flat
open Classical Finset Function Common
variable {E : Evaluator}

/-- Reading one entry of the pads is additive. -/
def Masked.readHom (m : Masked) : Pads →+ m.Pad := AddMonoidHom.mk' m.read fun a b => by cases m <;> rfl
theorem Masked.read_neg_sum {ι : Type} (m : Masked) (s : Finset ι) (f : ι → Pads) :
    m.read (-∑ k ∈ s, f k) = -∑ k ∈ s, m.read (f k) :=
  (map_neg m.readHom _).trans (congrArg Neg.neg (map_sum m.readHom f s))
namespace Agree
theorem lead_mem {C P : Finset Party} {j : Party} (u : j ∈ P \ C) : Sums.lead C P ∈ P \ C := by
  obtain ⟨k, e⟩ := min_of_mem u
  rw [Sums.lead, e]; exact mem_of_min e
theorem lead_least {C P : Finset Party} {j : Party} (u : j ∈ P \ C) (l : IsLeast (P : Set Party) j) : Sums.lead C P = j := by
  have : (P \ C).min = (j : WithTop Party) :=
    le_antisymm (min_le u) (Finset.le_min fun k hk => WithTop.coe_le_coe.2 (l.2 (mem_coe.2 (mem_sdiff.1 hk).1)))
  rw [Sums.lead, this]; rfl
/-- A signer's share of the lock reads the halves c1, and the halves c0 only if it is the least signer. -/
theorem lock_lead {C P : Finset Party} {j : Party} (u : j ∈ P \ C) (b : E.Block) (k s B X) (c : Party → Fin 8 → Ciphertext)
    (e : ∀ n, (c j n).2 = (c (Sums.lead C P) n).2) :
    lockValues E b k P j s B X (c (Sums.lead C P)) = lockValues E b k P j s B X (c j) := by
  have one (n) : part P j s (c (Sums.lead C P) n) = part P j s (c j n) := by
    unfold part
    split_ifs with l
    · rw [lead_least u l]
    · rw [e]
  funext π; simp only [lockValues, one]
theorem raise_sum {ι : Type} (s : Finset ι) (f : ι → Fq) :
    ((2 ^ 8 * (∑ k ∈ s, f k).val : ℕ) : ZMod (2 ^ 8 * q)) = ∑ k ∈ s, ((2 ^ 8 * (f k).val : ℕ) : ZMod (2 ^ 8 * q)) :=
  map_sum (AddMonoidHom.mk' (fun a : Fq => ((2 ^ 8 * a.val : ℕ) : ZMod (2 ^ 8 * q))) fun a b => by
    rw [← Nat.cast_add, ZMod.natCast_eq_natCast_iff', ZMod.val_add, ← mul_add, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left,
      Nat.mod_mod]) f s
namespace Ground
variable (G : Ground E) (h : Held)
theorem total_eq (m : Masked) (c : Context) (v : Party → RQ → Fin m.size → ZQ) :
    G.total h.x (G.block h.x h.α) m c v = ∑ k ∈ h.x.signers \ G.C, G.noise k (G.member h k) m c (v k) := rfl
theorem shown_eq : (G.shown h.x h.α).1 = ∑ k ∈ h.x.signers \ G.C, G.onW k (G.member h k) ∧
    (G.shown h.x h.α).2 = ∑ k ∈ h.x.signers \ G.C, modq (G.y k (G.member h k)).1 := by
  have img := map_sum (ι := Party) (AddMonoidHom.mk' (fun v => Common.image G.table.A (halved v)) fun a b =>
    image_add G.table.A (halved a) (halved b))
  simp only [shown, total_eq]
  refine ⟨img .., funext fun i => ?_⟩
  simp only [modq, halved, y, Finset.sum_apply, Int.cast_sum]; rfl
theorem keyed_eq (c : Context) : G.keyed h c = ∑ k ∈ h.x.signers \ G.C, G.onKey k (G.member h k) c := funext fun i => by
  simp only [keyed, total_eq, Finset.sum_apply, Int.cast_sum]; rfl
theorem told_eq (c : Context) (o : Pick) (same : ∀ k ∈ h.x.signers \ G.C, E.value k G.table.toTable (G.block h.x h.α) h.x.k o.2 =
      E.value (Sums.lead G.C h.x.signers) G.table.toTable (G.block h.x h.α) h.x.k o.2) :
    G.told h c o = ∑ k ∈ h.x.signers \ G.C, G.onValue k (G.member h k) c o := by
  simp only [told, total_eq, Finset.sum_apply, Int.cast_sum]
  exact sum_congr rfl fun k u => by rw [← same k u]; rfl
theorem locked_eq (m : Mark) (same : ∀ k ∈ h.x.signers \ G.C, ∀ n,
      (E.products G.table (G.block h.x h.α) h.x.k k m.pick.2 m.report m.value n).2 =
      (E.products G.table (G.block h.x h.α) h.x.k (Sums.lead G.C h.x.signers) m.pick.2 m.report m.value n).2) :
    G.locked h m = ∑ k ∈ h.x.signers \ G.C, G.onLock k (G.member h k) m := funext fun π => by
  rw [Finset.sum_apply]
  by_cases l : π.val < lockLength #h.x.signers
  · refine (if_pos l).trans ?_
    simp only [total_eq, Finset.sum_apply, Int.cast_sum]
    refine sum_congr rfl fun k u => Eq.trans ?_ (if_pos l).symm
    simp only [lock_lead u _ _ _ _ _ (fun j => E.products G.table (G.block h.x h.α) h.x.k j m.pick.2 m.report m.value) (same k u)]
    rfl
  · exact (if_neg l).trans (sum_eq_zero fun k _ => if_neg l).symm
theorem answered_eq (m : Mark) (e : h.y = (G.shown h.x h.α).2) :
    G.answered h m = ∑ k ∈ h.x.signers \ G.C, G.onZ k (G.member h k) m := funext fun i => by
  simp only [answered, onZ, e, (G.shown_eq h).2, total_eq, Finset.sum_apply, Int.cast_sum, sum_add_distrib, raise_sum]; rfl
end Ground
end Agree
end Graupel.Flat

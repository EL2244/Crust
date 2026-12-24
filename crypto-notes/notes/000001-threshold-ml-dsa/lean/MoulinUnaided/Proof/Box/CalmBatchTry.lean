import MoulinUnaided.Proof.Box.AlgCover
import MoulinUnaided.Proof.Box.AlgGate
import MoulinUnaided.Proof.Box.CalmBaseRows
import MoulinUnaided.Proof.Box.CalmBatchNum
import MoulinUnaided.Proof.Box.CalmWaveRun
import MoulinUnaided.Proof.Box.Signs
import MoulinUnaided.Proof.Box.WaveRows
open Common Moulin Moulin.Proof
noncomputable section
namespace MoulinUnaided.Box.Calm
open Classical Finset Function Shared.Games Common MoulinUnaided.Box.Wit
open Shared.Gauss (Chal)
variable {G : Setup} {P : Finset (Party G)}

theorem lay_sum (f : Party G → Fin 429 → F) : ∑ j ∈ P, lay (f j) = lay (∑ j ∈ P, f j) :=
  (map_sum (AddMonoidHom.mk' lay Alg.lay_add) f P).symm
theorem flat_sum (f : Party G → Fin 256 → Fin 3 → Fp) : ∑ j ∈ P, flat (f j) = flat fun g => ∑ j ∈ P, f j g :=
  funext fun i => by simp only [flat, Finset.sum_apply]
structure SharedTry (P : Finset (Party G)) (y : Party G → Attempt Fp) (tie : TestMask → Fp) (row : Proof.Row) (m : KeyVec Fp) (x : Pair)
    (gn : ℕ) (gr : Fp) (mw : Fin 256 → Fin 3 → Fp) (n : Keys) : Prop where
  gate : Shared P (fun j => (y j).test) tie (gateOn row m x gn gr) n.1
  cell : ∃ t, Shared P (fun j => (y j).cell) t (hots gr) n.2.1
  digit : ∀ g, Shared P (fun j => (y j).digit g) 0 (mw g) (n.2.2.1 g)
  cover : ∀ g, ∃ t, Shared P (fun j => (y j).cover g) t (fun _ => ext (coords n.2.2.2.2) (spot g)) (n.2.2.2.1 g)
  veil : ∀ l : Fin 3, Shared P (fun j => (y j).cover (l.castLE (by decide))) 0 (fun _ => ext (coords n.2.2.2.2) (spot l))
    (n.2.2.2.1 (l.castLE (by decide)))
variable {y : Party G → Attempt Fp} {tie : TestMask → Fp} {row : Proof.Row} {m : KeyVec Fp} {x : Pair} {gn : ℕ} {gr : Fp}
  {mw : Fin 256 → Fin 3 → Fp} {n : Keys} (S : SharedTry P y tie row m x gn gr mw n)
include S
attribute [local irreducible] testCo gateOn testAt logRatio hots Admitted lay
theorem SharedTry.two (ne : P.Nonempty) (dw : Fin 768 → Fp) (g : Fin 256) :
    ∑ j ∈ P, (digitLine ((y j).digit g) dw g).sent (Least P j) = elem (unflat dw g + mw g) ∧
    ∑ j ∈ P, (digitLine ((y j).digit g) dw g).sigma (elem (unflat dw g + mw g)) = 0 := by
  have e : elem (fun a => dw (finProdFinEquiv (g, a))) + ∑ a, mw g a • thirds a = elem (unflat dw g + mw g) := by
    rw [sum_thirds, map_add]; rfl
  exact ⟨((S.digit g).sent ne _ _).trans e, ((S.digit g).sigma _ _ _).trans (by rw [e, sub_self, mul_zero])⟩
theorem SharedTry.three (ne : P.Nonempty) {k : Pair} {d : KeyVec Fp} (e : m + d = plain row k) (c : Chal)
    (hr : ∃ n : ℕ, row.sc2 = n * row.sc1 := by exact Class.divides _) :
    let gv := inF3 ((logRatio row x k c : ℤ) + gn + gr)
    ∑ j ∈ P, (testLine (y j).test row c d).sent (Least P j) = gv ∧ ∑ j ∈ P, (testLine (y j).test row c d).sigma gv = 0 := by
  intro gv
  have e : inF3 (testAt row c d) + ∑ p, gateOn row m x gn gr p • (inF3 ∘ testCo row c d) p = gv := by
    rw [show gv = inF3 _ from congrArg inF3 (gates row c x k gn gr m d hr e).symm, map_add, map_sum]
    exact congrArg _ (sum_congr rfl fun p _ => by rw [map_mul, Algebra.smul_def, mul_comm]; rfl)
  exact ⟨(S.gate.sent ne _ _).trans e, (S.gate.sigma _ _ _).trans (by rw [e, sub_self, mul_zero])⟩
theorem SharedTry.accepts {gv : Fp} (a : Accepts row gv gr) : ∑ j ∈ P, (cellLine (y j).cell row gv).sigma 0 = 0 := by
  obtain ⟨t, c⟩ := S.cell
  have e : ∑ j : Fin 120, hots gr j • (if Admitted row gv j.val then (1 : F) else 0) = inF3 1 := by
    rw [← if_pos (t := (1 : Fp)) (e := 0) a, ← cells row gv gr, map_sum, sum_filter]
    exact sum_congr rfl fun j _ => by split_ifs; exacts [(Waves.inF3_eq _).symm, smul_zero _]
  exact (c.sigma _ _ _).trans (by rw [e, map_one, neg_add_cancel, sub_zero, mul_zero])
theorem SharedTry.veils : ∑ j ∈ P, phi (y j).cover = n.2.2.2.2 := by
  simp only [phi, ← map_sum]
  refine (congrArg elem (funext fun l => ?_)).trans (elem_vals _)
  rw [Finset.sum_apply, ← Finset.sum_apply (), (S.veil l).mask, sub_zero]
  exact Alg.ext_at_spot _ l
theorem SharedTry.covered : ∑ j ∈ P, coverOn (fun g => ((y j).cover g).unmasked) (-n.2.2.2.2) = 0 := by
  unfold coverOn
  refine (lay_sum _).trans ((congrArg lay (funext fun g => ?_)).trans Alg.lay_zero)
  obtain ⟨t, c⟩ := S.cover g
  have e := Alg.ext_add (coords (-n.2.2.2.2)) (coords n.2.2.2.2) (spot g)
  rw [← map_add, neg_add_cancel, map_zero, Alg.ext_zero] at e
  simp only [Finset.sum_apply, Waves.sigma_unmasked]
  rw [c.sigma, Fintype.sum_unique, Pi.one_apply, ← Waves.inF3_eq, ← map_add, ← e, map_zero, sub_zero, mul_zero]
  rfl
theorem SharedTry.packed (A : Mat) (dth : Party G → Pair) :
    ∑ j ∈ P, ((y j).third row A (dth j)).sent + flat mw =
      ∑ j ∈ P, pack (enc' 14 (Common.image A (dth j + ((y j).third row A (dth j)).e))) := by
  have e : ∑ j ∈ P, flat (fun g => ((y j).digit g).mask) = flat mw :=
    (flat_sum _).trans (congrArg flat (funext fun g => (S.digit g).mask.trans (sub_zero _)))
  simp only [Attempt.third, sum_sub_distrib, e, sub_add_cancel]
attribute [local irreducible] answered coverOn digitLine testLine cellLine phi Accepts
theorem SharedTry.answers {O : Table} {A : Mat} {key : StoredShare} {k : Pair} {mu : Bytes} {u : Coin × Fp} {d : KeyVec Fp} {dw W gv z}
    {t : Party G → Ready} {ks : Party G → Vec 5 Fq} {dth part : Party G → Pair} (ne : P.Nonempty) (hP : #P ≤ 128)
    (hu : u.1.gn = gn ∧ u.2 = gr) (hd : m + d = plain row k) (hT : Common.image A k = key.T) (hk : ∑ j ∈ P, ks j = modq k.1)
    (hw : dw = ∑ j ∈ P, ((y j).third row A (dth j)).sent)
    (ht : ∀ j ∈ P, t j = ⟨y j, ((y j).third row A (dth j)).y1⟩ ∧ part j = dth j + ((y j).third row A (dth j)).e)
    (sum : Summed P row d dw t ks (pickOn O row A mu tie) W gv z)
    (hr : ∃ n : ℕ, row.sc2 = n * row.sc1 := by exact Class.divides _) : Answers O P row A key k mu x u part tie W gv z := by
  have atRows {M : Type} [AddCommMonoid M] (f : Party G → Ready → M) :
      ∑ j ∈ P, f j (t j) = ∑ j ∈ P, f j ⟨y j, ((y j).third row A (dth j)).y1⟩ := sum_congr rfl fun j hj => by rw [(ht j hj).1]
  have hp {M : Type} [AddCommMonoid M] (f : Pair → M) :
      ∑ j ∈ P, f (part j) = ∑ j ∈ P, f (dth j + ((y j).third row A (dth j)).e) := sum_congr rfl fun j hj => by rw [(ht j hj).2]
  have two (g) : W g = elem (unflat dw g + mw g) :=
    (sum.two g).trans ((atRows fun j t => (digitLine (t.rows.digit g) dw g).sent (Least P j)).trans (S.two ne dw g).1)
  refine ⟨?_, ?_, fun p hq => ?_⟩
  · exact (congrArg (fun v => modP (v + _)) (hp id)).trans (parts_sum (eq_sub_iff_add_eq.1 S.gate.mask) dth)
  · have e : flat (fun g => coords (W g)) = dw + flat mw := by
      simp only [two, vals_elem]
      exact congrArg (· + flat mw) (Waves.flat_unflat dw)
    rw [wTilde, e, hw, S.packed, unpack_sum hP, hp fun v => enc' 14 (Common.image A v)]
    rfl
  have pk : pickOn O row A mu tie W = some p.c := by
    rw [fixed_steer] at hq
    rw [pickOn, show O.pick _ _ _ _ = some p from (PMF.mem_support_pure_iff ..).1 (hq ▸ (PMF.mem_support_pure_iff ..).2 rfl)]
    rfl
  obtain ⟨rfl, rfl⟩ := hu
  obtain ⟨g1, g2⟩ := S.three ne hd p.c hr
  have three := (sum.three _ pk).trans ((atRows fun j t => (testLine t.rows.test row p.c d).sent (Least P j)).trans g1)
  refine ⟨three, fun acc => ?_⟩
  have four : ∑ l ∈ P, fourth row (gating row d dw W (t l) p.c) gv = -n.2.2.2.2 := by
    rw [atRows fun _ t => fourth row (gating row d dw W t p.c) gv]
    simp only [fourth, gating, three, two, sum_sub_distrib, sum_add_distrib, Waves.vals_inF3]
    rw [sum_comm, sum_eq_zero fun g _ => (S.two ne dw g).2, g2, S.accepts acc, S.veils, add_zero, add_zero, zero_sub]
  have five : z = ∑ j ∈ P, answered (modq (part j).1) (ks j) p.c := by
    rw [sum.five _ pk, four, sum_add_distrib, atRows fun _ t => coverOn (fun g => (t.rows.cover g).unmasked) (-n.2.2.2.2),
      S.covered, add_zero]
    exact sum_congr rfl fun j hj => by rw [(ht j hj).1, (ht j hj).2]; rfl
  refine (and_iff_left_of_imp fun e => ?_).2 ?_
  · rw [e, ← hT, add_right_comm, z_equation]
  · rw [five, sum_answered hP, hk, ← modq_sum, Prod.fst_add, Prod.fst_sum, modq_add]
    abel
end MoulinUnaided.Box.Calm

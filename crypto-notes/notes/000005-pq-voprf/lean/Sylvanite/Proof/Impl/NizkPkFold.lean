import Sylvanite.Proof.Impl.NizkPkDefs
import Sylvanite.Proof.Impl.NizkVecF
import Sylvanite.Gen.NizkPk
/-! The order in which the values of a ring element are committed. -/
open Aeneas Aeneas.Std sylvanite_core Finset
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Nizk KeyLayout
variable {q : ℕ} [Fact q.Prime]

theorem IsVec.glue {n m : ℕ} {a b : List U64} {f g : ℕ → ZMod q} (ha : IsVec q n a f) (hb : IsVec q m b g) :
    IsVec q (n + m) (a ++ b) (glue n f g) := ha.append hb

@[step] theorem push_folded_spec (v : Slice U64) (out : VecU) {N n f g} (hv : IsVec q N v.val f)
    (ho : IsVec q n out.val g) (hN : N % 2 = 0) (hl : n + N ≤ Usize.max) :
    nizk_pk.push_folded v out ⦃ r => IsVec q (n + N) r.val (glue n g fun c => f (perm N c)) ⦄ := by
  unfold nizk_pk.push_folded
  have l1 := hv.len; have l2 := ho.len
  step as ⟨h, hh⟩
  have hh' : h.val = N / 2 := by rw [hh]; simp [l1]
  step as ⟨s, hs, _⟩
  have a1 := hv.slice (lo := 0) (Nat.div_le_self N 2)
  simp only [Nat.sub_zero, hh'] at a1 hs
  have a0 : IsVec q (N / 2) s.val fun i => f (0 + i) := by rw [hs]; exact a1
  step with extend_u64 out s (by rw [a0.len]; omega) as ⟨o1, ho1⟩
  step as ⟨s1, hs1, _⟩
  have a2 := hv.slice (lo := N / 2) le_rfl
  have hs1' : s1.val = List.slice (N / 2) N v.val := by rw [hs1, hh']; simp [l1]
  step with reversed_spec s1 (hs1' ▸ a2) as ⟨v1, hv1⟩
  have a3 := (ho.glue a0).glue hv1
  step with extend_u64 o1 _ (by rw [ho1, deref_val, ← List.length_append, a3.len]; omega) as ⟨o2, ho2⟩
  rw [ho2, ho1, deref_val]
  have e : n + N / 2 + (N - N / 2) = n + N := by omega
  rw [e] at a3
  refine a3.congr fun i hi => ?_
  simp only [glue, perm]
  split_ifs <;> first | omega | rfl | (congr 1; omega)

@[step] theorem folded_spec (xs : Slice VecU) {r N M} (hx : IsMat q r N xs.val M) (hN : N % 2 = 0)
    (hl : r * N ≤ Usize.max) :
    nizk_pk.folded xs ⦃ o => IsVec q (r * N) o.val fun i => M (i / N) (perm N (i % N)) ⦄ := by
  unfold nizk_pk.folded nizk_pk.folded_loop
  have l1 := hx.len
  apply loop.spec_decr_nat (fun (p : VecU × Usize) => r - p.2.val)
    (fun p => p.2.val ≤ r ∧ IsVec q (p.2.val * N) p.1.val fun i => M (i / N) (perm N (i % N)))
  · rintro ⟨o, e⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    unfold nizk_pk.folded_loop.body
    dsimp only
    split
    · have he : e.val < r := by scalar_tac
      have hm : (e.val + 1) * N ≤ r * N := Nat.mul_le_mul_right _ he
      step with idx_spec as ⟨v, hv⟩
      have hr := hx.row _ he
      rw [← hv, ← deref_val v] at hr
      step with push_folded_spec _ o hr h2 hN (by rw [Nat.succ_mul] at hm; omega) as ⟨o1, ho1⟩
      step as ⟨e1, he1⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [he1, Nat.succ_mul]
      refine ho1.congr fun i hi => ?_
      unfold glue
      split_ifs with h
      · rfl
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h)
        have hj : j < N := by omega
        rw [Nat.add_sub_cancel_left, Nat.mul_comm, Nat.mul_add_div (by omega), Nat.mul_add_mod,
          Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj, Nat.add_zero]
    · have : e.val = r := by scalar_tac
      simp only [WP.spec_ok]; exact this ▸ h2
  · exact ⟨Nat.zero_le _, by simpa using IsVec.nil _⟩

end Sylvanite.Impl

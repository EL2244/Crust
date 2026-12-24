import NistP.Small.Check.ExtraVerify
import NistP.Small.Extra.Even
import NistP.Small.Extra.Witness
/-! # What the further functions of fastp.h that verify promise (statements) -/
namespace NistP.Small.Extra
variable [rt : Routines]
open Classical NistP.SmallBase Expect
open NistP.SmallBase.Trace (real RTree Sig SigHom)
variable (C : Curve) (K : Consts) (ι : ℕ → List ℕ)

/-- The inputs.  m has the points: the multiples, the key, or A and R.  r and s are the signature, or s and h of a claim. -/
structure Given (a n : ℕ) (m : List (Bytes × Bytes)) (h r s : Bytes) : Prop where
  count : m.length ∈ if a = 11 then [2, 3, 6] else if a = 12 then [1] else [2]
  points : ∀ j (h : j < m.length), ι (if j = 0 then 3 else 60 + 2 * j) = values m[j].1 ∧ ι (if j = 0 then 4 else 61 + 2 * j) = values m[j].2 ∧ m[j].1.length = C.bytes ∧ m[j].2.length = C.bytes
  digest : a ≠ 13 → ι 2 = values h ∧ h.length = n
  numbers : (ι 5 = values r ∧ r.length = C.bytes) ∧ ι 6 = values s ∧ s.length = C.bytes
  tables : HasPublic C K ι 300 C.G
  right : a = 11 → (∀ x ∈ m, ∃ P, Names C x.1 x.2 P) → ∃ P, Multiples C K.across m P

/-- What status 0 says -/
def Accepts (a : ℕ) (m : List (Bytes × Bytes)) (h r s : Bytes) : Prop :=
  let x := m.getD 0 ([], [])
  let y := m.getD 1 ([], [])
  if a = 13 then Claim C x.1 x.2 y.1 y.2 r s else (∀ z ∈ m, ∃ P, Names C z.1 z.2 P) ∧ ∃ P, Names C x.1 x.2 P ∧ Valid C P h r s

theorem verifying_map {α δ β ε : Type} {S : Sig α δ} {T : Sig β ε} {φ : α → β} {g : δ → ε} (H : SigHom S T φ g) (gen a n c) : (verifying S K gen a n c).map g = verifying T K gen a n c := by
  unfold verifying
  split
  exacts [verifyMultiples_map K H c n, verifyEven_map K H gen n, checkClaim_map K H gen]

variable {C K ι} {R : C.S}

/-- STATUS: the trees of verify_multiples, verify_even and check_claim give 0 exactly for valid signatures and true claims.  Which path gives the answer is not stated. -/
theorem verifying_real (k : K.Of C R) (far : K.Far C) (bits : C.bits = 384 ∨ C.bits = 521) (root : Rooted C) (w : Writable (K.shape 2) true) {a n m h r s} (ha : a ∈ [11, 12, 13]) (I : Given C K ι a n m h r s) :
    (verifying (real C.p (ideal C R) ι) K (C.gx, C.gy) a n m.length).Holds (ideal C R) [[if Accepts C a m h r s then 0 else 1]] := by
  have room : Half.Room C K.across := by unfold Consts.across; rw [k.bits]; exact Half.room bits
  obtain ⟨c, p, d, ⟨⟨e5, lr⟩, e6, ls⟩, G, right⟩ := I
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl
  · have pos : 0 < m.length := by revert c; generalize m.length = n; decide +revert
    have := verifyMultiples_real (R := R) k far w G c (d (by decide)).1 (d (by decide)).2 e5 e6 lr ls p (right rfl)
    suffices e : Accepts C 11 m h r s ↔ ∃ P, Multiples C K.across m P ∧ Valid C P h r s by simp only [e]; exact this
    simp only [Accepts, List.getD_eq_getElem _ _ pos, show ¬ 11 = 13 by decide, if_false]
    refine Iff.symm ⟨fun ⟨P, a, v⟩ => ⟨fun x hx => ?_, P, by simpa using a 0 pos, v⟩, fun ⟨all, P, a, v⟩ => ?_⟩
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx; exact ⟨_, a j hj⟩
    · obtain ⟨Q, q⟩ := right rfl all
      exact ⟨Q, q, Names.unique a (show Names C m[0].1 m[0].2 Q by simpa using q 0 pos) ▸ v⟩
  · obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 (by simpa using c)
    obtain ⟨ex, ey, lx, ly⟩ := p 0 (by simp)
    have := verifyEven_real (R := R) k far.1 room root w G (gen := (C.gx, C.gy)) Half.at_G (d (by decide)).1 (d (by decide)).2 ex ey e5 e6 lx ly lr ls
    suffices e : Accepts C 12 [x] h r s ↔ ∃ P, Names C x.1 x.2 P ∧ Valid C P h r s by simp only [e]; exact this
    simp only [Accepts, show ¬ 12 = 13 by decide, if_false, List.forall_mem_singleton]
    exact ⟨And.right, fun ⟨P, a, v⟩ => ⟨⟨P, a⟩, P, a, v⟩⟩
  · obtain ⟨x, y, rfl⟩ := List.length_eq_two.1 (by simpa using c)
    obtain ⟨ex, ey, lx, ly⟩ := p 0 (by simp)
    obtain ⟨ex', ey', lx', ly'⟩ := p 1 (by simp)
    exact checkClaim_real (R := R) k far.1 room G (gen := (C.gx, C.gy)) Half.at_G w ex ey ex' ey' e5 e6 (by simp_all)

omit rt in
/-- STATUS: what fastp_multiples writes is what verify_multiples asks for. -/
theorem multiples_right (k : K.bits = C.bits) {x y : Bytes} {P : C.Point} (hP : Names C x y P) {n} {u v : ℕ → C.F} (big : C.p ≤ 256 ^ C.bytes) (hn : 1 ≤ n)
    (a : ∀ j ∈ List.range' 1 (n - 1), IsAff ((2 ^ place C.bits n j : C.S) • P) (u j) (v j)) :
    Multiples C K.across ((x, y) :: (List.range' 1 (n - 1)).map fun j => (beBytes C.bytes (u j).val, beBytes C.bytes (v j).val)) P := by
  intro j hj
  rcases j with _ | j
  · simpa using hP
  have l : j < n - 1 := by simpa using hj
  have b (z : C.F) : beNat (beBytes C.bytes z.val) = z.val := beNat_beBytes ((ZMod.val_lt z).trans_le big)
  have := a (1 + j) (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_range', List.length_cons, List.length_map, List.length_range', Names, b, one_mul, ZMod.natCast_zmod_val, Nat.sub_add_cancel hn]
  refine ⟨ZMod.val_lt _, ZMod.val_lt _, ?_⟩
  rw [← Nat.cast_smul_eq_nsmul C.S, Consts.across, k]
  convert this using 2
  rw [place]; push_cast; ring

end NistP.Small.Extra

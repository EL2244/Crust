import Gyre.Erasure.Witness.Toy
/-! # Gifts and proofs in the toy world, and the steps that they allow -/
noncomputable section
namespace Gyre.Erasure.Witness
open Common Classical Polynomial Gyre.Party
variable {w : Bool} {lab : Fin 256} {h : History}

def vec (v : Fin 256) : List Fq := List.replicate 1280 (v.val : Fq)
@[simp] theorem vec_length (v) : (vec v).length = 1280 := List.length_replicate
theorem vec_getD (v) {c} (hc : c < 1280) : (vec v).getD c 0 = v.val := by
  rw [List.getD_eq_getElem _ _ (by simpa)]; exact List.getElem_replicate _
theorem vec_cons (v) : ∃ l, vec v = (v.val : Fq) :: l := ⟨_, List.replicate_succ (n := 1279)⟩
theorem vec_ext {l : List Fq} {v} (hl : l.length = 1280) (e : ∀ i (hi : i < l.length), l[i] = (v.val : Fq)) : l = vec v :=
  List.ext_getElem (by simpa) fun i h1 _ => (e i h1).trans (List.getElem_replicate _).symm
attribute [irreducible] vec
theorem pack_head (v) : (pack (vec v)).getD 0 0 = v := by
  obtain ⟨l, e⟩ := vec_cons v
  have hl : (pack (vec v)).length = 3680 := by rw [pack_length, vec_length]; rfl
  rw [List.getD_eq_getElem _ _ (by omega)]
  simp only [pack, List.getElem_map, List.getElem_range, pow_zero, Nat.div_one]
  rw [e, List.foldr_cons, ZMod.val_natCast, Nat.mod_eq_of_lt (v.isLt.trans (by norm_num [q]))]
  apply Fin.ext; simp only [byte, Fin.val_ofNat]; omega
def parcel (v : Fin 256) : Bytes := rep 1568 0 ++ pack (vec v)
@[simp] theorem parcel_length (v) : (parcel v).length = 5248 := by simp [parcel, pack_length, packedLen]
theorem dig_parcel (v) : (toy w).digest 23 (parcel v) = D v := by
  show dig w 23 _ = _
  simp only [dig, parcel]; rw [if_neg (by decide), if_pos trivial, getD_right (j := 0) (by simp), pack_head]
/-- A giver's digests and signature, and the same with its parcel. -/
def sealed (v : Fin 256) : Bytes := rep 192 v ++ rep 4627 0
def packet (v : Fin 256) : Bytes := rep 192 v ++ (rep 4627 0 ++ parcel v)
@[simp] theorem sealed_length (v) : (sealed v).length = 4819 := by simp [sealed]
@[simp] theorem packet_length (v) : (packet v).length = 10067 := by simp [packet]
/-- The gifts of three givers, and the proof with two givers and three receipts. -/
def body (lab : Fin 256) : Bytes := D (sid lab) ++ (D 0 ++ ([3, 1, 2, 3] ++ (packet (val lab) ++ (packet (val lab) ++ packet (val lab)))))
def proof (lab : Fin 256) : Bytes := D (sid lab) ++ (D 0 ++ ([2, 1, 2] ++ (sealed (val lab) ++ (sealed (val lab) ++ rep 13881 0))))
theorem head64 (a) (r : Bytes) : (D a ++ r).take 64 = D a := List.take_left' (by simp)
theorem head128 (a) (r : Bytes) : (D a ++ (D 0 ++ r)).take 128 = D a ++ D 0 := by
  rw [← List.append_assoc]; exact List.take_left' (by simp)
theorem view64 (a) (r : Bytes) : cut (D a ++ (D 0 ++ r)) 64 64 = D 0 := by rw [cut_skip (j := 0) (by simp), cut_here (by simp)]
theorem parties_at (a) (l r : Bytes) (n : Fin 256) (hl : l.length = n) (up : (l.map Fin.val).Pairwise (· < ·))
    (hin : ∀ x ∈ l.map Fin.val, 0 < x ∧ x ∈ [1, 2, 3]) : parties (D a ++ (D 0 ++ (n :: l ++ r))) 128 [1, 2, 3] = some (l.map Fin.val) := by
  have e1 : (D a ++ (D 0 ++ (n :: l ++ r))).getD 128 0 = n := by
    rw [getD_right (j := 64) (by simp), getD_right (j := 0) (by simp)]; rfl
  have e2 : cut (D a ++ (D 0 ++ (n :: l ++ r))) 129 n = l := by
    rw [cut_skip (j := 65) (by simp), cut_skip (j := 1) (by simp), ← List.singleton_append, List.append_assoc,
      cut_skip (j := 0) (by simp), cut_here hl]
  simp only [parties, e1, e2]
  exact if_pos ⟨by simp; omega, by simpa, up, hin⟩
theorem body_parties : parties (body lab) 128 [1, 2, 3] = some [1, 2, 3] := parties_at _ [1, 2, 3] _ 3 rfl (by decide) (by decide)
theorem proof_parties : parties (proof lab) 128 [1, 2, 3] = some [1, 2] := parties_at _ [1, 2] _ 2 rfl (by decide) (by decide)
theorem cut_drop {b : Bytes} {i j n} : cut b (i + j) n = cut (b.drop i) j n := by simp [cut]
theorem body_at {k} (hk : k < 3) : ∃ r, (body lab).drop (132 + k * 10067) = packet (val lab) ++ r := by
  have e : (body lab).drop 132 = packet (val lab) ++ (packet (val lab) ++ packet (val lab)) := by
    rw [body, ← List.append_assoc, ← List.append_assoc]; exact List.drop_left' (by simp)
  rw [← List.drop_drop, e]
  interval_cases k
  · exact ⟨_, rfl⟩
  · exact ⟨_, List.drop_left' (by simp)⟩
  · exact ⟨[], by rw [← List.append_assoc, List.append_nil]; exact List.drop_left' (by simp)⟩
theorem proof_at {k} (hk : k < 2) : ∃ r, (proof lab).drop (131 + k * 4819) = sealed (val lab) ++ r := by
  have e : (proof lab).drop 131 = sealed (val lab) ++ (sealed (val lab) ++ rep 13881 0) := by
    rw [proof, ← List.append_assoc, ← List.append_assoc]; exact List.drop_left' (by simp)
  rw [← List.drop_drop, e]
  interval_cases k
  · exact ⟨_, rfl⟩
  · exact ⟨_, List.drop_left' (by simp)⟩
theorem body_digests {k} (hk : k < 3) : cut (body lab) (132 + k * 10067) 192 = rep 192 (val lab) := by
  obtain ⟨r, e⟩ := body_at (lab := lab) hk
  rw [← Nat.add_zero (132 + _), cut_drop, e, packet, List.append_assoc, cut_here (by simp)]
theorem proof_digests {k} (hk : k < 2) : cut (proof lab) (131 + k * 4819) 192 = rep 192 (val lab) := by
  obtain ⟨r, e⟩ := proof_at (lab := lab) hk
  rw [← Nat.add_zero (131 + _), cut_drop, e, sealed, List.append_assoc, cut_here (by simp)]
theorem body_parcel {k} (hk : k < 3) : cut (body lab) (132 + k * 10067 + 4819) 5248 = parcel (val lab) := by
  obtain ⟨r, e⟩ := body_at (lab := lab) hk
  rw [cut_drop, e, packet, List.append_assoc, List.append_assoc, cut_skip (j := 4627) (by simp), cut_skip (j := 0) (by simp),
    cut_here (by simp)]
theorem body_digest {k j} (hk : k < 3) (hj : j < 3) : cut (body lab) (132 + k * 10067 + 64 * j) 64 = D (val lab) := by
  obtain ⟨r, e⟩ := body_at (lab := lab) hk
  have : rep 192 (val lab) = rep (64 * j) (val lab) ++ (rep 64 (val lab) ++ rep (128 - 64 * j) (val lab)) := by
    rw [rep_add, rep_add]; congr 1; omega
  rw [cut_drop, e, packet, this]; simp only [List.append_assoc]
  rw [cut_skip (j := 0) (by simp), cut_here (by simp)]
theorem unwrap_eq {k j} (hk : k < 3) (hj : j ∈ [1, 2, 3]) (link g) :
    unwrap (toy w) (task lab) 3 j link g (body lab) (132 + k * 10067) = some (vec (val lab)) := by
  have e1 : cut (body lab) (132 + k * 10067 + 64 * 3 + sigBytes) (kemBytes + packedLen 1280) = parcel (val lab) := body_parcel hk
  have e2 := body_digest (lab := lab) hk (j := j - 1) (by simp at hj; omega)
  have e3 : unpack (parcel (val lab)) kemBytes 1280 = some (vec (val lab)) := by
    have := unpack_pack (rep 1568 0) [] (vec (val lab)); rwa [List.append_nil, rep_length, vec_length] at this
  simp only [unwrap, e1, e2, dig_parcel, e3]
  rw [if_neg (not_not.2 ⟨trivial, trivial⟩)]
  show some _ = _
  congr 1
  exact vec_ext (by simp) fun i hi => by
    have hi' : i < 1280 := by simpa using hi
    rw [List.getElem_mapIdx, ← List.getD_eq_getElem _ 0, vec_getD _ hi']; exact sub_zero _
end Gyre.Erasure.Witness

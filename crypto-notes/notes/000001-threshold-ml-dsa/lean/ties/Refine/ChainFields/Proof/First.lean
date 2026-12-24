import Refine.ChainFields.Statement
/-! # No encoding of a certificate begins another -/
noncomputable section
namespace Refine.ChainFields
open Spec Classical
open Common (Bytes)

theorem same_of_prefix {a a' x y b : Bytes} (h : a ++ x <+: b) (h' : a' ++ y <+: b) (hl : a.length = a'.length) :
    a = a' ∧ x <+: b.drop a.length ∧ y <+: b.drop a.length := by
  obtain ⟨u, rfl⟩ := h
  obtain ⟨v, e⟩ := h'
  rw [List.append_assoc, List.append_assoc] at e
  obtain ⟨rfl, e'⟩ := List.append_inj e hl.symm
  simp only [List.append_assoc, List.drop_left, true_and]
  exact ⟨List.prefix_append _ _, e' ▸ List.prefix_append _ _⟩

theorem ofNat_val {n : ℕ} (h : n < 256) : (Fin.ofNat 256 n).val = n := Nat.mod_eq_of_lt h

theorem varint_prefix (n m : ℕ) {x y b : Bytes} (h : varint n ++ x <+: b) (h' : varint m ++ y <+: b) :
    n = m ∧ ∃ c, x <+: c ∧ y <+: c := by
  induction n using Nat.strongRecOn generalizing m b with
  | ind n ih =>
  rw [varint] at h h'
  by_cases a : n < 128 <;> by_cases c : m < 128
  · rw [if_pos a] at h; rw [if_pos c] at h'
    obtain ⟨e, h1, h2⟩ := same_of_prefix h h' rfl
    have := congrArg Fin.val (List.singleton_injective e)
    rw [ofNat_val (by omega), ofNat_val (by omega)] at this
    exact ⟨this, _, h1, h2⟩
  · rw [if_pos a] at h; rw [if_neg c, ← List.singleton_append, List.append_assoc] at h'
    have := congrArg Fin.val (List.singleton_injective (same_of_prefix h h' rfl).1)
    rw [ofNat_val (by omega), ofNat_val (by omega)] at this
    omega
  · rw [if_neg a, ← List.singleton_append, List.append_assoc] at h; rw [if_pos c] at h'
    have := congrArg Fin.val (List.singleton_injective (same_of_prefix h h' rfl).1)
    rw [ofNat_val (by omega), ofNat_val (by omega)] at this
    omega
  · rw [if_neg a, ← List.singleton_append, List.append_assoc] at h
    rw [if_neg c, ← List.singleton_append, List.append_assoc] at h'
    obtain ⟨e, h1, h2⟩ := same_of_prefix h h' rfl
    have := congrArg Fin.val (List.singleton_injective e)
    rw [ofNat_val (by omega), ofNat_val (by omega)] at this
    obtain ⟨e', z⟩ := ih (n / 128) (by omega) (m / 128) h1 h2
    exact ⟨by omega, z⟩

theorem cert_prefix {n : ℕ} {c c' : Cert} {b : Bytes} (h : c.Fits n) (h' : c'.Fits n) (hb : c.bytes <+: b)
    (hb' : c'.bytes <+: b) : c = c' := by
  obtain ⟨s, t, v, f⟩ := c
  obtain ⟨s', t', v', f'⟩ := c'
  simp only [Cert.bytes, List.append_assoc] at hb hb'
  have seed : s = s' ∧ ∃ b, varint t.length ++ (t ++ (v ++ (varint f.length ++ f))) <+: b ∧
      varint t'.length ++ (t' ++ (v' ++ (varint f'.length ++ f'))) <+: b := by
    rcases s with _ | s <;> rcases s' with _ | s'
    · exact ⟨rfl, _, (same_of_prefix hb hb' rfl).2⟩
    · exact absurd (same_of_prefix (a := [0]) (a' := [1]) hb hb' rfl).1 (by decide)
    · exact absurd (same_of_prefix (a := [1]) (a' := [0]) hb hb' rfl).1 (by decide)
    · obtain ⟨e, z⟩ := same_of_prefix hb hb' (by simp [h.1 s rfl, h'.1 s' rfl])
      exact ⟨by rw [(List.cons.inj e).2], _, z⟩
  obtain ⟨rfl, b, hb, hb'⟩ := seed
  obtain ⟨l1, b, hb, hb'⟩ := varint_prefix _ _ hb hb'
  obtain ⟨rfl, hb, hb'⟩ := same_of_prefix hb hb' l1
  obtain ⟨rfl, hb, hb'⟩ := same_of_prefix hb hb' (h.2.2.1.trans h'.2.2.1.symm)
  obtain ⟨l2, b, hb, hb'⟩ := varint_prefix _ _ hb hb'
  rw [List.prefix_iff_eq_take.1 hb, List.prefix_iff_eq_take.1 hb', ← l2]

/-- No encoding of a certificate within the bounds begins another one. -/
theorem first_of {n : ℕ} {c : Cert} {b : Bytes} (h : c.Fits n) (hb : c.bytes <+: b) : first n b = some c := by
  have e : ∃ c : Cert, c.Fits n ∧ c.bytes <+: b := ⟨c, h, hb⟩
  rw [first, dif_pos e, cert_prefix e.choose_spec.1 h e.choose_spec.2 hb]

end Refine.ChainFields

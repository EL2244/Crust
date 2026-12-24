import Proof.Malleability
/-! The description of a check and what its argument presents are functions of the transaction. -/
namespace Upgrade.Sharing.Witness

theorem describes_unique {tx i} {d d' : Desc} (h : Describes d tx i) (h' : Describes d' tx i) (k : d.kind = d'.kind)
    (c : d.codesep = d'.codesep) : d = d' := by
  obtain ⟨κ, v, l, ins, outs, ax, lv, sc, cs⟩ := d
  obtain ⟨κ', v', l', ins', outs', ax', lv', sc', cs'⟩ := d'
  obtain ⟨⟨-, a, n, s⟩, rfl, rfl, x, e, f, o, t, p⟩ := h
  obtain ⟨⟨-, a', n', s'⟩, rfl, rfl, x', e', f', o', t', p'⟩ := h'
  cases k; cases c; cases e.symm.trans e'
  simp only at a a' n n' s s' f f' o o' t t' p p'
  obtain ⟨q, rfl, r⟩ : _ ∧ lv = lv' ∧ sc.1 = sc'.1 := by simpa using p.symm.trans p'
  obtain rfl := Option.map_injective Subtype.val_injective q
  obtain rfl := Subtype.ext r
  obtain rfl : ins = ins' := by
    rcases ins with y | y <;> rcases ins' with y' | y' <;> simp at a a' f f' ⊢
    · exact Prod.ext (f.1.trans f'.1.symm) (Fin.ext (f.2.trans f'.2.symm))
    · exact a' a
    · exact a a'
    · exact f.trans f'.symm
  obtain rfl : outs = outs' := by
    have : (κ &&& 3).toNat ≤ 3 := by rw [UInt8.toNat_and]; exact Nat.and_le_right
    have : κ &&& 3 < 2 ∨ κ &&& 3 = 2 ∨ κ &&& 3 = 3 := by
      simp only [UInt8.lt_iff_toNat_lt, ← UInt8.toNat_inj]
      simp only [UInt8.toNat_ofNat]; omega
    rcases this with c | c | c
    · rw [o c, o' c]
    · rw [n c, n' c]
    · obtain ⟨y, rfl⟩ := List.length_eq_one_iff.1 (s c)
      obtain ⟨y', rfl⟩ := List.length_eq_one_iff.1 (s' c)
      simpa using (t c).trans (t' c).symm
  rfl

theorem var_sizes (s : Str) : (s.1.length = 252 → var s = 252 :: s.1) ∧ (s.1.length = 253 → var s = [253, 253, 0] ++ s.1) ∧
    (s.1.length = 2 ^ 16 - 1 → var s = [253, 255, 255] ++ s.1) ∧ (s.1.length = 2 ^ 16 → var s = [254, 0, 0, 1, 0] ++ s.1) ∧
    (s.1.length = 2 ^ 32 - 1 → var s = [254, 255, 255, 255, 255] ++ s.1) ∧
    (s.1.length = 2 ^ 32 → var s = [255, 0, 0, 0, 0, 1, 0, 0, 0] ++ s.1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> simp only [var, h] <;> rfl

theorem opens_unique {e ρ ρ' r r'} (h : Opens e ρ r) (h' : Opens e ρ' r') : ρ = ρ' := by
  obtain ⟨K, L, σ⟩ := ρ
  obtain ⟨K', L', σ'⟩ := ρ'
  obtain ⟨a, b, k, -, -, rfl⟩ := h
  obtain ⟨a', b', k', -, -, e⟩ := h'
  simp only [Record.bytes, List.append_assoc, List.cons_append, List.cons.injEq] at e
  obtain ⟨rfl, e₁⟩ := fixed_free _ _ _ _ e.2
  obtain ⟨n, e₂⟩ := le_free (w := 1) a a' e₁
  have len : ∀ L : List Digest, (L.flatMap (·.1)).length = 32 * L.length := fun L => by
    induction L with
    | nil => rfl
    | cons x L ih => simp only [List.flatMap_cons, List.length_append, ih, x.2, List.length_cons]; omega
  obtain ⟨f, e₃⟩ := List.append_inj e₂ (by rw [len, len, n])
  obtain ⟨m, e₄⟩ := le_free (w := 2) b b' e₃
  rw [fixed_flatMap f, (List.append_inj e₄ m).1]

theorem presents_unique {tx arg p p'} (h : Presents tx arg p) (h' : Presents tx arg p') : p = p' := by
  obtain _ | ⟨k, s⟩ := arg
  · cases p <;> exact h.elim
  have hd : ∀ {ρ r}, Opens (k :: s) ρ r → flags k = record := fun o => by
    obtain ⟨κ, u, v⟩ := o.head; cases u; exact v
  rcases p with σ | ρ <;> rcases p' with σ' | ρ'
  · rw [h.2, h'.2]
  · rcases h' with o | o
    exacts [absurd (h.1.symm.trans (hd o)) (by decide), absurd (h.1.symm.trans o.1) (by decide)]
  · rcases h with o | o
    exacts [absurd (h'.1.symm.trans (hd o)) (by decide), absurd (h'.1.symm.trans o.1) (by decide)]
  · rcases h with o | ⟨f, -, e, m, r, o⟩ <;> rcases h' with o' | ⟨f', -, e', m', r', o'⟩
    · rw [opens_unique o o']
    · exact absurd ((hd o).symm.trans f') (by decide)
    · exact absurd ((hd o').symm.trans f) (by decide)
    · cases m.symm.trans m'; rw [opens_unique o o']

instance : DecidablePred Allowed := fun _ => inferInstanceAs (Decidable (_ ∧ _))

/-- The types are Taproot's seven, each with no flag or with one. -/
theorem allowed_types : (List.ofFn fun k : Fin 256 => k.val).filter (fun k => Allowed (.ofNat k)) =
    [0, 1, 2, 3, 0x10, 0x11, 0x12, 0x13, 0x20, 0x21, 0x22, 0x23, 0x81, 0x82, 0x83, 0x91, 0x92, 0x93, 0xa1, 0xa2, 0xa3] := by
  decide +kernel

/-- Script paths with and without an annex lose the parity bit, and spends by the key path have no script. -/
theorem parts_samples : [[[7], [0xc1]], [[7], [0x51]], [[7], [0xc3], [0x50, 1]], [[7], [0x50]], [[7]]].map parts =
    [some (none, 0xc0, [7]), some (none, 0x50, [7]), some (some [0x50, 1], 0xc2, [7]), none, none] := by decide +kernel

/-- The description that a validator computes. -/
def describe (tx : Tx) (i : ℕ) (kind : UInt8) (codesep : Fixed 4) : Option Desc :=
  tx.ins[i]?.bind fun x => (parts x.witness).bind fun (a, v, s) =>
    if h : i < 2 ^ 32 ∧ s.length < 2 ^ 64 ∧ (a.getD []).length < 2 ^ 64 ∧ Allowed kind ∧ (kind &&& 3 = 3 → i < tx.outs.length)
    then some ⟨kind, tx.version, tx.locktime,
      if kind &&& 0x80 = 0 then .inl (tx.ins.map (·.toPrevout), ⟨i, h.1⟩) else .inr x.toPrevout,
      if kind &&& 3 < 2 then tx.outs else if kind &&& 3 = 3 then tx.outs[i]?.toList else [],
      a.map fun _ => ⟨a.getD [], h.2.2.1⟩, v, ⟨s, h.2.1⟩, codesep⟩ else none

theorem describe_sound {tx i k c d} (h : describe tx i k c = some d) : Describes d tx i := by
  simp only [describe, Option.bind_eq_some_iff] at h
  obtain ⟨x, e, ⟨a, v, s⟩, p, h⟩ := h
  simp only at h
  split_ifs at h with g <;> cases h <;>
    refine ⟨⟨g.2.2.2.1, by simp [*], ?_, ?_⟩, rfl, rfl, x, e, by simp, ?_, ?_, by cases a <;> simpa using p⟩ <;>
    intro c <;> simp_all

/-- A hash function given by a table. -/
def lookup (t : List (Bytes × Digest)) (x : Bytes) : Digest := (t.lookup x).getD ⟨le 32 0, le_length ..⟩

end Upgrade.Sharing.Witness

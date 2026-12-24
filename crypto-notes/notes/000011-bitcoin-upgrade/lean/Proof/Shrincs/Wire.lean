import Proof.Shrincs.Fors
/-! The verifier on bytes accepts exactly the encodings of what the family's verifier accepts, and each has one. -/
open Classical
namespace Upgrade.Shrincs.Reference
open ManyKeys Scheme
variable {n tries : ℕ} (H : ∀ i : (scheme n tries).In, (scheme n tries).Out i)

theorem index_lt (p : KF) : p.1.2.val < 256 ^ leafIndexSize (255 - p.1.1) := by
  rw [show 256 = 2 ^ 8 by rfl, ← pow_mul, leafIndexSize]
  rcases le_total (255 - p.1.1.val) 64 with h | h
  · exact p.2.trans_le (Nat.pow_le_pow_right (by omega) (by omega))
  · exact p.1.2.2.trans_le (Nat.pow_le_pow_right (by omega) (by omega))

theorem verify_cons (pk m) (p : KF) (t s) (hs : s = 16 + leafIndexSize (255 - p.1.1))
    (e : p.1.2.val = fromBytes ((t.take s).drop 16)) :
    shrincsVerify H m (p.1.1.castSucc :: t) pk = true ↔ t.length = s + 2 + 512 + 16 * (255 - p.1.1) ∧
      fxmssPubkeyFromSig H (fromBytes ((t.drop s).take 2)) (word (t.drop (s + 2)))
        (H (.hashF (word t 0) p ((scheme n tries).bind .hashF pk m))) p = some pk.2 := by
  obtain ⟨⟨z, i, h1⟩, h2⟩ := p
  subst hs
  dsimp only at e h2
  subst e
  rw [shrincsVerify, dite_eq_left (by exact z.2)]
  dsimp only
  rw [dite_eq_left (by exact ⟨h1, h2⟩)]
  exact decide_eq_true_iff

theorem verify_stateful (pk m) (p : KF) (r : Word) (c : Fin (2 ^ 16)) (x : List Word) :
    shrincsVerify H m (encode (n := n) (tries := tries) (.stateful p r (some c, x))) pk = true ↔
      x.length = 32 + (255 - p.1.1) ∧ fxmssPubkeyFromSig H c (x.getD · 0)
        (H (.hashF r p ((scheme n tries).bind .hashF pk m))) p = some pk.2 := by
  have hi := index_lt p
  simp only [encode, List.cons_append, Option.elim_some]
  generalize hs : leafIndexSize _ = s at *
  have l : (toBytes r 16 ++ toBytes p.1.2 s).length = 16 + s := by simp
  rw [verify_cons H pk m p _ (16 + s) (by rw [hs]) (by
    rw [List.append_assoc, List.take_left' l, List.drop_left' (by simp), from_to, Nat.mod_eq_of_lt hi])]
  rw [List.drop_left' (i := 16 + s + 2) (by simp; omega), List.append_assoc, List.drop_left' l, List.take_left' (by simp), from_to,
    Nat.mod_eq_of_lt (b := 256 ^ 2) c.2, List.append_assoc (toBytes r 16), word_zero, funext (word_bytes x)]
  exact and_congr (by simp; omega) .rfl

theorem chunks : ∀ (m) (x : List Word), x.length = 44 * m → ∃ ls : List (scheme n tries).Layer,
    ls.length = m ∧ (∀ L ∈ ls, L.1 = none ∧ L.2.length = 44) ∧ ls.flatMap (·.2) = x
  | 0, x, h => ⟨[], rfl, by simp, (List.length_eq_zero_iff.1 h).symm⟩
  | m + 1, x, h => by
    obtain ⟨ls, a, b, c⟩ := chunks m (x.drop 44) (by simp; omega)
    exact ⟨(none, x.take 44) :: ls, by simp [a], List.forall_mem_cons.2 ⟨⟨rfl, by simp; omega⟩, b⟩, by simp [c]⟩
theorem chunks_inj : ∀ (ls ls' : List (scheme n tries).Layer), ls.length = ls'.length →
    (∀ L ∈ ls, L.1 = none ∧ L.2.length = 44) → (∀ L ∈ ls', L.1 = none ∧ L.2.length = 44) →
    ls.flatMap (·.2) = ls'.flatMap (·.2) → ls = ls'
  | [], [], _, _, _, _ => rfl
  | L :: ls, L' :: ls', l, a, b, e => by
    obtain ⟨a1, a⟩ := List.forall_mem_cons.1 a; obtain ⟨b1, b⟩ := List.forall_mem_cons.1 b
    obtain ⟨e1, e⟩ := List.append_inj e (a1.2.trans b1.2.symm)
    rw [chunks_inj ls ls' (by simpa using l) a b e, Prod.ext (a1.1.trans b1.1.symm) e1]

theorem verify_iff (pk m b) : shrincsVerify H m b pk = true ↔ ∃ σ, encode σ = b ∧ verifyP H pk m σ = true := by
  constructor
  · intro h
    obtain _ | ⟨z, t⟩ := b
    · cases h
    by_cases hz : z.val < 255
    · have h0 := h
      simp only [shrincsVerify, hz, dite_true] at h
      split_ifs at h with hi
      simp only [Bool.decide_and, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨l, -⟩ := h
      generalize hs : leafIndexSize (255 - z.val) = s at *
      obtain ⟨x, hx⟩ := exists_bytes (32 + (255 - z)) (t.drop (16 + s + 2)) (by simp; omega)
      have c := fromBytes_lt ((t.drop (16 + s)).take 2)
      rw [show ((t.drop (16 + s)).take 2).length = 2 by simp; omega] at c
      have e : encode (n := n) (tries := tries) (.stateful ⟨(⟨z, hz⟩, ⟨_, hi.1⟩), hi.2⟩ (word t 0) (some ⟨_, c⟩, x)) = z :: t := by
        have a := to_from ((t.take (16 + s)).drop 16)
        have b := to_from ((t.drop (16 + s)).take 2)
        rw [show ((t.take (16 + s)).drop 16).length = s by simp; omega] at a
        rw [show ((t.drop (16 + s)).take 2).length = 2 by simp; omega] at b
        simp only [encode, Option.elim_some, hs, a, b, hx, toBytes_word t (by omega), List.cons_append]
        congr 1
        rw [show t.drop (16 + s + 2) = (t.drop (16 + s)).drop 2 from List.drop_drop.symm, List.append_assoc, List.take_append_drop,
          show t.take 16 = (t.take (16 + s)).take 16 by simp [List.take_take], List.take_append_drop, List.take_append_drop]
      refine ⟨_, e, @decide_eq_true _ (_) ((layer_inr H _ _ _ _).2 ⟨_, rfl, ?_⟩)⟩
      exact (verify_stateful H pk m _ _ _ _).1 (e ▸ h0)
    · obtain rfl : z = 255 := Fin.ext (by omega)
      replace h : slhDsaVerify H m t pk = true := h
      have l : t.length = 5776 := by simp only [slhDsaVerify_eq, verifyWords, Bool.decide_and, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1
      obtain ⟨x, rfl⟩ := exists_bytes 361 t l
      obtain _ | ⟨r, x⟩ := x
      · cases l
      simp only [length_bytes, List.length_cons] at l
      obtain ⟨ls, a, b, c⟩ := chunks (n := n) (tries := tries) 5 (x.drop 140) (by simp; omega)
      have e : r :: x.take 140 ++ ls.flatMap (·.2) = r :: x := by simp [c]
      exact ⟨.stateless r (x.take 140) ls, by rw [encode, e], (stateless_iff H ..).2 ⟨by simp; omega, a, b, e ▸ h⟩⟩
  · rintro ⟨⟨r, o, ls⟩ | ⟨p, r, c, x⟩, rfl, h⟩
    · exact ((stateless_iff H ..).1 h).2.2.2
    · obtain ⟨c, rfl, h⟩ := (layer_inr H _ _ _ _).1 (@of_decide_eq_true _ (_) h)
      exact (verify_stateful H ..).2 h

theorem encode_unique {pk pk' m m' σ σ'} (h : verifyP H pk m σ = true) (h' : verifyP H pk' m' σ' = true)
    (e : encode σ = encode σ') : σ = σ' := by
  rcases σ with ⟨r, o, ls⟩ | ⟨⟨⟨z, i⟩, p⟩, r, c, x⟩ <;> rcases σ' with ⟨r', o', ls'⟩ | ⟨⟨⟨z', i'⟩, p'⟩, r', c', x'⟩ <;>
    simp only [encode, List.cons_append, List.cons.injEq] at e
  · obtain ⟨a, b, c, -⟩ := (stateless_iff H ..).1 h
    obtain ⟨a', b', c', -⟩ := (stateless_iff H ..).1 h'
    obtain ⟨rfl, f⟩ := List.cons.inj (bytes_inj e.2)
    obtain ⟨rfl, g⟩ := List.append_inj f (a.trans a'.symm)
    rw [chunks_inj _ _ (b.trans b'.symm) c c' g]
  · exact absurd e.1.symm (Fin.castSucc_ne_last _)
  · exact absurd e.1 (Fin.castSucc_ne_last _)
  · obtain ⟨c, rfl, -⟩ := (layer_inr H _ _ _ _).1 (@of_decide_eq_true _ (_) h)
    obtain ⟨c', rfl, -⟩ := (layer_inr H _ _ _ _).1 (@of_decide_eq_true _ (_) h')
    obtain rfl := Fin.castSucc_injective _ e.1
    obtain ⟨e, e4⟩ := List.append_inj e.2 (by simp)
    obtain ⟨e, e3⟩ := List.append_inj e (by simp)
    obtain ⟨e1, e2⟩ := List.append_inj e (by simp)
    obtain rfl := Fin.ext (toBytes_inj r.2 r'.2 e1)
    obtain rfl := Fin.ext (toBytes_inj (index_lt ⟨_, p⟩) (index_lt ⟨_, p'⟩) e2)
    obtain rfl := Fin.ext (toBytes_inj c.2 c'.2 e3)
    rw [bytes_inj e4]

end Upgrade.Shrincs.Reference

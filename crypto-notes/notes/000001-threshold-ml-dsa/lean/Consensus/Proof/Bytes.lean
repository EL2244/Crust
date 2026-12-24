import Consensus.Statement.Format
/-! Injectivity of the encodings. -/
namespace Consensus
open Common

theorem length_be (k n : ℕ) : (be k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [be, ih]

theorem be_inj : ∀ (k n m : ℕ), n < 256 ^ k → m < 256 ^ k → be k n = be k m → n = m
  | 0, n, m, hn, hm, _ => by simp at hn hm; omega
  | k + 1, n, m, hn, hm, h => by
    simp only [be] at h
    have hl := List.append_inj h (by simp [length_be])
    have h1 := be_inj k (n / 256) (m / 256) (by rw [pow_succ] at hn; omega) (by rw [pow_succ] at hm; omega) hl.1
    have h2 : (Fin.ofNat 256 n : Fin 256) = Fin.ofNat 256 m := by simpa using hl.2
    simp [Fin.ext_iff] at h2
    omega

theorem Header.input_inj {h h' : Header} (e : h.input = h'.input) : h = h' := by
  obtain ⟨a, b, c, d, x⟩ := h
  obtain ⟨a', b', c', d', x'⟩ := h'
  simp only [Header.input, List.append_assoc] at e
  obtain ⟨e1, e⟩ := List.append_inj e (by simp [length_be])
  obtain ⟨e2, e⟩ := List.append_inj e (by simp [b.2, b'.2])
  obtain ⟨e3, e⟩ := List.append_inj e (by simp [c.2, c'.2])
  obtain ⟨e4, e5⟩ := List.append_inj e (by simp [d.2, d'.2])
  have := be_inj 8 a a' (by have := a.2; norm_num at this ⊢; omega) (by have := a'.2; norm_num at this ⊢; omega) e1
  simp only [Header.mk.injEq]
  exact ⟨Fin.ext this, List.Vector.ext_iff.2 (fun i => by simp [List.Vector.get, e2]) , List.Vector.ext_iff.2 (fun i => by simp [List.Vector.get, e3]),
    List.Vector.ext_iff.2 (fun i => by simp [List.Vector.get, e4]), List.Vector.ext_iff.2 (fun i => by simp [List.Vector.get, e5])⟩


theorem flatMap_chunks_inj {K K' : Committee} {k : ℕ} (hK : ∀ m ∈ K, m.key.length = k) (hK' : ∀ m ∈ K', m.key.length = k)
    (hl : K.length = K'.length) (e : K.flatMap (fun m => m.id.1 ++ m.key) = K'.flatMap fun m => m.id.1 ++ m.key) :
    K = K' := by
  induction K generalizing K' with
  | nil => cases K' <;> simp_all
  | cons a K ih =>
    cases K' with
    | nil => simp at hl
    | cons b K' =>
      simp only [List.flatMap_cons, List.append_assoc] at e
      obtain ⟨e1, e'⟩ := List.append_inj e (by simp [a.id.2, b.id.2])
      obtain ⟨e2, e''⟩ := List.append_inj e' (by simp [hK a (by simp), hK' b (by simp)])
      have hab : a = b := by
        obtain ⟨⟨ai, ha⟩, ak⟩ := a; obtain ⟨⟨bi, hb⟩, bk⟩ := b
        simp_all
      subst hab
      simp only [List.cons.injEq, true_and]
      exact ih (fun m hm => hK m (by simp [hm])) (fun m hm => hK' m (by simp [hm])) (by simpa using hl) e''

theorem Committee.input_inj {K K' : Committee} {k : ℕ} (hK : ∀ m ∈ K, m.key.length = k)
    (hK' : ∀ m ∈ K', m.key.length = k) (hn : K.length ≤ 1024) (hn' : K'.length ≤ 1024) (e : K.input = K'.input) :
    K = K' := by
  simp only [Committee.input] at e
  obtain ⟨e1, e2⟩ := List.append_inj e (by simp [length_be])
  have := be_inj 2 _ _ (by norm_num; omega) (by norm_num; omega) e1
  exact flatMap_chunks_inj hK hK' this e2

theorem Subject.body_inj {s s' : Subject} (e : s.body = s'.body) : s = s' := by
  have b8 : ∀ x y : U64, be 8 x = be 8 y → x = y := fun x y h =>
    Fin.ext (be_inj 8 x y (by have := x.2; norm_num at this ⊢; omega) (by have := y.2; norm_num at this ⊢; omega) h)
  have prop : ∀ p p' : Proposal, be 8 p.epoch ++ be 8 p.view ++ be 8 p.parent ++ p.payload =
      be 8 p'.epoch ++ be 8 p'.view ++ be 8 p'.parent ++ p'.payload → p = p' := by
    rintro ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ e
    simp only [List.append_assoc] at e
    obtain ⟨e1, e⟩ := List.append_inj e (by simp [length_be])
    obtain ⟨e2, e⟩ := List.append_inj e (by simp [length_be])
    obtain ⟨e3, e4⟩ := List.append_inj e (by simp [length_be])
    simp [b8 _ _ e1, b8 _ _ e2, b8 _ _ e3, e4]
  have hk := congrArg List.head? e
  cases s <;> cases s' <;> simp only [Subject.body, List.cons_append, List.head?_cons, Option.some.injEq] at hk e <;>
    first | exact absurd hk (by decide) | simp only [List.cons.injEq, true_and] at e
  · simp [prop _ _ e]
  · obtain ⟨e1, e2⟩ := List.append_inj e (by simp [length_be])
    simp [b8 _ _ e1, b8 _ _ e2]
  · simp [prop _ _ e]
  · obtain ⟨e1, e2⟩ := List.append_inj e (by simp [length_be])
    simp [b8 _ _ e1, e2]

variable (S : Suite)
/-- Equal messages of two members give one domain, one index and one subject. -/
theorem message_inj {T T' : Term} {j j' : ℕ} {s s' : Subject} (hj : j < 2 ^ 32) (hj' : j' < 2 ^ 32)
    (e : message S T j s = message S T' j' s') : T.domain S = T'.domain S ∧ j = j' ∧ s = s' := by
  simp only [message, List.cons.injEq, true_and, List.append_assoc, List.append_cancel_left_eq] at e
  obtain ⟨e1, e⟩ := List.append_inj e (by simp [(T.domain S).2, (T'.domain S).2])
  obtain ⟨e2, e3⟩ := List.append_inj e (by simp [length_be])
  exact ⟨List.Vector.ext_iff.2 (fun i => by simp [List.Vector.get, e1]), be_inj 4 j j' (by norm_num; omega)
    (by norm_num; omega) e2, Subject.body_inj e3⟩


/-- Every message of a vote or an attestation has the shape that the call other refuses. -/
theorem message_shaped (T : Term) (j : ℕ) (s : Subject) : VoteShaped (message S T j s) := by
  have h1 : (ascii "simplex-lists").length = 13 := by decide
  refine ⟨by simp [message, h1], ?_⟩
  have e : (message S T j s)[67]? = s.body[0]? := by
    simp only [message, List.getElem?_cons_succ, List.append_assoc]
    rw [List.getElem?_append_right (by omega), h1, List.getElem?_append_right (by simp), (T.domain S).2,
      List.getElem?_append_right (by simp [length_be])]
    simp [length_be]
  rw [e]
  cases s <;> simp [Subject.body]

end Consensus

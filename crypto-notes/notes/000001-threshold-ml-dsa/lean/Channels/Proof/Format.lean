import Channels.Statement.Game
/-! The framing is injective, the labels are no suffixes of one another, and a body fixes its fields. -/
namespace Channels
open Common Consensus

theorem ofNat_inj {a b : ℕ} (ha : a < 256) (hb : b < 256) (e : (Fin.ofNat 256 a) = Fin.ofNat 256 b) : a = b := by
  have := congrArg Fin.val e
  simp only [Fin.ofNat] at this
  omega

theorem varint_inj : ∀ (a b : ℕ) (x y : Bytes), varint a ++ x = varint b ++ y → a = b ∧ x = y := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro b x y e
    rw [varint, varint.eq_def b] at e
    by_cases ha : a < 128 <;> by_cases hb : b < 128 <;>
      simp only [ha, hb, if_true, if_false, List.cons_append, List.nil_append, List.cons.injEq] at e
    · exact ⟨ofNat_inj (by omega) (by omega) e.1, e.2⟩
    · have := ofNat_inj (by omega) (by omega) e.1; omega
    · have := ofNat_inj (by omega) (by omega) e.1; omega
    · have h1 := ofNat_inj (by omega) (by omega) e.1
      obtain ⟨h2, h3⟩ := ih (a / 128) (by omega) _ _ _ e.2
      exact ⟨by omega, h3⟩

theorem frame_inj {ns ns' m m' : Bytes} (e : frame ns m = frame ns' m') : ns = ns' ∧ m = m' := by
  simp only [frame, List.cons.injEq, true_and, List.append_assoc] at e
  obtain ⟨h1, h2⟩ := varint_inj _ _ _ _ e
  exact List.append_inj h2 h1

theorem labels_apart {ns ns' : Bytes} : ns ++ listenerLabel ≠ ns' ++ dialerLabel := by
  intro e
  have h : dialerLabel <:+ listenerLabel :=
    List.suffix_of_suffix_length_le (l₃ := ns ++ listenerLabel) (e ▸ List.suffix_append _ _) (List.suffix_append _ _)
      (by decide)
  revert h
  decide

theorem body_inj {a b c d a' b' c' d' : Bytes} (h : a.length = b.length) (h' : a'.length = b'.length)
    (hc : c.length = c'.length) (hd : d.length = d'.length) (e : a ++ b ++ c ++ d = a' ++ b' ++ c' ++ d') :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  obtain ⟨e1, e2⟩ := List.append_inj' e hd
  obtain ⟨e3, e4⟩ := List.append_inj' e1 hc
  have hl := congrArg List.length e3
  simp only [List.length_append] at hl
  obtain ⟨e5, e6⟩ := List.append_inj e3 (by omega)
  exact ⟨e5, e6, e4, e2⟩

/-- A dialer and a listener that form one signed string agree on all fields. -/
theorem signed_inj {s t : Session} {label ct ct' : Bytes} (hs : s.dialer = true) (ht : t.dialer = false)
    (ls : s.peer.length = s.me.length) (lt : t.peer.length = t.me.length) (le : s.ek.length = t.ek.length)
    (lc : ct.length = ct'.length) (e : s.signed label ct = t.signed label ct') :
    s.ns = t.ns ∧ s.me = t.peer ∧ s.peer = t.me ∧ s.ek = t.ek ∧ ct = ct' := by
  obtain ⟨e1, e2⟩ := frame_inj e
  simp only [Session.body, hs, ht, if_true, Bool.false_eq_true, if_false] at e2
  obtain ⟨a, b, c, d⟩ := body_inj ls lt.symm le lc e2
  exact ⟨List.append_cancel_right e1, b, a, c, d⟩

end Channels

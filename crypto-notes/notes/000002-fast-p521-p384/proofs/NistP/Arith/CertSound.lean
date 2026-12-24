import NistP.Arith.CertData
import NistP.Arith.Sound
import NistP.Arith.Link
/-! # What an accepted certificate proves -/
namespace NistP.Arith
open Isa

theorem Cert.holds {c : Cert} {m i o calls f t} (h : c.check m i o calls f t = true) (F : Calls)
    (hc : ∀ e ∈ calls, e.2.Holds (F.fn e.1) (F.pre e.1)) : Spec.Holds ⟨m, i, o, c.prog⟩ (f.eval F) (f.Pre F) := by
  simp only [Cert.check, Bool.and_eq_true] at h
  exact check_sound F _ calls f _ _ hc h.1.1

/-- STATUS: an accepted certificate shows that the word function keeps the stated ranges and computes the chain
of formulas on residues. -/
theorem Cert.refines {c : Cert} {m i o calls f t} (h : c.check m i o calls f t = true) (F : Calls)
    (hc : ∀ e ∈ calls, e.2.Holds (F.fn e.1) (F.pre e.1)) : Refines m i o (f.eval F) (f.Pre F) t.eval := by
  have h1 := Cert.holds h F hc
  simp only [Cert.check, Bool.and_eq_true, beq_iff_eq] at h
  exact h1.refines_chain h.2 h.1.2

theorem Cert.holds_words {c : Cert} {m i o calls f} (h : c.checkWords m i o calls f = true) (F : Calls)
    (hc : ∀ e ∈ calls, e.2.Holds (F.fn e.1) (F.pre e.1)) : Spec.Holds ⟨m, i, o, c.prog⟩ (f.eval F) (f.Pre F) :=
  check_sound F _ calls f _ _ hc h

theorem Cert.refinesIf {c : Cert} {m i o A calls f t} (h : c.checkIf m i o A calls f t = true) (F : Calls)
    (hc : ∀ e ∈ calls, e.2.Holds (F.fn e.1) (F.pre e.1)) (x : List W) (hx : i.InRange x)
    (hA : ∀ e ∈ A, dec e.2.lo (f.nodes F.fn x e.1) ≤ e.2.hi) :
    f.Pre F x ∧ o.InRange (f.eval F x) ∧ o.res m (f.eval F x) = t.eval (i.res m x) := by
  simp only [Cert.checkIf, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨h1, h2, h3⟩ := checkIf_sound F _ A calls f _ _ hc h.1.1 x hx hA
  refine ⟨h1, h2, Eq.trans ?_ (slpEquiv_sound h.2 (ZMod.natCast_self _) _ ((Side.length_res ..).trans h.1.2))⟩
  rw [Side.res, h3.cast]
  exact (SlpHom.ofRingHom (Int.castRingHom (ZMod m))).slp _ _

theorem Spec.Holds.of_eq {s : Spec} {f g : List W → List W} {P Q : List W → Prop} (h : s.Holds f P)
    (e : ∀ x, g x = f x) (p : ∀ x, P x → Q x) : s.Holds g Q := by
  intro x hx
  rw [e x]
  exact ⟨p x (h x hx).1, (h x hx).2⟩

/-- Function number `i` of `F` is `f`. -/
def Exact (F : Calls) (i : Nat) (f : Fn) : Prop := ∀ x, F.fn i x = f.eval F x ∧ (F.pre i x ↔ f.Pre F x)

theorem Spec.Holds.exact {s : Spec} {F : Calls} {i : Nat} {f : Fn} (h : s.Holds (f.eval F) (f.Pre F))
    (e : Exact F i f) : s.Holds (F.fn i) (F.pre i) :=
  h.of_eq (fun x => (e x).1) fun x => (e x).2.2

theorem calls_nil {F : Calls} : ∀ e ∈ ([] : List (Nat × Spec)), e.2.Holds (F.fn e.1) (F.pre e.1) :=
  fun _ h => nomatch h

theorem calls_cons {F : Calls} {i : Nat} {s : Spec} {l : List (Nat × Spec)} (h : s.Holds (F.fn i) (F.pre i))
    (t : ∀ e ∈ l, e.2.Holds (F.fn e.1) (F.pre e.1)) : ∀ e ∈ (i, s) :: l, e.2.Holds (F.fn e.1) (F.pre e.1) := by
  intro e he
  rcases List.mem_cons.1 he with rfl | he
  · exact h
  · exact t e he

end NistP.Arith

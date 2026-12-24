import NistP.Small.Check.ExtraMultiples
import NistP.Small.Extra.Calls
import NistP.Small.Extra.Verifying
/-! # verify_multiples over the assembly (statement) -/
namespace NistP.Small.Extra
open Classical Isa NistP.Word Isa.Word NistP.Edge NistP.Edge.Sym Text Expect
open NistP.SmallBase.Trace (Atoms)
variable [rt : Routines] {C : Curve} {D : Dump} {X : Format C.p}

/-- With c multiples and a digest of n bytes, the status is 0 exactly for valid signatures. -/
def Verifies (C : Curve) (D : Dump) (R : C.S) (X : Format C.p) (P : Program) (c n : ℕ) : Prop :=
  ∀ ι m h r s, m.length = c → Given C D.consts ι 11 n m h r s → Answers C D R X P (multiplesForm D c n) (multiplesGiven D c n) ι (· = [[if Accepts C 11 m h r s then 0 else 1]])

def multiplesTrees (K : Consts) (c n : ℕ) : Trees := ⟨fun _ => fun S => verifyMultiples S K c n, fun _ => fun H => verifyMultiples_map K H c n, rfl, fun _ _ => rfl⟩

omit rt in
theorem Given.congr {K ι ι' a n m h r s} (few : (K.shape 0).count < 50) (e : ∀ i < rawBase, ι' i = ι i) (I : Given C K ι a n m h r s) : Given C K ι' a n m h r s := by
  have z (i) (hi : i < 1000) : ι' i = ι i := e i (by unfold rawBase; omega)
  have l : m.length ≤ 6 := by have := I.count; split_ifs at this <;> simp at this <;> omega
  obtain ⟨t, a, b⟩ := I.tables
  exact ⟨I.count, fun j hj => by rw [z, z]; exact I.points j hj; all_goals (split <;> omega), z 2 (by decide) ▸ I.digest, z 5 (by decide) ▸ z 6 (by decide) ▸ I.numbers,
    ⟨t, a, fun j hj => by beta_reduce; rw [z, z]; exact b j hj; all_goals omega⟩, I.right⟩

/-- STATUS: if the checks on paths pass, verify_multiples over the assembly answers as the specification says. -/
theorem verifies {R : ℕ} (ok : D.Ok C R) (far : D.consts.Far C) (bits : C.bits = 384 ∨ C.bits = 521) (root : Rooted C) {P T aids jobs lanes le r A} {K : Key} {means inl laws known fine late c n setting} (hl : le = X.le)
    (hb : ∀ F, SmallBase.Words.Modulus.Gives F T → Text.Part F T.length aids → ∀ e ∈ lanes, Small.Means (Seam.flat X D.form.limbs) (ideal C R) (F.fn e.1) e.2.1 e.2.2)
    (U : Units P T jobs) (hr : T.length + aids.length = r) (wf : wfTable 0 (T ++ aids.map some) = true) (L : Lawful (T ++ aids.map some) lanes means inl laws)
    (S : Stocked (K.consts false) A known) (e : bitsAny A.look (Expect.fine A.sig) 0 = fine ∧ (multiplesTrees (K.consts false) c n).bt A false = late)
    (h : (ready D P K (multiplesForm D c n).runs r && (D.comb 0).shape.count < 50) = true)
    (v : Covered inl P rules (taken setting (jobs.map (·.sum) ++ outsides D (multiplesForm D c n).runs r)) (multiplesForm D c n).entry late.paths
      (context A le means laws (keyed (infos D (multiplesForm D c n).runs r)) known) (multiplesGiven D c n) (aims 0 fine true [] late late)) : Verifies C D R X P c n := fun ι m h' r' s l I => by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have kk : D.consts = K.consts false := by
    have := h.1; simp only [ready, Bool.and_eq_true, decide_eq_true_eq] at this; rw [← this.1.2, D.consts_key]
  have o := ok.of false
  refine covered (E := multiplesTrees (K.consts false) c n) hl hb U hr wf L S ⟨e.1, e.2, e.2⟩ h.1 v (fun ι' q => .inl ⟨_, ?_, rfl⟩) fun _ => ?_
  · exact kk ▸ l ▸ verifying_real o far bits root (ok.writable 2 (by decide)) (a := 11) (by decide) (I.congr h.2 q)
  · obtain ⟨⟨a, b⟩, c, d⟩ := I.numbers
    simp only [a, c, values, List.length_map, b, d, show D.form.size = C.bytes from o.size, and_self]

end NistP.Small.Extra

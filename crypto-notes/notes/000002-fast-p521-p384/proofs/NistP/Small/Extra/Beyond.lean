import NistP.Small.Extra.Text
import NistP.Small.Check.ExtraClaims
import NistP.Small.Check.ExtraMultiples
import NistP.Small.Check.ExtraDecompress
/-! # Calls that are refused before any run (statements) -/
namespace NistP.Small.Extra
open Isa NistP.Word Isa.Word NistP.Edge NistP.Edge.Sym Text

/-- check_claims on two claims, without a room -/
def claimsForm (D : Dump) : Form := let s := D.form.size
  ⟨"call15", "fastp_check_claims(&c, &e, &w, 0, claims, random, 2u)", [("claims", 12 * s, []), ("random", 32, [])], "own", 0, 0, 0, 0, [9]⟩
/-- sign8 with the length in word 70 of the input -/
def longForm (D : Dump) : Form := { form D 9 0 with text := "fastp_sign8(&c, &e, &w, own, d, k, digest, in[70])", runs := [9] }

/-- If the length is above 65, the n words of the output are zero and the status is 1. -/
def Zeros (P : Program) (G : Form) (n : ℕ) : Prop :=
  SmallBase.Words.ActsOn P G.entry (fun x => 65 < (x.getD 70 0).toNat) fun _ y => y = .replicate n 0 ++ [1]

def zeroing (n : ℕ) (ws : List Way) (_ : Unit) : Bool := ws.any fun w =>
  w.π == [true] && w.tests == [.lazy .ltu [⟨.c 65, 0, 64⟩] [⟨.n 70, 0, 64⟩] []] && Nat.blt 70 w.base && sameNodes (w.outs.drop 1) (.replicate n (.c 0) ++ [.c 1])

theorem zeros_of {P} {G : Form} {n} (c : Walks P rules [] G.entry (zeroing n)) : Zeros P G n := by
  obtain ⟨ws, _, w, c⟩ := c
  simp only [zeroing, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, sameNodes_iff, Nat.blt_eq] at c
  obtain ⟨v, hv, ⟨⟨e, t⟩, b⟩, o⟩ := c
  intro Y m args x ld I pw long
  let F : Calls := ⟨fun _ _ => [], fun _ _ => True⟩
  have g := (w v hv).good (F := F) (Y := Y) (fun _ _ => trivial) rules_ok (by simp)
  have k := g.tests.2 x
  have a : v.at F x 70 = x.getD 70 0 := Fn.nodes_in F v.fn x _ b
  rw [e, t] at k
  refine (g.follows m args x ld I pw fun z hz => ?_).mono fun _ m' ⟨a1, a2, y, ey, q⟩ => ⟨a1, a2, y, ey.symm.trans ?_, q⟩
  · rw [e] at hz
    cases h : v.fn.eval F x with
    | nil => simp [h] at hz
    | cons r l =>
      simp only [h, List.zip_cons_cons, List.zip_nil_right, List.mem_singleton, List.length_singleton, List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hz k
      have lt := (x.getD 70 0).isLt
      subst hz k
      simp only [den, Isa.Op.eval, W.ofBool, catEval, catNat, Atom.eval, a]
      generalize x.getD 70 0 = u at *
      simp [Nat.mod_eq_of_lt lt]; omega
  · rw [e, List.length_singleton, Fn.eval, ← List.map_drop, show v.fn.outs.drop 1 = _ from o]; simp [Atom.eval]

end NistP.Small.Extra

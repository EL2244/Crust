import Model.PE.CoreDefs
import Model.PE.Late
import Model.PE.Rounds
namespace E2E.PE
open Lean.Grind MM Fields Classical

class Plain (R : Par) : Prop where
  nb : R.kind ≠ .batch
theorem npk_of {R : Par} (h : R.kind ≠ .batch) : ¬ R.pk := fun x => h x.1
theorem Plain.np {R : Par} [P : Plain R] : ¬ R.pk := npk_of P.nb
theorem Plain.of_ne {R : Par} (h : R.kind ≠ .batch) : Plain R := ⟨h⟩
theorem Plain.of_kg {R : Par} (h : R.kind = .keygen) : Plain R := .of_ne (by rw [h]; decide)
theorem Plain.of_rs {R : Par} (h : R.kind = .reshare) : Plain R := .of_ne (by rw [h]; decide)
theorem Plain.of_ok {R : Par} (h : R.Ok) (p : ¬ R.pk) : Plain R := ⟨fun b => p ⟨b, (h.K_ok b).2⟩⟩
theorem two_ne_zero_L : (2 : FP) ≠ 0 := by decide +kernel

variable (R : Par) [P : Plain R]
theorem npk : ¬ R.pk := (npk_of P.nb)
theorem nbatch : ¬ R.kind = .batch := P.nb
theorem k_plain : R.k = R.lens.length + 1 := if_neg (npk_of P.nb)
theorem stop_plain (i : Id) : R.stop i = if R.kind = .reshare then (if i ∈ R.S then 4 else 5) else R.k + 7 := by
  unfold Par.stop; simp only [(npk_of P.nb), false_and, if_false]
theorem keeps_plain (i : Id) : R.keeps i ↔ R.kind ≠ .reshare ∨ i ∉ R.S := by
  unfold Par.keeps; simp only [(npk_of P.nb), false_and, not_false_eq_true, and_true]
theorem send_plain (v : View) (key : Vec) (i : Id) (tr : List Reply) :
    R.send v key i tr = if R.kind = .reshare then R.sendR v key i tr else R.sendKB v i tr := by
  unfold Par.send; simp only [(npk_of P.nb), if_false]
theorem test_plain (cs : List Common) (c : Common) : R.test cs c = if R.kind = .reshare then R.testR cs c else R.testKB cs c := by
  unfold Par.test; simp only [(npk_of P.nb), if_false]
theorem form_plain (i : Id) (r : Nat) (x : Reply) : R.Form i r x =
    (x.com.sum.Len (R.sumLen r) ∧ R.WordOk r x.com.word ∧ (∀ L, R.lst r = some L → ∀ j ∈ L.snd, (x.com.ents j).Len (L.len j)) ∧
    (r = 0 → ∀ j, (R.Sends false j i → (x.prv.plain j).Len (ndeal (R.cntP false) R.wd, ndeal (R.cntQ false) R.wd)) ∧
      (R.Sends true j i → (x.prv.kept j).Len (ndeal (R.cntP true) R.wd, ndeal (R.cntQ true) R.wd)))) := if_neg (npk_of P.nb)
theorem lst_one : R.lst 1 = some ⟨some .dealt, R.places, R.places, fun _ => (0, 0)⟩ := by
  unfold Par.lst; rw [if_neg (npk_of P.nb)]; rfl
theorem xsh_plain (ω : Om) (t : RunSt) (j : Id) : R.xsh ω t j = R.shP (R.viewAt ω t j) j (t.tr j) := if_neg (npk_of P.nb)
theorem prs_plain (cs : List Common) (a : Nat) : R.prs cs a = R.pair cs a := if_neg (npk_of P.nb)
theorem outAt_plain (ω : Om) (t : RunSt) (cs : List Common) (j : Id) :
    R.outAt ω t cs j = outOn R cs (shAtP R ω t j) (shAtQ R ω t j) := by
  have b := P.nb
  unfold Par.outAt outOn shAtP shAtQ; cases e : R.kind
  · rfl
  · exact absurd e b
  · rfl
theorem out_plain (v : View) (i : Id) (tr : List Reply) :
    R.out v i tr = (outOn R (tr.map (·.com)) (R.shP v i tr) (R.shQ v i tr)).add (R.priv v i) := by
  have b := P.nb
  rw [priv_zero b]; unfold Par.out outOn; cases e : R.kind
  · rfl
  · exact absurd e b
  · rfl
omit P in
theorem conv_priv (v v' : View) (i : Id) (o : Sec) : R.conv v i (o.add (R.priv v' i)) = R.conv v i o := by
  by_cases b : R.kind = .batch
  · unfold Par.conv; rw [if_neg (by rw [b]; decide), if_neg (by rw [b]; decide)]
  · rw [priv_zero b]
theorem N_plain (h : R.Ok) (k : R.kind ≠ .reshare) : R.N = [] := h.N_nil k (npk_of P.nb)

omit P in
theorem sendKB_give (v : View) (i : Id) (tr : List Reply) : (R.sendKB v i tr).give = .nil := by
  unfold Par.sendKB
  dsimp only
  repeat' split
  all_goals rfl

end E2E.PE

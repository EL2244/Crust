import Model.S2.BoxM2
namespace E2E.S2.Bx
open MM Fields Classical Skel Skel.Dist Skel.Q E2E E2E.RO E2E.SB E2E.S2
set_option linter.unusedSectionVars false
variable {K : Kem1} {cd : Codec} {nk cm : Nat}

theorem wgt_step (M : Nat) {s : ISt K} (hl : ∀ e ∈ s.link, e.2.2.length = 64) (k : SB.KS K) (q : BQ K) (x : Call K) :
    (istep cd nk cm (s, k) q).E (fun y => wgt M y.2.1 x) ≤ wgt M s x := Mw.istep_le (Mw.pot_wgt M x) (fun _ => hl) k q
theorem istep_dom {s : ISt K} {k : SB.KS K} {q : BQ K} {y : BA K × RS K} (hy : (istep cd nk cm (s, k) q).Supp y) (x : Call K)
    (hx : look s.ro x ≠ none) : look y.2.1.ro x ≠ none := fun c => by
  have a := Mw.istep_le (cd := cd) (nk := nk) (cm := cm) (s := s) (Mw.pot_un x) False.elim k q
  have e : Mw.un x s = 0 := I_neg hx
  rw [e] at a
  have b := Mw.supp_le (f := fun y : BA K × RS K => Mw.un x y.2.1) (fun _ => I_nonneg _) hy a
  have e1 : Mw.un x y.2.1 = 1 := I_pos c
  simp only [e1] at b
  exact absurd b (by decide)

end E2E.S2.Bx

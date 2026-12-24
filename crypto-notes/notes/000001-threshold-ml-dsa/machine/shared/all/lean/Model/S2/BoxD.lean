import Model.S2.Store
namespace E2E.S2.Bx
open MM Fields Classical Skel Skel.Dist Skel.Q E2E E2E.RO E2E.SB E2E.S2
set_option linter.unusedSectionVars false
variable {K : Kem1} {R : OReg K} {zs : List (Call K)} {cd : Codec} {nk cm : Nat}

abbrev TT (R : OReg K) := QP R (BQ K) (BA K) Bool
noncomputable def FR (zs : List (Call K)) (cd : Codec) (nk cm : Nat) (T : TT R) (h : BH K) (Ψ : Fam R) (r : RS K) : Rat :=
  Wf (univ Big) zs (plainT cd nk cm T false (· ∈ zs) h (setRo r [])) Ψ r.1.ro
noncomputable def XI (zs : List (Call K)) (cd : Codec) (nk cm : Nat) (T : TT R) (h : BH K) (Ψ : Fam R) (x : RS K) : Rat :=
  Wf (univ Big) zs (idealT cd nk cm false T h x) Ψ []
noncomputable def stepF (zs : List (Call K)) (cd : Codec) (nk cm : Nat) (q : BQ K) (f : BA K → TT R) (h : BH K) (Ψ : Fam R) (r : RS K) : Rat :=
  (rstep cd nk cm r q).E fun y => FR zs cd nk cm (f y.1) ((q, y.1) :: h) Ψ y.2
noncomputable def XL (zs : List (Call K)) (cd : Codec) (nk cm : Nat) (q : BQ K) (f : BA K → TT R) (h : BH K) (Ψ : Fam R)
    (l : List (Call K)) (s : ISt K) (k : SB.KS K) : Rat :=
  (tabs (univ Big) R.y0 zs).E fun g => Skel.Q.pv g (fun y => ev g ind (idealT cd nk cm false (f y.1) ((q, y.1) :: h) y.2) (Ψ g))
    ((preO false l s).bind fun s => .coin (istep cd nk cm (s, k) q) .ret)
noncomputable def rds (s : ISt K) : BQ K → List (Call K)
  | .ro c => [c]
  | .derive h c => valPt (s.name h) c
  | .pair a b i j cx lo hi => [.key (jval s a) (.pair i j cx lo hi), .key (jval s b) (.pair j i cx lo hi)]
  | .eval h c => valPt (s.name h) c
  | .check h c _ _ => [.key (jval s h) c]
  | .vkey th i w l => l.map fun x => .key (jval s x.2) (.vtag x.1 i th w)
  | .seal sk th i w _ _ => [.key (jval s sk) (.stream th i w)]
  | _ => []
def Unread (s : ISt K) (x : Call K) : Prop := ∃ y, own s x = some y ∧ look s.priv y = none
def Done (s : ISt K) (x : Call K) : Prop := (own s x = none → look s.ro x ≠ none) ∧ ¬ Unread s x
noncomputable def wgt (M : Nat) (s : ISt K) (x : Call K) : Rat :=
  (if Unread s x ∧ s.opened.length ≤ M then 1 else 0) + ((M - s.opened.length : Nat) : Rat) * w384 * (if look s.ro x = none then 1 else 0)
noncomputable def Pt (zs : List (Call K)) (M : Nat) (s : ISt K) (Ψ : Fam R) : Rat := Skel.lsum zs fun x => wgt M s x * Dx (univ Big) zs x Ψ
noncomputable def lazyAll : List (Call K) → Tab K → Dist (Tab K)
  | [], t => .pure t
  | x :: l, t => (lazy (univ Big) t x).bind fun r => lazyAll l r.2
structure FnN (N : Rat) (F : RS K → Rat) : Prop where
  resp : ∀ r r', Same r r' → F r = F r'
  nn : ∀ r, 0 ≤ F r
  le : ∀ r, F r ≤ N
theorem full_big : Skel.Q.Full (univ Big) := ⟨nodup_univ, mem_univ⟩

end E2E.S2.Bx

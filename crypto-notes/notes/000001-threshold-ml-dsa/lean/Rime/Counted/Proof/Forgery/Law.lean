import Rime.Counted.Proof.Forgery.LawInj
import Rime.Counted.Proof.Laws.Cell
import Rime.Counted.Proof.Laws.On
import Rime.Counted.Proof.Plan
noncomputable section
set_option synthInstance.maxSize 2000
set_option linter.unusedVariables false
set_option maxRecDepth 8000
namespace Rime.Counted.Forgery
open Classical Function Common Cost.Val Rime.Keygen
open Rime
open Common (Bytes Mat Prog unif call sample each)
open Rime.Shake (forger route pull asked)
open Cost.Data (code)
variable (x : Caps) {α : Type}

def NoMat (z : Ora x.T ⊕ Cell x.G) : Prop := ∀ rho, z ≠ .inl (.a rho)
theorem within_ite {Q : Type} {R : Q → Type} {P : Q → Prop} {c : Prop} {d : Decidable c} {p q : Prog Q R α} (h : Laws.Within P p) (h' : Laws.Within P q) :
    Laws.Within P (@ite _ c d p q) := by split_ifs <;> assumption
theorem within_asked (p : Shake.Code x.C.L α) : Laws.Within (Laws.Side (NoMat x)) (asked x.C p) := by
  induction p with
  | ret => trivial
  | draw _ _ ih => exact fun b _ => ih b
  | ask _ _ ih => exact And.intro trivial ih
theorem within_route (use : Bool) {p} : Laws.Within (Laws.Side (NoMat x)) (Prog.via (α := α) (Shake.route x.C use) p) := by
  refine Laws.Within.via (P := fun _ => True) (fun c _ => ?_) (Laws.Within.all _ fun _ => trivial)
  rcases c with ⟨_, _, _⟩ | e | e | _ | e | z | c
  · trivial
  · exact e.elim
  · exact e.elim
  · trivial
  · exact e.elim
  · change Laws.Within _ (pull x.C z)
    unfold pull
    split_ifs with h
    exacts [within_asked x _, ⟨fun rho e => h (.inl ⟨rho, Sum.inl.inj e⟩), fun _ => trivial⟩]
  · have : NoMat x (.inr c) := fun _ e => Sum.inr_ne_inl e
    exact And.intro this fun _ => trivial
theorem spares (use : Bool) (i : HonestParty x.G) : Laws.Spares (forger x.C x.S use i) (NoMat x) where
  first vk := (Laws.Within.sample _).seq fun _ => (within_asked x _).seq fun _ => Laws.Within.map _ (within_route x use)
  host
    | .inl (.inl z), s => ⟨trivial, fun _ => trivial⟩
    | .inl (.inr y), s => Laws.Within.map _ (within_route x use)
    | .inr (j, y, rnd), s => within_ite (And.intro trivial fun _ => trivial) (within_ite trivial (Laws.Within.map _ (within_asked x _)))
  last f s := Laws.Within.map _ (within_route x use)
def placeOf : Ora x.T ⊕ Cell x.G → Piece | .inl z => .long (code (0, z)) | .inr c => cellAt x c
def valueOf : (z : Ora x.T ⊕ Cell x.G) → (placeOf x z).Ans x.L → Below x.T z
  | .inl z, o => x.C.reading (Whole.stream o) z | .inr c, o => cellRead x (Laws.streamOf x _ o) c
theorem pieces (h : x.ρ ∈ Rime.rows) :
    Laws.Parts (NoMat x) (laws Ora.law Cell.law) (Piece.law x.L) (eufWay x) fun z u => u = placeOf x z := by
  refine Laws.Parts.single (m := valueOf x) ?_ ?_ ?_
  · rintro (z | c) n
    · cases z <;> first | rfl | exact absurd rfl (n _)
    · exact Laws.cellWay_eq x c
  · rintro (z | c) n
    exacts [Laws.reading_law x h z fun rho e => n rho (congrArg _ e), Laws.cell_law x c]
  · have k : ∀ (z : Ora x.T) c, Piece.long (code (0, z)) ≠ cellAt x c := fun z c e => by
      rcases cellAt_eq x c with ⟨-, q, l⟩ | ⟨-, n, q⟩ <;> rw [q] at e
      · have : 0 = (keyOf c).1 := num.inj (pair.inj (Piece.long.inj e)).1
        omega
      · cases e
    rintro (z | c) (z' | c') - - e
    exacts [congrArg _ (tail (Piece.long.inj e)), (k _ _ e).elim, (k _ _ e.symm).elim, congrArg _ (cellAt_inj x h e)]
theorem euf_law : EufLaw x := fun h use j D hD v σ H s =>
  (Laws.split_sameOn (spares x use j) (pieces x h) D v σ H s).trans ((_root_.Cost.limited_alike hD v).lawWith_eq H s).symm
end Rime.Counted.Forgery

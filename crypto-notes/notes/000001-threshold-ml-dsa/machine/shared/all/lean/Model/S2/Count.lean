import Model.S2.Game
import Model.S2.Shade
import Model.QT.Sim
import Model.TP.Pair
namespace E2E.S2.Count
open MM Fields Classical Skel Skel.Q Skel.Prog E2E.RO E2E.SB
variable {K : Kem1} {R : Reg' K} {α : Type}

theorem fix_bud {Q A : Type} {c : Q → Nat} {a b n : Nat} (h : Bytes → Y) {T : QP2 R Q A α} (H : T.Budget c a b n) :
    (T.fixFst h).Budget c b n := by
  induction T generalizing n with
  | ret x => trivial
  | ask q k ih => exact ⟨H.1, fun x => ih x (H.2 x)⟩
  | coin d k ih => exact fun x hx => ih x (H x hx)
  | meas I k ih => exact fun o => ih o (H o)
  | qry u k ih => exact fun _ => (ih H.2).mono (Nat.sub_le _ _)
  | qry' u k ih => exact ⟨H.1, ih H.2⟩
theorem zero_bud {Q A : Type} (P : Prog Q A α) : Prog.Budget (fun _ => 0) P 0 := by
  induction P with
  | ret x => trivial
  | ask q k ih => exact ⟨Nat.le_refl 0, ih⟩
  | coin d k ih => exact fun x _ => ih x

def inj (_ : Call K) : RCmd K := .hash []
def inj' (_ : Call K) : BQ K := .hash []
def prj (b : Big) (a : RAns K) : Option Big := (QT.prjR a).map fun _ => b
def prj' (b : Big) (a : BA K) : Option Big := (QT.prjB a).map fun _ => b
theorem passes (U : Setup) (cap : Caps) (E : Env) (np : Caps2) (named : Bool) (b : Big) (s : RWorld K) :
    Passes inj (prj b) inj' (prj' b) (rctrl U cap E np.np named) s := by
  obtain ⟨f, hf, hi⟩ := QT.rctrl_passes U cap np named E s
  refine ⟨f, fun a => ?_, fun _ => hi []⟩
  unfold prj'
  rw [← hf a]
  cases f a <;> rfl
theorem lift (U : Setup) (cap : Caps) (E : Env) (np : Caps2) (named : Bool) (T : QP R.snd (RCmd K) (RAns K) α) (fin : α × RWorld K → BP K Bool)
    {c : BQ K → Nat} (hc : c (.hash []) = 0) {m : Nat}
    (h : ∀ P, Shade (RCmd.hash []) T P → Budget c ((P.via (rctrl U cap E np.np named) {}).bind fin) m) :
    ((T.via (rctrl U cap E np.np named) (fun _ => []) {}).bind fun r => .ofProg (fin r)).Budget c 0 m :=
  budget_of_shades (I := fun _ => True) (inj := inj) (prj := prj R.y0') (inj' := inj') (prj' := prj' R.y0') (fun _ _ _ => Ends.triv _)
    (fun t _ => passes U cap E np named _ t) fin (a0 := .y fun _ => 0) rfl (R.snd.pt R.b0) hc T {} trivial m h
end E2E.S2.Count

namespace E2E.S2
open MM Fields Classical Skel Skel.Q Skel.Prog E2E.RO E2E.SB E2E.S2.Count
attribute [local irreducible] rctrl in
theorem hopCountQ (K : Kem1) : StmtCountQ K := by
  intro R pr U cap c named α A fin hf qH q qR qM qA hA E h
  have cd : Codec := ⟨fun _ => [], fun _ => 0, fun _ => rfl, fun _ => Nat.zero_le _, fun _ _ x => nomatch x⟩
  obtain ⟨f, hg, hf'⟩ : ∃ f : α → RWorld K → BP K Bool, gameT pr U cap c named A fin E h =
      ((((A E).fixFst h).via (rctrl U cap E c.np named) (fun _ => []) {}).bind fun r => .ofProg (f r.1 r.2)) ∧
      ∀ o s, Budget BQ.isCall (f o s) 0 := by
    refine ⟨fun o s => if pr s then fin E o s else .ret false, rfl, fun o s => ?_⟩
    dsimp only
    split
    · exact hf E o s
    · trivial
  have b2 := fix_bud h (hA E).2.2.1
  have b3 := fix_bud h (hA E).2.2.2.1
  have b4 := fix_bud h (hA E).2.2.2.2
  have fp := fun P (s : Shade (RCmd.hash []) ((A E).fixFst h) P) =>
    (SK.F.fair_plain cd U cap c.np named E P f hf').2 qR qM qM (s.budget (Nat.le_refl 0) b2) (s.budget (Nat.le_refl 0) b3)
      (SK.F.budget_le (fun x => by cases x <;> first | exact Nat.le_refl _ | exact Nat.zero_le _) (s.budget (Nat.le_refl 0) b3))
  have e : (isPair : BQ K → Nat) = BQ.isPr := funext fun x => by cases x <;> rfl
  rw [hg, e]
  exact ⟨((fix_bud h (hA E).2.1).via (c' := fun _ => 0) _ (fun _ _ => zero_bud _) _).bind (m := 0) fun _ => .ofProg (zero_bud _),
    lift U cap E c named _ _ rfl fun P s => SK.P.pair_plain U cap c.np named E P f hf' (s.budget (Nat.le_refl 0) b4),
    lift U cap E c named _ _ rfl fun P s => (fp P s).2.2.1,
    lift U cap E c named _ _ rfl fun P s => (fp P s).2.1,
    lift U cap E c named _ _ rfl fun P s => (fp P s).1,
    lift U cap E c named _ _ rfl fun P s => SK.F.dec_plain U cap c.np named E P f hf' (s.budget (Nat.le_refl 0) b4)⟩

end E2E.S2

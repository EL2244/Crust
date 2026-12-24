import Model.S2.Wrap
import Model.S2.Join
import Model.TC.Main
import Model.QU.Clock
namespace E2E.S2
open MM Fields Classical Skel Skel.Prog Skel.Q E2E.RO E2E.RO.Open E2E.QM E2E.SK E2E.SC
variable {K : Kem1} {R : Reg' K} {α β : Type}

abbrev CAdv2 (R : Reg' K) (α : Type) := Env → QP2 R (CCmd K) (RAns K) α
def CWithin2 (A : CAdv2 R α) (qH q qR qM qA : Nat) : Prop :=
  ∀ E, (A E).Budget (CCmd.cost RCmd.isHash) 1 0 qH ∧ (A E).Budget (fun _ => 0) 0 1 q ∧ (A E).Budget (CCmd.cost RCmd.isRo) 0 0 qR ∧
    (A E).Budget (CCmd.cost RCmd.isMsg) 0 0 qM ∧ (A E).Budget (CCmd.cost RCmd.isKeyed) 0 0 qA
noncomputable def timed2 (C : Clock) (A : CAdv2 R α) : Adv2 R (α × CSt) := fun E => (A E).via (clk C) {}
def less (B : Adv2 R (α × β)) : Adv2 R α := fun E => (B E).map (·.1)

namespace Ck
def readC : List (Call K) → Prog (CCmd K) (RAns K) (Tab K)
  | [] => .ret []
  | c :: l => .ask (.base (.ro c)) fun a => match a with | .big b => (readC l).map ((c, b) :: ·) | _ => Prog.fail
noncomputable def unfC (g : Call K → Big) : QP2 R (CCmd K) (RAns K) α → QP R.toReg (CCmd K) (RAns K) α
  | .ret x => .ret x
  | .ask q k => .ask q fun a => unfC g (k a)
  | .coin d k => .coin d fun b => unfC g (k b)
  | .meas I k => .meas I fun o => unfC g (k o)
  | .qry u k => .qry u (unfC g k)
  | .qry' u k => (QP.ofProg (readC (R.snd.pts.filter fun c => ¬ isApart c))).bind fun t =>
      .meas (R.snd.perm (Skel.Q.over (u ++ t) g)).toFst fun _ => unfC g k
variable (g : Call K → Big)
theorem unf_after (P : Prog (RCmd K) (RAns K) β) (k : β → QP2 R (RCmd K) (RAns K) α) :
    unf g (QP2.after P k) = (QP.ofProg P).bind fun x => unf g (k x) := by
  induction P with
  | ret x => rfl
  | ask q f ih => simp only [QP2.after, unf, QP.ofProg, QP.bind, ih]
  | coin d f ih => simp only [QP2.after, unf, QP.ofProg, QP.bind, ih]
theorem read_clk (C : Clock) (c : CSt) (l : List (Call K)) (k : Tab K → QP R.toReg (CCmd K) (RAns K) α) :
    ((QP.ofProg (readC l)).bind k).via (clk C) (fun _ => []) c = (QP.ofProg (readRo l)).bind fun t => (k t).via (clk C) (fun _ => []) c := by
  induction l generalizing k with
  | nil => rfl
  | cons x l ih =>
    refine congrArg (QP.ask (RCmd.ro x)) (funext fun a => ?_)
    cases a with
    | big b =>
      have := ih fun t => k ((x, b) :: t)
      simp only [readC, readRo, Prog.map, QP.ofProg_bind, QP.bind_assoc, QP.ofProg, QP.bind] at this ⊢
      exact this
    | _ => exact congrArg (QP.coin _) (funext fun b => b.elim)
theorem unf_timed (C : Clock) (T : QP2 R (CCmd K) (RAns K) α) (c : CSt) :
    unf g (T.via (clk C) c) = (unfC g T).via (clk C) (fun _ => []) c := by
  induction T generalizing c with
  | ret x => rfl
  | ask q k ih => simp only [QP2.via, unf_after, unfC, QP.via, ih]
  | coin d k ih => simp only [QP2.via, unf, unfC, QP.via, ih]
  | meas I k ih => simp only [QP2.via, unf, unfC, QP.via, ih]
  | qry u k ih => simp only [QP2.via, unf, unfC, QP.via, ih, List.append_nil]
  | qry' u k ih => simp only [QP2.via, unf, unfC, read_clk, QP.via, ih]
theorem unf_map (f : α → β) (T : QP2 R (RCmd K) (RAns K) α) : unf g (T.map f) = (unf g T).map f := by
  unfold QP.map
  induction T with
  | ret x => rfl
  | ask q k ih => simp only [QP2.map, unf, QP.bind, ih]
  | coin d k ih => simp only [QP2.map, unf, QP.bind, ih]
  | meas I k ih => simp only [QP2.map, unf, QP.bind, ih]
  | qry u k ih => simp only [QP2.map, unf, QP.bind, ih]
  | qry' u k ih => simp only [QP2.map, unf, QP.bind_assoc, QP.bind, ih]
theorem on_timed (C : Clock) (A : CAdv2 R α) : ((timed2 C A).on g).den = timed C (QT.QCAdv.den fun E => unfC g (A E)) := by
  rw [QT.timed_den]; exact congrArg QT.QRAdv.den (funext fun E => unf_timed g C (A E) {})
theorem on_less (B : Adv2 R (α × β)) : ((less B).on g).den = drop2 (B.on g).den := by
  rw [QT.drop2_den]; exact congrArg QT.QRAdv.den (funext fun E => unf_map g _ (B E))
theorem less_within {B : Adv2 R (α × β)} {qH q qR qM qA : Nat} (h : Within2 B qH q qR qM qA) : Within2 (less B) qH q qR qM qA :=
  fun E => ⟨(h E).1.map _, (h E).2.1.map _, (h E).2.2.1.map _, (h E).2.2.2.1.map _, (h E).2.2.2.2.map _⟩
theorem timed_within (C : Clock) {A : CAdv2 R α} {qH q qR qM qA : Nat} (h : CWithin2 A qH q qR qM qA) :
    Within2 (timed2 C A) qH q qR qM qA := fun E =>
  have v := fun {f : RCmd K → Nat} {f' : CCmd K → Nat} {a b n : Nat} (x : ∀ c q, Budget f (clk C c q) (f' q)) (y : (A E).Budget f' a b n) =>
    QP2.Budget.viaI (I := fun _ => True) (clk C) (fun c q _ => QP2.bi_true (x c q)) y {} trivial
  have k := QT.clk_bud (K := K) C RCmd.isKeyed (fun _ _ _ _ _ _ => rfl) fun _ _ _ => Nat.zero_le _
  ⟨v (QT.clk_bud C _ (fun _ _ _ _ _ _ => rfl) fun _ _ _ => Nat.zero_le _) (h E).1,
   QP2.Budget.viaI (I := fun _ => True) (clk C) (fun c q _ => QP2.bi_zero (QP2.bi_true (k c q))) (h E).2.1 {} trivial,
   v (QT.clk_bud C _ (fun _ _ _ _ _ _ => rfl) fun _ _ _ => Nat.zero_le _) (h E).2.2.1,
   v (QT.clk_bud C _ (fun _ _ _ _ _ _ => rfl) fun q _ e => by cases q <;> first | exact Nat.le_refl _ | cases e) (h E).2.2.2.1,
   v k (h E).2.2.2.2⟩
end Ck

end E2E.S2

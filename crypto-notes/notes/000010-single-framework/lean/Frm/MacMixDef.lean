import Frm.MacSumTop
import Frm.AdWMixBox
namespace Frm.Mac.Vs
open Skel Classical Lean.Grind Frm.Lss Frm.Sum
open Comp (Res Proto Simu inL call)
variable {Pt K Pb L X O A C : Type} [CommRing K] [Mod K O] {lam : Nat}

/-- Below there are plain sums, and openings among the same sets. -/
def highB (K : Type) [CommRing K] [Mod K X] [Mod K O] (lam : Nat) (B : BoxPar Pt X O) : BoxPar Pt (Au Pt lam X) (Au Pt lam O) :=
  ⟨B.cor, B.Q, Lin K, (B.x0, fun _ _ => B.x0)⟩
/-- The opening for a request. Its MAC part is zero. -/
def opnR (K : Type) [CommRing K] [Mod K O] (lam : Nat) (r : Req Pt L X O) : Req Pt (Req Pt L X O) (Au Pt lam X) (Au Pt lam O) :=
  ⟨r, r.W, r.G, fun v => (r.fn fun g => (v g).1, fun _ _ => (0 : O))⟩
/-- The honest parties: a marked request runs as a verified sum, any other as an opening below. -/
noncomputable def partiesM (sum : L → Bool) (B : BoxPar Pt X O) (n : Nat) (α : Al Pt K) (β : Be Pt X lam) :
    Proto (BH Pt L X O) (BB Pb O) (VQ Pt L X O lam) (VA K X lam) (VH Pt L X O lam) (BB Pb (Au Pt lam O) ⊕ Bool) where
  τ := Nat × (Pt → PS Pt L X O)
  t0 := (n, fun _ => ([], []))
  hon s q := match q with
    | .info i g => (parties B n α β).hon s (.info i g)
    | .opn i r => if sum r.lab then (parties B n α β).hon s (.opn i r) else if B.adm r.G r.fn then
        (inL (call (.inl (.opn i (opnR K lam r))))).map fun a => (match a with | .bit b => .bit b | _ => .bit false, s)
      else .ret (.bit false, s)
    | .get i r => if sum r.lab then (parties B n α β).hon s (.get i r) else
        (inL (call (.inl (.get i (opnR K lam r))))).map fun a => (match a with | .val o => .val (o.map (·.1)) | _ => .val none, s)
  net := (parties B n α β).net
/-- **The MPC layer**: as engine, on an MPC layer R α β for sums and openings. -/
noncomputable def engineM (sum : L → Bool) (B : BoxPar Pt X O) (n : Nat) (a0 : Al Pt K) (Ω : Dist (Al Pt K)) (D : Dist (Be Pt X lam))
    (R : Al Pt K → Be Pt X lam → Res (GH Pt (Req Pt L X O) (Au Pt lam X) (Au Pt lam O)) (BB Pb (Au Pt lam O)) A C) :
    Res (BH Pt L X O) (BB Pb O) (VQ Pt L X O lam ⊕ (A ⊕ Unit)) (VA K X lam ⊕ (C ⊕ List (Pt × Req Pt L X O))) :=
  mix Ω fun a => mix D fun β =>
    (partiesM sum B n (keyOf B.cor a0 a) β).on ((R (keyOf B.cor a0 a) β).par (tags B.cor (Req Pt L X O)))

/-- The marked requests alone. -/
def view (sum : L → Bool) (_ : Unit) : Ad.VN Pt L X O ⊕ A → IP Pt L X O A C ((Ad.VD Pt L X O ⊕ C) × Unit)
  | .inl .log => vlog.map fun l => (.inl (.log (l.filter fun x => sum x.2.lab)), ())
  | .inl (.allow i r) => if sum r.lab then (call (.inl (.allow i r))).map (·, ()) else .ret (.inl (.bit false), ())
  | .inl (.look r) => if sum r.lab then (call (.inl (.look r))).map (·, ()) else .ret (.inl (.val none), ())
  | .inr a => (call (.inr a)).map (·, ())
def opnE (K : Type) [CommRing K] [Mod K O] (lam : Nat) (x : Pt × Req Pt L X O × O) :
    Pt × Req Pt (Req Pt L X O) (Au Pt lam X) (Au Pt lam O) × Au Pt lam O := (x.1, opnR K lam x.2.1, (x.2.2, fun _ _ => (0 : O)))
noncomputable def stepM (sum : L → Bool) (cor : Pt → Bool) (a0 : Al Pt K) (A C : Type) (s : Nat × Be Pt X lam) :
    AQ Pt L X O A lam → IP Pt L X O A C (AC Pt K L X O C lam × (Nat × Be Pt X lam))
  | .inr (.inl (.inl (.inl .log))) => vlog.bind fun l => (Ad.W.looks (l.filter fun x => !sum x.2.lab)).map fun x =>
      (.inr (.inl (.inl (.inl (.log (x.map (opnE K lam)))))), s)
  | .inr (.inl (.inl (.inl (.allow i x)))) => if x = opnR K lam x.lab ∧ sum x.lab.lab = false then
      .ask (.inl (.allow i x.lab)) fun a => match a with
        | .inl (.bit b) => .ret (.inr (.inl (.inl (.inl (.bit b)))), s)
        | _ => Prog.fail
      else .ret (.inr (.inl (.inl (.inl (.bit false)))), s)
  | q => ((step cor a0 A C s q).via (view sum) ()).map (·.1)
noncomputable def simM (sum : L → Bool) (cor : Pt → Bool) (n : Nat) (a0 : Al Pt K) (D : Dist (Be Pt X lam)) (A C : Type) :
    Simu (AQ Pt L X O A lam) (AC Pt K L X O C lam) (Ad.VN Pt L X O ⊕ A) (Ad.VD Pt L X O ⊕ C) :=
  ⟨Option (Nat × Be Pt X lam), none, drawStep (stepM sum cor a0 A C) (D.map fun u => (n, u))⟩

end Frm.Mac.Vs

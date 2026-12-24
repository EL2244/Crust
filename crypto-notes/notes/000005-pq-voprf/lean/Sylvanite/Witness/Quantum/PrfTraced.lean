import Sylvanite.Witness.Quantum.PrfZero
import Sylvanite.Proof.Math.Leak.QAimCount
import Sylvanite.Proof.Math.Leak.QAimTold
import Sylvanite.Spec.Leak.QRedSim
/-! The zero terms of PrfZero.lean with traces, for an adversary without requests and sessions. -/
open ENNReal Function
namespace Sylvanite.Witness.QPrfW
open Final Final.Model Final.Scheme Bridge Quantum Final.QPrf Final.QPrfL Leak
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (L : N.Shows) (T : Setting C N) {M : Reg Final.Bytes}

/-- No request and no session. -/
def Still : Srv → Prop
  | .eval .. | .session .. | .start .. | .finish .. => False
  | _ => True

theorem calm_unaimed {b : Final.Bytes} (h : ¬ Aimed b) : Calm T (.inl b) :=
  calm_of T (partialInv_none.2 fun ⟨k, e⟩ => h (.inl (e ▸ T.kindOf_h2In k)))

theorem of_aim {α} {c : Comp (TQ C N) (TR C N) α} (h : c.Cost wAim 0) : Only (Calm T) c := by
  refine Only.of_cost (fun q e => ?_) h
  rcases q with b | q
  · exact calm_unaimed T (by simpa [wAim] using e)
  · exact calm_typed T (by rcases q with ((_ | _ | _ | _ | _ | _) | _ | _) | _ <;> first | rfl | cases e)

theorem told_calm {Leak' α} {E : View → Comp Final.Bytes (RB Final.Bytes Block) (Shown → Leak')} (hE : Aimless E)
    {A : (Qrom M).Adv Srv (Srv.Ans Leak') α} (h : Only (Quiet T Still) A) : Only (Quiet T Still) (toldFirst E A) := by
  have m : ∀ l : List View, Only (fun b => Calm T (.inl b)) (l.mapM E) := fun l => by
    induction l with
    | nil => trivial
    | cons v l ih =>
      rw [List.mapM_cons]
      exact (Only.of_cost (fun b e => calm_unaimed T (by simpa using e)) (hE v)).bind fun _ => ih.bind fun _ => trivial
  refine (h.sim (fun x s hx => ?_) _).map _
  rcases x with x | q
  · exact Only.map (Only.ask (by exact hx)) _
  have : Only (Quiet T Still) ((call (M := Qrom M) (RG := Srv.Ans Shown) q) >>= fun r =>
      alone (Model.hon ((Tell.srv.views q r s).mapM E)) >>= fun fs => pure (Tell.srv.attach q fs r, Tell.srv.next q r s)) := by
    refine (Only.ask (by exact hx)).bind fun r => Only.bind ?_ fun _ => trivial
    unfold alone Model.hon
    exact Only.subst (p := fun x => Quiet T Still (.inl x)) (fun _ e => Only.ask (by exact e))
      (Only.subst (fun _ e => Only.ask (by exact e)) (m _))
  cases q <;> first | exact hx.elim | exact this

theorem restL_calm {α} {D : (T.qmodel M).Adv Srv (Srv.Ans Shown) α} (h : Only (Sum.elim (CalmOwn T) Still) D) (ks) :
    Only (slimOk T) (restSL L T D ks) := by
  have own : ∀ {β} {c : Comp (TQ C N) (TR C N) β}, Only (Calm T) c → Only (Sum.elim (CalmOwn T) Still)
      (alone (G := Srv) (RG := Srv.Ans Shown) (Model.hon (M := T.qmodel M) c)) := fun h => by
    unfold alone Model.hon
    exact Only.subst (p := CalmOwn T) (fun _ e => Only.ask (by exact e)) (Only.subst (fun _ e => Only.ask (by exact e)) h)
  have look : ∀ s i t n, Only (Calm T) ((retell T.W).looked s i t n) := fun s i t n => by
    unfold Retell.looked; cases (s.getD i ([], none)).2
    exacts [trivial, (of_aim T (aim_afterTag ..)).map _]
  refine Only.map (Only.sim (p := Sum.elim (CalmOwn T) Still) (fun x s hx => ?_) ((h.sim (fun x s hx => ?_) _).map _) _) _
  · rcases x with x | q
    · exact Only.map (Only.ask (by exact hx)) _
    cases q with
    | value => exact (own_calm T (look ..)).bind fun _ => (Only.ask trivial).map _
    | check => exact (own_calm T (look ..)).bind fun _ => (Only.ask trivial).map _
    | eval => exact hx.elim
    | _ => exact (Only.ask trivial).map _
  · rcases x with x | q
    · exact (Only.ask hx).map _
    cases q with
    | key => trivial
    | corrupt j => simp only [slimCall]; split; exacts [(Only.ask trivial).map _, trivial]
    | upkeep j => simp only [slimCall]; cases s.key j; exacts [trivial, (Only.ask trivial).map _]
    | value j t x => simp only [slimCall]; cases s.key j; exacts [trivial, (Only.ask trivial).map _]
    | check j t x y =>
      simp only [slimCall]; cases s.key j
      exacts [trivial, (Only.ask trivial).bind fun _ => (own (of_aim T ((sparingL L T).verdict ..))).map _]
    | _ => exact hx.elim

/-- **Both assumption terms of POPRF with traces are zero** for an adversary without requests and sessions that reads no input of H2,
when the traces are computed without H2 and CHECK (`completeIn_aimless`). -/
theorem traced_zero (U : Thin C N) (π) {K₁ K₂ : Type} [LinearOrder K₁] [LinearOrder K₂] (κ₁ κ₂ J)
    {Leak'} {E : View → Comp Final.Bytes (RB Final.Bytes Block) (Shown → Leak')} (hE : Aimless E)
    {A : (Qrom M).Adv Srv (Srv.Ans Leak') Bool} (h : Only (Quiet T Still) A) (u V two m) :
    U.stops (K₁ := K₁) (K₂ := K₂) T π κ₁ κ₂ J u (prfOn L T (toldFirst E A)) V two m = 0 :=
  stops_zero T U π κ₁ κ₂ J (restL_calm L T (Only.subst (p := Quiet T Still) (fun x hx => by
    rcases x with (o | b) | q <;> exact Only.ask hx) (told_calm T hE h))) u V two m

end Sylvanite.Witness.QPrfW

import Sylvanite.Proof.Math.Leak.ExtraIdeal
import Sylvanite.Proof.Math.Quantum.PrfLight
/-! Weighted hash calls of adversaries that complete their leakage, when only requests cost. -/
namespace Sylvanite.Final
open Model Tell
open Sylvanite.Comp hiding pure

/-- One for a request. -/
def View.asks : View → ℕ | .request .. => 1 | _ => 0

variable {Q : Type} {R : Q → Type} {Leak Leak' α : Type} {M : Model Q R}
  {E : View → Comp Q R (Leak → Leak')} {ν : Q → ℕ} {x z : ℕ} (hE : ∀ v, (E v).Cost ν (x * v.asks))
include hE

theorem asks_views (vs : List View) : (vs.mapM E).Cost ν (x * (vs.map View.asks).sum) := by
  induction vs with
  | nil => exact Cost.pure ..
  | cons v vs ih =>
    rw [List.mapM_cons, List.map_cons, List.sum_cons, mul_add]
    exact Cost.bind (hE v) fun _ => Cost.bind (m := 0) ih fun _ => Cost.pure ..

omit hE in
private theorem lcall {G RG} (q : G) : Lite ν (call q : M.Adv G RG (RG q)) 0 := Cost.ask _

theorem Teller.lite {G Ans} (T : Teller G Ans) {w : G → ℕ}
    (hw : ∀ q (r : Ans Leak q) s, ((T.views q r s).map View.asks).sum ≤ w q)
    {A : M.Adv G (Ans Leak') α} (a : Lite ν A z) {m} (b : Calls A w m) : Lite ν (T.told E A) (z + x * m) := by
  refine (Lite.wrap (w := fun q => x * w q) (fun q τ => ?_) a (b.smul x) _).map _
  exact Cost.mono ((lcall q).bind (m := x * w q + 0) fun r =>
    Cost.bind ((Lite.hon (asks_views hE _)).mono (Nat.mul_le_mul_left _ (hw q r τ))) fun _ => .pure ..) (by simp)

omit hE in
theorem srv_asks {L} (q) (r : Srv.Ans L q) (s) : ((srv.views q r s).map View.asks).sum ≤ q.wEval + q.wSession := by
  cases q <;> simp [srv, Tell.session, opening, closing, View.asks, Srv.wEval, Srv.wSession]

theorem lite_told {A : M.Adv Srv (Srv.Ans Leak') α} {e s} (a : Lite ν A z) (b : Calls A Srv.wEval e)
    (c : Calls A Srv.wSession s) : Lite ν (srv.told E A) (z + x * (e + s)) :=
  Teller.lite hE srv srv_asks a (b.add c)

theorem lite_toldFirst {A : M.Adv Srv (Srv.Ans Leak') α} {e s} (a : Lite ν A z) (b : Calls A Srv.wEval e)
    (c : Calls A Srv.wSession s) : Lite ν (toldFirst E A) (z + x * (e + s)) := by
  rw [toldFirst_eq]
  refine (Lite.wrap (w := fun q => x * (q.wEval + q.wSession)) (fun q τ => ?_) a ((b.add c).smul x) _).map _
  have gen : ∀ q, Lite ν (srv.tell E M q τ) (x * (q.wEval + q.wSession)) := fun q =>
    Cost.mono ((lcall q).bind (m := x * (q.wEval + q.wSession) + 0) fun r =>
      Cost.bind ((Lite.hon (asks_views hE _)).mono (Nat.mul_le_mul_left _ (srv_asks q r τ))) fun _ => .pure ..) (by simp)
  cases q with
  | eval i t r =>
    show Cost _ _ (x * 1 + 0)
    exact Cost.bind (Lite.hon (hE (.request _ t r))) fun _ => (lcall _).map _
  | _ => exact gen _

theorem lite_told_pw {j} {A : M.Adv Pw (Pw.Ans Leak') α} {e s} (a : Lite ν A z)
    (b : Calls A (fun q => (q.srvCalls.map Srv.wEval).sum) e)
    (c : Calls A (fun q => (q.srvCalls.map Srv.wSession).sum) s) :
    Lite ν ((Tell.pw j).told E A) (z + x * (e + s)) :=
  Teller.lite hE (Tell.pw j) (fun q r τ => by
    rcases q with q | _ | _ | _ | _ | (_ | _ | _)
    · exact (srv_asks q r τ.2.1).trans (by simp [Pw.srvCalls])
    all_goals simp [Tell.pw, cli, Tell.session, opening, closing, View.asks, Pw.srvCalls, Srv.wEval, Srv.wSession])
    a (b.add c)

end Sylvanite.Final

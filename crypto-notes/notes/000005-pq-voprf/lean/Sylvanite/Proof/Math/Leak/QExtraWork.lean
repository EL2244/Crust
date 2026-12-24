import Sylvanite.Spec.Leak.QExtraWork
import Sylvanite.Proof.Math.Leak.QExtraMain
import Sylvanite.Proof.Math.Final.LazyCosts
/-! What completing the leakage costs a simulator and an adversary. -/
namespace Sylvanite.Final
open Model Scheme Bridge Tell Quantum
open Sylvanite.Comp hiding pure
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {Leak Leak' : Type}
  {E : View → Comp Q R (Leak → Leak')} {M : Reg Q} {X : QSim R R' M Leak}
  {w ready boot a h c₀} (W : X.Works w ready boot a h c₀)
include W

theorem QSim.Works.keeps {β} (p : Front R Leak β) {s} (e : ready s = true) :
    (p.sim X.call s).Ends (ready ·.2) := by
  induction p generalizing s with
  | pure a => exact .pure _ e
  | sample p k ih => exact .sample _ _ fun b => ih b e
  | query q k ih => exact Ends.bind (W.call q s).2 fun o ho => ih _ ho

theorem QSim.Works.sim {β} {p : Front R Leak β} {n} (hp : p.Cost (Sum.elim h fun _ => c₀) n) (s) :
    (p.sim X.call s).Cost w ((bif ready s then 0 else boot) + n) := by
  induction hp generalizing s with
  | pure a => exact .pure ..
  | sample p k n _ ih => exact .sample _ _ _ fun b => ih b s
  | query q k n _ ih =>
    rw [← add_assoc]
    refine Cost.bind_ends (W.call q s).1 (W.call q s).2 fun o ho => ?_
    simpa only [ho, cond_true, zero_add] using ih o.1 o.2

theorem QSim.Works.around {α β} (p : Front R Leak α) (q) (k : α → _ → Front R Leak β) (s) :
    ((p >>= fun x => ask q >>= k x).sim X.call s).Ends (ready ·.2) := by
  rw [sim_bind]
  have top : ∀ {γ} (c : Prog (SimR R') X.reg (Q' ⊕ Triple) (SimR R') γ), c.Ends fun _ => True := fun c => by
    induction c with
    | pure => exact .pure _ trivial
    | query _ _ ih => exact .query _ _ ih
    | sample _ _ ih => exact .sample _ _ ih
  refine Ends.bind (top _) fun o _ => ?_
  rw [sim_bind, sim_ask]
  exact Ends.bind (W.call q _).2 fun _ e => W.keeps _ e

omit W in
theorem price_telling {c} {w : Q ⊕ SimQ → ℕ} (hc : ∀ v, (E v).Cost (fun q => w (.inl q)) (c * v.weight))
    (q : SimQ) (s) : (telling E (.inr q) s).Cost w (w (.inr q) + c * 9) := by
  have hm : ∀ vs : List View, (vs.mapM E).Cost (fun q => w (.inl q)) (c * (vs.map View.weight).sum) := fun vs => by
    induction vs with
    | nil => exact .pure ..
    | cons v vs ih =>
      rw [List.mapM_cons, List.map_cons, List.sum_cons, mul_add]
      exact Cost.bind (hc v) fun _ => Cost.bind (m := 0) ih fun _ => Cost.pure ..
  have hs : ∀ vs : List View, (vs.map View.weight).sum ≤ 9 →
      (hashed (vs.mapM E) : Front R Leak _).Cost w (c * 9) := fun vs hv =>
    (Cost.subst (fun q => Cost.ask (Sum.inl q)) (hm vs)).mono (by gcongr)
  cases q <;> simp only [telling]
  case corrupt => exact ((Cost.ask _).map _).mono le_self_add
  case respond => exact ((Cost.ask _).map _).mono le_self_add
  case accept => exact ((hs _ (by simp [View.weight])).bind fun _ => (Cost.ask _).map _).mono (add_comm ..).le
  all_goals exact (Cost.ask _).bind fun _ => (hs _ (by
    simp [View.weight, Tell.session, opening, closing])).map _

theorem QSim.Works.addLeak {c} (hc : ∀ v, (E v).Cost h (c * v.weight)) :
    (X.addLeak E).Works w (fun s => ready s.2) boot a h (c₀ + c * 9) := by
  refine ⟨fun s => ⟨(W.wake _).1.map _, Ends.bind (W.wake _).2 fun _ e => .pure _ e⟩,
    fun q s => ⟨(W.query ..).1.map _, Ends.bind (W.query ..).2 fun _ e => .pure _ e⟩, fun q s => ⟨?_, ?_⟩⟩
  · refine Cost.map (W.sim ?_ _) _
    rcases q with q | q
    exacts [(Cost.ask (Sum.inl q)).map _, price_telling (w := Sum.elim h fun _ => c₀) hc q _]
  · refine Ends.bind (P := fun o => ready o.2 = true) ?_ fun _ e => .pure _ e
    rcases q with q | q
    · exact W.around (pure ()) (.inl q) (fun _ r => pure (r, s.1)) _
    cases q
    case accept => exact W.around _ (.inr _) _ _
    all_goals exact W.around (pure ()) (.inr _) (fun _ => _) _

omit W in
theorem _root_.Sylvanite.Comp.Cost.short {R : Bytes → Type} {α} {c : Comp Bytes R α} {n x} {v : Bytes → ℕ}
    (h : c.QBound n) (s : c.Cost (wLong (2 ^ 24)) 0) (hv : ∀ b, b.length < 2 ^ 24 → v b ≤ x) :
    c.Cost v (x * n) := by
  induction h with
  | pure a => exact .pure ..
  | sample p k n _ ih => exact .sample _ _ _ fun b => ih b (s.of_sample b)
  | query q k n _ ih =>
    obtain ⟨a, b⟩ := s.of_query
    have := hv q (by by_contra e; rw [wLong, if_pos (not_lt.1 e)] at a; omega)
    exact .query' (fun r => ih r ((b r).mono (Nat.sub_le ..))) (by rw [mul_add]; omega)

omit W in
theorem Completes.short {E : View → Comp Bytes (RB Bytes Block) (Leak → Leak')} {c x} (hE : Completes E c)
    (s : ∀ y, (E y).Cost (wLong (2 ^ 24)) 0) {v : Bytes → ℕ} (hv : ∀ b, b.length < 2 ^ 24 → v b ≤ x) (y) :
    (E y).Cost v (c * x * y.weight) := ((hE.cost y).short (s y) hv).mono (le_of_eq (by ring))

omit W in
theorem QSim.Cheap.addLeak {E : View → Comp Bytes (RB Bytes Block) (Leak → Leak')} {M : Reg Bytes}
    {X : QSim (RB Bytes Block) (RB Bytes Block) M Leak} {c u} (hE : Completes E c)
    (s : ∀ y, (E y).Cost (wLong (2 ^ 24)) 0) (h : X.Cheap u) : (X.addLeak E).CheapAt c u := by
  obtain ⟨a, r, x, y⟩ := h
  refine ⟨a.addLeak hE.cost, fun s => r s.2, ?_, fun v b hv => ?_⟩
  · have := x.addLeak (c := c * 68) (hE.short s fun _ _ => le_rfl)
    rwa [show c * 68 * 9 = 68 * (c * 9) by ring] at this
  · have := (y v).addLeak (hE.short (x := b) s fun z l => by split_ifs; exacts [Nat.zero_le _, hv z l])
    rwa [zero_add] at this

omit W
section
variable {N : Model Q R} {c : ℕ} {p : N.E ⊕ Q → ℕ}
  (hc : ∀ v, (E v).Cost (fun q => p (.inr q)) (c * v.weight)) {α : Type} {n m : ℕ}
include hc

theorem price_views (vs : List View) {G} {RG : G → Type} :
    (alone (hon (vs.mapM E)) : N.Adv G RG _).Cost (Sum.elim p fun _ => 0)
      (c * (vs.map View.weight).sum) := by
  refine Cost.subst (fun _ => Cost.ask _) (Cost.subst (w := fun q => p (.inr q)) (fun _ => Cost.ask _) ?_)
  induction vs with
  | nil => exact Cost.pure ..
  | cons v vs ih =>
    rw [List.mapM_cons, List.map_cons, List.sum_cons, mul_add]
    exact Cost.bind (hc v) fun _ => Cost.bind (m := 0) ih fun _ => Cost.pure ..

/-- At any prices `p` of operations and hash calls, the adversary that completes its leakage pays at most what
`A` pays and what `E` costs on the views. -/
theorem Teller.price {G Ans} (T : Teller G Ans) {v : G → ℕ}
    (hv : ∀ q (r : Ans Leak q) s, ((T.views q r s).map View.weight).sum ≤ v q)
    {A : N.Adv G (Ans Leak') α} (h : A.Cost (Sum.elim p fun _ => 0) n) (h' : Calls A v m) :
    (T.told E A).Cost (Sum.elim p fun _ => 0) (n + c * m) := by
  refine Cost.map (Cost.sim (w := Sum.elim p fun q => c * v q) ?_ ((h.add (h'.smul c)).mono_weight ?_) _) _
  · rintro (q | q) s
    · exact (Cost.subst (fun _ => Cost.ask _) (Cost.ask q)).map _
    refine ((Cost.ask _).bind (m := c * v q + 0) fun r => Cost.bind ?_ fun _ => .pure ..).mono (by simp)
    exact (price_views hc _).mono (Nat.mul_le_mul_left _ (hv q r s))
  · rintro (_ | _) <;> simp

theorem first_price {A : N.Adv Srv (Srv.Ans Leak') α} (h : A.Cost (Sum.elim p fun _ => 0) n)
    (h' : Calls A Srv.heavy m) : (toldFirst E A).Cost (Sum.elim p fun _ => 0) (n + c * m) := by
  rw [toldFirst_eq]
  refine Cost.map (Cost.sim (w := Sum.elim p fun q => c * q.heavy) ?_ ((h.add (h'.smul c)).mono_weight ?_) _) _
  · rintro (q | q) s
    · exact (Cost.subst (fun _ => Cost.ask _) (Cost.ask q)).map _
    have gen : ∀ q, (srv.tell E N q s).Cost (Sum.elim p fun _ => 0) (c * q.heavy) := fun q => by
      refine ((Cost.ask _).bind (m := c * q.heavy + 0) fun r => Cost.bind ?_ fun _ => .pure ..).mono (by simp)
      exact (price_views hc _).mono (Nat.mul_le_mul_left _ (srv_heavy q r s))
    cases q with
    | eval i t r =>
      show Cost _ _ (c * 1 + 0)
      refine Cost.bind ?_ fun _ => (Cost.ask _).map _
      exact Cost.subst (fun _ => Cost.ask _) (Cost.subst (w := fun q => p (.inr q)) (fun _ => Cost.ask _)
        (hc (.request _ t r)))
    | _ => exact gen _
  · rintro (_ | _) <;> simp
end

variable {c m : ℕ} {α : Type} {E : View → Comp Bytes (RB Bytes Block) (Leak → Leak')} {N : Model Bytes (RB Bytes Block)}
  {p : N.E ⊕ Bytes → ℕ} (hc : ∀ v, (E v).Cost (fun q => p (.inr q)) (c * v.weight)) {n : Count}
include hc

/-- The prices of the two adversaries at the servers that the traced reductions run. -/
theorem told_price {A : N.Adv Srv (Srv.Ans Leak') α} (a : AtServers A n)
    (h : A.Cost (Sum.elim p fun _ => 0) m) :
    (srv.told E A).Cost (Sum.elim p fun _ => 0) (m + c * (8 * n.upkeep + n.eval + 9 * n.session)) ∧
    (toldFirst E A).Cost (Sum.elim p fun _ => 0) (m + c * (8 * n.upkeep + n.eval + 9 * n.session)) :=
  have k : Calls A Srv.heavy _ := (((a.upkeep.smul 8).add a.eval).add (a.session.smul 9)).mono_weight
    fun q => by simp [Srv.heavy]
  ⟨Teller.price hc srv srv_heavy h k, first_price hc h k⟩

theorem told_price_pw {k} {A : N.Adv Pw (Pw.Ans Leak') α} (a : Within A Pw.srvCalls Pw.cliCalls n)
    (h : A.Cost (Sum.elim p fun _ => 0) m) : ((Tell.pw k).told E A).Cost (Sum.elim p fun _ => 0)
      (m + c * (8 * n.upkeep + n.eval + 9 * n.session + 8 * n.load)) :=
  Teller.price hc (Tell.pw k) (fun q r τ => by
    rcases q with q | _ | _ | _ | _ | (_ | _ | _)
    · exact (srv_heavy q r τ.2.1).trans (by simp [Srv.heavy, Pw.srvCalls])
    all_goals simp [Tell.pw, cli, Tell.session, opening, closing, View.weight, Pw.srvCalls, Pw.cliCalls,
      Srv.wUpkeep, Srv.wEval, Srv.wSession, Cli.wLoad]) h
    ((((a.upkeep.smul 8).add a.eval).add (a.session.smul 9)).add (a.load.smul 8))

omit hc in
theorem Completes.telling {c} (hE : Completes E c) (s : ∀ y, (E y).Cost (wLong (2 ^ 24)) 0) (M) :
    Telling E c M where
  srv _ _ a := ⟨fun _ _ _ hv h => (told_price (hE.short s hv) a h).1.mono (le_of_eq (by ring)),
    fun _ _ _ hv h => (told_price (hE.short s hv) a h).2.mono (le_of_eq (by ring))⟩
  pw _ _ _ a _ _ _ hv h := (told_price_pw (hE.short s hv) a h).mono (le_of_eq (by ring))

end Sylvanite.Final

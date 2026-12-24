import Faest.QProof.HopSimBody
import Faest.QProof.Run
/-! G4 = G5. -/
namespace Faest
open Prog
namespace Ctx
variable {C : Ctx}

def normSt (C : Ctx) (k : C.Key) (st : QSt C) : QSt C :=
  ⟨st.prog, st.recs.map fun r => { r with gate := C.normG k r.gate }⟩

theorem override_norm (k : C.Key) (st : QSt C) :
    C.override (· == k) (C.normSt k st) = C.override (· == k) st := by
  funext q
  simp only [override, normSt]
  congr 1
  split
  · rename_i h
    rw [List.findSome?_map]
    congr 1; funext r
    simp only [Function.comp]
    split
    · rename_i h2
      simp only [normG, h.2.1, ite_true, eq_of_beq h2.2]
    · rfl
  · rfl

theorem override_normEq {k : C.Key} {s s' : QSt C} (h : C.normSt k s = C.normSt k s') :
    C.override (· == k) s = C.override (· == k) s' := by
  rw [← override_norm k s, h, override_norm]

theorem sev_qrun {α : Type} (H : Fn C.P.M) (ov : QSt C → Query → Option C.Ans) (st : QSt C) (p : Prog C.O α) (f : α → Rat) :
    (C.qrun (ask (S := C.O)) ov st p).ev H f = p.ev (ovr (ov st) H) f :=
  Prog.ev_lift (fun q f => by unfold ovr; cases ov st q <;> rfl) p f

theorem sev_congr {m : Nat} {α : Type} {H : Fn m} {p : Prog (RO m) α} {f g : α → Rat} (h : ∀ a, f a = g a) :
    p.ev H f = p.ev H g := by rw [funext h]

theorem normG_idem (k : C.Key) (g : C.Gate) : C.normG k (C.normG k g) = C.normG k g := by
  funext e k'; simp only [normG]; split <;> rfl

/-- The end of `qSign`. -/
def simPost (C : Ctx) (mu : C.Mu) (a1 a2 : C.Ans) (a3 : List C.Ans) (st : QSt C) (t : Transcript C)
    (gate : C.Gate) : Option Bits × QSt C :=
  let ch1 : C.Ch1 := a1.setWidth _
  let ch2 : C.Ch2 := a2.setWidth _
  let ch3 : C.Key := (a3.getLastD 0).setWidth _
  let q1 : Query := ⟨.H21, C.z1 mu t.com t.c t.cmult t.ivpre⟩
  let q2 : Query := ⟨.H22, C.z2 ch1 t.ut t.vt t.d⟩
  let q3 := a3.zipIdx.map fun (a, ctr) =>
    ((⟨.H23, C.z3 ch2 (t.a0 :: t.a.toList) (BitVec.ofNat 32 ctr)⟩ : Query), a)
  let σ : Signature C.P :=
    { c := t.c, cmult := t.cmult, ut := t.ut, d := t.d, a := t.a, coms := t.coms
      nodes := Vector.ofFn fun i => t.nodes.getD i 0
      ch3 := ch3, ivpre := t.ivpre, ctr := BitVec.ofNat 32 (a3.length - 1) }
  (if C.admissible ch3 then some σ.toBits else none,
    { prog := (q1, a1) :: (q2, a2) :: q3 ++ st.prog
      recs := ⟨mu, ch1, ch2, if C.admissible ch3 then some σ.toBits else none, ⟨t.iv, t.labels.map (· ^^^ t.d.setWidth _)⟩, gate⟩ :: st.recs })

theorem simPost_rel {k : C.Key} {s s' : QSt C} (h : C.normSt k s = C.normSt k s') (mu a1 a2 a3 t)
    {g g' : C.Gate} (hg : C.normG k g = C.normG k g') :
    (C.simPost mu a1 a2 a3 s t g).1 = (C.simPost mu a1 a2 a3 s' t g').1 ∧
      C.normSt k (C.simPost mu a1 a2 a3 s t g).2 = C.normSt k (C.simPost mu a1 a2 a3 s' t g').2 := by
  have hp := congrArg QSt.prog h
  have hr := congrArg QSt.recs h
  simp only [normSt] at hr hp
  simp only [normSt, simPost, List.map_cons, hg, hp, hr, and_self]

theorem ev_qSign_sim (H : Fn C.P.M) (sel : QSt C → Query → Option C.Ans) (pk) (b : C.Mu → C.Chal → C.Ch1 → C.Ch2 → Prog C.O (Transcript C × C.Gate))
    (msg : Bits) (s : QSt C) (F : Option Bits × QSt C → Rat) :
    (C.qSign (ask (S := C.O)) sel pk (fun mu δ ch1 ch2 => .pure (b mu δ ch1 ch2)) msg s).ev H F =
      (C.hash .H20 (C.z0 pk msg) (2 * C.P.lam)).ev (ovr (sel s) H) fun mu =>
      (bits C.P.M).ev H fun a1 => (bits C.P.M).ev H fun a2 => (C.sampleUntil (2 ^ 32)).ev H fun a3 =>
        (b mu (if C.admissible ((a3.getLastD 0).setWidth _) then
          ((a3.getLastD 0).setWidth C.P.lam).setWidth _ else 0) (a1.setWidth _) (a2.setWidth _)).ev
          (ovr (sel s) H) fun r => F (C.simPost mu a1 a2 a3 s r.1 r.2) := by
  simp only [qSign, bind_eq, pure_eq, pure_bind', SimQ.ev_bind, SimQ.ev_pure, sev_qrun, simPost]

theorem body_ev' (H : Fn C.P.M) (hC : C.OK) {k : C.Key} {pk : PK C.P} (hk : C.validKey pk k = true)
    (mu : C.Mu) (δ : C.Chal) (ch1 : C.Ch1) (ch2 : C.Ch2) (f f' : Transcript C × C.Gate → Rat)
    (e1 : ∀ t g, f (t, g) = f' (t, C.normG k g)) (e2 : ∀ t g, f' (t, C.normG k g) = f' (t, g)) :
    (C.body4 k pk mu δ ch1 ch2).ev H f = (C.qSimBody pk mu δ ch1 ch2).ev H f' := by
  have := body_ev H hC hk mu δ ch1 ch2 fun t g => f' (t, g)
  rw [show f = fun r => f' (r.1, C.normG k r.2) from funext fun r => e1 r.1 r.2, this]
  exact sev_congr fun r => e2 r.1 r.2

theorem sign_ev (hC : C.OK) {k : C.Key} {pk : PK C.P} (hk : C.validKey pk k = true) (H : Fn C.P.M)
    (msg : Bits) {s s' : QSt C} (h : C.normSt k s = C.normSt k s') (F F' : Option Bits × QSt C → Rat)
    (hF : ∀ a t t', C.normSt k t = C.normSt k t' → F (a, t) = F' (a, t')) :
    (C.qSign (ask (S := C.O)) (C.override (· == k)) pk (fun mu δ ch1 ch2 => .pure (C.body4 k pk mu δ ch1 ch2)) msg s).ev H F =
    (C.qSign (ask (S := C.O)) (C.override (· == k)) pk (fun mu δ ch1 ch2 => .pure (C.qSimBody pk mu δ ch1 ch2)) msg s').ev H F' := by
  have hF' : ∀ x y : Option Bits × QSt C, x.1 = y.1 ∧ C.normSt k x.2 = C.normSt k y.2 → F x = F' y := by
    rintro ⟨a, t⟩ ⟨_, t'⟩ ⟨rfl, e⟩; exact hF a t t' e
  rw [ev_qSign_sim, ev_qSign_sim, override_normEq h]
  refine sev_congr fun mu => sev_congr fun a1 => sev_congr fun a2 => sev_congr fun a3 => ?_
  have e1 : ∀ t g, F (C.simPost mu a1 a2 a3 s t g) = F' (C.simPost mu a1 a2 a3 s' t (C.normG k g)) :=
    fun t g => hF' _ _ (simPost_rel h mu a1 a2 a3 t (normG_idem k g).symm)
  have e2 : ∀ t g, F' (C.simPost mu a1 a2 a3 s' t (C.normG k g)) = F' (C.simPost mu a1 a2 a3 s' t g) :=
    fun t g => (e1 t g).symm.trans (hF' _ _ (simPost_rel h mu a1 a2 a3 t rfl))
  generalize (if C.admissible ((a3.getLastD 0).setWidth _) then
    ((a3.getLastD 0).setWidth C.P.lam).setWidth _ else 0 : C.Chal) = δ
  apply body_ev' _ hC hk
  · exact e1
  · exact e2

theorem sim_runK (hC : C.OK) {k : C.Key} {pk : PK C.P} (hk : C.validKey pk k = true) (H : Fn C.P.M)
    {α : Type} {d : Nat} (K K' : α × QSt C → QState d → Rat)
    (hK : ∀ a t t', C.normSt k t = C.normSt k t' → K (a, t) = K' (a, t'))
    (A : QProg C.WSig C.P.M d α) {s s' : QSt C} (h : C.normSt k s = C.normSt k s') (ψ : QState d) :
    (A.simulate (C.qSimOracles (ask (S := C.O)) (C.override (· == k)) pk
      (fun mu δ ch1 ch2 => .pure (C.body4 k pk mu δ ch1 ch2))) (C.override (· == k)) s).runK H ψ K =
    (A.simulate (C.qSimOracles (ask (S := C.O)) (C.override (· == k)) pk
      (fun mu δ ch1 ch2 => .pure (C.qSimBody pk mu δ ch1 ch2))) (C.override (· == k)) s').runK H ψ K' := by
  induction A generalizing s s' ψ with
  | pure a => exact congrFun (hK a _ _ h) ψ
  | unif n k ih => exact avg_congr fun i => ih i h ψ
  | query q c ih =>
    rw [runK_sim_query, runK_sim_query]
    cases q with
    | ro q =>
      show ((C.qrun _ _ _ _).bind _).ev H _ = ((C.qrun _ _ _ _).bind _).ev H _
      rw [SimQ.ev_bind, SimQ.ev_bind, sev_qrun, sev_qrun, override_normEq h]
      exact sev_congr fun a => ih a h ψ
    | sign msg => exact sign_ev hC hk H msg h _ _ fun a t t' e => ih a e ψ
  | gate U hU c ih => exact ih h _
  | measure b c ih => rw [runK_sim_measure, runK_sim_measure, ih _ h, ih _ h]
  | qquery x put hk' c ih => rw [runK_sim_qquery, runK_sim_qquery, override_normEq h, ih h]

end Ctx

open Ctx in
theorem hop_sim {C : Ctx} {d : Nat} {α : Type} {k : C.Key} {pk : PK C.P} {B : QProg C.WSig C.P.M d α}
    {fin : α → C.View → Prog C.O Bool} (hC : C.OK) (hk : C.validKey pk k = true) :
    probQROM (C.G4 k pk B fin) = probQROM (C.qSimGame (C.override (· == k)) pk B fin) := by
  refine probQROM_congr fun H => ?_
  unfold G4 qSimGame qSimRun QProg.run
  rw [runK_bind, runK_bind]
  refine sim_runK hC hk H _ _ (fun a t t' e => ?_) _ rfl _
  funext χ
  have hr := congrArg QSt.view e
  simp only [normSt, QSt.view, List.map_map, Function.comp_def] at hr
  simp only [runK_ofProg, sev_qrun, override_normEq e, QSt.view, hr]

end Faest

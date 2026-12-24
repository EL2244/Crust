import Sylvanite.Proof.Math.Final.World
import Sylvanite.Proof.Math.Final.Played
/-! The queries of the forger. -/
namespace Sylvanite.Final.Scheme
open Model
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {Leak : Type} (S : Scheme Q R Leak) (L : S.Last)
  (X : S.ClientSim) (E : S.Echo X) {M : Model Q R} {α : Type}

/-- Bounds on the hash queries of the programs that only simulators and the forger run. -/
structure LastCosts (cName cEval cVal : ℕ) : Prop where
  name : ∀ r, (L.name r).QBound cName
  point : ∀ k t x, (L.point k t x).QBound cVal
  permit : ∀ r t n, (L.permit r t n).QBound cVal
  verdict : ∀ r t n m b, (L.verdict r t n m b).QBound cVal
  reply : ∀ st, (E.reply st).QBound cEval
  again : ∀ pk t r y, (E.again pk t r y).QBound cEval

/-- Hash queries count `a` times, calls by `v`. -/
def wMix (M : Model Q R) (a : ℕ) (v : Srv → ℕ) : (M.E ⊕ Q) ⊕ Srv → ℕ :=
  Sum.elim (Sum.elim (fun e => a * M.cost e) fun _ => a) v

theorem mix_hon {a n : ℕ} {v} {c : Comp Q R α} (h : c.QBound n) :
    (alone (hon c) : Forger M Leak α).Cost (wMix M a v) (a * n) := by
  refine Cost.mono_weight ?_ (Cost.smul a (Hashes.hon (M := M) (G := Srv) (RG := Srv.Ans Leak) h)
    |>.add (Calls.alone (G := Srv) (RG := Srv.Ans Leak) (hon c) v))
  rintro ((e | q) | q) <;> simp [wMix]

theorem mix_call {a : ℕ} {v} (q : Srv) :
    (call q : Forger M Leak _).Cost (wMix M a v) (v q) := Cost.ask ..

/-- The hash queries of the forger for one call. -/
def wForge (cLoad cBlind cEval cFin cVal : ℕ) (q : Srv) : ℕ :=
  cEval * q.wEval + cVal * q.wValue + 2 * cVal * q.wCheck +
    (cLoad + cBlind + 2 * cEval + cFin) * q.wSession + cFin * q.wFinish

/-- The calls that the forger passes on. -/
def passed (v : Srv → ℕ) : Srv → ℕ
  | q@(.corrupt _) => v q
  | q@(.upkeep _) => v q
  | q@(.eval ..) => v q
  | _ => 0

variable {S L X E} {cKey cLoad cBlind cEval cFin cVal cName : ℕ}
  (hC : S.Costs X cKey cLoad cBlind cEval cFin cVal) (hL : S.LastCosts L X E cName cEval cVal)

theorem qb_limited (b p f) : (S.limited b p f : Comp Q R _).QBound 0 := by
  unfold limited; split_ifs
  exacts [(Cost.coin ..).map _, (Cost.coin ..).map _, .pure ..]

include hC hL in
theorem qb_forgeRequest (i t lens k s) :
    (S.forgeRequest X E i t lens k s).QBound (cLoad + (cBlind + cEval)) := by
  unfold forgeRequest
  refine (hC.validate ..).bind ?_
  rintro ⟨l, _ | ck⟩
  · exact .pure ..
  refine (hC.start ..).bind ?_
  rintro ⟨l, _ | ⟨req, st⟩⟩
  · exact .pure ..
  exact (hL.reply _).bind' (m := 0) (fun _ => .pure ..) le_rfl

theorem mix_onLive {β} {w n} {s : S.Forging X} {i} {d : β} {c}
    (h : ∀ k, (c k).Cost w n) : (S.onLive (M := M) X s i d c).Cost w n := by
  unfold onLive; cases s.live.getD i none
  exacts [.pure .., h _]

theorem mix_forgeHash {a vc : ℕ} {v} (hv : ∀ i t x y, v (.check i t x y) ≤ vc) (made q s) :
    (S.forgeHash (M := M) L X made q s).Cost (wMix M a v) (a + vc) := by
  unfold forgeHash
  refine (mix_hon (Cost.ask q)).bind' (m := vc) (fun r => ?_) (by simp)
  rcases L.parse q with _ | ⟨nm, t, x⟩
  · exact .pure ..
  dsimp only
  cases (made.map Prod.snd).idxOf? (some nm)
  · exact .pure ..
  refine (mix_call _).bind' (m := 0) ?_ (by simpa using hv ..)
  rintro ⟨l, ok⟩
  dsimp only
  split_ifs
  · exact .pure ..
  · refine (mix_hon (qb_limited ..)).bind' (m := 0) ?_ (by simp)
    rintro ⟨_ | y, f⟩ <;> exact .pure ..
  · exact .pure ..

include hC hL in
theorem mix_forgeCall {a : ℕ} {v} (made q s) : (S.forgeCall (M := M) L X E made q s).Cost
    (wMix M a v) (a * wForge cLoad cBlind cEval cFin cVal q + passed v q) := by
  cases q with
  | key src => exact .pure ..
  | corrupt i => exact mix_onLive fun _ => ((mix_call _).map _).mono (by simp [passed])
  | upkeep i => exact mix_onLive fun _ => ((mix_call _).map _).mono (by simp [passed])
  | eval i t req =>
    refine mix_onLive fun k => ?_
    split
    · exact ((mix_hon (hL.again ..)).map _).mono
        (by simp [wForge, Srv.wEval, Srv.wValue, Srv.wCheck, Srv.wSession, Srv.wFinish])
    · exact ((mix_call _).map _).mono (by simp [passed])
  | value i t x =>
    refine mix_onLive fun k => (mix_hon (n := cVal) ?_).mono
      (by simp [wForge, Srv.wEval, Srv.wValue, Srv.wCheck, Srv.wSession, Srv.wFinish])
    refine (hL.permit ..).bind' (m := 0) ?_ le_rfl
    rintro ⟨l, ok⟩
    dsimp only
    split_ifs
    exacts [.pure .., (Cost.coin ..).map _]
  | check i t x y =>
    refine (mix_hon (Cost.coin _ 0)).bind' (m := a * (cVal + cVal)) (fun o => mix_onLive fun k =>
      mix_hon ((hL.permit ..).bind fun _ => (hL.verdict ..).map _)) ?_
    simp [wForge, Srv.wEval, Srv.wValue, Srv.wCheck, Srv.wSession, Srv.wFinish, two_mul]
  | session i t xs shown =>
    refine mix_onLive fun k => (mix_hon (n := cLoad + (cBlind + cEval) + (cEval + cFin)) ?_).mono
      (le_add_right (Nat.mul_le_mul_left _ (by
        simp [wForge, Srv.wEval, Srv.wValue, Srv.wCheck, Srv.wSession, Srv.wFinish]; omega)))
    refine (qb_forgeRequest hC hL ..).bind ?_
    rintro ⟨⟨l, _ | ⟨req, st, resp⟩⟩, s⟩
    · exact .pure ..
    refine (hL.again ..).bind ?_
    rintro ⟨l, _ | resp⟩
    · exact .pure ..
    refine (hC.finish ..).bind' (m := 0) ?_ le_rfl
    rintro ⟨⟨l, d⟩, st⟩
    dsimp only
    split_ifs
    exacts [.pure .., (Cost.coin ..).map _]
  | start i t xs =>
    refine Cost.map (mix_onLive fun k => (mix_hon (qb_forgeRequest hC hL ..)).mono
      (le_add_right (Nat.mul_le_mul_left _ (by
        simp [wForge, Srv.wEval, Srv.wValue, Srv.wCheck, Srv.wSession, Srv.wFinish]; omega)))) _
  | finish j resp =>
    rw [forgeCall]
    split
    · exact ((mix_hon (hC.finish ..)).map _).mono
        (by simp [wForge, Srv.wEval, Srv.wValue, Srv.wCheck, Srv.wSession, Srv.wFinish])
    · exact .pure ..

include hL in
theorem mix_makeKeys {a : ℕ} {v} (u : ℕ) :
    (S.makeKeys (M := M) L u).Cost (wMix M a v) (u * (v (.key none) + a * cName)) := by
  induction u with
  | zero => exact .pure ..
  | succ u ih =>
    refine ih.bind' (fun ks => (mix_call _).bind fun r => Cost.map (mix_hon (n := cName) ?_) _)
      (by rw [Nat.succ_mul])
    unfold nameOf; cases r.2
    exacts [.pure .., (hL.name _).map _]

include hC hL in
theorem mix_forger {a vc : ℕ} {v} (hv : ∀ i t x y, v (.check i t x y) ≤ vc)
    {A : M.Adv Srv (Srv.Ans Leak) α} {n m k : ℕ} (h : Hashes A n)
    (h' : Calls A (wForge cLoad cBlind cEval cFin cVal) m) (h'' : Calls A (passed v) k) (u : ℕ) :
    (S.forger L X E u A).Cost (wMix M a v)
      (u * (v (.key none) + a * cName) + ((a + vc) * n + a * m + k)) := by
  refine (mix_makeKeys hL u).bind fun made => Cost.map ?_ _
  refine Cost.sim ?_ (((Cost.smul (a + vc) h).add (Cost.smul a h')).add h'') _
  rintro ((e | q) | q) s
  · exact (Cost.map (Cost.ask ..) _).mono (by simp [wMix, add_mul])
  · rw [forgeStep]
    split_ifs
    · exact ((mix_hon (Cost.ask q)).map _).mono (by simp)
    · exact (mix_forgeHash hv ..).mono (by simp)
  · rw [forgeStep]
    split_ifs
    · exact .pure ..
    · exact ((mix_forgeCall hC hL ..).map _).mono (by simp)

include hC hL in
/-- The forger makes `u` keys, passes on evaluations and upkeep, and tests each hash query once. -/
theorem forger_bound {A : M.Adv Srv (Srv.Ans Leak) α} {qH qK qU qE qF qV qS qN : ℕ}
    (h : SrvBound A qH qK qU qE qF qV qS qN) (u : ℕ) :
    SrvBound (S.forger L X E u A)
      (qH + cName * u + cEval * qE + cVal * qF + 2 * cVal * qV +
        (cLoad + cBlind + 2 * cEval + cFin) * qS + cFin * qN) u qU qE 0 qH 0 0 := by
  have hw := (((((h.eval.smul cEval).add (h.value.smul cVal)).add (h.check.smul (2 * cVal))).add
    (h.session.smul (cLoad + cBlind + 2 * cEval + cFin))).add (h.finish.smul cFin))
  have calls : ∀ {v : Srv → ℕ} {vc k : ℕ}, (∀ i t x y, v (.check i t x y) ≤ vc) →
      Calls A (passed v) k → Calls (S.forger L X E u A) v (u * v (.key none) + vc * qH + k) :=
    fun hv hk => ((mix_forger (a := 0) hC hL hv h.hash hw hk u).mono_weight
      (by rintro ((e | q) | q) <;> simp [wMix])).mono (by simp [add_assoc])
  have z : ∀ {v : Srv → ℕ}, (∀ q, passed v q ≤ 0) → Calls A (passed v) 0 :=
    fun hv => (Calls.zero A).mono_weight hv
  refine ⟨((mix_forger (a := 1) (v := fun _ => 0) (vc := 0) hC hL (by simp) h.hash hw
      (z (by intro q; cases q <;> rfl)) u).mono_weight
      (by rintro ((e | q) | q) <;> simp [wMix])).mono (by ring_nf; omega), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [Srv.wKey] using calls (v := Srv.wKey) (vc := 0) (fun _ _ _ _ => le_rfl)
      (z (by intro q; cases q <;> rfl))
  · simpa [Srv.wUpkeep] using calls (v := Srv.wUpkeep) (vc := 0) (fun _ _ _ _ => le_rfl)
      (h.upkeep.mono_weight (by intro q; cases q <;> simp [passed]))
  · simpa [Srv.wEval] using calls (v := Srv.wEval) (vc := 0) (fun _ _ _ _ => le_rfl)
      (h.eval.mono_weight (by intro q; cases q <;> simp [passed]))
  · simpa [Srv.wValue] using calls (v := Srv.wValue) (vc := 0) (fun _ _ _ _ => le_rfl)
      (z (by intro q; cases q <;> rfl))
  · simpa [Srv.wCheck] using calls (v := Srv.wCheck) (vc := 1) (fun _ _ _ _ => le_rfl)
      (z (by intro q; cases q <;> rfl))
  · simpa [Srv.wSession] using calls (v := Srv.wSession) (vc := 0) (fun _ _ _ _ => le_rfl)
      (z (by intro q; cases q <;> rfl))
  · simpa [Srv.wFinish] using calls (v := Srv.wFinish) (vc := 0) (fun _ _ _ _ => le_rfl)
      (z (by intro q; cases q <;> rfl))

end Sylvanite.Final.Scheme

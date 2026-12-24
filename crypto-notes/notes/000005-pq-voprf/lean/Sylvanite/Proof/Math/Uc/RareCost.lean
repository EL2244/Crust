import Sylvanite.Proof.Math.Uc.RareBase
import Sylvanite.Proof.Math.Uc.Fixed
/-! What a call of the hybrid leaves unchanged, and what it costs. -/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Final.Uc
open Model Sylvanite.Comp Privacy
variable {Q A O F Leak : Type} [DecidableEq Q] [Field F] [DecidableEq F] [Fintype A] [Nonempty A]
  {S : Scheme Q (fun _ => A) Leak} {C : S.ClientSim} {P : Shape S C O F} {U : Aux P} {bytes : O → Bytes}
  {free : Q → Prop} {v : Bool} {lim : ℕ∞} {α β : Type} {H : Q → A}
  {cKey cLoad cBlind cEval cFin cVal cExt : ℕ}

theorem leaves_low {p : β → Prop} {c : HProg P β} (h : Leaves p c) {k o}
    (ho : May H (low U c k) o) : p o.1 := by
  rw [May, low, eval_sim] at ho; exact h.run _ _ o ho

/-- The environment's queries. -/
abbrev EQ (Q A : Type) [DecidableEq Q] [Fintype A] [Nonempty A] (free : Q → Prop) :=
  ((Rom Q A).E ⊕ Q) ⊕ Call free

def wStart : EQ Q A free → ℕ | .inr (.cli (.start ..)) => 1 | _ => 0
def wEval : EQ Q A free → ℕ | .inr (.eval ..) => 1 | _ => 0

/-- Sessions keep their number and inputs, and at most `n` answers are added. -/
structure Frame (n : ℕ) (f f' : Fn) : Prop where
  inputs : f'.sessions.map (·.map (·.inputs)) = f.sessions.map (·.map (·.inputs))
  answers : f'.answers.length ≤ f.answers.length + n

theorem Fn.spend_frame {f g : Fn} {i t n} (h : f.spend i t n = some g) :
    g.sessions = f.sessions ∧ g.answers = f.answers := by
  unfold Fn.spend at h; split_ifs at h <;> cases h <;> exact ⟨rfl, rfl⟩

theorem Fn.grant_frame (f : Fn) (pre n i t r) :
    (f.grant pre n i t r).sessions = f.sessions ∧ (f.grant pre n i t r).answers = f.answers := by
  unfold Fn.grant; split_ifs <;> exact ⟨rfl, rfl⟩

theorem Fn.settle_frame {f : Fn} {pre v e r ls g} (h : f.settle pre v e r ls = some g) :
    g.2.sessions = f.sessions ∧ g.2.answers = f.answers := by
  simp only [Fn.settle, Option.bind_eq_bind, Option.pure_def] at h
  rcases ho : f.owner e.ref with _ | i <;> simp only [ho] at h <;> split_ifs at h <;>
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at h <;>
    obtain ⟨_, -, _, -, g', h1, rfl⟩ := h <;>
    first | exact Fn.spend_frame h1 | (subst h1; exact ⟨rfl, rfl⟩)

theorem leaves_bind {Q : Type} {R : Q → Type} {p : α → Prop} {q : β → Prop} {c : Comp Q R β}
    (hc : Leaves q c) {k : β → Comp Q R α} (h : ∀ b, q b → Leaves p (k b)) : Leaves p (c >>= k) := by
  induction hc with
  | pure a => exact h _ a
  | query _ ih => exact .query ih
  | sample _ ih => exact .sample ih

theorem set_inputs {l : List (Option Session)} {j e} (h : l[j]?.join = some e) :
    (l.set j (some { e with isOpen := false })).map (·.map (·.inputs)) = l.map (·.map (·.inputs)) := by
  rw [List.map_set]
  refine List.ext_getElem? fun i => ?_
  rw [List.getElem?_set]
  split_ifs with a b
  · subst a
    rcases hl : l[j]? with _ | _ | x <;> simp_all
  · subst a; simp at b; simp [List.getElem?_eq_none b]
  · rfl

theorem frame (q : EQ Q A free) (hq : wStart q = 0) (s : Hyb C) :
    Leaves (fun o => Frame (wEval q) s.f o.2.f ∧ (o.2.flags.reused ↔ s.flags.reused))
      (hybStep U bytes v lim q s) := by
  have id : Frame (wEval q) s.f s.f ∧ (s.flags.reused ↔ s.flags.reused) :=
    ⟨⟨rfl, Nat.le_add_right ..⟩, .rfl⟩
  rcases q with (e | q) | q
  · exact e.elim
  · simp only [hybStep, hybHash]
    split
    · refine .bind _ fun ⟨i, k⟩ => ?_
      dsimp only; split
      · refine .bind _ fun c => ?_
        split
        · split
          · refine .map _ fun _ => ?_
            dsimp only; split_ifs
            · exact id
            · split
              · rename_i hs; have := Fn.spend_frame hs
                exact ⟨⟨by simp [this.1], by simp [this.2]⟩, .rfl⟩
              · exact id
          · exact .map _ fun _ => id
        · exact .map _ fun _ => id
      · exact .map _ fun _ => id
    · exact .map _ fun _ => id
  have val : ∀ sk i t x, Leaves (fun o => o.2.f = s.f ∧ (o.2.flags.reused ↔ s.flags.reused))
      (hybValue bytes (P := P) sk i t x s) := fun sk i t x =>
    .bind _ fun _ => .bind _ fun _ => .pure ⟨rfl, .rfl⟩
  rcases q with ⟨q, h⟩ | src | i | i | ⟨i, t, r⟩ | ⟨i, t, x⟩ | ⟨i, t, x, y⟩ | l | ⟨k, t, xs⟩ | ⟨j, r⟩
  · exact .map _ fun _ => id
  · exact .map _ fun _ => ⟨⟨rfl, id.1.2⟩, .rfl⟩
  · refine .map _ fun _ => ?_
    dsimp only; split_ifs
    exacts [id, ⟨⟨rfl, id.1.2⟩, .rfl⟩]
  · exact .map _ fun _ => id
  · refine .map _ fun ⟨_, a⟩ => ?_
    have := s.f.grant_frame S.reqId S.nOut i t r
    cases a
    exacts [id, ⟨⟨by simp [this.1], by simp [this.2, wEval]⟩, .rfl⟩]
  · refine .bind _ fun ks => ?_
    split
    · exact (val ..).map' fun o e => ⟨by simpa [e.1] using id.1, e.2⟩
    · exact .pure id
  · refine .bind _ fun ks => ?_
    split
    · exact leaves_bind (val ..) fun o e => .map _ fun _ => ⟨by simpa [e.1] using id.1, e.2⟩
    · exact .pure id
  · exact .map _ fun _ => ⟨⟨rfl, id.1.2⟩, .rfl⟩
  · cases hq
  · simp only [hybStep, hybCall]
    split
    · rename_i e ck st he _
      split_ifs
      · exact .pure id
      refine .bind _ fun ⟨⟨l, d⟩, st⟩ => ?_
      cases d with
      | none => exact .pure ⟨⟨set_inputs he, id.1.2⟩, .rfl⟩
      | some d =>
        refine .bind _ fun ys => .pure ⟨?_, .rfl⟩
        dsimp only
        generalize hg : Fn.settle .. = g
        cases g with
        | none => exact ⟨set_inputs he, id.1.2⟩
        | some g =>
          have := Fn.settle_frame hg
          exact ⟨by simpa [this.1] using set_inputs he, by simp [this.2]⟩
    · exact .pure id

/-- No session has more inputs than a request holds. -/
def Short (s : Hyb C) : Prop := ∀ e, some e ∈ s.f.sessions → e.inputs.length ≤ S.nOut

theorem guard_of_short {s : Hyb C} (hs : Short s) (q : EQ Q A free) :
    guardStep U bytes v lim q s = hybStep U bytes v lim q s := by
  unfold guardStep
  split
  · rename_i j r
    refine if_pos ?_
    rcases e : s.f.sessions[j]? with _ | _ | x <;> simp
    exact hs x (List.mem_of_getElem? e)
  · rfl

theorem wStart_cases (q : EQ Q A free) : wStart q = 0 ∨ ∃ k t xs, q = .inr (.cli (.start k t xs)) := by
  unfold wStart; split
  exacts [.inr ⟨_, _, _, rfl⟩, .inl rfl]

theorem short_step (h : Laws U bytes H) (q : EQ Q A free) (s : Hyb C × Low P) (hs : Short s.1) :
    ∀ o ∈ (under U (hybStep U bytes v lim) H q s).support, Short o.2.1 := by
  intro o ho
  replace ho := mem_under ho
  rcases wStart_cases q with e | ⟨k, t, xs, rfl⟩
  · intro x hx
    have := (leaves_low (frame q e s.1) ho).1.inputs
    have m : some x.inputs ∈ _ := this ▸ List.mem_map.2 ⟨some x, hx, rfl⟩
    obtain ⟨_ | y, hy, e⟩ := List.mem_map.1 m
    · cases e
    · exact Option.some.inj e ▸ hs y hy
  · simp only [hybStep, hybCall] at ho
    split at ho
    · have e := congrArg (·.1.2) (may_pure.1 ho)
      intro x hx; dsimp only at e; rw [e] at hx; exact hs x (by simpa using hx)
    · rw [low_map, may_map] at ho
      obtain ⟨⟨⟨l, r⟩, k'⟩, ha, e⟩ := ho
      replace e := congrArg (·.1.2) e
      intro x hx; dsimp only at e; rw [← e] at hx
      rcases List.mem_append.1 hx with hx | hx
      · exact hs x hx
      · cases r with
        | none => simp at hx
        | some r =>
          obtain rfl : x = _ := by simpa using hx
          simpa using (h.start _ _ _ _ _ (may_plain (Avoids.false _) ha).1).1.le

theorem guard_eq (h : Laws U bytes H) (Z : Env (Rom Q A) free Leak α) (k : Low P) :
    Z.run (under U (guardStep U bytes v lim) H) ({}, k) =
      Z.run (under U (hybStep U bytes v lim) H) ({}, k) :=
  (run_congr (fun s => Short s.1) (short_step h) (fun q s hs => by
    unfold under; rw [guard_of_short hs]) Z _ (by simp [Short])).symm

/-! ### Costs -/

/-- Prices of a hash query and of the calls to the world of keys. -/
structure Price where
  (hash key upkeep eval other load probe : ℕ)

def Price.k (p : Price) (q : KQ) : ℕ := p.key * q.wKey + p.upkeep * q.wUpkeep + p.eval * q.wEval +
  p.other * q.wOther + p.load * q.wLoad + p.probe * q.wProbe

def Price.h (p : Price) : ((Rom Q A).E ⊕ Q) ⊕ (KQ ⊕ Q × Point) → ℕ
  | .inr (.inl q) => p.k q
  | _ => p.hash

/-- The price of a query of the environment. -/
def Price.env (p : Price) (n cBlind cFin cVal : ℕ) : EQ Q A free → ℕ
  | .inl _ => p.probe + p.hash * (cVal + 1)
  | .inr (.hash ..) => p.hash
  | .inr (.key _) => p.key
  | .inr (.corrupt _) => 0
  | .inr (.upkeep _) => p.upkeep
  | .inr (.eval ..) => p.eval
  | .inr (.value ..) => p.hash * (3 * cVal + 1)
  | .inr (.check ..) => p.hash * (3 * cVal + 1)
  | .inr (.cli (.load _)) => p.load
  | .inr (.cli (.start ..)) => p.hash * cBlind
  | .inr (.cli (.finish ..)) => p.hash * (cFin + n * (cVal + 1))

theorem cost_plain (p : Price) {c : Comp Q (fun _ => A) β} {n} (h : c.QBound n) :
    (plain P c).Cost p.h (p.hash * n) := by
  have h1 : c.Cost (fun _ => p.hash) (p.hash * n) := by simpa using Cost.smul p.hash h
  have h2 : (hon c : (Rom Q A).Prog β).Cost (fun _ => p.hash) (p.hash * n) :=
    Cost.subst (fun _ => Cost.ask _) h1
  exact Cost.subst (fun _ => Cost.ask _) h2

theorem cost_kq (p : Price) (q : KQ) : (kq P q).Cost p.h (p.k q) := Cost.ask ..
theorem cost_named (p : Price) (q n) : (named P q n).Cost p.h p.hash := Cost.ask ..

theorem cost_mapM {Q : Type} {R : Q → Type} {w : Q → ℕ} {f : α → Comp Q R β} {n}
    (h : ∀ a, (f a).Cost w n) (l : List α) : (l.mapM f).Cost w (l.length * n) := by
  induction l with
  | nil => exact .pure ..
  | cons a l ih =>
    rw [List.mapM_cons]
    exact ((h a).bind fun _ => ih.bind (m := 0) fun _ => .pure ..).mono
      (by rw [List.length_cons, Nat.succ_mul]; omega)

variable (h : Setting U bytes free cKey cLoad cBlind cEval cFin cVal cExt)
include h

theorem cost_output (p : Price) (k : P.Key) (r t x δ n) :
    (output bytes k r t x δ n).Cost p.h (p.hash * (cVal + 1)) :=
  Cost.bind' (cost_plain p (h.more.symbol ..)) (m := p.hash) (fun | none => .pure .. | some _ => (cost_named ..).map _)
    (mul_add_one ..).ge

theorem cost_hybValue (p : Price) (sk : S.SK) (i t x s) :
    (hybValue bytes (P := P) sk i t x s).Cost p.h (p.hash * (2 * cVal + 1)) :=
  Cost.bind' (cost_plain p (h.more.permit ..)) (fun _ => (cost_output h p ..).bind (m := 0) fun _ => .pure ..)
    (le_of_eq (by ring))

theorem guard_cost (p : Price) (q : EQ Q A free) (s : Hyb C) :
    (guardStep U bytes v lim q s).Cost p.h (p.env S.nOut cBlind cFin cVal q) := by
  have ask : ∀ q : Q, (plain P (Comp.ask q)).Cost p.h p.hash := fun q => by
    simpa using cost_plain (P := P) p (Cost.ask q)
  have keys : (kq P .keys).Cost p.h 0 := by
    simpa [Price.k, KQ.wKey, KQ.wUpkeep, KQ.wEval, KQ.wOther, KQ.wLoad, KQ.wProbe] using cost_kq (P := P) p .keys
  have one : ∀ q n, p.k q ≤ n → (kq P q).Cost p.h n := fun q n e => (cost_kq p q).mono e
  rcases q with (e | q) | q
  · exact e.elim
  · simp only [guardStep, hybStep, hybHash, Price.env]
    split
    · refine (one _ p.probe (by simp [Price.k, KQ.wKey, KQ.wUpkeep, KQ.wEval, KQ.wOther, KQ.wLoad,
        KQ.wProbe])).bind fun ⟨i, k⟩ => ?_
      dsimp only; split
      · refine Cost.bind' (cost_plain p (h.more.symbol ..)) (m := p.hash) (fun c => ?_) (mul_add_one ..).ge
        split
        · split <;> exact (cost_named ..).map _
        · exact (ask _).map _
      · exact ((ask _).map _).mono (by nlinarith)
    · exact ((ask _).map _).mono (by nlinarith)
  rcases q with ⟨q, hq⟩ | src | i | i | ⟨i, t, r⟩ | ⟨i, t, x⟩ | ⟨i, t, x, y⟩ | l | ⟨k, t, xs⟩ | ⟨j, r⟩
  · exact (ask _).map _
  iterate 4
    exact (one _ _ (by simp [Price.env, Price.k, KQ.wKey, KQ.wUpkeep, KQ.wEval, KQ.wOther, KQ.wLoad,
      KQ.wProbe, Srv.wKey, Srv.wUpkeep, Srv.wEval, Srv.wValue, Srv.wCheck, Srv.wSession,
      Srv.wFinish])).map _
  · refine keys.bind' (fun ks => ?_) (zero_add _).le
    split
    · exact ((cost_hybValue h p ..).map _).mono (by simp only [Price.env]; gcongr; omega)
    · exact .pure ..
  · refine keys.bind' (fun ks => ?_) (zero_add _).le
    split
    · exact Cost.bind' (cost_hybValue h p ..) (fun _ => (cost_plain p (h.more.verdict ..)).map _)
        (le_of_eq (by simp only [Price.env]; ring))
    · exact .pure ..
  · exact (one _ _ (by simp [Price.env, Price.k, KQ.wKey, KQ.wUpkeep, KQ.wEval, KQ.wOther, KQ.wLoad,
      KQ.wProbe])).map _
  · simp only [guardStep, hybStep, hybCall]
    split
    · exact .pure ..
    · exact (cost_plain p (h.costs.start ..)).map _
  · simp only [guardStep]
    split_ifs with hg
    · simp only [hybCall]
      split
      · rename_i e ck st he _
        split_ifs
        · exact .pure ..
        refine Cost.bind' (cost_plain p (h.costs.finish ..)) (m := S.nOut * (p.hash * (cVal + 1)))
          (fun ⟨⟨l, d⟩, st⟩ => ?_) (le_of_eq (by simp only [Price.env]; ring))
        cases d with
        | none => exact .pure ..
        | some d =>
          refine Cost.bind' (cost_mapM (fun _ => cost_output h p ..) _) (m := 0) (fun _ => .pure ..) ?_
          rw [he] at hg
          rw [add_zero, List.length_zip]
          exact Nat.mul_le_mul_right _ ((min_le_left ..).trans (by simpa using hg))
      · exact .pure ..
    · exact .pure ..

omit h in
/-- The hash queries that the hybrid makes outside the world of keys. -/
def tHyb (n cBlind cFin cVal qH qV qS qF : ℕ) : ℕ :=
  qH * (cVal + 1) + qV * (3 * cVal + 1) + qS * cBlind + qF * (cFin + n * (cVal + 1))

omit h in
theorem Bound.env {Z : Env (Rom Q A) free Leak α} {qH u qU qE qV qL qS qF : ℕ}
    (hZ : Bound Z qH u qU qE qV qL qS qF) (p : Price) (n : ℕ) :
    Z.Cost (p.env n cBlind cFin cVal) (p.hash * tHyb n cBlind cFin cVal qH qV qS qF +
      (u * p.key + qU * p.upkeep + qE * p.eval + qL * p.load + qH * p.probe)) := by
  refine ((((((((hZ.hash.smul (p.probe + p.hash * (cVal + 1))).add (Cost.smul p.key hZ.key)).add
    (Cost.smul p.upkeep hZ.upkeep)).add (Cost.smul p.eval hZ.eval)).add
    (Cost.smul (p.hash * (3 * cVal + 1)) hZ.value)).add (Cost.smul p.load hZ.load)).add
    (Cost.smul (p.hash * cBlind) hZ.start)).add
    (Cost.smul (p.hash * (cFin + n * (cVal + 1))) hZ.finish)).mono_weight (fun q => ?_) |>.mono
    (le_of_eq (by unfold tHyb; ring))
  rcases q with (e | q) | q
  · exact e.elim
  · simp [Price.env]
  rcases q with ⟨q, hq⟩ | src | i | i | ⟨i, t, r⟩ | ⟨i, t, x⟩ | ⟨i, t, x, y⟩ | l | ⟨k, t, xs⟩ | ⟨j, r⟩ <;>
    simp [Price.env, Cli.wLoad, Cli.wStart, Cli.wFinish]
  nlinarith

theorem cost_servers (q : Srv) (s : S.Servers) : (S.servers q s).QBound ((cKey + 1) * q.wKey +
    cKey * q.wUpkeep + cEval * q.wEval +
    (cLoad + cBlind + cEval + cFin + cVal) * (q.wValue + q.wCheck + q.wSession + q.wFinish)) := by
  have on : ∀ {γ} (i) (d : γ) (c : S.SK → Bytes → Comp Q (fun _ => A) γ) n, (∀ a b, (c a b).QBound n) →
      (S.onKey s i d c).QBound n := fun i d c n hc => by
    unfold Scheme.onKey; split
    exacts [(hc _ _).map _, .pure ..]
  have rq : ∀ sk pk t xs, (S.request sk pk t xs).QBound (cLoad + cBlind) := fun sk pk t xs =>
    (h.costs.validate ..).bind fun | (_, none) => .pure .. | (_, some _) => (h.costs.blind ..).map _
  cases q <;> simp only [Scheme.servers, Srv.wKey, Srv.wUpkeep, Srv.wEval, Srv.wValue, Srv.wCheck,
    Srv.wSession, Srv.wFinish, mul_one, mul_zero, add_zero, zero_add]
  case key src =>
    refine Cost.bind' (n := 1) (m := cKey) ?_ (fun ⟨seed, s⟩ => ?_) (by omega)
    · rcases src with _ | ⟨j, l⟩
      · exact (Cost.coin ..).map _
      · simp only [Scheme.newSeed]; split_ifs
        · exact .pure ..
        · exact (Cost.coin _ 0).bind' (fun _ => (h.costs.derive ..).bind (m := 0) fun _ => .pure ..) le_rfl
    · cases seed
      · exact .pure ..
      · exact (h.costs.keyGen _).bind (m := 0) fun _ => .pure ..
  case corrupt => exact on _ _ _ _ fun _ _ => .pure ..
  case upkeep => exact on _ _ _ _ fun _ _ => (h.costs.upkeep _).map _
  case eval => exact on _ _ _ _ fun _ _ => (h.costs.blindEval ..).map _
  case value => exact on _ _ _ _ fun _ _ => ((h.costs.evaluate ..).map _).mono (by omega)
  case check => exact on _ _ _ _ fun _ _ => ((h.costs.verify ..).map _).mono (by omega)
  case session =>
    refine on _ _ _ _ fun _ _ => Cost.map (Cost.bind' (rq ..) (m := cEval + cFin) ?_ (by omega)) _
    rintro ⟨_, _ | ⟨_, _⟩⟩
    · exact .pure ..
    · exact (h.costs.blindEval ..).bind fun
        | (_, none) => .pure ..
        | (_, some _) => (h.costs.finalize ..).bind (m := 0) fun _ => .pure ..
  case start => exact Cost.bind' (on _ _ _ _ fun _ _ => rq ..) (m := 0) (fun _ => .pure ..) (by omega)
  case finish =>
    split
    · exact ((h.costs.finalize ..).map _).mono (by omega)
    · exact .pure ..

end Sylvanite.Final.Uc

import Sylvanite.Proof.Math.Final.Basic
import Sylvanite.Proof.Math.Final.Average
import Sylvanite.Proof.Math.Extra.Final.RedServers
/-! The honest clients of the server games are replaced by simulated ones. -/
open ENNReal
namespace Sylvanite
open Sylvanite.Comp hiding pure

/-- Two programs that ask the same queries and toss the same coins, with related results. -/
inductive Comp.Twin {Q : Type} {R : Q → Type} {α β : Type} (Ψ : α → β → Prop) :
    Comp Q R α → Comp Q R β → Prop
  | pure {a b} : Ψ a b → Twin Ψ (.pure a) (.pure b)
  | query (q) {k : R q → _} {k' : R q → _} : (∀ r, Twin Ψ (k r) (k' r)) → Twin Ψ (.query q k) (.query q k')
  | sample {γ : Type} (p : PMF γ) {k : γ → _} {k' : γ → _} : (∀ r, Twin Ψ (k r) (k' r)) →
      Twin Ψ (.sample p k) (.sample p k')

namespace Comp.Twin
variable {Q : Type} {R : Q → Type} {α β γ σ : Type} {Ψ : α → β → Prop}

theorem bind (c : Comp Q R γ) {k : γ → Comp Q R α} {k' : γ → Comp Q R β}
    (h : ∀ a, Twin Ψ (k a) (k' a)) : Twin Ψ (c >>= k) (c >>= k') := by
  induction c with
  | pure a => exact h a
  | query q _ ih => exact .query q ih
  | sample p _ ih => exact .sample p ih

theorem lift {c : Comp Q R α} {c' : Comp Q R β} (h : Twin Ψ c c') (g : ∀ q, σ → PMF (R q × σ))
    (t : σ) : Lift (fun o o' => Ψ o.1 o'.1 ∧ o.2 = o'.2) 0 (c.run g t) (c'.run g t) := by
  induction h generalizing t with
  | pure h => exact Lift.pure ⟨h, rfl⟩
  | query q _ ih => exact Lift.bind_same _ fun o _ => ih _ _
  | sample p _ ih => exact Lift.bind_same _ fun o _ => ih _ _
end Comp.Twin

namespace Final.Scheme
open Model
variable {Q : Type} {R : Q → Type} {Leak : Type} (S : Scheme Q R Leak) {M : Model Q R} {α : Type}

/-- The scheme with another Blind and Finalize. -/
@[reducible] def reclient (St : Type)
    (b : S.CK → Bytes → List Bytes → Comp Q R (Leak × Option (Bytes × St)))
    (f : St → Bytes → Comp Q R ((Leak × Option (List Bytes)) × St)) : Scheme Q R Leak :=
  { S with St := St, blind := b, finalize := f }

variable {St : Type} {b : S.CK → Bytes → List Bytes → Comp Q R (Leak × Option (Bytes × St))}
  {f : St → Bytes → Comp Q R ((Leak × Option (List Bytes)) × St)}

/-- The state of client session `a`. -/
def stOf {A : Type} (l : List (Option (A × St))) (a : Option ℕ) : Option St :=
  a.bind fun a => (l.getD a none).map Prod.snd

structure Carried (s : Final.Servers S.SK St) (r : S.Carry × Final.Clients S.CK St) : Prop where
  keys : s.keys = r.1.1.keys
  masters : s.masters = r.1.1.masters
  labels : s.labels = r.1.1.labels
  nk : r.2.keys.length = r.1.2.2
  ns : r.2.sessions.length = r.1.2.2
  lt : ∀ a, some a ∈ r.1.2.1 → a < r.1.2.2
  inj : ∀ i j a : ℕ, r.1.2.1[i]? = some (some a) → r.1.2.1[j]? = some (some a) → i = j
  sess : s.sessions = r.1.2.1.map (stOf r.2.sessions)

theorem map_stOf_append {A : Type} {l l' : List (Option (A × St))} {m : List (Option ℕ)}
    (h : ∀ a, some a ∈ m → a < l.length) : m.map (stOf (l ++ l')) = m.map (stOf l) :=
  List.map_congr_left fun a ha => by
    cases a with
    | none => rfl
    | some a => simp [stOf, List.getElem?_append_left (h a ha)]

theorem map_stOf_set' {A : Type} {l : List (Option (A × St))} {m : List (Option ℕ)} {j a : ℕ} {x : A}
    {st : St} (hj : m[j]? = some (some a)) (ha : a < l.length)
    (inj : ∀ i, m[i]? = some (some a) → i = j) :
    (m.map (stOf l)).set j (some st) = m.map (stOf (l.set a (some (x, st)))) := by
  refine List.ext_getElem? fun i => ?_
  by_cases e : j = i
  · subst e
    have := (List.getElem?_eq_some_iff.1 hj).1
    simp [this, stOf, ha, (List.getElem?_eq_some_iff.1 hj).2]
  · rw [List.getElem?_set_ne e, List.getElem?_map, List.getElem?_map]
    rcases hi : m[i]? with _ | _ | a'
    · rfl
    · rfl
    · have : a ≠ a' := fun e' => e (inj i (e' ▸ hi)).symm
      simp [stOf, List.getElem?_set_ne this]

theorem carry_step (q : Srv) (s : Final.Servers S.SK St) (r : S.Carry × Final.Clients S.CK St)
    (h : S.Carried s r) :
    Comp.Twin (fun o o' => o.1 = o'.1 ∧ S.Carried o.2 o'.2)
      (hon ((S.reclient St b f).servers q s) : M.Prog _)
      (through S.carry (fun q s => hon (((S.reclient St b f).clients ⊤) q s)) q r) := by
  obtain ⟨⟨s', m, n⟩, c⟩ := r
  obtain ⟨ks, ms, ls, ss⟩ := s
  obtain ⟨ks', ms', ls', ss'⟩ := s'
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  dsimp only at h1 h2 h3 h4 h5 h6 h7 h8
  subst h1 h2 h3 h8
  rw [through_serve]
  have hr : S.Carried ⟨ks, ms, ls, m.map (stOf c.sessions)⟩ ((⟨ks, ms, ls, ss'⟩, m, n), c) :=
    ⟨rfl, rfl, rfl, h4, h5, h6, h7, rfl⟩
  have hn : some n ∉ m := fun e => (h6 n e).false
  have hlt : ∀ a, some a ∈ m → a < c.sessions.length := h5 ▸ h6
  have hlt' : ∀ a, some a ∈ m → a < n + 1 := fun a e => (h6 a e).trans n.lt_succ_self
  have grow : ∀ (o : Option ℕ), (∀ a, o = some a → a = n) → ∀ i j a : ℕ,
      (m ++ [o])[i]? = some (some a) → (m ++ [o])[j]? = some (some a) → i = j := by
    intro o ho i j a hi hj
    have key : ∀ i : ℕ, (m ++ [o])[i]? = some (some a) →
        (m[i]? = some (some a) ∧ a < n) ∨ (i = m.length ∧ a = n) := fun i hi => by
      by_cases e : i < m.length
      · rw [List.getElem?_append_left e] at hi
        exact .inl ⟨hi, h6 a (List.mem_of_getElem? hi)⟩
      · have l := (List.getElem?_eq_some_iff.1 hi).1
        have e' : i = m.length := by simp at l; omega
        subst e'; simp at hi; exact .inr ⟨rfl, ho a hi⟩
    rcases key i hi with x | x <;> rcases key j hj with y | y
    exacts [h7 i j a x.1 y.1, by omega, by omega, by omega]
  cases q with
  | key src =>
    rcases src with _ | ⟨j, l⟩
    · simp [servers, carry, newSeed, map_def]
      exact .bind _ fun _ => .bind _ fun _ => .pure ⟨rfl, rfl, rfl, rfl, h4, h5, h6, h7, rfl⟩
    · by_cases e : (j, l) ∈ ls <;> simp [servers, carry, newSeed, map_def, e]
      · exact .pure ⟨rfl, rfl, rfl, rfl, h4, h5, h6, h7, rfl⟩
      · exact .bind _ fun _ => .bind _ fun _ => .bind _ fun _ =>
          .pure ⟨rfl, rfl, rfl, rfl, h4, h5, h6, h7, rfl⟩
  | session i t xs shown =>
    simp only [servers, carry, onKey]
    rcases hk : ks[i]? with _ | _ | k <;>
      simp [map_def, session, request, loadStart, clients]
    · exact .pure ⟨rfl, hr⟩
    · exact .pure ⟨rfl, hr⟩
    refine .bind _ ?_
    rintro ⟨l₀, _ | ck⟩ <;> simp [← h4]
    · exact .pure ⟨rfl, rfl, rfl, rfl, by simp [h4], by simp [h5, h4], h4 ▸ hlt', h7,
        (map_stOf_append hlt).symm⟩
    refine .bind _ ?_
    rintro ⟨l₁, _ | ⟨req, st⟩⟩ <;> simp [map_def]
    · exact .pure ⟨rfl, rfl, rfl, rfl, by simp [h4], by simp [h5, h4], h4 ▸ hlt', h7,
        (map_stOf_append hlt).symm⟩
    refine .bind _ ?_
    rintro ⟨l₂, _ | resp⟩ <;> simp [clients, h4, ← h5]
    · exact .pure ⟨rfl, rfl, rfl, rfl, by simp [h4, h5], by simp, h5 ▸ hlt', h7,
        (map_stOf_append hlt).symm⟩
    refine .bind _ fun o => .pure ⟨rfl, rfl, rfl, rfl, by simp [h4, h5], by simp, h5 ▸ hlt', h7,
        (map_stOf_append hlt).symm⟩
  | start i t xs =>
    simp only [servers, carry, onKey]
    rcases hk : ks[i]? with _ | _ | k <;>
      simp [map_def, request, loadStart, clients]
    · exact .pure ⟨rfl, rfl, rfl, rfl, h4, h5, by simpa using h6, grow _ (by simp), by simp [stOf]⟩
    · exact .pure ⟨rfl, rfl, rfl, rfl, h4, h5, by simpa using h6, grow _ (by simp), by simp [stOf]⟩
    have lt : ∀ a, some a ∈ m ++ [some n] → a < n + 1 := fun a e => by
      rcases List.mem_append.1 e with e | e
      · exact hlt' a e
      · simp at e; omega
    refine .bind _ ?_
    rintro ⟨l₀, _ | ck⟩ <;> simp [← h4]
    · exact .pure ⟨rfl, rfl, rfl, rfl, by simp [h4], by simp [h5, h4], h4 ▸ lt,
        h4 ▸ grow _ (by simp), by simp [map_stOf_append hlt, stOf, h4, ← h5]⟩
    refine .bind _ ?_
    rintro ⟨l₁, o⟩
    exact .pure ⟨rfl, rfl, rfl, rfl, by simp [h4], by simp [h5, h4], h4 ▸ lt,
      h4 ▸ grow _ (by simp), by cases o <;> simp [map_stOf_append hlt, stOf, h4, ← h5]⟩
  | finish j resp =>
    simp only [servers, carry, List.getElem?_map]
    rcases hj : m[j]? with _ | _ | a
    · exact .pure ⟨rfl, hr⟩
    · exact .pure ⟨rfl, hr⟩
    have ha := hlt a (List.mem_of_getElem? hj)
    rcases hs : c.sessions[a]? with _ | _ | ⟨x, st⟩ <;>
      simp [stOf, clients, hs, map_def]
    · exact .pure ⟨rfl, hr⟩
    · exact .pure ⟨rfl, hr⟩
    exact .bind _ fun o => .pure ⟨rfl, rfl, rfl, rfl, h4, by simp [h5], h6, h7,
      map_stOf_set' hj ha fun i hi => h7 i j a hi hj⟩
  | corrupt i | upkeep i | eval i | value i | check i =>
    simp only [servers, carry, onKey]
    rcases ks[i]? with _ | _ | k <;> simp [map_def] <;>
      first | exact .pure ⟨rfl, hr⟩ | exact .bind _ fun _ => .pure ⟨rfl, hr⟩

/-- **The servers' world seen from the clients**, exactly and in any model. -/
theorem real_reclient (A : M.Adv Srv (Srv.Ans Leak) α) :
    (S.reclient St b f).real A = (S.reclient St b f).withClients ⊤ (S.asEnv A) := by
  unfold real withClients asEnv
  rw [serve_map, serve_wrap, serve_eq_drive]
  have := run_lift_of (M := M) (Ψ := fun o o' => o.1 = o'.1) fun t =>
    (drive_lift (M := M) S.Carried (fun q s r t h => (S.carry_step (b := b) (f := f) q s r h).lift
      M.step t |>.mono (fun _ _ x => ⟨x.1.1, x.1.2, x.2⟩) le_rfl) A
      (s := {}) (s' := (({}, [], 0), {})) ⟨rfl, rfl, rfl, rfl, rfl, by simp, by simp, rfl⟩ t).mono
      (fun _ _ x => x.1) le_rfl
  simp only [run_map', PMF.map_comp]
  exact close_zero (this.close fun _ _ x => x)

theorem real_asEnv (A : M.Adv Srv (Srv.Ans Leak) α) : S.real A = S.withClients ⊤ (S.asEnv A) :=
  S.real_reclient (b := S.blind) (f := S.finalize) A

theorem simulated_asEnv (X : S.ClientSim) (e : Bool) (A : M.Adv Srv (Srv.Ans Leak) α) :
    (S.simulated X e).real A = (S.simulated X e).withClients ⊤ (S.asEnv A) :=
  S.real_reclient (b := (S.simulated X e).blind) (f := (S.simulated X e).finalize) A

/-! ### Costs -/

/-- Bounds on hash queries and on the calls of each kind. -/
structure SrvBound {α} (A : M.Adv Srv (Srv.Ans Leak) α) (qH qK qU qE qF qV qS qN : ℕ) : Prop where
  hash : Hashes A qH
  key : Calls A Srv.wKey qK
  upkeep : Calls A Srv.wUpkeep qU
  eval : Calls A Srv.wEval qE
  value : Calls A Srv.wValue qF
  check : Calls A Srv.wCheck qV
  session : Calls A Srv.wSession qS
  finish : Calls A Srv.wFinish qN

variable {S} {X : S.ClientSim} {cKey cLoad cBlind cEval cFin cVal : ℕ}

/-- A bound on the hash queries that the servers make for one call, without those of the clients. -/
def wServe (cKey cEval cVal : ℕ) (q : Srv) : ℕ :=
  (1 + cKey) * q.wKey + cKey * q.wUpkeep + cEval * (q.wEval + q.wSession) +
    cVal * (q.wValue + q.wCheck)

theorem cost_onKey {β} {s : S.Servers} {i} {d : β} {c n} (h : ∀ k pk, (c k pk).QBound n) :
    (S.onKey s i d c).QBound n := by
  unfold onKey; split
  exacts [(h _ _).map _, .pure ..]

theorem cost_servers (hC : S.Costs X cKey cLoad cBlind cEval cFin cVal) (q : Srv) (s : S.Servers)
    (h : q.wSession = 0) (h' : q.wFinish = 0) : (S.servers q s).QBound (wServe cKey cEval cVal q) := by
  cases q <;> simp only [servers, wServe, Srv.wKey, Srv.wUpkeep, Srv.wEval, Srv.wSession,
    Srv.wValue, Srv.wCheck, Srv.wFinish, mul_zero, mul_one, add_zero, zero_add] at h h' ⊢
  case key src =>
    refine Cost.bind ?_ ?_
    · rcases src with _ | ⟨j, l⟩ <;> simp only [newSeed]
      · exact (Cost.coin _ _).map _
      · split
        · exact .pure ..
        · exact (Cost.coin _ 0).bind' (m := 1)
            (fun _ => (hC.derive _ _).bind (m := 0) fun _ => .pure ..) le_rfl
    · rintro ⟨_ | seed, s⟩
      · exact .pure ..
      · exact (hC.keyGen _).bind (m := 0) fun _ => .pure ..
  case corrupt => exact cost_onKey fun _ _ => .pure ..
  case upkeep => exact cost_onKey fun _ _ => (hC.upkeep _).map _
  case eval => exact cost_onKey fun _ _ => (hC.blindEval ..).map _
  case value => exact cost_onKey fun _ _ => (hC.evaluate ..).map _
  case check => exact cost_onKey fun _ _ => (hC.verify ..).map _
  all_goals omega

theorem hashes_carry (hC : S.Costs X cKey cLoad cBlind cEval cFin cVal) (q : Srv) (s : S.Carry) :
    Hashes (S.carry (M := M) q s) (wServe cKey cEval cVal q) := by
  have ls : ∀ sk pk t xs n, Hashes (S.loadStart (M := M) sk pk t xs n) 0 := fun _ _ _ _ _ =>
    (Hashes.call _).bind (m := 0) fun _ => (Hashes.call _).bind (m := 0) fun _ => .pure ..
  obtain ⟨s, m, n⟩ := s
  cases q with
  | session i t xs shown =>
    simp only [carry]; split
    · refine ((ls ..).bind (m := cEval) ?_).mono
        (by simp [wServe, Srv.wKey, Srv.wUpkeep, Srv.wEval, Srv.wSession])
      rintro ⟨l, _ | req⟩
      · exact .pure ..
      refine (Hashes.hon (hC.blindEval ..)).bind (m := 0) ?_
      rintro ⟨l, _ | resp⟩
      · exact .pure ..
      · exact (Hashes.call _).bind (m := 0) fun _ => .pure ..
    · exact .pure ..
  | start i t xs =>
    simp only [carry]; split
    exacts [((ls ..).map _).mono zero_le, .pure ..]
  | finish j r =>
    simp only [carry]; split
    exacts [((Hashes.call _).map _).mono zero_le, .pure ..]
  | _ => exact (Hashes.hon (cost_servers hC _ _ rfl rfl)).map _

theorem calls_carry {w : Cli (List Bytes) → ℕ} {a z : ℕ}
    (h : ∀ pk r k t xs, w (.load (.full pk r)) + w (.start k t xs) ≤ a) (h' : ∀ j r, w (.finish j r) ≤ z)
    (q : Srv) (s : S.Carry) :
    Calls (S.carry (M := M) q s) w ((a + z) * q.wSession + z * q.wFinish) := by
  have ls : ∀ sk pk t xs n, Calls (S.loadStart (M := M) sk pk t xs n) w a := fun _ _ _ _ _ =>
    ((Calls.call _ _).bind fun _ => (Calls.call _ _).bind (m := 0) fun _ => .pure ..).mono (h ..)
  obtain ⟨s, m, n⟩ := s
  cases q with
  | session i t xs shown =>
    simp only [carry]; split
    · refine ((ls ..).bind (m := z) ?_).mono (by simp [Srv.wSession])
      rintro ⟨l, _ | req⟩
      · exact .pure ..
      refine ((Calls.alone _ _).bind (m := z) ?_).mono (by simp)
      rintro ⟨l, _ | resp⟩
      · exact .pure ..
      · exact ((Calls.call _ _).bind (m := 0) fun _ => .pure ..).mono (h' ..)
    · exact .pure ..
  | start i t xs =>
    simp only [carry]; split
    exacts [((ls ..).map _).mono (by simp [Srv.wSession, Srv.wFinish]), .pure ..]
  | finish j r =>
    simp only [carry]; split
    exacts [((Calls.call _ _).map _).mono (by simpa [Srv.wSession, Srv.wFinish] using h' ..), .pure ..]
  | _ => exact ((Calls.alone _ _).map _).mono zero_le

variable {A : M.Adv Srv (Srv.Ans Leak) α} {qH qK qU qE qF qV qS qN : ℕ}

theorem SrvBound.serve (h : SrvBound A qH qK qU qE qF qV qS qN) (cKey cEval cVal : ℕ) :
    Calls A (wServe cKey cEval cVal)
      ((1 + cKey) * qK + cKey * qU + cEval * (qE + qS) + cVal * (qF + qV)) :=
  (((h.key.smul _).add (h.upkeep.smul _)).add ((h.eval.add h.session).smul _)).add
    ((h.value.add h.check).smul _)

theorem asEnv_bound (hC : S.Costs X cKey cLoad cBlind cEval cFin cVal)
    (h : SrvBound A qH qK qU qE qF qV qS qN) : EnvBound (S.asEnv A)
      (qH + ((1 + cKey) * qK + cKey * qU + cEval * (qE + qS) + cVal * (qF + qV))) qS qS (qS + qN) := by
  have c := fun a z => (h.session.smul (a + z)).add (h.finish.smul z)
  refine ⟨(Hashes.wrap (hashes_carry hC) h.hash (h.serve ..) _).map _, ?_, ?_, ?_⟩
  · exact ((Calls.wrap (calls_carry (a := 1) (z := 0) (fun _ _ _ _ _ => le_rfl) fun _ _ => le_rfl)
      (c ..) _).map _).mono (by simp)
  · exact ((Calls.wrap (calls_carry (a := 1) (z := 0) (fun _ _ _ _ _ => le_rfl) fun _ _ => le_rfl)
      (c ..) _).map _).mono (by simp)
  · exact ((Calls.wrap (calls_carry (a := 0) (z := 1) (fun _ _ _ _ _ => le_rfl) fun _ _ => le_rfl)
      (c ..) _).map _).mono (by simp)

theorem asEnv_short (A : M.Adv Srv (Srv.Ans Leak) α) : Calls (S.asEnv A) Cli.wShort 0 :=
  (Calls.wrap (fun q s => (calls_carry (a := 0) (z := 0) (fun _ _ _ _ _ => le_rfl)
    (fun _ _ => le_rfl) q s).mono (by simp)) (Calls.zero A) _).map _

/-- **Simulated clients in the servers' world.** -/
theorem real_sim {ε} (hs : S.SimCore X M ε) (hC : S.Costs X cKey cLoad cBlind cEval cFin cVal)
    (h : SrvBound A qH qK qU qE qF qV qS qN) :
    Close (ε (qH + ((1 + cKey) * qK + cKey * qU + cEval * (qE + qS) + cVal * (qF + qV))) qS qS
      (qS + qN)) (S.real A) ((S.simulated X false).real A) := by
  rw [real_asEnv, simulated_asEnv]
  exact hs _ _ _ _ _ (asEnv_bound hC h) (asEnv_short A)

end Final.Scheme
end Sylvanite

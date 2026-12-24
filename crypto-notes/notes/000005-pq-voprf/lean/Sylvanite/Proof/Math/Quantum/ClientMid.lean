import Sylvanite.Proof.Math.Quantum.ClientKeep
import Sylvanite.Proof.Math.Quantum.ClientTrack
import Sylvanite.Proof.Math.Quantum.ClientDefs
import Sylvanite.Proof.Math.Protocol.Client.Session
import Sylvanite.Proof.Math.Protocol.Bytes.Watch
/-! Clients whose sessions are all-dummy whenever the key and the points are fit. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite
open Sylvanite.Comp hiding pure
open Privacy Quantum

namespace Suite
variable {S : Suite} (Good : S.P.PkWit → Prop)

abbrev Attempts (S : Suite) := Comp S.cl.Q S.cl.R (ℕ × Option (S.Request × S.ClientState))
abbrev Body (S : Suite) := S.ClientKey → S.H.Tag → S.Inputs → (Fin S.P.e → S.P.F) →
  (Fin S.P.nMain → S.P.F) → S.Attempts

/-- The key has a good witness, and no point is zero or cancels the key. -/
def Fit (ck : S.ClientKey) (h : Fin S.P.e → S.P.F) (x : Fin S.P.nMain → S.P.F) : Prop :=
  (∃ w : S.P.PkWit, w.Encrypts ck.K ∧ Good w) ∧
    ∀ i, x i ≠ 0 ∧ S.P.tagKey (S.keyOf Good ck.K) h + x i ≠ 0

/-- All-dummy attempts, and the client state that the slot values and the key determine. -/
noncomputable def dummyBody : S.Body := fun ck tag xs h x =>
  retryN (S.dummyAttempt ck tag h) S.P.blindTries >>= fun o => coin S.Dsel >>= fun sel => .pure
    (o.1, o.2.map fun r =>
      (r.1, S.rebuild ck tag xs (S.P.tagKey (S.keyOf Good ck.K) h) x r.1.ct r.2 sel))

open Classical in
noncomputable def realBody : S.Body := fun ck tag xs h x =>
  if ∃ i, x i = 0 then .pure (0, none) else retryN (S.blindAttempt ck tag xs h x) S.P.blindTries

open Classical in
noncomputable def midBody : S.Body := fun ck tag xs h x =>
  if Fit Good ck h x then dummyBody Good ck tag xs h x else realBody ck tag xs h x

noncomputable def blindBy (body : S.Body) (ck : S.ClientKey) (tag : S.H.Tag) (xs : S.Inputs) :
    S.M (ℕ × Option (S.Request × S.ClientState)) :=
  hash (.ht ck.kid tag) >>= fun r => (S.H.toH r).elim (.pure (0, none)) fun h =>
    (forFin fun i => S.H.toX <$> hash (.h1 ck.kid tag (xs i))) >>= fun x =>
      liftCl (body ck tag xs h x)

theorem blindN_eq (ck tag xs) : S.blindN ck tag xs = blindBy realBody ck tag xs := by
  unfold blindN blindBy realBody
  congr 1; funext r
  cases S.H.toH r with
  | none => rfl
  | some h => dsimp only [Option.elim]; congr 1; funext x; split_ifs <;> rfl

/-- The attempts of one session ask at most `c` queries. When the key and the points are fit, they are within
`ε B` of all-dummy attempts in every quantum context of `B` calls before and `B` after. -/
structure QSession (c : ℕ) (ε : ℕ → ℝ≥0∞) : Prop where
  real : ∀ ck tag xs h x, (retryN (S.blindAttempt ck tag xs h x) S.P.blindTries).QBound c
  dummy : ∀ ck tag h, (retryN (S.dummyAttempt ck tag h) S.P.blindTries).QBound c
  close : ∀ (M : Reg S.cl.Q) B ck tag xs r h x, S.H.toH r = some h → Fit Good ck h x →
    QCC (M := M) (fun _ => True) (ε B) B B
      (hon (retryN (S.blindAttempt ck tag xs h x) S.P.blindTries)) (hon (dummyBody Good ck tag xs h x))

variable {Good} {c : ℕ} {ε : ℕ → ℝ≥0∞}

theorem QSession.qb_real (h : QSession Good c ε) (ck tag xs hh x) :
    (realBody (S := S) ck tag xs hh x).QBound c := by
  unfold realBody; split_ifs
  exacts [.pure _ _, h.real ..]

theorem QSession.qb_mid (h : QSession Good c ε) (ck tag xs hh x) :
    (midBody Good ck tag xs hh x).QBound c := by
  unfold midBody; split_ifs
  exacts [(h.dummy ..).bind (m := 0) fun _ => .sample _ _ _ fun _ => .pure _ _, h.qb_real ..]

theorem QSession.body (hs : QSession Good c ε) (M : Reg S.cl.Q) (B ck tag xs) {r h} (x)
    (e : S.H.toH r = some h) : QCC (M := M) (fun _ => True) (ε B) B B
      (hon (realBody ck tag xs h x)) (hon (midBody Good ck tag xs h x)) := by
  unfold midBody; split_ifs with f
  · rw [realBody, if_neg (by simpa using fun i => (f.2 i).1)]; exact hs.close M B ck tag xs r h x e f
  · exact (WE.refl _).qcc

theorem qb_points (kid tag) (xs : S.Inputs) :
    (forFin fun i => S.H.toX <$> hash (.h1 kid tag (xs i)) : S.M _).QBound S.P.nMain :=
  Seeding.BW.qb_forFin fun _ => (Cost.ask (w := fun _ => 1) _).map _

theorem qb_blindBy {body : S.Body} (h : ∀ ck tag xs hh x, (body ck tag xs hh x).QBound c) (ck tag xs) :
    (blindBy body ck tag xs).QBound (1 + S.P.nMain + c) := by
  refine .bind' (m := S.P.nMain + c) (Cost.ask _) (fun r => ?_) (by omega)
  cases S.H.toH r
  · exact .pure _ _
  · exact (qb_points ..).bind fun _ => Cost.subst (fun _ => Cost.ask _) (h ..)

end Suite

namespace Final
open Function (partialInv)
open Suite Seeding
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (W : (C.suite N).Codec)
  {Good : P.PkWit → Prop} {α : Type} {c cL : ℕ} {ε : ℕ → ℝ≥0∞}

/-- A program of the suite over strings and typed queries. -/
noncomputable abbrev up (c : (C.suite N).M α) : Comp (TQ C N) (TR C N) α :=
  liftR ((C.seeding N).lift c)

/-- `attempts` with the attempts of Blind given by `body`. -/
noncomputable def withBody (body : (C.suite N).Body) : Parties C N ℕ :=
  { attempts W with
    blind := fun ck info inputs _ =>
      match partialInv W.tag info, partialInv W.inputs inputs with
      | some t, some xs => (fun r => (r.1, r.2.map fun o => (W.req o.1, o.2))) <$>
          (C.seeding N).lift (blindBy body ck t xs)
      | _, _ => pure (0, none) }

theorem ideal_eq : ideal W = withBody W realBody := by
  simp only [ideal, withBody, blindN_eq]; rfl

variable (C N) in
/-- The queries of the client proof. -/
def clEmb : Emb (C.suite N).cl.R (TR C N) where
  dec | .inr (.inl (.inr (.inl q))) => some ⟨q, .refl _⟩ | _ => none
  inj := by
    rintro (q | (q | q | q) | q) (q' | (q' | q' | q') | q') a a' h h' e <;> cases h <;> cases h'
    cases e; rfl

theorem keep_liftCl (p : Comp (C.suite N).cl.Q (C.suite N).cl.R α) (L) :
    (up (liftCl p)).sim (clEmb C N).keep.cl L = (·, L) <$> p := by
  induction p with
  | pure a => rfl
  | sample p k ih => exact congrArg _ (funext ih)
  | query q k ih =>
    refine (sim_query ..).trans ?_
    rw [(clEmb C N).keep_cl (q := .inr (.inl (.inr (.inl q)))) (a := ⟨q, .refl _⟩) rfl L]
    exact congrArg _ (funext ih)

theorem qb_upLift {p : (C.suite N).M α} {n} (h : p.QBound n) : (up p).QBound (3 * n) :=
  (BW.qb_lift h).liftR

theorem qb_finalize (st r) : ((C.suite N).finalize st r).QBound (1 + P.nMain) := by
  refine .bind (n := 1) ?_ fun b => ?_
  · unfold accept; split_ifs
    exacts [.pure _ _, .pure _ _, (Cost.ask _).bind (m := 0) fun _ => .pure _ _]
  · split_ifs
    · refine Cost.map (BW.qb_forFin fun i => ?_) _
      exact Client.hash_cost (fun _ => 1) _
    · exact .pure _ _

/-- Hash queries of the clients. -/
def wCli (cL cS cF : ℕ) (q : Cli (List Bytes)) : ℕ := cL * q.wLoad + cS * q.wStart + cF * q.wFinish

theorem qb_fullOnly {Q R Leak} {S : Scheme Q R Leak} {cS cF} (hv : ∀ pk r, (S.validate pk r).QBound cL)
    (hb : ∀ k t xs, (S.blind k t xs).QBound cS) (hf : ∀ st r, (S.finalize st r).QBound cF) (q s) :
    (S.fullOnly q s).QBound (wCli cL cS cF q) := by
  rcases q with (⟨pk, ref⟩ | _) | ⟨k, t, xs⟩ | ⟨j, r⟩ <;>
    simp only [Scheme.fullOnly, Scheme.clients, wCli, Cli.wLoad, Cli.wStart, Cli.wFinish]
  · exact (hv ..).bind' (fun _ => .pure _ 0) (by simp)
  · exact .pure _ _
  · split
    exacts [(hb ..).bind' (fun _ => .pure _ 0) (by simp), .pure _ _]
  · split
    · split_ifs
      exacts [.pure _ _, (hf ..).bind' (fun _ => .pure _ 0) (by simp)]
    · exact .pure _ _

theorem qb_validate (hv : ∀ b, ((C.seeding N).wValidate W b).QBound cL) (pk r) :
    ((typed W (attempts W) Good).validate pk r).QBound cL :=
  Cost.map (Cost.liftR (Cost.map (hv _) _)) _

theorem qb_fin (st r) : ((typed W (attempts W) Good).finalize st r).QBound (3 * (1 + P.nMain)) := by
  rcases st with _ | st
  · exact .pure _ _
  refine Cost.map (Cost.liftR (Cost.map ?_ _)) _
  unfold wFinalize; split
  exacts [BW.qb_lift (qb_finalize ..), .pure _ _]

theorem blindBy_qcc (hs : QSession (S := C.suite N) Good c ε) (M : Reg (C.suite N).cl.Q) (B ck t xs L) :
    QCC (M := M) (fun _ => True) (ε (B + 3 + 3 * P.nMain)) B B
      (hon ((up (blindBy realBody ck t xs)).sim (clEmb C N).keep.cl L))
      (hon ((up (blindBy (midBody Good) ck t xs)).sim (clEmb C N).keep.cl L)) := by
  have cost : ∀ {β n} {p : (C.suite N).M β}, p.QBound n → ∀ L,
      (hon (M := M) ((up p).sim (clEmb C N).keep.cl L)).Cost (wq fun _ => True) (3 * n) :=
    fun h L => cost_hon_le _ (Cost.sim (Local.cl_cost _) (qb_upLift h) L)
  have ub : ∀ {β γ} (p : (C.suite N).M β) (k : β → (C.suite N).M γ), up (p >>= k) = up p >>= fun a => up (k a) :=
    fun p k => by simp only [up, lift, liftR, subst_bind]
  simp only [blindBy, ub, sim_bind, hon_bind]
  refine QCC.right (cost (Cost.ask _) L) fun o => ?_
  cases e : (C.suite N).H.toH o.1 with
  | none => exact (WE.refl _).qcc
  | some h =>
    simp only [Option.elim, ub, sim_bind, hon_bind]
    refine QCC.right (cost (qb_points ..) _) fun o => ?_
    simp only [keep_liftCl, map_def, hon_bind]
    have := hs.body M (B + 3 + 3 * P.nMain) ck t xs o.1 e
    refine QCC.left (m := 0) ⟨fun γ K hK => this.1 γ K fun a => (hK a).mono (by omega),
      fun γ K hK => this.2 γ K fun a => (hK a).mono (by omega)⟩ fun _ => .pure _ _

/-- Blind on strings. -/
noncomputable def blindW (body : (C.suite N).Body) (ck : (C.suite N).ClientKey) (t : Bytes)
    (xs : List Bytes) : Comp (TQ C N) (TR C N) (ℕ × Option (Bytes × Option (C.suite N).ClientState)) :=
  coin (PMF.uniformOfFintype Digest) >>= fun _ =>
    match partialInv W.tag t, partialInv W.inputs xs with
    | some t, some xs => (fun r => (r.1, r.2.map fun o => (W.req o.1, some o.2))) <$>
        up (blindBy body ck t xs)
    | _, _ => .pure (0, none)

theorem blind_withBody (body) :
    (typed W (withBody W body) Good).blind = blindW W body := by
  funext ck t xs
  unfold blindW
  simp only [typed, withBody]
  congr 1; funext _
  rcases partialInv W.tag t with _ | t
  · rfl
  rcases partialInv W.inputs xs with _ | xs
  · rfl
  simp only [liftR, subst_map, Functor.map_map]
  congr 1; funext r; rcases r with ⟨_, _ | _⟩ <;> rfl

theorem qb_blind {body} (hb : ∀ ck tag xs h x, (body ck tag xs h x).QBound c) (k t xs) :
    (blindW W body k t xs).QBound (3 * (1 + P.nMain + c)) := by
  refine .sample _ _ _ fun _ => ?_
  split
  exacts [(qb_upLift (qb_blindBy hb ..)).map _, .pure _ _]

theorem finalize_withBody (body) :
    (typed W (withBody W body) Good).finalize = (typed W (attempts W) Good).finalize := by
  funext st r; cases st <;> rfl

theorem typed_withBody (body) : typed W (withBody W body) Good =
    (typed W (attempts W) Good).sessions (blindW W body) (typed W (attempts W) Good).finalize := by
  rw [← finalize_withBody W body, ← blind_withBody (Good := Good)]; rfl

theorem sessions_other {Q R Leak St} (S : Scheme Q R Leak) (b b' f) {q} (hq : Cli.wStart q = 0) (s) :
    (S.sessions (St := St) b f).fullOnly q s = (S.sessions (St := St) b' f).fullOnly q s := by
  rcases q with (_ | _) | _ | ⟨j, r⟩
  · rfl
  · rfl
  · cases hq
  · simp only [Scheme.fullOnly, Scheme.clients]
    rcases s.sessions[j]? with _ | _ | _ <;> rfl

theorem qcc_refl {Q₁ β} {R₁ : Q₁ → Type} [DecidableEq Q₁] [∀ q, Fintype (R₁ q)]
    [∀ q, Nonempty (R₁ q)] {M : Reg Q₁} {rel δ B B'} (c : Game R₁ M β) : QCC rel δ B B' c c :=
  (WE.refl c).qcc

theorem qcc_coin {Q Q₁ τ β γ} {R : Q → Type} {R₁ : Q₁ → Type} [DecidableEq Q₁] [∀ q, Fintype (R₁ q)]
    [∀ q, Nonempty (R₁ q)] {M : Reg Q₁} {k : ∀ q, τ → Comp Q₁ R₁ (R q × τ)} {δ B L}
    {p p' : Comp Q R β} (μ : PMF γ)
    (h : QCC (M := M) (fun _ => True) δ B B (hon (p.sim k L)) (hon (p'.sim k L))) :
    QCC (M := M) (fun _ => True) δ B B (hon ((coin μ >>= fun _ => p).sim k L))
      (hon ((coin μ >>= fun _ => p').sim k L)) :=
  QCC.right (c := coin μ) (m := 0) (f := fun _ => hon (p.sim k L)) (f' := fun _ => hon (p'.sim k L))
    (.coin _ _) fun _ => h

theorem qcc_then {Q Q₁ τ β γ} {R : Q → Type} {R₁ : Q₁ → Type} [DecidableEq Q₁] [∀ q, Fintype (R₁ q)]
    [∀ q, Nonempty (R₁ q)] {M : Reg Q₁} {k : ∀ q, τ → Comp Q₁ R₁ (R q × τ)} {δ B L}
    {p p' : Comp Q R β} (f : β → γ)
    (h : QCC (M := M) (fun _ => True) δ B B (hon (p.sim k L)) (hon (p'.sim k L))) :
    QCC (M := M) (fun _ => True) δ B B (hon ((f <$> p).sim k L)) (hon ((f <$> p').sim k L)) := by
  simp only [map_def, sim_bind, hon_bind]
  exact QCC.left (m := 0) (by rwa [zero_add]) fun _ => .pure _ _

theorem EnvBound.calls {Q R Leak} {M : Model Q R} {A : Scheme.Env M Leak α} {qH qL qS qF}
    (h : Scheme.EnvBound A qH qL qS qF) (a b d) : Model.Calls A (wCli a b d) (a * qL + b * qS + d * qF) :=
  ((h.load.smul _).add (h.start.smul _)).add (h.finish.smul _)

/-- Replacing Blind by a program that is close on a part of the oracle. -/
theorem sessions_close {Q Q₁ Q₂ Leak St : Type} {R : Q → Type} {R₁ : Q₁ → Type} {R₂ : Q₂ → Type}
    [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
    [DecidableEq Q₁] [∀ q, Fintype (R₁ q)] [∀ q, Nonempty (R₁ q)]
    [DecidableEq Q₂] [∀ q, Fintype (R₂ q)] [∀ q, Nonempty (R₂ q)] {M : Reg Q}
    (E : Local R R₁ R₂) (law : E.Law) (S : Scheme Q R Leak) {b b' f} {cS cF T} {δ : ℝ≥0∞}
    (hv : ∀ pk r, (S.validate pk r).QBound cL) (hb : ∀ k t xs, (b k t xs).QBound cS)
    (hb' : ∀ k t xs, (b' k t xs).QBound cS) (hf : ∀ st r, (f st r).QBound cF)
    (e : ∀ k t xs L, QCC (M := E.reg M) (fun _ => True) δ T T
      (hon ((b k t xs).sim E.cl L)) (hon ((b' k t xs).sim E.cl L)))
    {A : Scheme.Env (qrom R M) Leak α} {qH qL qS qF} (hA : Scheme.EnvBound A qH qL qS qF)
    (hT : qH + (cL * qL + cS * qS + cF * qF) ≤ T) :
    Close (qS * δ) ((qrom R M).run (Model.serve (S.sessions (St := St) b f).fullOnly A {}))
      ((qrom R M).run (Model.serve (S.sessions (St := St) b' f).fullOnly A {})) := by
  refine E.serve_close law (h := (S.sessions b f).fullOnly) (h' := (S.sessions b' f).fullOnly)
    (qb_fullOnly hv hb hf) (qb_fullOnly (S := S.sessions b' f) hv hb' hf) ?_ hA.hash
    (EnvBound.calls hA ..) hA.start hT _
  rintro (l | ⟨k, t, xs⟩ | ⟨j, r⟩) s L
  · rw [sessions_other S b b' f rfl]; exact qcc_refl _
  · simp only [Scheme.fullOnly, Scheme.clients, Cli.wStart, Nat.cast_one, one_mul]
    rcases s.keys[k]? with _ | _ | ck
    · exact qcc_refl _
    · exact qcc_refl _
    · exact qcc_then (p := b ck t xs) (p' := b' ck t xs) _ (e ..)
  · rw [sessions_other S b b' f rfl]; exact qcc_refl _

/-- The clients with the attempts of Blind given by `body`. -/
noncomputable abbrev bodied (Good : P.PkWit → Prop) (body : (C.suite N).Body) :=
  (typed W (attempts W) Good).sessions (blindW W body) (typed W (attempts W) Good).finalize

/-- **The quantum step.** -/
theorem real_mid (hs : QSession (S := C.suite N) Good c ε)
    (hv : ∀ b, ((C.seeding N).wValidate W b).QBound cL) {M : Reg (TQ C N)}
    {A : Scheme.Env (qrom (TR C N) M) ℕ α} {qH qL qS qF T} (hA : Scheme.EnvBound A qH qL qS qF)
    (hT : qH + (cL * qL + 3 * (1 + P.nMain + c) * qS + 3 * (1 + P.nMain) * qF) ≤ T) :
    Close (qS * ε (T + 3 + 3 * P.nMain))
      ((qrom (TR C N) M).run (Model.serve (bodied W Good realBody).fullOnly A {}))
      ((qrom (TR C N) M).run (Model.serve (bodied W Good (midBody Good)).fullOnly A {})) := by
  refine sessions_close (clEmb C N).keep (Emb.keep_law _) (typed W (attempts W) Good)
    (b := blindW W realBody) (b' := blindW W (midBody Good))
    (f := (typed W (attempts W) Good).finalize) (qb_validate W hv)
    (qb_blind W hs.qb_real) (qb_blind W hs.qb_mid) (qb_fin W) (fun ck t xs L => ?_) hA hT
  unfold blindW
  refine qcc_coin _ ?_
  rcases partialInv W.tag t with _ | t
  · exact qcc_refl _
  rcases partialInv W.inputs xs with _ | xs
  · exact qcc_refl _
  exact qcc_then _ (blindBy_qcc hs _ T ck t xs _)

end Final
end Sylvanite

import Sylvanite.Proof.Math.Final.SimTop
import Sylvanite.Proof.Math.Final.ClientTools
import Sylvanite.Proof.Math.Final.Via
import Sylvanite.Proof.Math.Protocol.Bytes.Main
import Sylvanite.Proof.Math.Protocol.Bytes.Watch
import Sylvanite.Proof.Math.Protocol.Bytes.WireOmu
/-!
Lemmas for `SimCore`: the typed real clients as a `Gen`, seeded real clients close to any typed family close to them,
and the environment over typed oracles with strings simulated, with its costs.
-/
open PMF ENNReal
namespace Sylvanite
open Sylvanite.Comp hiding pure
open Privacy Function
namespace Suite
variable {S : Suite} {α : Type}

noncomputable abbrev realGen (S : Suite) : S.Gen S.Outs where
  St := S.ClientState
  blind := S.blindN
  fin st r := Option.map (fun y j => some (y j)) <$> S.finalize st r
  quietB := quiet_blindN
  quietF _ _ := (quiet_finalize ..).map _

theorem realGen_run (G) (env : Comp S.CQ (S.CRo S.Outs) α) :
    S.realGen.run G env = S.realClients G (env.subst upC) := by
  rw [Gen.run, realClients, sim_subst]
  congr 3; funext q s
  cases q with
  | hash q => exact (sim_ask ..).symm
  | start pk π t xs =>
    simp only [upC]
    erw [sim_ask]
    simp only [Gen.oracle, clientOracle]
    congr 1; funext o; cases o <;> rfl
  | finish i r =>
    simp only [upC, sim_map]
    erw [sim_ask]
    simp only [Gen.oracle, clientOracle]
    rcases s[i]? with _ | _ | st
    exacts [rfl, rfl, by simp]
end Suite

namespace Seeding
open Suite
variable {S : Suite} {Z : Seeding S} {O α : Type}

noncomputable def ZGen.run (Γ : Z.ZGen O) (env : Z.EnvO O α) : PMF α :=
  ((env.sim Γ.oracle []).run Z.rom Z.noLogs).map fun o => o.1.1

variable (Z) in
noncomputable abbrev ofGen (Γ : S.Gen O) : Z.ZGen O where
  St := Γ.St
  blind ck t xs := Z.lift (Γ.blind ck t xs)
  fin st r := Z.lift (Γ.fin st r)

theorem ofGen_run (Γ : S.Gen O) (env : Z.EnvO O α) : (Z.ofGen Γ).run env = Z.genRun Γ env := by
  rw [ZGen.run, genRun]
  congr 3; funext q s
  rcases q with (q | _ | ⟨i, r⟩) | x
  · rfl
  · simp only [ZGen.oracle, genOracle, Gen.oracle, lift, subst_bind]
    congr 1; funext o; cases o <;> simp [lift]
  · simp only [ZGen.oracle, genOracle, Gen.oracle]
    rcases s[i]? with _ | _ | st <;> simp [lift]
  · rfl

variable (Z) in
/-- The real clients with seeded Blind. -/
noncomputable abbrev seededGen : Z.ZGen S.Outs where
  St := S.ClientState
  blind ck t xs := coin (uniformOfFintype Z.Sd) >>= Z.blindN ck t xs
  fin st r := Option.map (fun y j => some (y j)) <$> Z.lift (S.finalize st r)

def upZ : ∀ q : S.CQ ⊕ Z.XQ, Z.Env (SumR (S.CRo S.Outs) Z.XR q)
  | .inl q => liftL (upC q)
  | .inr x => askX x

theorem seeded_run (env : Z.EnvO S.Outs α) :
    Z.seededGen.run env = Z.realClients (env.subst upZ) := by
  rw [ZGen.run, realClients, sim_subst]
  congr 3; funext q s
  rcases q with (q | _ | ⟨i, r⟩) | x
  · rfl
  · simp only [upZ, upC, liftL]
    erw [subst_ask, sim_ask]
    simp only [ZGen.oracle, clientOracle, client]
    congr 1; funext o; cases o
    · rfl
    · simp; rfl
  · simp only [upZ, upC, liftL, subst_map, sim_map]
    erw [subst_ask, sim_ask]
    simp only [ZGen.oracle, clientOracle, client]
    rcases s[i]? with _ | _ | st
    exacts [rfl, rfl, by simp]
  · rfl

theorem mid_run (env : Z.EnvO S.Outs α) :
    Z.midClients (env.subst upZ) = (Z.ofGen S.realGen).run env := by
  rw [ZGen.run, midClients, sim_subst]
  congr 3; funext q s
  rcases q with (q | _ | ⟨i, r⟩) | x
  · rfl
  · simp only [upZ, upC, liftL]
    erw [subst_ask, sim_ask]
    simp only [ZGen.oracle, midClientOracle, midClient]
    congr 1; funext o; cases o <;> rfl
  · simp only [upZ, upC, liftL, subst_map, sim_map]
    erw [subst_ask, sim_ask]
    simp only [ZGen.oracle, midClientOracle, midClient, client]
    rcases s[i]? with _ | _ | st
    exacts [rfl, rfl, by simp [lift]]
  · rfl

theorem cost_upZ {w : S.CQ ⊕ Z.XQ → ℕ} {env : Z.EnvO S.Outs α} {n} (h : env.Cost w n) :
    (env.subst upZ).Cost w n :=
  Cost.subst (by
    rintro ((_ | _ | _) | _)
    exacts [Cost.ask _, Cost.ask _, Cost.liftL ((Cost.ask _).map _), Cost.ask _]) h

/-- Seeded real clients against any typed family `Γ` that is close to the typed real clients. -/
theorem seeded_close {Dcl Dpk ε} (hZ : Z.Faithful Dcl Dpk ε) (Γ : S.Gen S.Outs)
    {env : Z.EnvO S.Outs α} {qH qS qF : ℕ} {δ : ℝ≥0∞}
    (hH : env.Cost wHC qH) (hS : env.Cost (Sum.elim CQ.wS fun _ => 0) qS)
    (hF : env.Cost (Sum.elim CQ.wF fun _ => 0) qF)
    (h : ∀ G (e : Comp S.CQ (S.CRo S.Outs) α), e.Cost CQ.wH qH → e.Cost CQ.wS qS →
      e.Cost CQ.wF qF → Close δ (S.realClients G (e.subst upC)) (Γ.run G e)) :
    Close (δ + 4 * Z.kidErr (qH + 5 * qS) + Z.blindErr ε qH qS)
      (Z.seededGen.run env) ((Z.ofGen Γ).run env) := by
  have a := clients_seeded hZ (cost_upZ (hH.mono_weight (wAdv_le _))) (wStart_eq ▸ cost_upZ hS)
  rw [mid_run, ofGen_run, ← seeded_run] at a
  rw [ofGen_run]
  exact (a.trans (genRun_close₂ _ Γ hH hS hF fun G e a b c => realGen_run G e ▸ h G e a b c)).mono
    (le_of_eq (by rw [blindErr]; ring))

def toEnvO : ∀ q : Z.Q, Z.EnvO O (Z.R q)
  | .inl q => ask (Q := S.CQ ⊕ Z.XQ) (R := SumR (S.CRo O) Z.XR) (.inl (.hash q))
  | .inr q => ask (Q := S.CQ ⊕ Z.XQ) (R := SumR (S.CRo O) Z.XR) (.inr q)

end Seeding

namespace Final
open Suite Seeding Model
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (W : (C.suite N).Codec)
  (Good : P.PkWit → Prop) {M : Model (TQ C N) (TR C N)} {α : Type}

theorem top_at {St : Type} {blind fin} {Γ : (C.seeding N).ZGen (C.suite N).Outs} {live dead H}
    (sp : Speaks (St := St) W blind fin Γ live dead H)
    (det : ∀ pk π, ∃ o, ((C.seeding N).lift ((C.suite N).checkKey pk π)).eval (right H) = PMF.pure o)
    (A : Scheme.Env M ℕ α) {τ : Type} (e : ∀ x : M.E, τ → PMF (M.RE x × τ)) (t : τ) :
    (M.at H e t).run (Prod.fst <$> serve (noShort (withC W Good St blind fin)) A {}) =
      (M.at H e t).run (Prod.fst <$> serve (trz W Good Γ) A (([], [], 0), [])) :=
  serve_fst_eq e t (TopRel live dead H) (top_step W Good sp det) A ⟨.nil, .nil, rfl, by simp⟩

theorem withClients_eq {St : Type} {blind fin} {Γ : (C.seeding N).ZGen (C.suite N).Outs} {ok}
    (p : M.Pointwise ok)
    (sp : ∀ H, ok H → ∃ live dead, Speaks (St := St) W blind fin Γ live dead H)
    (det : ∀ (H : ∀ q, (C.seeding N).R q) pk π,
      ∃ o, ((C.seeding N).lift ((C.suite N).checkKey pk π)).eval H = PMF.pure o)
    {A : Scheme.Env M ℕ α} (hA : Calls A Scheme.Cli.wShort 0) :
    (withC W Good St blind fin).withClients ⊤ A =
      M.run (Prod.fst <$> serve (zh Γ) (trEnv W Good A) []) := by
  rw [serve_trEnv, Scheme.withClients, serve_noShort _ hA]
  refine p.run_eq fun H hH τ e t => ?_
  obtain ⟨live, dead, sp⟩ := sp H hH
  rw [Cl.serve_at H e t (noShort _), Cl.serve_at H e t (trz W Good Γ)]
  exact top_at W Good sp (det _) A e t

variable (β : Bridge Bytes Block (C.seeding N).Q (C.seeding N).R)

abbrev BEnv (C : Consts P) (N : Proofs P C.hashes) :=
  Comp (Bytes ⊕ ((C.suite N).CQ ⊕ (C.seeding N).XQ)) (SumR (Bridge.RB Bytes Block)
    (SumR ((C.suite N).CRo (C.suite N).Outs) (C.seeding N).XR))

noncomputable def flatE : ∀ q : (Empty ⊕ TQ C N) ⊕ (C.suite N).CQ, BEnv C N
    (SumR (SumR Empty.elim (TR C N)) ((C.suite N).CRo (C.suite N).Outs) q)
  | .inl (.inl e) => e.elim
  | .inl (.inr (.inl b)) => liftL (ask (R := Bridge.RB Bytes Block) b)
  | .inl (.inr (.inr q)) => liftR (toEnvO q)
  | .inr q => liftR (liftL (ask q))

/-- The environment over typed oracles, with strings simulated. -/
noncomputable def zEnv (B : TEnv (romT β) α) : (C.seeding N).EnvO (C.suite N).Outs α :=
  Prod.fst <$> (Comp.subst (Q := (Empty ⊕ TQ C N) ⊕ (C.suite N).CQ) flatE B).sim
    (raiseStr β toEnvO) ([], [])

theorem romT_zh (Γ : (C.seeding N).ZGen (C.suite N).Outs) (B : TEnv (romT β) α) :
    (romT β).run (Prod.fst <$> serve (zh Γ) B []) = Γ.run (zEnv β B) := by
  have e : flat β (serve (zh Γ) B []) =
      (Comp.subst (Q := (Empty ⊕ TQ C N) ⊕ (C.suite N).CQ) flatE B).sim (strBoth Γ.oracle) [] := by
    refine (subst_sim ..).trans (Eq.trans ?_ (sim_subst ..).symm)
    congr 1; funext q s
    rcases q with (e | b | q | q) | q
    · exact e.elim
    · rfl
    · rfl
    · rfl
    · exact (flat_hon β _).trans (sim_ask (strBoth Γ.oracle) (.inr (.inl q)) s).symm
  rw [romT_typed, flat_map, e, sim_map,
    strBoth_raise β _ toEnvO (by rintro (q | q) s <;> rfl), ZGen.run, zEnv, sim_map]
  simp only [Functor.map_map, run_map, PMF.map_comp]; rfl

theorem cost_zEnv_hash {B : TEnv (romT β) α} {n} (h : B.Cost (Sum.elim (Sum.elim (romT β).cost
    fun _ => 1) CQ.wH) n) : (zEnv β B).Cost wHC n :=
  (cost_raiseStr β toEnvO (w' := str 1 wHC) (by rintro (q | q) <;> exact Cost.ask _) (fun _ => rfl)
    (fun _ => rfl) (Cost.subst (by
      rintro ((e | b | q | q) | q)
      exacts [e.elim, Cost.ask _, Cost.ask _, Cost.ask _, Cost.ask _]) h) _).map _

theorem cost_zEnv_call {B : TEnv (romT β) α} {w : (C.suite N).CQ → ℕ} (hw : ∀ q, w (.hash q) = 0)
    {n} (h : Calls B w n) : (zEnv β B).Cost (Sum.elim w fun _ => 0) n :=
  (cost_raiseStr_zero β toEnvO (w' := str 0 (Sum.elim w fun _ => 0)) (by
      rintro (q | q)
      exacts [(Cost.ask _).mono (hw q).le, Cost.ask _]) (fun _ => rfl) (Cost.subst (by
      rintro ((e | b | q | q) | q)
      exacts [e.elim, Cost.ask _, (Cost.ask _).mono (hw q).le, Cost.ask _, Cost.ask _]) h) _).map _

theorem calls_tr {w : (C.suite N).CQ → ℕ} {v : Cli (List Bytes) → ℕ}
    (hs : ∀ pk π t xs k t' xs', w (.start pk π t xs) ≤ v (.start k t' xs'))
    (hf : ∀ i r j r', w (.finish i r) ≤ v (.finish j r')) (q s) :
    Calls (tr (M := M) W Good q s) w (v q) := by
  rcases q with (⟨pk, ref⟩ | _) | ⟨k, tag, xs⟩ | ⟨j, r⟩
  · exact ((Calls.alone _ _).map _).mono (Nat.zero_le _)
  · exact Calls.pure ..
  · simp only [tr]
    split
    · split
      exacts [((Calls.call _ _).map _).mono (hs ..), Calls.pure ..]
    · exact Calls.pure ..
  · simp only [tr]
    split
    · split
      exacts [((Calls.call _ _).map _).mono (hf ..), Calls.pure ..]
    · exact Calls.pure ..

theorem hashes_tr {c : ℕ} (hv : ∀ pk r, ((typed W (attempts W) Good).validate pk r).QBound c) (q s) :
    Model.Hashes (tr (M := M) W Good q s) (c * Cli.wLoad q) := by
  rcases q with (⟨pk, ref⟩ | _) | ⟨k, tag, xs⟩ | ⟨j, r⟩
  · exact ((Hashes.hon (hv ..)).map _).mono (by simp [Cli.wLoad])
  · exact Hashes.pure ..
  · simp only [tr]
    split
    · split
      exacts [((Hashes.call _).map _).mono (Nat.zero_le _), Hashes.pure ..]
    · exact Hashes.pure ..
  · simp only [tr]
    split
    · split
      exacts [((Hashes.call _).map _).mono (Nat.zero_le _), Hashes.pure ..]
    · exact Hashes.pure ..

theorem cost_zEnv {c : ℕ} (hv : ∀ pk r, ((typed W (attempts W) Good).validate pk r).QBound c)
    {A : Scheme.Env (romT β) ℕ α} {qH qL qS qF} (h : Scheme.EnvBound A qH qL qS qF) :
    (zEnv β (trEnv W Good A)).Cost wHC (qH + c * qL) ∧
      (zEnv β (trEnv W Good A)).Cost (Sum.elim CQ.wS fun _ => 0) qS ∧
      (zEnv β (trEnv W Good A)).Cost (Sum.elim CQ.wF fun _ => 0) qF := by
  refine ⟨cost_zEnv_hash β ?_, cost_zEnv_call β (fun _ => rfl) ?_, cost_zEnv_call β (fun _ => rfl) ?_⟩
  · have a := (Hashes.wrap (hashes_tr W Good hv) h.hash (h.load.smul c) ([], [], 0)).map Prod.fst
    have b := (Calls.wrap (calls_tr W Good (w := CQ.wH) (v := fun _ => 0) (fun _ _ _ _ _ _ _ => le_rfl)
      fun _ _ _ _ => le_rfl) (Calls.zero A) ([], [], 0)).map Prod.fst
    exact (Cost.add a b).mono_weight (by rintro (q | q) <;> simp)
  · exact (Calls.wrap (calls_tr W Good (fun _ _ _ _ _ _ _ => le_rfl) fun _ _ _ _ => le_rfl)
      h.start _).map _
  · exact (Calls.wrap (calls_tr W Good (fun _ _ _ _ _ _ _ => le_rfl) fun _ _ _ _ => le_rfl)
      h.finish _).map _

end Final
end Sylvanite

import Sylvanite.Proof.Math.Uc.Defs
import Sylvanite.Proof.Math.Final.Played
/-! An adversary against servers and clients, seen from the clients: it runs the servers itself. -/
open ENNReal
namespace Sylvanite.Final.Uc
open Model Scheme
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {M : Model Q R} {G G' σ τ α Leak : Type} {RG : G → Type}
  {RG' : G' → Type}

/-- Two groups of honest parties side by side. -/
def both (h : ∀ q, σ → Comp Q R (RG q × σ)) (h' : ∀ q, τ → Comp Q R (RG' q × τ)) :
    ∀ q : G ⊕ G', σ × τ → Comp Q R (SumR RG RG' q × (σ × τ))
  | .inl q, s => (fun o => (o.1, o.2, s.2)) <$> h q s.1
  | .inr q, s => (fun o => (o.1, s.1, o.2)) <$> h' q s.2

/-- Runs the first group and passes the calls of the second on. -/
def absorbH (h : ∀ q, σ → Comp Q R (RG q × σ)) :
    ∀ q : G ⊕ G', σ → M.Adv G' RG' (SumR RG RG' q × σ)
  | .inl q, s => alone (hon (h q s))
  | .inr q, s => (·, s) <$> call q

def absorb (h : ∀ q, σ → Comp Q R (RG q × σ)) (A : M.Adv (G ⊕ G') (SumR RG RG') α) (s : σ) :
    M.Adv G' RG' (α × σ) := wrap (absorbH h) A s

theorem serve_absorb (h : ∀ q, σ → Comp Q R (RG q × σ)) (h' : ∀ q, τ → Comp Q R (RG' q × τ))
    (A : M.Adv (G ⊕ G') (SumR RG RG') α) (s : σ) (t : τ) :
    serve h' (absorb h A s) t = (fun o => ((o.1, o.2.1), o.2.2)) <$> serve (both h h') A (s, t) := by
  refine serve_wrap_of _ _ _ ?_ A s t
  rintro (q | q) s <;> simp [absorbH, both, Functor.map_map]

theorem absorb_calls (h : ∀ q, σ → Comp Q R (RG q × σ)) {w : G' → ℕ}
    {A : M.Adv (G ⊕ G') (SumR RG RG') α} {n} (h₁ : Calls A (Sum.elim (fun _ => 0) w) n) (s : σ) :
    Calls (absorb h A s) w n :=
  Calls.wrap (by rintro (q | q) s; exacts [.alone _ _, (Calls.call _ _).map _]) h₁ s

/-! ### The environment of the simulation game -/

variable (S : Scheme Q R Leak) {free : Q → Prop}

/-- The environment's calls, with the servers run in place. -/
noncomputable def envH : ∀ q : Call free, S.Servers → Scheme.Env M Leak (q.Ans R Leak × S.Servers)
  | .hash q _, s => (·, s) <$> alone (hon (ask q))
  | .key src, s => alone (hon (S.servers (.key src) s))
  | .corrupt i, s => alone (hon (S.servers (.corrupt i) s))
  | .upkeep i, s => alone (hon (S.servers (.upkeep i) s))
  | .eval i t r, s => alone (hon (S.servers (.eval i t r) s))
  | .value i t x, s => alone (hon (S.servers (.value i t x) s))
  | .check i t x y, s => alone (hon (S.servers (.check i t x y) s))
  | .cli q, s => (·, s) <$> call (RG := Cli.Ans Leak) q

noncomputable def asClientEnv (Z : Env M free Leak α) : Scheme.Env M Leak α :=
  Prod.fst <$> wrap (envH S) Z {}

variable {St : Type} {b : S.CK → Bytes → List Bytes → Comp Q R (Leak × Option (Bytes × St))}
  {f : St → Bytes → Comp Q R ((Leak × Option (List Bytes)) × St)}

/-- The servers of `S` beside the clients of the scheme with another client. -/
noncomputable def mixed (lim : ℕ∞) : ∀ q : Call free, S.Servers × Final.Clients S.CK St →
    Comp Q R (q.Ans R Leak × (S.Servers × Final.Clients S.CK St))
  | .hash q _, s => (·, s) <$> ask q
  | .key src, s => (fun o => (o.1, o.2, s.2)) <$> S.servers (.key src) s.1
  | .corrupt i, s => (fun o => (o.1, o.2, s.2)) <$> S.servers (.corrupt i) s.1
  | .upkeep i, s => (fun o => (o.1, o.2, s.2)) <$> S.servers (.upkeep i) s.1
  | .eval i t req, s => (fun o => (o.1, o.2, s.2)) <$> S.servers (.eval i t req) s.1
  | .value i t x, s => (fun o => (o.1, o.2, s.2)) <$> S.servers (.value i t x) s.1
  | .check i t x y, s => (fun o => (o.1, o.2, s.2)) <$> S.servers (.check i t x y) s.1
  | .cli q, s => (fun o => (o.1, s.1, o.2)) <$> (S.reclient St b f).clients lim q s.2

theorem serve_asClientEnv (lim : ℕ∞) (Z : Env M free Leak α) :
    serve ((S.reclient St b f).clients lim) (asClientEnv S Z) {} =
      (fun o => (o.1, o.2.2)) <$> serve (mixed S (b := b) (f := f) lim) Z ({}, {}) := by
  rw [asClientEnv, serve_map, serve_wrap_of _ _ (mixed S (b := b) (f := f) lim), Functor.map_map]
  intro q s
  cases q <;> simp [envH, mixed, Functor.map_map]

theorem real_mixed (lim : ℕ∞) (Z : Env M free Leak α) : real (S.reclient St b f) lim Z =
    M.run (Prod.fst <$> serve (mixed S (b := b) (f := f) lim) Z ({}, {})) := by
  unfold real
  rw [serve_eq_drive, serve_eq_drive]
  have := run_lift_of (M := M) (Ψ := fun o o' => o.1 = o'.1) fun t =>
    (drive_lift (M := M) (g := fun q s => hon (parties (S.reclient St b f) lim q s))
      (g' := fun q s => hon (mixed S (b := b) (f := f) lim q s))
      (fun s s' => s.1.keys = s'.1.keys ∧ s.1.masters = s'.1.masters ∧ s.1.labels = s'.1.labels ∧
        s.2 = s'.2)
      (fun q s r t h => (Comp.Twin.lift (Ψ := fun o o' => o.1 = o'.1 ∧ o.2.1.keys = o'.2.1.keys ∧
        o.2.1.masters = o'.2.1.masters ∧ o.2.1.labels = o'.2.1.labels ∧ o.2.2 = o'.2.2) ?_
        M.step t).mono (fun _ _ x => ⟨x.1.1, x.1.2, x.2⟩) le_rfl) Z
      (s := ({}, {})) (s' := ({}, {})) ⟨rfl, rfl, rfl, rfl⟩ t).mono (fun _ _ x => x.1) le_rfl
  · simp only [run_map']
    exact close_zero (this.close fun _ _ x => x)
  obtain ⟨⟨ks, ms, ls, ss⟩, c⟩ := s
  obtain ⟨⟨ks', ms', ls', ss'⟩, c'⟩ := r
  obtain ⟨h1, h2, h3, h4⟩ := h
  dsimp only at h1 h2 h3 h4
  subst h1 h2 h3 h4
  cases q with
  | hash q _ => exact .query _ fun _ => .pure ⟨rfl, rfl, rfl, rfl, rfl⟩
  | key src =>
    rcases src with _ | ⟨j, l⟩
    · simp [parties, mixed, servers, newSeed, map_def]
      exact .bind _ fun _ => .bind _ fun _ => .pure ⟨rfl, rfl, rfl, rfl, rfl⟩
    · by_cases e : (j, l) ∈ ls <;> simp [parties, mixed, servers, newSeed, map_def, e]
      · exact .pure ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact .bind _ fun _ => .bind _ fun _ => .bind _ fun _ => .pure ⟨rfl, rfl, rfl, rfl, rfl⟩
  | cli q =>
    simp only [parties, mixed, map_def, hon_bind, hon_pure]
    exact .bind _ fun _ => .pure ⟨rfl, rfl, rfl, rfl, rfl⟩
  | corrupt i | upkeep i | eval i | value i | check i =>
    simp only [parties, mixed, servers, onKey]
    rcases ks[i]? with _ | _ | k <;> simp [map_def] <;>
      first | exact .pure ⟨rfl, rfl, rfl, rfl, rfl⟩
            | exact .bind _ fun _ => .pure ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem real_reclient (lim : ℕ∞) (Z : Env M free Leak α) :
    real (S.reclient St b f) lim Z = (S.reclient St b f).withClients lim (asClientEnv S Z) := by
  rw [real_mixed, withClients, serve_asClientEnv, Functor.map_map]

theorem real_asClientEnv (lim : ℕ∞) (Z : Env M free Leak α) :
    real S lim Z = S.withClients lim (asClientEnv S Z) :=
  real_reclient S (b := S.blind) (f := S.finalize) lim Z

theorem simulated_asClientEnv (X : S.ClientSim) (e : Bool) (lim : ℕ∞) (Z : Env M free Leak α) :
    real (S.simulated X e) lim Z = (S.simulated X e).withClients lim (asClientEnv S Z) :=
  real_reclient S (b := (S.simulated X e).blind) (f := (S.simulated X e).finalize) lim Z

/-- The hash queries of everything but the clients. -/
def tSrv (cKey cEval cVal qH u qU qE qV : ℕ) : ℕ :=
  qH + (u * (cKey + 1) + qU * cKey + qE * cEval + qV * cVal)

variable {S} {X : S.ClientSim} {cKey cLoad cBlind cEval cFin cVal qH u qU qE qV qL qS qF : ℕ}
  {Z : Env M free Leak α}

theorem asClientEnv_bound (hC : S.Costs X cKey cLoad cBlind cEval cFin cVal)
    (h : Bound Z qH u qU qE qV qL qS qF) :
    EnvBound (asClientEnv S Z) (tSrv cKey cEval cVal qH u qU qE qV) qL qS qF := by
  have cl : ∀ {w : Cli (List Bytes) → ℕ} {n}, Calls Z (fun | .cli q => w q | _ => 0) n →
      Calls (asClientEnv S Z) w n := fun hw => (Calls.wrap (fun q s => by
    cases q <;> first | exact .alone _ _ | exact (Calls.alone _ _).map _ | exact (Calls.call _ _).map _)
      hw _).map _
  refine ⟨Cost.map ?_ _, cl h.load, cl h.start, cl h.finish⟩
  rw [wrap_eq]
  have := h.hash.add ((((h.key.smul (cKey + 1)).add (h.upkeep.smul cKey)).add
    (h.eval.smul cEval)).add (h.value.smul cVal))
  refine (Cost.sim ?_ this _).mono (le_of_eq (by unfold tSrv; ring))
  have sv := fun q s h h' => Hashes.hon (M := M) (G := Cli (List Bytes)) (RG := Cli.Ans Leak)
    (cost_servers hC q s h h')
  rintro (q | q) s
  · exact Cost.map (Cost.mono (Cost.ask ..) (by simp)) _
  cases q with
  | hash q _ => exact Cost.map (Cost.mono (Hashes.hon (n := 1) (Cost.ask ..)) (by simp)) _
  | cli q => exact Cost.map (Cost.mono (Hashes.call _) (by simp)) _
  | _ => exact Cost.mono (sv _ s rfl rfl) (by
      simp [wServe, Srv.wKey, Srv.wUpkeep, Srv.wEval, Srv.wSession, Srv.wValue, Srv.wCheck, add_comm])

theorem real_close_of {ε : ℕ → ℕ → ℕ → ℕ → ℝ≥0∞} {lim : ℕ∞}
    (hs : ∀ (A : Scheme.Env M Leak α) qH qL qS qF, EnvBound A qH qL qS qF →
      Close (ε qH qL qS qF) (S.withClients lim A) ((S.simulated X false).withClients lim A))
    (hC : S.Costs X cKey cLoad cBlind cEval cFin cVal) (h : Bound Z qH u qU qE qV qL qS qF) :
    Close (ε (tSrv cKey cEval cVal qH u qU qE qV) qL qS qF) (real S lim Z)
      (real (S.simulated X false) lim Z) := by
  rw [real_asClientEnv, simulated_asClientEnv]
  exact hs _ _ _ _ _ (asClientEnv_bound hC h)

end Sylvanite.Final.Uc

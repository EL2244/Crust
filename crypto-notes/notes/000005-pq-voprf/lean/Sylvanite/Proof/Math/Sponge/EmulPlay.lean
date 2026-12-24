import Sylvanite.Proof.Math.Sponge.Emul
import Sylvanite.Spec.Final.Play
/-! A sound emulation carries each winning probability from one model to the other. -/
open ENNReal
namespace Sylvanite.Final
open Model Scheme
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {M M' : Model Q R} {α Leak : Type}

/-- The two probabilities differ by at most `ε`. -/
def Near (ε a b : ℝ≥0∞) : Prop := a ≤ b + ε ∧ b ≤ a + ε

theorem _root_.Sylvanite.Close.near {ε} {p p' : PMF Bool} (h : Close ε p p') (v : Bool) :
    Near ε (p v) (p' v) := by
  have := h (· = v)
  simpa only [Near, Pr, Set.ofPred_eq_eq_singleton, PMF.toOuterMeasure_apply_singleton] using this

/-- `Model.extend` is the emulation by its handler. -/
theorem extend_run {E τ : Type} {RE : E → Type} (h : ∀ e, τ → Comp Q R (RE e × τ)) (t₀ cost)
    (c : (M.extend h t₀ cost).Prog α) :
    (M.extend h t₀ cost).run c = M.run ((Emul.ofHandler (M.extend h t₀ cost) M h t₀).prog c) := by
  rw [Emul.prog, run_map', run_def, run_def, PMF.map_bind]
  refine (PMF.bind_map ..).trans (congrArg _ (funext fun s => ?_))
  rw [run_sim, PMF.map_comp, PMF.map_comp]
  show (Comp.run _ c (t₀, s)).map _ = _
  congr 2; funext q s
  rcases q with e | q
  · exact congrArg (PMF.map _) (run_hon (M := M) (h e s.1) s.2).symm
  · simp only [compose, Emul.onProg, run_map, run_hon, run_ask, PMF.map_comp]; rfl

/-- The weight of a game: the adversary's own, and `v q` for each call `q`. -/
theorem Model.cost_serve_weight {G σ : Type} {RG : G → Type} {w : M.E ⊕ Q → ℕ} {v : G → ℕ}
    {h : ∀ q, σ → Comp Q R (RG q × σ)} (hh : ∀ q s, (h q s).Cost (fun q => w (.inr q)) (v q))
    {A : M.Adv G RG α} {n} (hA : A.Cost (Sum.elim w v) n) (s : σ) : (serve h A s).Cost w n := by
  refine Cost.sim ?_ hA s
  rintro (q | q) s
  · exact Cost.map (Cost.ask ..) _
  · exact Cost.subst (fun _ => Cost.ask ..) (hh q s)

namespace Emul.Sound
variable {X : Emul M M'} {w N ε} (h : X.Sound w N ε) (S : Scheme Q R Leak)
include h

theorem real {A : M.Adv Srv (Srv.Ans Leak) α} (hc : (serve S.servers A {}).Cost w N) :
    Close ε (S.real A) (S.real (X.adv A)) := by
  rw [Scheme.real, Scheme.real, ← X.prog_serve_fst]; exact h _ _ (hc.map _)

theorem withClients {lim} {A : Env M Leak α} (hc : (serve (S.clients lim) A {}).Cost w N) :
    Close ε (S.withClients lim A) (S.withClients lim (X.adv A)) := by
  rw [Scheme.withClients, Scheme.withClients, ← X.prog_serve_fst]; exact h _ _ (hc.map _)

/-- A game on the clients with an honest judge. -/
theorem judged {lim β} {A : Env M Leak α} {f : α × S.Clients → Comp Q R β}
    (hc : (serve (S.clients lim) A {} >>= fun o => hon (f o)).Cost w N) :
    Close ε (M.run (serve (S.clients lim) A {} >>= fun o => hon (f o)))
      (M'.run (serve (S.clients lim) (X.adv A) {} >>= fun o => hon (f o))) := by
  rw [← X.prog_judged]; exact h _ _ hc

variable (good : Bytes → Bytes → Comp Q R Bool)

theorem servers {A} (hc : (serve S.servers A {}).Cost w N) :
    Near ε ((S.play good M).servers A) ((S.play good M').servers (X.adv A)) :=
  (h.real S hc).near true

theorem clients {lim A} (hc : (serve (S.clients lim) A {}).Cost w N) :
    Near ε ((S.play good M).clients lim A) ((S.play good M').clients lim (X.adv A)) :=
  (h.withClients S hc).near true

theorem pw {g p A} (hc : (serve S.servers (S.pw g p A) {}).Cost w N) :
    Near ε ((S.play good M).pw g p A) ((S.play good M').pw g p (X.adv A)) :=
  by have := (h.real S hc).near true; rwa [X.pw] at this

theorem verif {lim} {A : Env M Leak α} (hc : (serve (S.clients lim) A {} >>= fun o =>
      hon (every (o.2.accepted.map (S.agrees o.2.valid)))).Cost w N) :
    Near ε (S.verifAdv lim A) (S.verifAdv lim (X.adv A)) := (h.judged S hc).near false

theorem uniq {lim} {A : Env M Leak α} (hc : (serve (S.clients lim) A {}).Cost w N) :
    Near ε (S.uniqAdv lim A) (S.uniqAdv lim (X.adv A)) := by
  rw [uniqAdv, uniqAdv, ← X.prog_serve]; exact h _ _ hc _

/-- The judge of `keyAdv`. -/
abbrev _root_.Sylvanite.Final.Scheme.keyChecks (S : Scheme Q R Leak)
    (good : Bytes → Bytes → Comp Q R Bool) (s : S.Clients) : Comp Q R Bool :=
  every (s.pinned.map (fun v => pure (v.1 == v.2)) ++
    s.valid.map (fun v => (· && s.valid.lookup v.1 == some v.2) <$> good v.2 v.1) ++
    s.short.map fun v => (s.valid.lookup v.1).elim (pure false) fun pk =>
      (· == some v.2) <$> S.shorten pk)

theorem key {A : Env M Leak α}
    (hc : (serve (S.clients ⊤) A {} >>= fun o => hon (S.keyChecks good o.2)).Cost w N) :
    Near ε (S.keyAdv good A) (S.keyAdv good (X.adv A)) := (h.judged S hc).near false

end Emul.Sound
end Sylvanite.Final

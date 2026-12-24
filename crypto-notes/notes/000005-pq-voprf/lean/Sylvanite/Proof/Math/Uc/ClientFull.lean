import Sylvanite.Proof.Math.Uc.Fixed
import Sylvanite.Proof.Math.Uc.Defs
import Sylvanite.Proof.Math.Final.ClientClosed
import Sylvanite.Proof.Math.Final.ClientDev
import Sylvanite.Proof.Math.Final.TransferVia
import Sylvanite.Spec.Final.Sylvanite
/-! `SimFull` and `DevFull` for a scheme on strings from the client theorems on typed queries. -/
open ENNReal
namespace Sylvanite.Final.Uc
open Model Scheme
open Sylvanite.Comp hiding pure
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {Leak α : Type}

/-- The advantage with deviations not applied is at most the advantage with deviations applied. -/
theorem devAdv_false_le {S : Scheme Q R Leak} (X : S.ClientSim) {M : Model Q R} {ok}
    (hM : M.Pointwise ok) (lim) (A : Scheme.Env M Leak α) :
    S.devAdv X false lim A ≤ S.devAdv X true lim A := by
  refine Cl.avg_le hM fun H _ τ e t => ?_
  rw [Cl.serve_at H e t, Cl.serve_at H e t ((S.simulated X.marked true).clients lim)]
  have := (serve_until_bad (M := M) (H := H) e t (h := (S.simulated X.marked true).clients lim)
    (h' := (S.simulated X.marked false).clients lim) Eq (S.Deviated X) (fun _ => False)
    (fun q s b o m => S.deviated_keeps X H lim q s b o m) (by simp) ?_ A (s := {}) rfl).symm
  · refine (this.pr_le ?_).trans_eq (add_zero _)
    rintro ⟨a, s⟩ ⟨b, s'⟩ (x | x | ⟨-, rfl⟩) y
    exacts [x, x.elim, y]
  rintro q s _ rfl - -
  have := S.client_step (S.simulated X.marked true).blind (S.simulated X.marked true).finalize
    (S.simulated X.marked false).blind (S.simulated X.marked false).finalize id
    (fun o => o.2.2 = true) H lim (fun k t x => by
      simp only [simulated, Functor.map_map]
      congr 1; funext o; rcases o with ⟨l, _ | o⟩ <;> rfl) ?_ q s
  · have i : ∀ s : Final.Clients S.CK ((S.CK × Bytes × List Bytes) × X.St × Bool),
        { s with sessions := s.sessions.map (Option.map (Prod.map id id)) } = s := fun s => by simp
    erw [i] at this
    refine this.mono ?_ le_rfl
    rintro o o' (x | x)
    exacts [.inl x, .inr (.inr ⟨x.1, (x.2.trans (i _)).symm⟩)]
  rintro ⟨b, st, fl⟩ r
  simp only [simulated, ClientSim.marked, bind_map_left, eval_bind, id]
  refine Lift.bind_same _ ?_
  rintro ⟨⟨l, _ | d⟩, st'⟩ -
  · exact Lift.pure (.inr ⟨rfl, rfl⟩)
  dsimp only
  by_cases c : ∀ a ∈ d, a = X.one
  · have := S.mapM_zip_one X (fun x v => (·.getD []) <$> X.fn b.1 v b.2.1 x) b.2.2 d c
    simp only [if_true, Bool.false_eq_true, if_false, eval_bind]
    rw [this]
    exact Lift.bind_same _ fun _ _ => Lift.pure (.inr ⟨rfl, rfl⟩)
  · push Not at c
    refine Lift.of_forall fun o ho _ _ => Or.inl ?_
    refine Cl.Leaves.may (P := fun o : _ × _ × X.St × Bool => o.2.2.2 = true)
      (.bind_all _ fun y => ?_) ho
    show (_ || _) = true
    simpa using Or.inr c

variable (S : Scheme Q' R' Leak) (X : S.ClientSim) (ι ι' : ∀ q, Comp Q R (R' q))

/-- The clients' programs, real and simulated, are the same under both lowerings. -/
structure SameClients (H : ∀ q, R q) : Prop where
  validate : ∀ pk r, ((S.validate pk r).subst ι).eval H = ((S.validate pk r).subst ι').eval H
  stored : ∀ sh r, ((S.stored sh r).subst ι).eval H = ((S.stored sh r).subst ι').eval H
  blind : ∀ k t x, ((S.blind k t x).subst ι).eval H = ((S.blind k t x).subst ι').eval H
  finalize : ∀ st r, ((S.finalize st r).subst ι).eval H = ((S.finalize st r).subst ι').eval H
  start : ∀ k t l, ((X.start k t l).subst ι).eval H = ((X.start k t l).subst ι').eval H
  finish : ∀ st r, ((X.finish st r).subst ι).eval H = ((X.finish st r).subst ι').eval H
  fn : ∀ k d t x, ((X.fn k d t x).subst ι).eval H = ((X.fn k d t x).subst ι').eval H

variable {S X ι ι'}

theorem clients_same {H} (h1 : ∀ pk r, ((S.validate pk r).subst ι).eval H = ((S.validate pk r).subst ι').eval H)
    (h2 : ∀ sh r, ((S.stored sh r).subst ι).eval H = ((S.stored sh r).subst ι').eval H)
    (h3 : ∀ k t x, ((S.blind k t x).subst ι).eval H = ((S.blind k t x).subst ι').eval H)
    (h4 : ∀ st r, ((S.finalize st r).subst ι).eval H = ((S.finalize st r).subst ι').eval H) (lim q s) :
    ((S.clients lim q s).subst ι).eval H = ((S.clients lim q s).subst ι').eval H := by
  rcases q with (_ | _) | _ | _ <;> simp only [clients]
  · simp [h1]
  · split_ifs <;> simp [h2]
  · split <;> simp [h3]
  · split
    · split_ifs <;> simp [h4]
    · simp

theorem SameClients.simulated {H} (h : SameClients S X ι ι' H) (e lim q s) :
    (((S.simulated X e).clients lim q s).subst ι).eval H =
      (((S.simulated X e).clients lim q s).subst ι').eval H := by
  refine clients_same (S := S.simulated X e) h.validate h.stored (fun k t x => ?_) (fun ⟨a, st⟩ r => ?_) ..
  · simp only [Scheme.simulated, subst_map, eval_map]; exact congrArg _ (h.start ..)
  · simp only [Scheme.simulated, subst_bind, eval_bind, h.finish]
    congr 1; funext ⟨⟨l, d⟩, st'⟩
    cases d with
    | none => rfl
    | some d =>
      simp only [subst_bind, eval_bind]
      congr 1
      induction a.2.2.zip d with
      | nil => rfl
      | cons x l ih => simp [List.mapM_cons, h.fn, ih]

theorem SameClients.marked {H} (h : SameClients S X ι ι' H) : SameClients S X.marked ι ι' H :=
  { h with
    start := fun k t l => by simp [ClientSim.marked, h.start]
    finish := fun st r => by simp [ClientSim.marked, h.finish] }

variable {M : Model Q R} {ok : (∀ q, R q) → Prop} (hM : M.Pointwise ok) {j : ∀ q, Comp Q' R' (R q)}
  (hj : ∀ q, (j q).subst ι' = ask q)
include hM hj

/-- The clients on strings, in terms of the typed game. -/
theorem run_clients {T : Scheme Q' R' Leak} (lim)
    (h : ∀ H, ok H → ∀ q s, ((T.clients lim q s).subst ι).eval H = ((T.clients lim q s).subst ι').eval H)
    (A : Scheme.Env M Leak α) : M.run (serve ((T.lower ι).clients lim) A {}) =
      (M.via ι').run (serve (T.clients lim) (upA ι' j A) {}) := by
  rw [← run_down, ← serve_clients_down, downA_upA hj]
  have := Cl.map_eq hM (h := (T.lower ι).clients lim) (h' := (T.lower ι').clients lim)
    (fun _ => Eq) (fun H o q s _ e => e ▸ by
      rw [← lower_clients, ← lower_clients, h H o]
      exact Lift.refl _ fun _ _ => ⟨rfl, rfl⟩) A (s := {}) (s' := {}) (fun _ _ => rfl)
    (f := id) (f' := id) fun _ _ _ _ _ e => e ▸ rfl
  simpa using this

end Sylvanite.Final.Uc

namespace Sylvanite.Final.Uc
open Model Scheme
open Sylvanite.Comp hiding pure
variable {Q Q' A Leak : Type} [DecidableEq Q] [Fintype A] [Nonempty A] {R' : Q' → Type}
  {S : Scheme Q' R' Leak} {X : S.ClientSim} {ι ι' : ∀ q, Comp Q (fun _ => A) (R' q)}
  {j : Q → Comp Q' R' A} (hj : ∀ q, (j q).subst ι' = ask q) (hj1 : ∀ q, (j q).QBound 1)
  (h : ∀ H, SameClients S X ι ι' H)

omit h hj in
theorem envBound_up {α} {Z : Scheme.Env (Rom Q A) Leak α} {qH qL qS qF} (hj1 : ∀ q, (j q).QBound 1)
    (b : EnvBound Z qH qL qS qF) : EnvBound (upA ι' j Z) qH qL qS qF :=
  ⟨b.hash.upA hj1, b.load.upA, b.start.upA, b.finish.upA⟩

include hj hj1 h

theorem simFull_of {ε : ℕ → ℕ → ℕ → ℕ → ℝ≥0∞}
    (hs : ∀ {α : Type} (Z : Scheme.Env ((Rom Q A).via ι') Leak α) lim qH qL qS qF, EnvBound Z qH qL qS qF →
      Close (ε qH qL qS qF) (S.withClients lim Z) ((S.simulated X false).withClients lim Z)) :
    SimFull (S.lower ι) (X.lower ι) ε := by
  intro α Z lim qH qL qS qF b
  rw [simulated_lower]
  unfold withClients
  rw [run_map', run_map', run_clients Pointwise.rom hj lim (fun H _ => clients_same (h H).validate
    (h H).stored (h H).blind (h H).finalize lim), run_clients Pointwise.rom hj lim
    fun H _ => (h H).simulated false lim, ← run_map', ← run_map']
  exact hs _ lim _ _ _ _ (envBound_up hj1 b)

theorem devFull_of {ε} (hd : S.DevCore X ((Rom Q A).via ι') ε) (lim : ℕ) :
    DevFull (S.lower ι) (X.lower ι) lim (ε lim) := by
  intro α Z qH qL qS qF b
  refine (devAdv_false_le _ Pointwise.rom _ _).trans (le_of_eq_of_le ?_
    (hd _ lim _ _ _ _ (envBound_up hj1 b)))
  unfold devAdv
  rw [← run_clients Pointwise.rom hj lim fun H _ => (h H).marked.simulated true lim]
  have : ((S.lower ι).simulated (X.lower ι).marked true).clients lim =
      ((S.simulated X.marked true).lower ι).clients lim := by
    have k : ∀ {St : Type} {b b' f f'}, b = b' → f = f' → ((S.lower ι).client (St := St) b f).clients lim =
        ((S.lower ι).client b' f').clients lim := by rintro _ _ _ _ _ rfl rfl; rfl
    refine k (b := ((S.lower ι).simulated (X.lower ι).marked true).blind)
      (f := ((S.lower ι).simulated (X.lower ι).marked true).finalize)
      (b' := ((S.simulated X.marked true).lower ι).blind)
      (f' := ((S.simulated X.marked true).lower ι).finalize) ?_ ?_
    · funext k t x; simp only [simulated, ClientSim.marked, ClientSim.lower, subst_map]
    · funext ⟨a, st⟩ r
      simp only [simulated, ClientSim.marked, ClientSim.lower, subst_map, subst_bind]
      congr 1; funext ⟨⟨l, d⟩, st⟩
      cases d with
      | none => rfl
      | some d =>
        simp only [subst_bind]; congr 1
        induction a.2.2.zip d with
        | nil => rfl
        | cons x l ih => simp only [if_true] at ih; simp [List.mapM_cons, ← ih]
  erw [this]; rfl

omit hj hj1
variable {good : Bytes → Bytes → Comp Q' R' Bool} {l s f v : ℕ} {ρ δ : ℝ≥0∞} {fs fk fd : ℕ → ℝ≥0∞}

/-- The count of hash queries in the closed bounds. -/
def tCli (l s f qH qL qS qF : ℕ) : ℕ := qH + 2 * l * qL + s * qS + f * qF

theorem simFull_closed (c : Closed (Rom Q A) ι' S X good l s f v ρ fs fk) :
    SimFull (S.lower ι) (X.lower ι) fun qH qL qS qF =>
      qS * ρ + fs (tCli l s f qH qL qS qF) + 2 * fk (tCli l s f qH qL qS qF) := by
  obtain ⟨j, e, e1, ok, cL, cB, cF, cV, εs, εk, H, -, -, k⟩ := c.unpack
  refine simFull_of e e1 h fun Z lim qH qL qS qF b => (H.sim_close b lim).mono ?_
  obtain ⟨k1, k2⟩ := k qH qL qS qF _ le_rfl
  unfold tCli; gcongr

/-- `DevFull` from the closed cores; the error counts at most `min lim qF` rejected responses. -/
theorem devFull_closed (c : Closed (Rom Q A) ι' S X good l s f v ρ fs fk)
    (d : ClosedDev (Rom Q A) ι' S X l s f δ fd) (lim : ℕ∞) :
    DevFull (S.lower ι) (X.lower ι) lim fun qH qL qS qF =>
      (min lim qF).toNat * δ + fd (tCli l s f qH qL qS qF + (min lim qF).toNat) := by
  obtain ⟨j, e, e1⟩ := c.up
  obtain ⟨εd, d, hd⟩ := d
  intro α Z qH qL qS qF b
  have hn : min lim qF ≤ ((min lim qF).toNat : ℕ) :=
    (ENat.natCast_toNat (ne_top_of_le_ne_top (ENat.natCast_ne_top qF) (min_le_right ..))).ge
  obtain ⟨m, hm, r⟩ : ∃ m ≤ (min lim qF).toNat, (S.lower ι).devAdv (X.lower ι) false lim Z =
      (S.lower ι).devAdv (X.lower ι) false m Z :=
    (lim_cases hn).elim (fun ⟨m, a, r⟩ => ⟨m, a, r ▸ rfl⟩) fun ⟨a, r⟩ => ⟨qF, a, by
      unfold devAdv; rw [serve_top_eq _ b.finish r]⟩
  rw [r]
  refine (devFull_of e e1 h d m Z _ _ _ _ b).trans ((hd m _ _ _ _
    (tCli l s f qH qL qS qF + (min lim qF).toNat) ?_).trans (by dsimp only; gcongr))
  unfold tCli; rw [mul_assoc]; omega

end Sylvanite.Final.Uc

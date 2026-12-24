import Sylvanite.Proof.Math.Leak.ExtraBase
import Sylvanite.Proof.Math.Final.Average
/-! The clients of `S.addLeak E` against those of `S` with a told adversary. -/
open ENNReal
namespace Sylvanite.Final
open Model Scheme Tell
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {Leak Leak' : Type} {M : Model Q R} {H : ∀ q, R q}
  {E : View → Comp Q R (Leak → Leak')} {e : View → Leak → Leak'} {α : Type} {S : Scheme Q R Leak}

namespace Extra

def bare (s : Clients S.CK (S.St × Mark)) : S.Clients :=
  { s with sessions := s.sessions.map (Option.map fun x => (x.1, x.2.1)) }
def marks (s : Clients S.CK (S.St × Mark)) : Marks := s.sessions.map (Option.map (·.2.2))

/-- The states of the two worlds and of the teller. -/
def Cl (s' : Clients S.CK (S.St × Mark)) (τ : Marks) (s : S.Clients) : Prop := s = bare s' ∧ τ = marks s'

theorem clients_step (hE : ∀ v, Gives H (E v) (e v)) (lim q) (s : Clients S.CK (S.St × Mark)) :
    Lift (fun o' o => o'.1 = env.attach q ((env.views q o.1 (marks s)).map e) o.1 ∧
        Cl o'.2 (env.next q o.1 (marks s)) o.2) 0
      (((S.addLeak E).clients lim q s).eval H) ((S.clients lim q (bare s)).eval H) := by
  rcases q with (⟨pk, r⟩ | ⟨sh, r⟩) | ⟨k, t, xs⟩ | ⟨j, r⟩
  · simp only [Scheme.clients, eval_bind, eval_completed hE, PMF.bind_map]
    exact Lift.bind_same _ fun ⟨l, k⟩ _ => Lift.pure ⟨rfl, rfl, rfl⟩
  · simp only [Scheme.clients]
    show Lift _ _ (eval H (if r ∉ s.valid.map Prod.fst then _ else _)) (eval H (if r ∉ s.valid.map Prod.fst then _ else _))
    split_ifs
    · simp only [eval_bind, eval_completed hE, PMF.bind_map]
      exact Lift.bind_same _ fun ⟨l, k⟩ _ => Lift.pure ⟨rfl, rfl, rfl⟩
    · exact Lift.pure ⟨rfl, rfl, rfl⟩
  · simp only [Scheme.clients]
    rw [show (bare s).keys = s.keys from rfl]
    rcases s.keys[k]? with _ | _ | ck
    · exact Lift.pure ⟨rfl, by simp [bare], by simp [marks, env, cli, started]⟩
    · exact Lift.pure ⟨rfl, by simp [bare], by simp [marks, env, cli, started]⟩
    · simp only [eval_bind, eval_map, eval_completed hE, PMF.bind_map, PMF.map_comp]
      refine Lift.bind_same _ fun ⟨l, o⟩ _ => Lift.pure ?_
      cases o <;> exact ⟨rfl, by simp [bare], by simp [marks, env, cli, started]⟩
  · simp only [Scheme.clients]
    have hb : (bare s).sessions[j]? = s.sessions[j]?.map (Option.map fun x => (x.1, x.2.1)) := by simp [bare]
    have hm : (marks s).getD j none = (s.sessions[j]?.map (Option.map (·.2.2))).getD none := by simp [marks]
    rw [hb]
    rcases h : s.sessions[j]? with _ | _ | ⟨a, st, m⟩
    · exact Lift.pure ⟨rfl, rfl, rfl⟩
    · exact Lift.pure ⟨rfl, rfl, rfl⟩
    · simp only [Option.map_some]
      rw [show (bare s).rejected = s.rejected from rfl]
      split_ifs
      · exact Lift.pure ⟨rfl, rfl, rfl⟩
      · simp only [eval_bind, eval_map, eval_completed hE, PMF.bind_map, PMF.map_comp]
        rw [h] at hm
        refine Lift.bind_same _ fun ⟨⟨l, o⟩, u⟩ _ => Lift.pure ⟨?_, ?_, ?_⟩
        · simp only [env, cli, closing, hm]; rfl
        · simp [bare, List.map_set]
        · simp only [env, cli, closed, hm]; simp [marks, List.map_set]

variable (hM : M.Fixed H) (hE : ∀ v, Gives H (E v) (e v))
include hM hE

theorem hon_step (lim q) {s' τ s} (h : Cl s' τ s) (t) :
    Lift (fun o' o => o'.1.1 = env.attach q ((env.views q o.1.1 τ).map e) o.1.1 ∧
        Cl o'.1.2 (env.next q o.1.1 τ) o.1.2 ∧ o'.2 = o.2) 0
      ((hon ((S.addLeak E).clients lim q s') : M.Prog _).run M.step t)
      ((hon (S.clients lim q s) : M.Prog _).run M.step t) := by
  obtain ⟨rfl, rfl⟩ := h
  exact (hM.lift_hon (clients_step hE lim q s') t).mono (fun _ _ h => ⟨h.1.1, h.1.2, h.2⟩) le_rfl

theorem serve_lift (lim) (A : Env M Leak' α) :
    Lift (fun o' o => o'.1 = o.1 ∧ o.2 = bare o'.2) 0 (M.run (serve ((S.addLeak E).clients lim) A {}))
      (M.run (serve (S.clients lim) (env.told E A) {})) := by
  rw [serve_eq_drive, serve_eq_drive]
  exact (env.lift hM hE (Φ := Cl) (fun q _ _ _ t h => hon_step hM hE lim q h t) A ⟨rfl, rfl⟩).mono
    (fun _ _ ⟨a, _, b⟩ => ⟨a, b.1⟩) le_rfl

theorem withClients_fixed (lim) (A : Env M Leak' α) :
    (S.addLeak E).withClients lim A = S.withClients lim (env.told E A) := by
  rw [withClients, withClients, run_map', run_map']
  exact Lift.eq_of (serve_lift hM hE lim A) fun _ _ x => x.1

/-- Under a model fixed at `H` where each `E v` gives `e v`, judging the bare final state of the clients of `S.addLeak
E` gives the same run as judging the clients of `S` against the told adversary. -/
theorem judged_fixed (lim) (A : Env M Leak' α) (f : S.Clients → Comp Q R Bool) :
    M.run (serve ((S.addLeak E).clients lim) A {} >>= fun o => hon (f (bare o.2))) =
      M.run (serve (S.clients lim) (env.told E A) {} >>= fun o => hon (f o.2)) := by
  refine (hM.run_bind_hon _ fun o : α × Clients S.CK (S.St × Mark) => f (bare o.2)).trans
    (Eq.trans ?_ (hM.run_bind_hon _ fun o : α × S.Clients => f o.2).symm)
  simpa only [PMF.map_id] using Lift.eq_of (u := id) (v := id)
    (Lift.bind0 (Ψ := Eq) (serve_lift (S := S) hM hE lim A) fun _ _ _ x => by rw [x.2]; exact Lift.of_eq rfl) fun _ _ x => x

omit hM hE
section
variable {τ G G' σ : Type} {RG : G → Type} {RG' : G' → Type} (x : ∀ x : M.E, τ → PMF (M.RE x × τ)) (t : τ)
theorem at_serve (h : ∀ q, σ → Comp Q R (RG q × σ)) (A : M.Adv G RG α) (s : σ) :
    serve (M := M) h A s = serve (M := M.at H x t) h A s := by
  unfold serve; congr 1; funext q s; cases q <;> rfl
theorem at_wrap (k : ∀ q, σ → M.Adv G' RG' (RG q × σ)) (A : M.Adv G RG α) (s : σ) :
    wrap (M := M) k A s = wrap (M := M.at H x t) k A s := by
  unfold wrap; congr 1; funext q s; cases q <;> rfl
theorem at_told {Ans} (T : Teller G Ans) (A : M.Adv G (Ans Leak') α) :
    T.told E (M := M) A = T.told E (M := M.at H x t) A := congrArg (Prod.fst <$> ·) (at_wrap x t _ A _)
end

end Extra
open Extra
variable {ok : (∀ q, R q) → Prop} (hM : M.Pointwise ok) (hE : ∀ H, ok H → ∃ e : View → Leak → Leak', ∀ v, Gives H (E v) (e v))
include hM hE

theorem withClients_told (lim) (A : Env M Leak' α) :
    (S.addLeak E).withClients lim A = S.withClients lim (env.told E A) :=
  hM.run_eq fun H h _ x t => (hE H h).elim fun _ hE => by
    have := withClients_fixed (S := S) (M := M.at H x t) (.at x t) hE lim A
    unfold withClients at this
    rw [at_serve (H := H) x t, at_serve (H := H) x t, at_told (H := H) x t]
    exact this

theorem told_clients (good lim A) : ((S.addLeak E).play good M).clients lim A =
    (S.play good M).clients lim (env.told E A) := congrArg (· true) (withClients_told hM hE lim A)

theorem judged_told (lim) (A : Env M Leak' α) (f : S.Clients → Comp Q R Bool) :
    M.run (serve ((S.addLeak E).clients lim) A {} >>= fun o => hon (f (bare o.2))) =
      M.run (serve (S.clients lim) (env.told E A) {} >>= fun o => hon (f o.2)) :=
  hM.run_eq fun H h _ x t => (hE H h).elim fun _ hE => by
    rw [at_serve (H := H) x t, at_serve (H := H) x t, at_told (H := H) x t]
    exact judged_fixed (S := S) (M := M.at H x t) (.at x t) hE lim A f

theorem told_verif (good lim A) : ((S.addLeak E).play good M).verif lim A =
    (S.play good M).verif lim (env.told E A) :=
  congrArg (· false) (judged_told hM hE lim A fun s => every (s.accepted.map (S.agrees s.valid)))

theorem told_key (good A) : ((S.addLeak E).play good M).key A = (S.play good M).key (env.told E A) :=
  congrArg (· false) (judged_told hM hE ⊤ A fun s => every (s.pinned.map (fun v => pure (v.1 == v.2)) ++
      s.valid.map (fun v => (· && s.valid.lookup v.1 == some v.2) <$> good v.2 v.1) ++
      s.short.map fun v => (s.valid.lookup v.1).elim (pure false) fun pk =>
        (· == some v.2) <$> S.shorten pk))

theorem told_uniq (good lim A) : ((S.addLeak E).play good M).uniq lim A =
    (S.play good M).uniq lim (env.told E A) := by
  have : M.run ((·.2.accepted) <$> serve ((S.addLeak E).clients lim) A {}) =
      M.run ((·.2.accepted) <$> serve (S.clients lim) (env.told E A) {}) :=
    hM.run_eq fun H h _ x t => (hE H h).elim fun _ hE => by
      rw [run_map', run_map', at_serve (H := H) x t, at_serve (H := H) x t, at_told (H := H) x t]
      exact Lift.eq_of (u := (·.2.accepted)) (v := (·.2.accepted))
        (serve_lift (S := S) (M := M.at H x t) (.at x t) hE lim A) fun _ _ x => by rw [x.2]; rfl
  rw [run_map', run_map'] at this
  have := congrArg (Pr · fun l : List Accepted => ∃ a ∈ l, ∃ b ∈ l,
    a.ref = b.ref ∧ a.tag = b.tag ∧ ∃ x y y', (x, y) ∈ a.inputs.zip a.outputs ∧
      (x, y') ∈ b.inputs.zip b.outputs ∧ y ≠ y') this
  simp only [Pr, PMF.toOuterMeasure_map_apply] at this
  exact this

end Sylvanite.Final

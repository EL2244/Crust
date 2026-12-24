import Sylvanite.Spec.Passwords.Ind
import Sylvanite.Proof.Math.Passwords.Refine
import Sylvanite.Proof.Math.Ind.Swap
/-! The games of Spec/Passwords/Ind are the machines of Spec/Ind on the OPRF's parties. -/
open ENNReal
namespace Sylvanite.Pw
open Final Final.Model Ind
variable {F : Face} {Λ : Leakage F} {Leak α G : Type} {RG : G → Type} {M : Model Bytes H}
  (hard : Stretch → Bytes → Bytes → Bytes)

def Cnt.over (l : List Leak) (c : Cnt Leak) : Cnt Leak := { c with leaks := c.leaks ++ l }

theorem lower_over (q) (c : Cnt Leak) (l) :
    lower (M := M) hard q (c.over l) = Prod.map id (Cnt.over l) <$> lower hard q c := by
  rcases q with _ | _ | _ | (_ | _ | _ | _ | _ | _) <;>
    simp only [lower, Functor.map_map, Prod.map, id, Cnt.over, List.append_assoc, map_pure]

theorem sim_over (p : Hon ℕ ℕ ℕ α) (c : Cnt Leak) (l) :
    p.sim (lower (M := M) hard) (c.over l) = Prod.map id (Cnt.over l) <$> p.sim (lower hard) c := by
  induction p generalizing c with
  | pure a => rfl
  | query q k ih => simp only [Comp.sim_query, lower_over, bind_map_left, map_bind, Prod.map, id, ih]
  | sample p k ih => exact congrArg (Comp.sample p) (funext fun r => ih r c)

/-- The counters agree. -/
def Cnt.Same (c c' : Cnt Leak) : Prop := c.nk = c'.nk ∧ c.nl = c'.nl ∧ c.ns = c'.ns

theorem sim_step (p : Hon ℕ ℕ ℕ α) {c c' : Cnt Leak} (h : c.Same c') :
    p.sim (lower (M := M) hard) c = Prod.map id (Cnt.over c.leaks) <$> Low.step (lower hard) p c' := by
  rw [Low.step, ← sim_over]
  obtain ⟨a, b, d, l⟩ := c
  obtain ⟨rfl, rfl, rfl⟩ : a = c'.nk ∧ b = c'.nl ∧ d = c'.ns := h
  rfl

/-- A handler of `Obs` that runs the steps of `g` and shows what each leaked. -/
noncomputable def Game.showing (g : Game (Obs Λ) (Obs.Ans Λ) Bool) (low : Low M G RG Leak) :
    ∀ q : Obs (Λ.shown Leak), g.σ ℕ ℕ ℕ × Cnt Leak → M.Adv G RG (q.Ans × g.σ ℕ ℕ ℕ × Cnt Leak)
  | .step n m i, s => (fun o => (o.1.1.map (·, o.2.leaks), o.1.2, o.2)) <$> low.step (g.step (.step n m i) s.1) s.2
  | .tell n u, s => (fun o => (o.1.1, o.1.2, o.2)) <$> low.step (g.step (.tell n u) s.1) s.2
  | .ask x, s => (fun o => ((o.1.1, o.2.leaks), o.1.2, o.2)) <$> low.step (g.step (.ask x) s.1) s.2
  | .leak n m, s => (fun o => (o.1.1, o.1.2, o.2)) <$> low.step (g.step (.leak n m) s.1) s.2

theorem env_reads (g : Game (Obs Λ) (Obs.Ans Λ) Bool) {s₀} (hi : g.init = pure s₀) (ht : ∀ n s, g.tick (K := ℕ) (St := ℕ) (SK := ℕ) n s = s)
    (hj : ∀ b s, g.judge (K := ℕ) (St := ℕ) (SK := ℕ) b s = b)
    (h₁ : ∀ n u s, ∃ o, g.step (K := ℕ) (St := ℕ) (SK := ℕ) (.tell n u) s = pure o)
    (h₂ : ∀ n m s, ∃ o, g.step (K := ℕ) (St := ℕ) (SK := ℕ) (.leak n m) s = pure o)
    (A : M.Adv (Obs (Λ.shown Leak)) (Obs.Ans _) Bool) :
    envOf hard g (reads A) = Prod.fst <$> wrap (g.showing (lower hard)) A (s₀, ⟨0, 0, 0, []⟩) := by
  rw [envOf, hi]
  simp only [Comp.pure_def, Comp.sim_pure, Comp.pure_bind', reads, wrap_eq, Comp.sim_map, Comp.sim_sim, Functor.map_map, hj]
  refine ((Bis.sim (fun (x : ℕ × g.σ ℕ ℕ ℕ × Cnt Leak) (y : g.σ ℕ ℕ ℕ × Cnt Leak) =>
    x.2.1 = y.1 ∧ x.2.2.Same y.2 ∧ x.1 = x.2.2.leaks.length) ?_ A ⟨rfl, ⟨rfl, rfl, rfl⟩, rfl⟩).map
    (Ψ := Eq) fun _ _ e => e.1).eq
  rintro (q | ⟨n, m, i⟩ | ⟨n, u⟩ | x | ⟨n, m⟩) ⟨k, s, c⟩ ⟨s', c'⟩ ⟨e, h, e'⟩ <;> dsimp only at e h e' <;> subst e e' <;>
    simp only [wrapH, Game.showing, Comp.sim_map, Comp.sim_bind, Model.call, alone_ask, Comp.sim_ask, envStep,
      Functor.map_map, map_pure, ht, sim_step hard _ h, bind_pure_comp]
  · exact Bis.both _ fun _ => ⟨rfl, rfl, h, rfl⟩
  · exact Bis.both _ fun _ => ⟨by simp [Cnt.over], rfl, ⟨rfl, rfl, rfl⟩, rfl⟩
  · obtain ⟨o, e⟩ := h₁ n u s
    rw [e]; exact .pure ⟨trivial, rfl, ⟨rfl, rfl, rfl⟩, rfl⟩
  · exact Bis.both _ fun _ => ⟨by simp [Cnt.over], rfl, ⟨rfl, rfl, rfl⟩, rfl⟩
  · obtain ⟨o, e⟩ := h₂ n m s
    rw [e]; exact .pure ⟨rfl, rfl, ⟨rfl, rfl, rfl⟩, rfl⟩

variable (C : Clients Λ) {B : Abstract Λ} (Y : Actor B) (low : Low M G RG Leak)

theorem Clients.play_showing (A : M.Adv (Obs (Λ.shown Leak)) (Obs.Ans _) α) :
    C.play low A = Prod.fst <$> wrap (C.game.showing low) A ((fun _ => C.blank, C.init), ⟨0, 0, 0, []⟩) := by
  simp only [Clients.play, Machine.play, wrap_eq]
  refine ((Bis.sim (fun x y => x.1 = y.1.1 ∧ x.2.1 = y.1.2 ∧ Cnt.Same x.2.2 y.2) ?_ A ⟨rfl, rfl, rfl, rfl, rfl⟩).map
    (Ψ := Eq) fun _ _ e => e.1).eq
  rintro (q | ⟨n, m, i⟩ | ⟨n, u⟩ | x | ⟨n, m⟩) ⟨s, h, ⟨a, b, d, l⟩⟩ ⟨⟨_, _⟩, ⟨_, _, _, l'⟩⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ <;>
    simp only [wrapH, Game.showing, Machine.real, Clients.game, Low.step]
  · exact Bis.both _ fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · split_ifs
    · simp only [Comp.sim_map, Functor.map_map]
      exact Bis.both _ fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact .pure ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact .pure ⟨trivial, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [Comp.sim_map, Functor.map_map]
    exact Bis.both _ fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact .pure ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Actor.play_showing (A : M.Adv (Obs (Λ.shown Leak)) (Obs.Ans _) α) :
    (Y.simulator low).play A = Prod.fst <$> wrap (Y.game.showing low) A ((fun _ => B.blank, Y.init), ⟨0, 0, 0, []⟩) := by
  simp only [Simulator.play, wrap_eq]
  refine ((Bis.sim (fun (x : _ × Y.σ ℕ ℕ ℕ × Cnt Leak) y => x.1 = y.1.1 ∧ x.2.1 = y.1.2 ∧ Cnt.Same x.2.2 y.2) ?_ A
    ⟨rfl, rfl, rfl, rfl, rfl⟩).map (Ψ := Eq) fun _ _ e => e.1).eq
  rintro (q | ⟨n, m, i⟩ | ⟨n, u⟩ | x | ⟨n, m⟩) ⟨s, h, ⟨a, b, d, l⟩⟩ ⟨⟨_, _⟩, ⟨_, _, _, l'⟩⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ <;>
    simp only [wrapH, Game.showing, Simulator.ideal, Actor.simulator, Actor.game, Low.step]
  · exact Bis.both _ fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · split_ifs
    · simp only [Comp.sim_map, Functor.map_map]
      exact Bis.both _ fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact .pure ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact .pure ⟨trivial, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [Comp.sim_map, Functor.map_map]
    exact Bis.both _ fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact .pure ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

variable (S : Scheme Bytes H Leak)

theorem Clients.play_uc (h : C.game.Linear) (A) :
    C.game.play S hard (reads A) = Uc.real S ⊤ (C.play (lower (M := M) hard) A) := by
  rw [play_eq_real hard S h, C.play_showing,
    env_reads hard _ rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => ⟨_, rfl⟩) fun _ _ _ => ⟨_, rfl⟩]

theorem Actor.play_uc (h : Y.game.Linear) (A) :
    Y.game.play S hard (reads A) = Uc.real S ⊤ ((Y.simulator (lower (M := M) hard)).play A) := by
  rw [play_eq_real hard S h, Y.play_showing,
    env_reads hard _ rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => ⟨_, rfl⟩) fun _ _ _ => ⟨_, rfl⟩]

/-- With the actor the hidden bit changes nothing, so the interactive form follows from the observational one. -/
theorem Actor.play_swapped (h : Y.game.Linear) (A : M.Adv (Swap (Λ.shown Leak)) Swap.Ans Bool) :
    Y.game.play S hard (reads (swapped false A)) = Y.game.play S hard (reads (swapped true A)) := by
  rw [Y.play_uc hard S h, Y.play_uc hard S h, Simulator.play_swapped]

/-! ### Clients alone -/

def Call.keyed : Call ℕ ℕ ℕ → ℕ | .oprf .gen | .oprf (.corrupt _) | .oprf (.evaluate ..) => 1 | _ => 0
/-- No call of a server's key. -/
def Hon.Client (p : Hon ℕ ℕ ℕ α) : Prop := p.Cost Call.keyed 0

theorem serve_client {p : Hon ℕ ℕ ℕ α} (h : p.Client) (c : Cnt Leak) (u : S.Servers) (v : S.Clients) :
    serve (Uc.parties S ⊤) (p.sim (lower (M := M) hard) c) (u, v) =
      (fun o => (o.1, u, o.2)) <$> serve (S.clients ⊤) (p.sim (onClients hard) c) v := by
  rw [Hon.Client] at h
  generalize e : 0 = n at h
  induction h generalizing c v with
  | pure => rfl
  | sample D k n _ ih => exact congrArg (Comp.sample D) (funext fun r => ih r c v e)
  | query q k n _ ih =>
    have z : 0 = n := by omega
    rcases q with _ | _ | _ | (_ | _ | _ | _ | _ | _) <;> try (simp only [Call.keyed] at e; omega)
    all_goals simp only [Comp.sim_query, lower, onClients, ucall, serve_bind, serve_call, serve_alone, serve_coin,
      Uc.parties, hon_map, bind_map_left, map_bind, ih _ _ _ z, pure_bind]

theorem real_clients (g : Game (Obs Λ) (Obs.Ans Λ) Bool) (h : ∀ q s, Hon.Client (g.step q s)) (A : M.Adv _ _ α) (s) :
    Uc.real S ⊤ (Prod.fst <$> wrap (g.showing (lower hard)) A s) =
      S.withClients ⊤ (Prod.fst <$> wrap (g.showing (onClients hard)) A s) := by
  simp only [Uc.real, Scheme.withClients, serve_map, serve_wrap, Functor.map_map, drive]
  congr 1
  refine ((Bis.sim (fun x y => x.1 = y.1 ∧ x.2.2 = y.2) ?_ A ⟨rfl, rfl⟩).map (Ψ := Eq) fun _ _ e => e.1).eq
  rintro (q | q) ⟨s, u, v⟩ ⟨_, _⟩ ⟨rfl, rfl⟩
  · exact Bis.both _ fun _ => ⟨rfl, rfl, rfl⟩
  · cases q <;> simp only [driveH, through_serve, Game.showing, Low.step, serve_map, serve_client hard S (h _ _), Functor.map_map] <;>
      exact Bis.both _ fun _ => ⟨by trivial, rfl, rfl⟩

theorem Clients.play_cli (h : C.game.Linear) (c : ∀ i s x, (C.step i s x).Client) (c' : ∀ i x, (C.ask i x).Client) (A) :
    C.game.play S hard (reads A) = S.withClients ⊤ (C.play (onClients (M := M) hard) A) := by
  rw [C.play_uc hard S h, C.play_showing, C.play_showing, real_clients]
  rintro (_ | _ | _ | _) ⟨s, x⟩ <;> simp only [Clients.game]
  · split_ifs
    exacts [(c ..).map _, .pure ..]
  exacts [.pure .., (c' ..).map _, .pure ..]

theorem Actor.play_cli (h : Y.game.Linear) (c : ∀ m i l s, (Y.step m i l s).Client) (c' : ∀ i x, (Y.ask i x).Client) (A) :
    Y.game.play S hard (reads A) = S.withClients ⊤ ((Y.simulator (onClients (M := M) hard)).play A) := by
  rw [Y.play_uc hard S h, Y.play_showing, Y.play_showing, real_clients]
  rintro (_ | _ | _ | _) ⟨s, x⟩ <;> simp only [Actor.game]
  · split_ifs
    exacts [(c ..).map _, .pure ..]
  exacts [.pure .., (c' ..).map _, .pure ..]

end Sylvanite.Pw

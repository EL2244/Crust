import Sylvanite.Proof.Math.Leak.ExtraClients
/-! The games with a challenger between a told adversary and the clients, and the counts. -/
open ENNReal
namespace Sylvanite.Final
open Model Scheme Tell
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {Leak Leak' : Type} {M : Model Q R} {H : ∀ q, R q}
  {E : View → Comp Q R (Leak → Leak')} {e : View → Leak → Leak'} {α β : Type} {S : Scheme Q R Leak}

namespace Extra

/-- The challengers agree, and the teller holds their references and the marks. -/
def Ch {κ : Type} (refs : κ → Refs) (s' : κ × Clients S.CK (S.St × Mark)) (τ : Refs × Marks)
    (s : κ × S.Clients) : Prop := s'.1 = s.1 ∧ τ.1 = refs s.1 ∧ Cl s'.2 τ.2 s.2

theorem draws_lengths {D : PMF Bytes} {len} (h : ∀ x ∈ D.support, x.length = len) {n xs}
    (hx : xs ∈ (draws D n).support) : xs.map List.length = List.replicate n len := by
  induction n generalizing xs with
  | zero => obtain rfl : xs = [] := by simpa [draws] using hx
            rfl
  | succ n ih =>
    obtain ⟨x, a, b⟩ := (PMF.mem_support_bind_iff _ _ _).1 hx
    obtain ⟨ys, c, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 b
    simp [List.replicate_succ, h x a, ih c]

variable (hM : M.Fixed H) (hE : ∀ v, Gives H (E v) (e v))
include hM hE

theorem step_bind {γ γ' : Type} {Ψ : γ' → γ → Prop} {lim q s' τ s} (h : Cl (S := S) s' τ s) {t k' k}
    (hk : ∀ o a c t, Cl a (env.next q o τ) c →
      Lift Ψ 0 (k' ((env.attach q ((env.views q o τ).map e) o, a), t)) (k ((o, c), t))) :
    Lift Ψ 0 (((hon ((S.addLeak E).clients lim q s') : M.Prog _).run M.step t).bind k')
      (((hon (S.clients lim q s) : M.Prog _).run M.step t).bind k) := by
  refine Lift.bind0 (hon_step hM hE lim q h t) fun ⟨⟨x, a⟩, u⟩ _ ⟨⟨o, c⟩, v⟩ ⟨h1, h2, h3⟩ => ?_
  dsimp only at h1 h2 h3
  subst h1 h3
  exact hk o a c u h2

theorem step_map {γ γ' : Type} {Ψ : γ' → γ → Prop} {lim q s' τ s} (h : Cl (S := S) s' τ s) {t u' u}
    (hk : ∀ o a c t, Cl a (env.next q o τ) c →
      Ψ (u' ((env.attach q ((env.views q o τ).map e) o, a), t)) (u ((o, c), t))) :
    Lift Ψ 0 (((hon ((S.addLeak E).clients lim q s') : M.Prog _).run M.step t).map u')
      (((hon (S.clients lim q s) : M.Prog _).run M.step t).map u) :=
  step_bind hM hE h fun o a c t x => Lift.pure (hk o a c t x)

omit hM hE in
theorem run_through_pure {G σ κ γ : Type} {RG : G → Type} (g : ∀ q, σ → M.Prog (RG q × σ)) (a : γ × κ) (s t) :
    ((fun o => (o.1.1, o.1.2, o.2)) <$> drive g (pure a) s).run M.step t = PMF.pure ((a.1, a.2, s), t) := rfl

theorem game_fixed {G κ : Type} {Ans : Type → G → Type} (T : Teller G Ans) {lim}
    {k' : ∀ q, κ → Env M Leak' (Ans Leak' q × κ)} {k : ∀ q, κ → Env M Leak (Ans Leak q × κ)}
    {Φ : κ × (S.addLeak E).Clients → T.τ → κ × S.Clients → Prop} (hΦ : ∀ a b c, Φ a b c → a.1 = c.1)
    (h : T.Steps (M := M) e (through k' fun q s => hon ((S.addLeak E).clients lim q s))
      (through k fun q s => hon (S.clients lim q s)) Φ)
    (A : M.Adv G (Ans Leak') α) (s₀ : κ) (h₀ : Φ (s₀, {}) T.init (s₀, {})) (u : α × κ → β) :
    (S.addLeak E).withClients lim (u <$> wrap k' A s₀) =
      S.withClients lim (u <$> wrap k (T.told E A) s₀) := by
  simp only [withClients, serve_map, serve_wrap, run_map', PMF.map_comp]
  exact Lift.eq_of (T.lift hM hE h A h₀) fun _ _ ⟨a, _, b⟩ => by simp [a, hΦ _ _ _ b]

theorem sides_steps (lim b) : sides.Steps (M := M) e
    (through (leftRight b) fun q s => hon ((S.addLeak E).clients lim q s))
    (through (leftRight b) fun q s => hon (S.clients lim q s)) (Ch (S := S) id) := by
  rintro q ⟨r', s'⟩ ⟨r'', τ⟩ ⟨r, s⟩ t ⟨h1, h2, h⟩
  dsimp only [id] at h1 h2 h
  subst h1 h2
  rcases q with l | ⟨k₀, tg, x₀, k₁, x₁⟩ | ⟨j, y⟩
  · simp only [through, leftRight, loadRef, drive_map, drive_call, run_map, PMF.map_comp]
    exact step_map hM hE h fun _ _ _ _ x => ⟨rfl, ⟨rfl, rfl, x⟩, rfl⟩
  · simp only [through, leftRight]
    by_cases f : Fair r'' k₀ k₁ x₀ x₁
    · simp only [if_neg (not_not.2 f), drive_map, drive_call, run_map, PMF.map_comp]
      refine step_map hM hE h ?_
      have l : (if b then x₁ else x₀).map List.length = x₀.map List.length := by
        cases b; exacts [rfl, f.2.2.symm]
      intro o a c t x
      simp only [env, cli, l] at x ⊢
      exact ⟨rfl, by simp only [sides]; rw [if_pos f]; exact ⟨rfl, rfl, x⟩, rfl⟩
    · rw [if_pos f, if_pos f, run_through_pure, run_through_pure]
      exact Lift.pure ⟨rfl, by simp only [sides]; rw [if_neg f]; exact ⟨rfl, rfl, h⟩, rfl⟩
  · simp only [through, leftRight, drive_map, drive_call, run_map, PMF.map_comp]
    exact step_map hM hE h fun _ _ _ _ x => ⟨rfl, ⟨rfl, rfl, x⟩, rfl⟩

theorem pop2_steps (lim b) : pop2.Steps (M := M) e
    (through (pairs b) fun q s => hon ((S.addLeak E).clients lim q s))
    (through (pairs b) fun q s => hon (S.clients lim q s)) (Ch (S := S) Prod.fst) := by
  rintro q ⟨r', s'⟩ ⟨r'', τ⟩ ⟨r, s⟩ t ⟨h1, h2, h⟩
  dsimp only [id] at h1 h2 h
  subst h1 h2
  rcases q with l | ⟨k₀, k₁, tg, x₀, x₁⟩ | ⟨j, sec, y⟩
  · simp only [through, pairs, loadRef, drive_map, drive_call, run_map, PMF.map_comp]
    exact step_map hM hE h fun _ _ _ _ x => ⟨rfl, ⟨rfl, rfl, x⟩, rfl⟩
  · simp only [through, pairs]
    by_cases f : Fair r'.1 k₀ k₁ x₀ x₁
    · simp only [if_neg (not_not.2 f), drive_bind, drive_call, run_map, run_bind, PMF.map_bind]
      have l : (if b then x₁ else x₀).map List.length = x₀.map List.length := by
        cases b; exacts [rfl, f.2.2.symm]
      have l' : (if b then x₀ else x₁).map List.length = x₀.map List.length := by
        cases b; exacts [f.2.2.symm, rfl]
      refine step_bind hM hE h fun o a c t x => ?_
      refine step_bind hM hE x fun o' a c t x => ?_
      simp only [env, cli, l, l'] at x ⊢
      exact Lift.map_iff (Lift.pure ⟨rfl, by simp only [pop2]; rw [if_pos f]; exact ⟨rfl, rfl, x⟩, rfl⟩)
    · rw [if_pos f, if_pos f, run_through_pure, run_through_pure]
      exact Lift.pure ⟨rfl, by simp only [pop2]; rw [if_neg f]; exact ⟨rfl, rfl, h⟩, rfl⟩
  · simp only [through, pairs, drive_bind, drive_call, run_map, run_bind, PMF.map_bind]
    refine step_bind hM hE h fun o a c t x => ?_
    exact Lift.map_iff (Lift.pure ⟨rfl, ⟨rfl, rfl, x⟩, rfl⟩)

theorem batch_steps (lim) {m b} (hb : b < m) : (Tell.batch m).Steps (M := M) e
    (through (Scheme.batch m b) fun q s => hon ((S.addLeak E).clients lim q s))
    (through (Scheme.batch m b) fun q s => hon (S.clients lim q s)) (Ch (S := S) Ledger.refs) := by
  rintro q ⟨r', s'⟩ ⟨r'', τ⟩ ⟨r, s⟩ t ⟨h1, h2, h⟩
  dsimp only [id] at h1 h2 h
  subst h1 h2
  rcases q with l | ⟨rf, tg, a⟩ | ⟨j, y⟩ | p
  · simp only [through, Scheme.batch, loadRef, drive_map, drive_call, run_map, PMF.map_comp]
    exact step_map hM hE h fun _ _ _ _ x => ⟨rfl, ⟨rfl, rfl, x⟩, rfl⟩
  · simp only [through, Scheme.batch]
    by_cases f : FairStart m r'.refs rf a
    · simp only [if_neg (not_not.2 f), drive_map, drive_call, run_map, PMF.map_comp]
      refine step_map hM hE h ?_
      have l : (a b).2.map List.length = (a 0).2.map List.length := (f b hb).2
      intro o a c t x
      simp only [env, cli, l] at x ⊢
      exact ⟨rfl, by simp only [Tell.batch]; rw [if_pos f]; exact ⟨rfl, rfl, x⟩, rfl⟩
    · rw [if_pos f, if_pos f, run_through_pure, run_through_pure]
      exact Lift.pure ⟨rfl, by simp only [Tell.batch]; rw [if_neg f]; exact ⟨rfl, rfl, h⟩, rfl⟩
  · simp only [through, Scheme.batch, drive_map, drive_call, run_map, PMF.map_comp]
    exact step_map hM hE h fun _ _ _ _ x => ⟨rfl, ⟨rfl, rfl, x⟩, rfl⟩
  · simp only [through, Scheme.batch, run_through_pure]
    exact Lift.pure ⟨rfl, ⟨rfl, rfl, h⟩, rfl⟩

theorem unlink_steps (lim n m) {D : Head → PMF Bytes} {len}
    (hD : ∀ h, ∀ x ∈ (D h).support, x.length = len h) : (Tell.unlink n len).Steps (M := M) e
    (through (Scheme.unlink D n m) fun q s => hon ((S.addLeak E).clients lim q s))
    (through (Scheme.unlink D n m) fun q s => hon (S.clients lim q s)) (Ch (S := S) Issued.refs) := by
  rintro q ⟨r', s'⟩ ⟨r'', τ⟩ ⟨r, s⟩ t ⟨h1, h2, h⟩
  dsimp only [id] at h1 h2 h
  subst h1 h2
  rcases q with l | ⟨k, tg, c⟩ | ⟨j, y⟩ | p | ⟨p, ps⟩
  · simp only [through, Scheme.unlink, loadRef, drive_map, drive_call, run_map, PMF.map_comp]
    exact step_map hM hE h fun _ _ _ _ x => ⟨rfl, ⟨rfl, rfl, x⟩, rfl⟩
  · simp only [through, Scheme.unlink, coin_bind, drive, sim_sample, run_map, run_sample, PMF.map_bind]
    refine Lift.bind_same _ fun xs hx => ?_
    have l := draws_lengths (hD _) hx
    have d := @drive_map
    have d' := @drive_call
    simp only [drive] at d d'
    simp only [d, d', run_map, PMF.map_comp]
    refine step_map hM hE h ?_
    intro o a c t x
    simp only [env, cli, l] at x ⊢
    exact ⟨rfl, ⟨rfl, rfl, x⟩, rfl⟩
  · simp only [through, Scheme.unlink, drive_map, drive_call, run_map, PMF.map_comp]
    refine step_map hM hE h ?_
    rintro ⟨l, _ | o⟩ a c t x <;> exact ⟨rfl, ⟨rfl, rfl, x⟩, rfl⟩
  · simp only [through, Scheme.unlink, run_through_pure]
    split_ifs <;> exact Lift.pure ⟨rfl, ⟨rfl, rfl, h⟩, rfl⟩
  · simp only [through, Scheme.unlink]
    split_ifs
    · simp only [drive_map, drive_coin, run_map, run_coin, PMF.map_comp]
      exact Lift.of_map _ _ _ fun _ _ => ⟨rfl, ⟨rfl, rfl, h⟩, rfl⟩
    · rw [run_through_pure, run_through_pure]
      exact Lift.pure ⟨rfl, ⟨rfl, rfl, h⟩, rfl⟩

end Extra
open Extra

section
variable {ok : (∀ q, R q) → Prop} (hM : M.Pointwise ok)
  (hE : ∀ H, ok H → ∃ e : View → Leak → Leak', ∀ v, Gives H (E v) (e v))
include hM hE

theorem told_priv (good lim b A) :
    ((S.addLeak E).play good M).clients lim (Prod.fst <$> wrap (leftRight b) A []) =
      (S.play good M).clients lim (Prod.fst <$> wrap (leftRight b) (sides.told E A) []) :=
  congrArg (· true) (hM.run_eq fun H h _ x t => (hE H h).elim fun _ hE => by
    rw [at_serve (H := H) x t, at_serve (H := H) x t, at_wrap (H := H) x t, at_wrap (H := H) x t,
      at_told (H := H) x t]
    exact game_fixed (S := S) (M := M.at H x t) (.at x t) hE sides
      (Φ := Ch (S := S) id) (fun _ _ _ h => h.1)
      (sides_steps (.at x t) hE lim b) A _ ⟨rfl, rfl, rfl, rfl⟩ _)

theorem told_popriv2 (good lim b A) :
    ((S.addLeak E).play good M).clients lim (Prod.fst <$> wrap (pairs b) A ([], fun _ => none)) =
      (S.play good M).clients lim (Prod.fst <$> wrap (pairs b) (pop2.told E A) ([], fun _ => none)) :=
  congrArg (· true) (hM.run_eq fun H h _ x t => (hE H h).elim fun _ hE => by
    rw [at_serve (H := H) x t, at_serve (H := H) x t, at_wrap (H := H) x t, at_wrap (H := H) x t,
      at_told (H := H) x t]
    exact game_fixed (S := S) (M := M.at H x t) (.at x t) hE pop2
      (Φ := Ch (S := S) Prod.fst) (fun _ _ _ h => h.1)
      (pop2_steps (.at x t) hE lim b) A _ ⟨rfl, rfl, rfl, rfl⟩ _)

theorem told_batch (good lim m b A) (hb : b < m) :
    ((S.addLeak E).play good M).clients lim (Prod.fst <$> wrap (Scheme.batch m b) A {}) =
      (S.play good M).clients lim (Prod.fst <$> wrap (Scheme.batch m b) ((Tell.batch m).told E A) {}) :=
  congrArg (· true) (hM.run_eq fun H h _ x t => (hE H h).elim fun _ hE => by
    rw [at_serve (H := H) x t, at_serve (H := H) x t, at_wrap (H := H) x t, at_wrap (H := H) x t,
      at_told (H := H) x t]
    exact game_fixed (S := S) (M := M.at H x t) (.at x t) hE (Tell.batch m)
      (Φ := Ch (S := S) Ledger.refs) (fun _ _ _ h => h.1)
      (batch_steps (.at x t) hE lim hb) A _ ⟨rfl, rfl, rfl, rfl⟩ _)

theorem told_unlink (good lim n m) (D : Head → PMF Bytes) (len A)
    (hD : ∀ h, ∀ x ∈ (D h).support, x.length = len h) :
    ((S.addLeak E).play good M).clients lim
        ((fun o => decide (o.2.hidden = some o.1)) <$> wrap (Scheme.unlink D n m) A {}) =
      (S.play good M).clients lim ((fun o => decide (o.2.hidden = some o.1)) <$>
        wrap (Scheme.unlink D n m) ((Tell.unlink n len).told E A) {}) :=
  congrArg (· true) (hM.run_eq fun H h _ x t => (hE H h).elim fun _ hE => by
    rw [at_serve (H := H) x t, at_serve (H := H) x t, at_wrap (H := H) x t, at_wrap (H := H) x t,
      at_told (H := H) x t]
    exact game_fixed (S := S) (M := M.at H x t) (.at x t) hE (Tell.unlink n len)
      (Φ := Ch (S := S) Issued.refs) (fun _ _ _ h => h.1)
      (unlink_steps (.at x t) hE lim n m hD) A _ ⟨rfl, rfl, rfl, rfl⟩ _)
end

/-! ### Counts -/
section
variable {M : Model Bytes (Bridge.RB Bytes Block)}
  {E : View → Comp Bytes (Bridge.RB Bytes Block) (Leak → Leak')} {c : ℕ} {n : Count}
  (hc : ∀ v, (E v).QBound (c * v.weight))
include hc

/-- Only loads are heavy. -/
theorem Within.told_loads {G : Type} {Ans : Type → G → Type} (T : Teller G Ans) {cs : G → List (Cli Unit)}
    (hw : ∀ q (r : Ans Leak q) s, ((T.views q r s).map View.weight).sum ≤ 8 * ((cs q).map Cli.wLoad).sum)
    {A : M.Adv G (Ans Leak') α} (h : Within A (fun _ => []) cs n) :
    Within (T.told E A) (fun _ => []) cs (n.told c) :=
  ⟨(T.hashes hc hw h.hash (h.load.smul 8)).mono (by simp only [Count.told]; gcongr; omega),
    T.calls h.key, T.calls h.upkeep, T.calls h.eval, T.calls h.value, T.calls h.check,
    T.calls h.session, T.calls h.close, T.calls h.load, T.calls h.start, T.calls h.finish⟩

theorem within_env {A : Env M Leak' α} (h : AtClients A n) : AtClients (env.told E A) (n.told c) :=
  h.told_loads hc env fun q _ _ => by cases q <;> exact le_rfl

theorem within_sides {A : M.Adv (Cli Sides) (Cli.Ans Leak') α} (h : AtClients A n) :
    AtClients (sides.told E A) (n.told c) :=
  h.told_loads hc sides fun q _ _ => by cases q <;> exact le_rfl

theorem within_pop2 {A : M.Adv Pop2 (Pop2.Ans Leak') α} (h : Within A (fun _ => []) Pop2.calls n) :
    Within (pop2.told E A) (fun _ => []) Pop2.calls (n.told c) :=
  h.told_loads hc pop2 fun q _ _ => by cases q <;> exact le_rfl

theorem within_batch {m} {A : M.Adv Batch (Batch.Ans Leak') α} (h : Within A (fun _ => []) Batch.calls n) :
    Within ((Tell.batch m).told E A) (fun _ => []) Batch.calls (n.told c) :=
  h.told_loads hc _ fun q _ _ => by cases q <;> exact le_rfl

theorem within_unlink {k len} {A : M.Adv Unlink (Unlink.Ans Leak') α}
    (h : Within A (fun _ => []) Unlink.calls n) :
    Within ((Tell.unlink k len).told E A) (fun _ => []) Unlink.calls (n.told c) :=
  h.told_loads hc _ fun q _ _ => by cases q <;> exact le_rfl
end

end Sylvanite.Final

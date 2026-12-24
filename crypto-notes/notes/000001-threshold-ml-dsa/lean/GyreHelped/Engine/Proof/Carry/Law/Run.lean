import GyreHelped.Engine.Proof.Carry.Law.Moves
import GyreHelped.Engine.Proof.Carry.Law.Draws
import Gyre.Engine.Proof.Served
/-! # The middle game's law

On the same draws, the middle game and the simulator against the bare layer are coupled move by move (`move_cpl`), and both end
with the adversary's output and the same nonces. So the middle game is won no more often (`middleLaw`). -/
noncomputable section
namespace GyreHelped.Engine.MidLaw
open Classical Function Common
open GyreHelped.Layer (padAt oracleAt)
open scoped ENNReal

variable {p : Setup} {L : Layer.LockField}

/-! ## The bare layer's host among the game's programs -/

section Via
variable {Q Q' Q₀ Q₀' : Type} {R : Q → Type} {R' : Q' → Type} {R₀ : Q₀ → Type} {R₀' : Q₀' → Type}
  (f : (x : Q) → Prog Q' R' (R x))
theorem padAt_via {N : ℕ} {K Γ : Type} [AddCommGroup Γ] [Fintype Γ] [Nonempty Γ] (P : Finset (Fin N))
    (t : K → Option (Fin N → Γ)) (k : K) : (padAt P t k : Prog Q R _).via f = padAt P t k := by
  unfold padAt; split <;> rfl
theorem oracleAt_via {K : Type} (t : K → Option (Fin 640 → Fq)) (k : K) :
    (oracleAt t k : Prog Q R _).via f = oracleAt t k := by
  unfold oracleAt; split <;> rfl
/-- The bare layer's host calls nothing when it answers an ask. -/
theorem parties_via {ν : Type} {N : ℕ} (up : (y : Q₀) → Prog Q R (R₀ y)) (up' : (y : Q₀') → Prog Q' R' (R₀' y))
    (H : Bytes → Out) (T : ℕ) (A : Mat) (sk : Pair) (pk : PK) (C P : Finset (Fin N)) (K₀ : Fin N → Fin L.ℓ → L.F) {n : ℕ}
    (hs : Fin n → Bare.Draw) (q : Bare.Ask ν L N) (b : Bare.State ν L N) :
    (Bare.parties up H L T A sk pk C P K₀ hs (.inr q) b).via f = Bare.parties up' H L T A sk pk C P K₀ hs (.inr q) b := by
  cases q <;> simp only [Bare.parties, digest_pure, pure_bind]
  all_goals
    repeat' (first
      | rfl
      | (simp only [via_bind, via_sample, padAt_via, oracleAt_via]; rfl)
      | split)
end Via

variable (H : Bytes → Out) (expandA : Rho → Mat) (sl : Key.Slots L)

theorem lift_parties (A : Mat) (sk : Pair) (pk : PK) (K₀ : Fin p.N → Fin L.ℓ → L.F) {n : ℕ} (hs : Fin n → Bare.Draw)
    (up : (y : (Layer.W H expandA).Q) → Prog Empty (fun _ => Unit) ((Layer.W H expandA).R y)) :
    Gyre.Engine.liftHost (V := Oracle.Reply) (Bare.parties up H L p.T A sk pk p.Cs p.Cs' K₀ hs) =
      bareCall H expandA A sk pk K₀ hs := by
  funext x b
  rcases x with (e | q) | o
  · exact nomatch e
  · exact parties_via _ up _ H p.T A sk pk p.Cs p.Cs' K₀ hs q b
  · rfl

/-! ## The whole run -/

/-- The states of the two runs between moves. -/
structure Beside (g : ℕ) (u : MidState p L × OTab p L) (v : SimState p L × BSt p L × OTab p L) : Prop where
  state : u.1.1.s = v.1.s
  keyed : u.1.1.keyed = v.1.keyed
  asked : u.1.1.asked = v.1.asked
  empty : u.1.1.gcache = fun _ => none
  rel : Rel g v.1.s (fun _ => none) (u.1.2, u.2) v.1.gcache v.2

theorem step_cpl (g n : ℕ) (a : Rho × Mat) (sk : Pair) (K₀ : Fin p.N → Fin L.ℓ → L.F) (hs : Fin n → Bare.Draw) (ω : Table p L)
    (mv : Move p L) (u : MidState p L × OTab p L) (v : SimState p L × BSt p L × OTab p L) (h : Beside g u v) :
    Cpl (fun r r' => r.1 = r'.1 ∧ Beside g r.2 r'.2) (under (tab p L) (midAnswer H expandA sl g n a sk K₀ hs ω) mv u)
      (under (lowB H expandA a.2 sk (PK.of a (image a.2 sk)) K₀ hs) (simAnswer H expandA sl g n (a, image a.2 sk) ω) mv v) := by
  obtain ⟨⟨⟨s, kd, ak, cm⟩, bm⟩, Tm⟩ := u
  obtain ⟨⟨s', kd', ak', cb⟩, bb, Tb⟩ := v
  obtain ⟨e₁, e₂, e₃, e₄, R⟩ := h
  dsimp only at e₁ e₂ e₃ e₄ R
  subst e₁ e₂ e₃ e₄
  simp only [under, midAnswer, lawWith_map, lawWith_serve, PMF.map_comp]
  refine Cpl.map ((move_cpl (H := H) (expandA := expandA) (sl := sl) (A := a.2) (sk := sk) (pk := PK.of a (image a.2 sk))
    (K₀ := K₀) (hs := hs) (key := (a, image a.2 sk)) (ω := ω) (kd := kd) (ak := ak) mv R).mono ?_)
  rintro ⟨⟨y, z⟩, bm', Tm'⟩ ⟨⟨y', z'⟩, bb', Tb'⟩ ⟨e, h⟩
  exact ⟨e, h.state, h.keyed, h.asked, rfl, (h.rel.grow h.born h.takes).clear⟩

/-- On the same draws, the middle game is won no more often than the simulator's run against the bare layer. -/
theorem run_le (g n : ℕ) (𝒜 : Adversary p L) (a : Rho × Mat) (sk : Pair) (K₀ : Fin p.N → Fin L.ℓ → L.F)
    (hs : Fin n → Bare.Draw) (ω : Table p L) (φ : Bytes × Sig → Prop)
    (up : (y : (Layer.W H expandA).Q) → Prog Empty (fun _ => Unit) ((Layer.W H expandA).R y)) :
    mean (Env.closed.law (aside Oracle.law (𝒜.serve (midAnswer H expandA sl g n a sk K₀ hs ω) MidState.start)))
        (fun y => ind (φ y.1.2 ∧ ¬ y.2.2.Signed p.Cs y.1.2.1)) ≤
      mean (Env.closed.law ((aside Oracle.law (𝒜.serve (simAnswer H expandA sl g n (a, image a.2 sk) ω)
          ⟨State.empty, false, 0, fun _ => none⟩)).serve
        (Bare.parties up H L p.T a.2 sk (PK.of a (image a.2 sk)) p.Cs p.Cs' K₀ hs) Bare.State.empty))
        (fun y => ind (φ y.1.1.2 ∧ ¬ y.2.Signed p.Cs y.1.1.2.1)) := by
  rw [Gyre.Engine.aside_serve, lift_parties, Gyre.Engine.law_aside, Gyre.Engine.law_aside, mean_map, mean_map,
    mean_lawWith_serve, mean_lawWith_serve]
  refine le_trans ?_ (mean_lawWith_serve (lowB H expandA a.2 sk (PK.of a (image a.2 sk)) K₀ hs) _ 𝒜 _ _ _).ge
  refine (only_all 𝒜).cpl (Inv := Beside g) (fun mv u v _ h => step_cpl H expandA sl g n a sk K₀ hs ω mv u v h) ?_ _ _ ?_
  · refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ h => (by cases h), ⟨fun o => ?_, fun o _ h => ?_, fun o _ _ h => ?_⟩,
      fun _ _ => rfl, fun _ _ h => (by cases h)⟩
    · cases o <;> rfl
    · cases o <;> exact (h rfl).elim
    · cases o <;> cases h
  · rintro ⟨y, u⟩ ⟨y', v⟩ ⟨e, h⟩
    cases e
    refine ind_mono fun w => ⟨w.1, fun hS => w.2 ?_⟩
    have hn : u.1.2.nonces = v.2.1.nonces := h.rel.nonces
    unfold Bare.State.Signed at hS ⊢
    rwa [hn]

end GyreHelped.Engine.MidLaw

namespace GyreHelped.Engine
open Classical Function Common MidLaw
open scoped ENNReal

/-- **The middle game's law**: over uniform draws it is won no more often than the bare layer against the simulator. -/
theorem middleLaw : MiddleLaw := by
  intro p L sl H expandA 𝒜 g n hD
  change _ ≤ (Env.closed.law (Bare.game H expandA p.T p.Cs p.Cs' n (toBare H expandA sl g n 𝒜)) True).toReal
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  refine (mean_draws hD n fun ω ρ sk K₀ hs => mean (Env.closed.law (aside Oracle.law (𝒜.serve
    (midAnswer H expandA sl g n (ρ, expandA ρ) sk K₀ hs ω) MidState.start))) fun y =>
      ind (Verifies H (ρ, expandA ρ) (image (expandA ρ) sk) y.1.2.1 y.1.2.2 ∧ ¬ y.2.2.Signed p.Cs y.1.2.1)).le.trans ?_
  rw [← mean_ind_true]
  refine le_trans ?_ (congrArg (mean · ind) (Env.closed.law_sample_seq _ _)).ge
  rw [mean_bind]
  refine mean_mono _ fun ρ _ => le_trans ?_ (congrArg (mean · ind) (Env.closed.law_sample_seq _ _)).ge
  rw [mean_bind]
  refine mean_mono _ fun sk _ => le_trans ?_ (congrArg (mean · ind) (Env.closed.law_sample_seq _ _)).ge
  rw [mean_bind]
  refine mean_mono _ fun K₀ _ => le_trans ?_ (congrArg (mean · ind) (Env.closed.law_sample_seq _ _)).ge
  rw [mean_bind]
  refine mean_mono _ fun hs _ => le_trans ?_ (congrArg (mean · ind) (Env.closed.law_sample_seq _ _)).ge
  rw [mean_bind]
  refine mean_mono _ fun ω _ => ?_
  refine (run_le H expandA sl g n 𝒜 (ρ, expandA ρ) sk K₀ hs ω
    (fun y => Verifies H (ρ, expandA ρ) (image (expandA ρ) sk) y.1 y.2) fun y => call y).trans (le_of_eq ?_)
  refine Eq.symm ((congrArg (mean · ind) (?_ : _ = Env.closed.law ((aside Oracle.law (𝒜.serve
      (simAnswer H expandA sl g n ((ρ, expandA ρ), image (expandA ρ) sk) ω) ⟨State.empty, false, 0, fun _ => none⟩)).serve
      (Bare.parties (fun y => call y) H L p.T (expandA ρ) sk (PK.of (ρ, expandA ρ) (image (expandA ρ) sk)) p.Cs p.Cs' K₀ hs)
      Bare.State.empty >>= fun y => accepts (fun x => (pure (H x) : Prog Empty (fun _ => Unit) Out)) 55
        (PK.of (ρ, expandA ρ) (image (expandA ρ) sk)) y.1.1.2.1 y.1.1.2.2 >>= fun r =>
          pure (r ∧ ¬ y.2.Signed p.Cs y.1.1.2.1)))).trans ?_)
  · refine congrArg Env.closed.law ?_
    refine (congrArg (· >>= _) (serve_seq _ (aside Oracle.law (𝒜.serve (simAnswer H expandA sl g n
      ((ρ, expandA ρ), image (expandA ρ) sk) ω) ⟨State.empty, false, 0, fun _ => none⟩)) (fun x => pure x.1.2) _)).trans ?_
    exact Prog.bind_assoc _ _ _
  rw [closed_law_bind, mean_bind]
  refine mean_congr _ fun y _ => ?_
  rw [closed_law_bind, law_accepts, PMF.pure_bind, Env.law_pure, mean_pure]
end GyreHelped.Engine

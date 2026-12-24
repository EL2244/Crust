import MoulinUnaided.Proof.Joined.PathGame
import MoulinUnaided.Proof.Played.EngineRelayed
import MoulinUnaided.Witness.Joined
/-! # From a path of the engine's game to a positive chance, for any protocol that follows -/
noncomputable section
namespace Graupel.Keygen.Program.Witness
open Classical Common
open Moulin.Engine (Setup Face After Mid Move Rules distM around lawM_bind lawM_map)
open Moulin.Engine.Bridge (lawM_ofLaw lawM_draw lazyT_draws)
variable {G : Setup} {α β : Type}
open MoulinUnaided.Engine.Witness Moulin.Engine in
/-- If the random cells hold z, the program ends in the outputs out. -/
def Yields (L : Layout G) (z : Spot → Moulin.Fp) (out : Results) : Prop :=
  ∀ (D : Scene G) g x, D.L = L → fresh D x = z → (ran D g x).1 = some out
open MoulinUnaided.Engine.Witness Moulin.Engine in
/-- The shares sum to the values z with exact products, at all cells but those that were opened at once. -/
def Exact (D : Scene G) (z : Spot → Moulin.Fp) (a : Moulin.Engine.Party G → Kept G) : Prop :=
  ∀ v, InRun D.L v → (∀ p c, v = .inr (p, c) → ¬ D.L.Shown D.t p c) → ∑ j ∈ D.t.old, (a j).σ v = D.L.exact z v

/-! ## On ideal channels -/
section
variable {F : Face G} (K : After F α)
theorem law_upper (p : Mid F β) (w : K.σ × Tab K.V) : distM 0 (p.serve (around K.upper) w) =
    (lazyT K.ν ((ofCoins p).serve K.around w.1) w.2).map fun r => (r.1.1, r.1.2, r.2) := by
  induction p generalizing w with
  | ret b => exact (PMF.pure_map (fun r : (β × K.σ) × Tab K.V => (r.1.1, r.1.2, r.2)) ((b, w.1), w.2)).symm
  | coin n k ih => exact (congrArg (PMF.bind _) (funext fun i => ih i w)).trans (PMF.map_bind ..).symm
  | ask x k ih =>
    have e : distM 0 (around K.upper x w) = (lazyT K.ν (K.around x w.1) w.2).map fun r => (r.1.1, r.1.2, r.2) := by
      cases x with
      | draw x l => exact (lawM_map ..).trans ((congrArg _ (lawM_draw x l)).trans
          (PMF.map_comp (fun z => ((z, w.1), w.2)) _ fun r : (ℤ × K.σ) × Tab K.V => (r.1.1, r.1.2, r.2)).symm)
      | _ => exact lawM_ofLaw ..
    refine (lawM_bind ..).trans (Eq.trans ?_ (congrArg _ (lazyT_bind ..)).symm)
    erw [e, PMF.bind_map, PMF.map_bind]
    exact congrArg _ (funext fun r => ih _ _)
/-- The real game as a chance in the network game, for a fixed output and a verdict that draws nothing. -/
theorem real_eq (ρ : Rules G) (p : Coin.Prog (Move F) Move.Reply β) (a : α) {i z} (hi : K.init = pure (i, z))
    (last : ∀ w, ∃ b, K.last a w = pure b) : (K.real ρ).chance (fun _ => (fun _ => a) <$> ofCoins p) =
      Moulin.Engine.chance 0 ρ K.upper (fun _ _ => p) fun _ w => K.last a w.1 = pure true := by
  rw [MoulinUnaided.Joined.chance_real _ _ _ _ (MoulinUnaided.Joined.Path.play_real K ρ _ hi rfl), lazy_bind, lazyT_draws, PMF.bind_map]
  refine congrArg (fun μ : PMF Bool => (μ true).toReal) (Eq.trans (congrArg _ (funext fun s => ?_)) (lawM_bind ..).symm)
  have init : distM 0 K.upper.init = .pure (i, z, fun _ => none) := (lawM_ofLaw ..).trans (by rw [hi]; exact PMF.pure_map ..)
  erw [lawM_bind, Moulin.Engine.Upper.play, lawM_bind, init, PMF.pure_bind, law_upper, MoulinUnaided.Joined.Path.ofCoins_serve, serve_serve_pair,
    lazyT_map, PMF.map_comp, PMF.bind_map, Function.comp_apply, serve_map, bind_map_left, lazy_bind]
  refine congrArg _ (funext fun r => ?_)
  obtain ⟨b, e⟩ := last r.1.2.2
  erw [e]
  exact congrArg PMF.pure (by cases b <;> simp [e, pure])
end
open MoulinUnaided.Engine.Witness Moulin.Engine in
/-- A relayed session reaches each event that holds once the outputs have entered with exact shares. -/
theorem relays_pos {F : Face G} {U : Upper F} {base coins takes} {ρ : Rules G} {t : Moulin.Engine.Task G} {n} (v : F.W)
    (hG : G.Ok) (ht : t.Ok) (hn : G.n ≤ ρ.nb) (hd : Disjoint (t.old ∪ t.new) G.C) (hU : IdealRules 0 U base coins takes ρ.lay)
    (hF : (ρ.lay t).Fits t) (hP : Plain t (ρ.lay t) n) {z out} (hz : Yields (ρ.lay t) z out) (hR : 0 < G.R)
    {E : U.σ → Prop} (keep : ∀ w c, E w → E (coins w c)) {y} (hy : y ∈ (distM 0 U.init).support)
    (hE : ∀ s a e, Exact (scene ρ s t) z a → (∀ j ∈ t.old, (a j).out = some out) → Holds (scene ρ s t) a out e →
      ∀ r ∈ (distM 0 (U.enter v e y.2)).support, E r.2) :
    0 < chance 0 ρ U (fun _ _ => relays t (ρ.lay t) (n + 7) v) fun _ w => E w := by
  obtain ⟨s, hs, τ, c, hD, hτ, hf, hg⟩ := reaches G t (ρ.lay t) n 0 z hG ht hF hP
  obtain ⟨a, hk, -, sum, -, ha⟩ := calm_holds ownR sums_hold G _ ⟨τ, c, 0⟩ hD (fun j _ => rangedOf G j _ (hτ j)) out (hz _ _ _ rfl hf) hg
  obtain ⟨e, he, go⟩ := enters G F 0 U base coins takes ρ s t n 0 (fun j => if j ∈ t.old ∪ t.new then some (a j) else none) a out
    hG ht hR hn hd hU hF hP (by
      rw [lifts, PMF.mem_support_bind_iff]
      refine ⟨τ, by rw [lawD_eq]; exact (mem_support_family _).2 fun j => lawD_eq false (taped j) ▸ hτ j, ?_⟩
      rw [PMF.mem_support_bind_iff]
      exact ⟨c, PMF.mem_support_uniformOfFintype c, (congrArg (_ ∈ PMF.support ·) hk).mpr ((PMF.mem_support_pure_iff _ _).2 rfl)⟩)
    (fun j hj => if_pos hj) fun j hj => (ha j hj).1
  obtain ⟨r, hr⟩ := (distM 0 (U.enter v e y.2)).support_nonempty
  obtain ⟨x, l, hx⟩ := go v y.2 r.1 r.2 (by rw [hU.init y hy]; exact hR) hr
  refine ENNReal.toReal_pos ?_ (PMF.apply_ne_top _ _)
  rw [← PMF.mem_support_iff, lawM_bind, PMF.mem_support_bind_iff]
  refine ⟨s, (congrArg (s ∈ PMF.support ·) (lawM_string (G := G) 0)).mpr hs, ?_⟩
  rw [lawM_bind, PMF.mem_support_bind_iff]
  refine ⟨((r.1, x), coins r.2 l), ?_, by simp [distM, keep _ l (hE s a e (hf ▸ sum) (fun j hj => (ha j hj).1) he r hr)]⟩
  rw [Upper.play, lawM_bind, PMF.mem_support_bind_iff]
  exact ⟨y, hy, hx⟩

/-! ## On real messages -/
section
open MoulinUnaided.Played MoulinUnaided.EngineWire MoulinUnaided.EngineWire.Played MoulinUnaided.Engine.Witness.Small
section
open Finset Moulin.Engine MoulinUnaided.Engine.Witness
attribute [local irreducible] cell uncell evened padOf honestRun Calm.keptOf Calm.opened Tape.replay Tape.Goes MoulinUnaided.Engine.Witness.ran
set_option maxRecDepth 8000 in
/-- Under any pads that cancel, a run on the string that holds z can end with exact shares. -/
theorem ends_exact {t : Moulin.Engine.Task G} {ρ : Rules G} {n} (hG : G.Ok) (ht : t.Ok) (hL : (ρ.lay t).Fits t) (hP : Plain t (ρ.lay t) n)
    {z out} (hz : Yields (ρ.lay t) z out) : let D := scene ρ (lone fun k => uncell fun c => z (k, c)) t
    Played.Ends D fun a o => o = out ∧ Exact D z a := fun v hv => by
  obtain ⟨i, hi⟩ := Small.old_nonempty hG ht
  let y (k : Fin 176) : O := uncell fun c => z (k, c)
  have mem (j : Moulin.Engine.Party G) : (if j = i then 1 else 0 : ℤ) ∈ ({0, 1} : Set ℤ) := by split_ifs <;> simp
  let D := scene ρ (lone y) t
  let τ (j : Moulin.Engine.Party G) : Tape G := plainTape (if j = i then 1 else 0) 0
  have hτ (j) := (nulls G j 0 rfl _ (mem j)).1
  have hD : Start D := ⟨hG, ht, ⟨hL, n, hP⟩, rfl, fun _ _ => In_zero (by norm_num), fun _ _ _ => In_zero (by norm_num)⟩
  have hf : fresh D (fun j => (τ j).x) = z := funext fun x => by
    refine (sum_congr rfl (g := fun j => if j = i then z x else 0) fun j _ => ?_).trans (by rw [sum_ite_eq', if_pos (show i ∈ D.t.old from hi)])
    refine (congrArg (cell · x.2) (phase_plain D (y := y) rfl (fun k => (size_uncell _).trans (by norm_num [Moulin.Engine.q])) (j = i) 0 x.1)).trans ?_
    split_ifs
    exacts [cell_uncell _ _, cell_zero _]
  obtain ⟨b, hb⟩ : ∃ b, Calm.opened D (fun j => (τ j).x) = b := ⟨_, rfl⟩
  let X : Crew G := ⟨fun j => { τ j with pad := evened t.old (fun j => padOf (v j b)) j }, fun _ _ => (0, 0, 1, 0), 0⟩
  have h : Calm.Even X D := ⟨ownR, sums_hold, hD, fun j _ => (rangedOf G j _ (hτ j)).toSized.padded _, sum_evened ⟨i, hi⟩ _⟩
  have e := h.named_eq (skip := ∅) (v := v) (fun j _ => by
    rw [show Calm.opened D (fun j => (X.τ j).x) = b from hb]; exact cong_evened (hv b) j) (by simp) (by simp)
  have c0 := coins_plain X D rfl
  rw [Calm.outcome, show (X.ran D).1 = some out from hz D 0 _ rfl hf, Option.elim_some, if_pos fun j _ => Calm.pass_of_goes
    ((goes_pad (τ j) _ j _ _).2 (goes_plain _ j (by rw [late_c1, c0]) (late_lane _ _ c0) (mem j) _ _))] at e
  refine ⟨Calm.keptOf X D out, out, ?_, fun j hj => by rw [Calm.kept_old out hj], rfl,
    fun v a b => (h.sum_kept out a b).trans (congrArg (D.L.exact · v) hf)⟩
  rw [lifts_named, PMF.mem_support_bind_iff]
  refine ⟨τ, by rw [lawD_eq]; exact (mem_support_family _).2 fun j => lawD_eq false (taped j) ▸ hτ j, ?_⟩
  rw [PMF.mem_support_bind_iff]
  refine ⟨X.c, PMF.mem_support_uniformOfFintype _, (congrArg (_ ∈ PMF.support ·) (Eq.trans ?_ e)).mpr ((PMF.mem_support_pure_iff _ _).2 rfl)⟩
  simp only [X, D, y, replay_pad]
end
/-- If each step extends the log, each log on a path is an end of the last one. -/
theorem walk_suffix {Q γ : Type} {R : Q → Type} {h : Host R (List γ)} (grow : ∀ x s r s', h x s r s' → s <:+ s') {p : Prog Q R β} {s a s'}
    (m : Walk h p s a s') : s <:+ s' ∧ Walk (fun x s r s₁ => h x s r s₁ ∧ s₁ <:+ s') p s a s' := by
  induction m with
  | ret => exact ⟨List.suffix_rfl, .ret _ _⟩
  | draw b hb _ ih => exact ⟨ih.1, .draw b hb ih.2⟩
  | ask r s₁ hx _ ih => exact ⟨(grow _ _ _ _ hx).trans ih.1, .ask r s₁ ⟨hx, ih.1⟩ ih.2⟩
variable {F : Face G} {Γ : Suite G} (Φ : Wider Γ) (ρ : Rules G) (L : Limits) (K : After F α)
  (start : Moulin.Engine.Crs G → MoulinUnaided.EngineWire.Whole Γ)
/-- The chance in the game on real messages, from any start of the network. -/
def chanceFrom (A : Asker F Γ α) : ℝ := (Env.random K.ν).Pr (Prod.fst <$> Prog.serve (Channels.underKeys Φ.F) (do
  let s ← constants
  let (i, k) ← K.init.via fun y => .ask (.inl y) .ret
  let (a, t) ← (A (i, s)).serve (fun x (t : MoulinUnaided.EngineWire.Whole Γ × K.σ) =>
    (fun r => (r.1.1, r.1.2, r.2)) <$> (lines Φ ρ L s x t.1).serve (MoulinUnaided.EngineWire.atop K) t.2) (start s, k)
  (· = true) <$> (K.last a t.2).via fun y => .ask (.inl y) .ret : Wide K Γ Prop) fun _ => none)
variable {Φ ρ L}
attribute [local irreducible] Moulin.Engine.crs matrix Common.each in
/-- A path of the network with one entry, which the later game takes and counts as won, has a positive chance. -/
theorem wins {A : Asker F Γ α} {y a w v e r i k₀ k₁} (init : K.init = pure (i, k₀)) (enter : K.enter v e k₀ = pure (some r, k₁))
    (last : K.last a k₁ = pure true) (p : Walk (top (fun y => Φ.F default y.2) (fun _ => True) r)
      ((A (i, lone y)).serve (lines Φ ρ L (lone y)) (start (lone y))) [] (a, w) [(v, e)]) : 0 < chanceFrom Φ ρ L K start A := by
  have hs := lone_mem (G := G) y
  have hW : (lone (G := G) y).W = 0 := rfl
  generalize lone (G := G) y = s at p hs hW
  let g (z : K.Z) := (K.ν z).support_nonempty.some
  let h : Host (Two K.V fun _ : Handle G × (Input G Moulin.Engine.Piece Moulin.Engine.Piece ⊕ PadInput G) => (Γ.Tag × Dealt) × Pad) Unit :=
    still (flatly g Φ.F)
  replace p := (walk_suffix (fun x _ _ _ m => by
    rcases x with (x | x | x) | x
    exacts [m.elim, m.2 ▸ List.suffix_rfl, m.2 ▸ List.suffix_cons .., m.2.2 ▸ List.suffix_rfl]) p).2
  obtain ⟨u, m, -, rfl⟩ := p.unserve.sim (h' := MoulinUnaided.Played.atop h fun x (t : Whole Γ × K.σ) =>
      (fun r => (r.1.1, r.1.2, r.2)) <$> (lines Φ ρ L s x t.1).serve (MoulinUnaided.EngineWire.atop K) t.2)
    (I := fun w u => u.1.1 = w.1 ∧ w.2.head?.elim k₀ (fun _ => k₁) = u.1.2) (fun x w r w₁ u i m => by
      obtain ⟨k, m, j⟩ := Walk.sim (h' := MoulinUnaided.Played.atop h (MoulinUnaided.EngineWire.atop K))
        (I := fun l k => l.head?.elim k₀ (fun _ => k₁) = k.1) (fun x l r _ k j m => by
          rcases x with (x | ⟨ex, d⟩ | ⟨v', e'⟩) | y
          · exact m.1.elim
          · exact ⟨k, .draw r m.1.1 (.ret _ _), m.1.2 ▸ j⟩
          · obtain ⟨⟨rfl, rfl⟩, m⟩ := m
            cases (List.suffix_cons_iff.1 m).resolve_right (by simp)
            refine ⟨(k₁, ()), ?_, rfl⟩
            show Walk h (Prog.via _ (K.enter v e k.1)) _ _ _
            rw [← j]; erw [enter]; exact .ret _ _
          · exact ⟨k, .ask _ () rfl (m.1.2.1 ▸ .ret _ _), m.1.2.2 ▸ j⟩) m (u.1.2, ()) i.2
      exact ⟨((w₁.1, k.1), ()), by rw [MoulinUnaided.Played.atop, i.1]; exact m.serve.map _, rfl, j⟩) ((_, k₀), ()) ⟨rfl, rfl⟩
  refine Walk.pos (g := g) (fun z => (K.ν z).support_nonempty.some_mem) (keyed ?_)
  refine Walk.bind (a := s) (s' := ()) (Walk.bind (a := s) (s' := ()) ?_ (Walk.bind (.sample Witness.matrices_zero ()) ?_))
    (Walk.bind (a := (i, k₀)) (by rw [init]; exact .ret _ ()) (Walk.bind m.serve ?_))
  · exact walk_of_path (Witness.path_draws _ s (by rwa [Moulin.Engine.lawM_string]))
  · rw [show (fun j => Moulin.Engine.nth (0 : Matrices) (G.point j - 1)) = s.W by rw [hW]; funext j; unfold Moulin.Engine.nth; split_ifs <;> rfl]
    exact .ret _ _
  · dsimp only
    rw [last]; exact (congrArg (fun a => Walk h (.ret (true = true)) () a ()) (eq_self true)).mp (.ret _ _)
end
end Graupel.Keygen.Program.Witness

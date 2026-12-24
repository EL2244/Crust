import ExactSeeds.Joined.Proof.WholeCellsLate
import ExactSeeds.Joined.Proof.WholeBackSalts
import ExactSeeds.Joined.Proof.WholeCountsHost
import ExactSeeds.Prep.Main
/-! # The whole protocol: from the ideal world of set-up and engine to worlds in query form -/
noncomputable section
namespace ExactSeeds.Joined.Proof.Whole
open Classical Finset Function Common Suite
open Shares (Engine)
open SeedEngine.Setting (Call hiddenKeys)
open SeedEngine.Setup.Setting (Serves Wire Look wiredSimulator Joint)
open Keys (Upper Desk base layers low upper upper₀ desk₀ memory₀ Won)
open Keys.Ends (stacked stacked_answer base_none upper_engine)
open Back (simEngine)
open scoped ENNReal

namespace Cells
variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G}
abbrev Sim (S : Suite Γ G) := (Upper S × Desk S × Keys.Tape S) × Unit
def engine (c : S.E.Call) (e : Sim S) : PMF (Call.Ans S.E c × Sim S) := (simEngine none 0 c e.1).map fun r => (r.1, r.2, e.2)
def opening (S : Suite Γ G) : Sim S := ((upper₀ S, desk₀ S), ())

theorem engine_fix (t : S.E.Program → S.E.Table) (e : Sim S) : engine (.fix t) e =
    .pure ((), (({ e.1.1.1 with known := some (e.1.1.1.known.getD t) }, e.1.1.2),
      (({ e.1.2.1.1.1 with known := some (e.1.2.1.1.1.known.getD (fun P => (t P).src)) }, e.1.2.1.1.2), e.1.2.1.2), e.1.2.2), ()) := by
  obtain ⟨⟨⟨sim, pages⟩, ⟨⟨s, v⟩, l⟩, T⟩, _⟩ := e
  have a : layers (.fix t) (sim, pages) = (fun _ => (((), { sim with known := some (sim.known.getD t) }), pages)) <$>
      call (R := Keys.Told S) (.inr (.fix (fun P => (t P).src))) := rfl
  have b : base none 0 (.inr (.fix (fun P => (t P).src))) (((s, v), l), T) = .pure ((), (({ s with known := some (s.known.getD (fun P => (t P).src)) }, v), l), T) := by
    simp only [base, under, Keys.stepWith]
    rw [dif_neg (by simp)]
    exact PMF.pure_map _ _
  simp only [engine, simEngine, a, lawWith_map, lawWith_call, b, PMF.pure_map]
theorem once : Once (engine (S := S)) fun e => e.1.1.1.known ≠ none ∧ e.1.2.1.1.1.known ≠ none where
  stays c e h r hr := by
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
    refine ⟨lawWith_leaves (P := fun r : (_ × S.E.Sim) × _ => r.1.2.known ≠ none) ?_ _ z hz,
      lawWith_inv (Inv := fun d : Desk S × Keys.Tape S => d.1.1.1.known ≠ none) (fun x d hd r hr => ?_) _ h.2 z hz⟩
    · have serve {α : Type} {A : α → Prop} {p : Prog S.E.Both (SeedEngine.Setting.Both.Ans S.E) α} (hp : Leaves A p) (b) :
          Leaves (fun r => A r.1) (Keys.middle p b) := by
        induction p generalizing b with
        | ret a => exact hp
        | draw l k ih => exact fun y => ih y (hp y) b
        | ask x k ih => exact Guess.leaves_any fun r => ih r.1 (hp r.1) r.2
      exact serve (front_known c e.1.1.1 h.1) _
    · obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      refine lawWith_leaves (P := fun r : _ × Desk S => r.2.1.1.known ≠ none) ?_ _ w hw
      obtain ⟨⟨⟨s, v⟩, l⟩, T⟩ := d
      rcases x with x | x
      · exact Guess.leaves_map (Guess.leaves_mono (user_known x s) fun _ e => e ▸ hd)
      · simp only [Keys.stepWith]
        split <;> exact Guess.leaves_map (generating_known _ _ x (s, _) hd)
  sets t e r hr := by
    rw [engine_fix, PMF.mem_support_pure_iff] at hr
    subst hr
    exact ⟨Option.some_ne_none _, Option.some_ne_none _⟩
  still t t' e h := by
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 h.1
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 h.2
    simp only [engine_fix, ha, hb, Option.getD_some]

/-- The ideal world of the engine is this host. -/
theorem ideal_eq {E : Rho → Mat} {C : Finset G.H} {k : ℕ} (f : S.Fits E C k) (A : Prog S.E.Call (Call.Ans S.E) Prop) :
    (SeedEngine.Setting.ideal S.X S.π.matching).law A True = mean (lawWith engine A (opening S)) fun r => ind r.1 := by
  have ok : S.X.Ok S.π.matching := ⟨fun x z e => by
    obtain ⟨a, b, s, t, -⟩ := f.programs x z e
    obtain ⟨y, get⟩ := Option.ne_none_iff_exists'.1 b
    have p := (S.π.ok _ _ get).1
    refine ⟨?_, a⟩
    rw [Prep.Key.Design.Picker.matching, get, ← p]
    exact Prep.keyMatched S.K f.design S.X y (p ▸ s) (p ▸ t), f.rings.1, f.rings.2.1, f.rings.2.2.1⟩
  have a : (SeedEngine.Setting.ideal S.X S.π.matching).law A = (stacked S).law A := by
    rw [SeedEngine.Setting.ideal, stacked, ← Env.law_serve, ← Env.law_serve,
      Prep.keyRealizes _ S.X _ _ _ _ _ S.K.expandA f.design.setting ok
        fun x z e => Prep.keyComputed S.K S.π f.design S.X _ (f.programs x z e).2.1 (f.programs x z e).2.2.1]
    rfl
  let see (e : Sim S) : (stacked S).σ := (e.1.1.1, e.1.1.2, e.1.2.1.1, e.1.2.2)
  have s : (stacked S).start = .pure (see (opening S)) :=
    (congrArg _ ((congrArg _ (PMF.pure_map _ _)).trans (PMF.pure_map _ _))).trans (PMF.pure_map _ _)
  have b := lawWith_abs (h := engine) (h' := (stacked S).answer) see (fun c e => by
    have a := lawWith_abs (h := base none 0) (fun d : Desk S × Keys.Tape S => (d.1.1, d.2)) (base_none 0) (layers c e.1.1) e.1.2
    refine Eq.symm ((stacked_answer c e.1.1 (e.1.2.1.1, e.1.2.2)).trans ((congrArg (PMF.map _) a.symm).trans
      ((PMF.map_comp _ _ _).trans ?_)))
    simp only [engine, simEngine, PMF.map_comp]
    rfl) A (opening S)
  rw [a]
  refine (Env.law_true _ _).trans ?_
  rw [show _ = _ from s, mean_pure]
  exact (congrArg (mean · _) b.symm).trans (mean_map _ _ _)

variable (Y : S.Keyring) (H : Bytes → Out) (C : Finset G.H) (cap : ℕ) (strong : Bool) {P : SeedEngine.Setup.Setting}
  (T : Serves S.E Y.keying P) (F : P.Dg → Y.keying.Fn) (W : P.Wiring)
/-- The engine, which takes no call under a key itself. -/
def stand : Stand S (Sim S) where
  engine := engine
  Takes _ _ := False
  takes kid key x e := ((cells Y H C cap strong).call kid key x fun _ => none).map fun r => (r.1, e)

/-- Set-up and engine, and what runs under keys, as one host. -/
def both : (c : Below Y W) → S.Stores → Joint Y.keying P (Wire W) Wire.Ans (c.Ans × S.Stores)
  | .inl c, w => (·, w) <$> call c
  | .inr ⟨kid, key, x⟩, w => onStore Y H C kid (streamed Y W kid) key x w
theorem atop_serve (x : Acts S P W) (m : S.Memory) (w : S.Stores) :
    (fun r => (r.1.1, r.1.2.1, r.2)) <$> (atop Y C W x (m, ())).serve (both Y H C W) w =
      parties Y W call C (fun kid => onStore Y H C kid (streamed Y W kid)) x (m, w) := by
  rcases x with (c | ⟨i, n⟩) | z | x
  · simp [atop, parties, both]
  · simp [atop, parties, both]
  · simp [atop, parties, host, both]
  cases x with
  | fix t => simp [atop, parties, host, both]
  | draw i =>
    simp only [atop, parties, host, both, serve_map, serve_call, Functor.map_map]
    exact congrArg (· <$> _) (funext fun a => by cases a <;> rfl)
  | start i y =>
    simp only [atop, parties, host, both, serve_map, serve_call, Functor.map_map]
    exact congrArg (· <$> _) (funext fun a => by rcases a with _ | ⟨_, _⟩ <;> rfl)
  | join i n y =>
    simp only [atop, parties, host]
    split
    · simp only [both, serve_map, serve_call, Functor.map_map]
      exact congrArg (· <$> _) (funext fun a => by cases a <;> rfl)
    · rfl
  | round i n y =>
    simp only [atop, parties, host]
    split
    · simp only [both, serve_map, serve_call, Functor.map_map]
      exact congrArg (· <$> _) (funext fun a => by cases a <;> rfl)
    · rfl
  | verdict i n y =>
    simp only [atop, parties, host]
    split
    · simp only [both, serve_seq, serve_call, bind_map_left, _root_.map_bind]
      exact congrArg _ (funext fun _ => congrArg _ (funext fun a => by cases a <;> rfl))
    · rfl
  | under kid y =>
    simp only [atop, parties, host]
    split
    · simp [both]
    · rfl
theorem served_eq (B : S.Attacker W) : WholeCounts.served Y H C B =
    (fun r => (r.1.1, r.1.2.1, r.2)) <$> (B.serve (atop Y C W) (memory₀ S)).serve (both Y H C W) Stores.start := by
  rw [serve_serve_pair, Functor.map_map]
  exact (serve_abs (fun u : (S.Memory × Unit) × S.Stores => (u.1.1, u.2)) (fun x u => by
    rw [Functor.map_map]; exact atop_serve Y H C W x u.1.1 u.2) B (memory₀ S, Stores.start)).symm
theorem shared_eq (c : Below Y W) (u : S.Stores × (Front Y W × Hid Y) × Sim S) :
    (under (under engine (rooted Y T F W)) (both Y H C W) c u).map (fun r => (r.1, (r.2.2.1, r.2.1), r.2.2.2)) =
      (stand Y H C cap strong).shared Y H C T F W c ((u.2.1, u.1), u.2.2) := by
  obtain ⟨w, v, e⟩ := u
  rcases c with c | ⟨kid, key, x⟩
  · simp only [under, both, Stand.shared, stand, lawWith_map, lawWith_call, PMF.map_comp]
    rfl
  · simp only [Stand.shared, stand, if_false, lawWith_serve, PMF.map_comp]
    exact (PMF.map_comp _ _ _).trans rfl
theorem apart_eq (c : S.Down) (u : Upper S × Keys.Ground (cells Y H C cap strong)) :
    (under (low (cells Y H C cap strong) none 0) upper c u).map (fun r => (r.1, ((r.2.1, r.2.2.1), ()), r.2.2.2.1)) =
      (stand Y H C cap strong).apart Y H C cap strong c (((u.1, u.2.1), ()), u.2.2.1) := by
  obtain ⟨u, d, w, hit⟩ := u
  rcases c with c | ⟨kid, key, x⟩
  · have e := upper_engine (low (cells Y H C cap strong) none 0) (·.1) (·.2.1) none 0
      (fun z u => by simp only [Keys.low, PMF.map_comp]; rfl) c u (d, w, hit)
    have e' := congrArg (PMF.map fun r => (r.1, ((((r.2.1, r.2.2.1), ()), r.2.2.2) : Sim S × Cells Y))) e
    rw [PMF.map_comp, PMF.map_comp] at e'
    refine e'.trans ?_
    simp only [Stand.apart, stand, engine, simEngine, PMF.map_comp]
    rfl
  · simp only [under, upper, Keys.low, Stand.apart, stand, if_false, lawWith_map, lawWith_call, PMF.map_comp]
    rfl
end Cells
open Cells

theorem toCells_of (hg : Grounded) : ToCells := by
  intro Γ G S Y H C P T F W k δ apart cap strong B given
  let φ (r : ((S.Kid × Bytes × Sig) × S.Memory × Unit) × S.Stores × Sim S) : ℝ≥0∞ :=
    ind (Wins H C cap strong r.1.2.1 r.1.1.1 (r.2.1 r.1.1.1).1 r.1.1.2.1 r.1.1.2.2)
  have g := congrArg (mean · φ) (hg Γ G S Y H C P T F W k δ apart cap strong B _ (stand Y H C cap strong) (opening S) given _
    (Back.salts none 0 _ (fun _ _ => rfl) fun kid key x e r hr => by
      obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      rfl) fun j h => h rfl)
  simp only [mean_map, mean_bind] at g
  refine le_of_eq ((PMF.bind_apply _ _ _).trans ?_)
  refine (congrArg (mean _) (funext fun g => ideal_eq given.keys _)).trans ((mean_beneath once _ _).trans ?_)
  refine Eq.trans (congrArg (mean _) (funext fun f => ?_)) (g.symm.trans ?_)
  · rw [WholeCounts.whole_eq, served_eq, Functor.map_map, mean_lawWith_map]
    refine (mean_lawWith_serve _ _ _ _ _ _).trans ?_
    have a := lawWith_abs (fun u : S.Stores × (Front Y W × Hid Y) × Sim S => ((u.2.1, u.1), u.2.2))
      (shared_eq Y H C cap strong T F W) (B.serve (atop Y C W) (memory₀ S)) (Stores.start, (f, fun _ => none), opening S)
    exact Eq.symm ((congrArg (mean · _) a.symm).trans (mean_map _ _ _))
  · have a := lawWith_abs (fun u : Upper S × Keys.Ground (cells Y H C cap strong) => ((((u.1, u.2.1), ()), u.2.2.1) : Sim S × Cells Y))
      (apart_eq Y H C cap strong) (outer Y C T F W B) (upper₀ S, desk₀ S, fun _ => none, False)
    refine (congrArg (mean · _) a.symm).trans ((mean_map _ _ _).trans (congrArg _ (funext fun z => ?_)))
    simp only [φ, Wins, Won, cells, Forged, storesOf]
    cases z.2.2.2.1 z.1.1.1 <;> rfl
end ExactSeeds.Joined.Proof.Whole

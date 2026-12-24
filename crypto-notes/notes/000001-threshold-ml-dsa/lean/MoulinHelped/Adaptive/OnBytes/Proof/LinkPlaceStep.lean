import MoulinHelped.Adaptive.OnBytes.Proof.LinkPlaceEasy
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Place
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Common.Hop (val)
open Common (Game)
open Common.Hop (val_ret val_draw val_ask avg_le_avg fixed_bind fixed_map fixed_pure)
open Common.Hop.Key (avg_bind' avg_comm avg_const avg_mono avg_map)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {β γ ι : Type} {k : Kit G} {g : Fixed} {x : Vault G} {s s' : HiddenStore G} {l : Link G} {e : ℕ} {r : Broadcast G}
  {p : Private G} {W : Watch G} {z : Stand G}

abbrev dithLaw (l : Link G) : PMF Pair := (unif (Fin 8 → Stream)).map fun v => ditherOf l.task.roundingRow (nth v)
abbrev wideLaw : PMF Vals := (unif (Fin 4 → Stream)).map MoulinHelped.wideOf
def rep (e : ℕ) (r : Broadcast G) (p : Private G) (named : Party G → Option (PairStreams × PairStreams)) (d : List Pair) (v : Vals) : Low G (Response G) :=
  bare (.reply e r { p with named := named } (d.getD · 0) v)
def pairArcs (l : Link G) (j : Party G) : Low G (Party G × PairStreams × PairStreams) := (fun x y => (j, x, y)) <$> l.streamsFor j l.party j <*> l.streamsFor j j l.party
theorem step_eq (h : l.runBelow = .inl e) (w : l.wide = none) (ideal : Bool) : @Eq (Low G (Response G)) (Vault.answer ideal (.step l r p)) <|
    ((others l).filter fun j => l.n = 1 ∧ (¬ ideal ∨ j ∈ l.apart)).mapM (pairArcs l) >>= fun named =>
    (if l.n = 2 ∧ ¬ ideal then l.seeds.zipIdx.mapM fun y => safely (.dither y.1 (l.dither y.2) l.task.roundingRow) else pure []) >>= fun d =>
    rep e r p (named.lookup ·) d 0 := by
  simp only [Vault.answer, h, w, Sum.elim_inl]
  congr 1; funext named
  split_ifs <;> rfl
def heed (g : Fixed) (z : Stand G) (e : ℕ) (r : Broadcast G) (p : Private G) (named : Party G → Option (PairStreams × PairStreams)) (d : List Pair) (v : Vals)
    (F : Response G × Stand G → ℝ≥0∞) : ℝ≥0∞ := avg (fixed (go g) ((StepCall.reply e r { p with named := named } (d.getD · 0) v).answer z)) F
def filledAt (l : Link G) (T : Table G) (named : Party G → Option (PairStreams × PairStreams)) (j : Party G) : Option (PairStreams × PairStreams) :=
  (named j).or (if l.n = 1 ∧ j ∈ others l then some (mask l j l.party j (T l.party j), mask l j j l.party (T j l.party)) else none)
theorem rl_reply (named d v σ F) : rl k g (rep e r p named d v) σ F =
    heed g σ.1 e r p named d v fun y => F (y.1, y.2, σ.2) := rl_bare k g (.reply ..) σ F
theorem rr_reply {r₀ p₀} (named d₀ v₀ σ F) : rr k g (.step l r₀ p₀) (rep e r p named d₀ v₀) σ F =
    avg (if l.n = 1 ∧ σ.2.2.lookup (ridOf l.task r) = none then (unif (Table G)).map fun T => (ridOf l.task r, T) :: σ.2.2 else .pure σ.2.2) fun tabs =>
    avg (fixed g (if l.n = 2 then l.seeds.mapM fun _ => sample (dithLaw l) else pure [] : Mc _)) fun d =>
    avg (if l.wide.isSome then wideLaw else .pure 0) fun v =>
    heed g σ.1 e r p (filledAt l (tab tabs (ridOf l.task r)) named) d v fun y => F (y.1, y.2, σ.2.1, tabs) := by
  unfold rr rep bare; erw [serve_one]
  simp only [filled]
  split_ifs <;> (simp only [fixed_bind, fixed_map, fixed_sample, fixed_pure, fixed_onOra, avg_bind', avg_map, avg_pure]; rfl)
theorem heed_le {named d v} {named' : Tabs G → Party G → Option (PairStreams × PairStreams)} {μ : PMF (Tabs G)} {F : Response G × Stand G → ℝ≥0∞}
    {F' : Tabs G → Response G × Stand G → ℝ≥0∞} (same : ∀ T ∈ μ.support, named' T = named)
    (h : ∀ y ∈ (fixed (go g) ((StepCall.reply e r { p with named := named } (List.getD d · 0) v).answer z)).support, F y ≤ avg μ (F' · y)) :
    heed g z e r p named d v F ≤ avg μ fun T => heed g z e r p (named' T) d v (F' T) := by
  refine ((avg_le_avg h).trans_eq (avg_comm ..)).trans (avg_le_avg fun T m => ?_)
  rw [same T m]; rfl
theorem places_early {W : Watch G} {z : Stand G} {s : HiddenStore G} (h : l.runBelow = .inl e) (y y' : Response G) :
    W.Places z s (.step l r p) y ↔ W.Places z s (.step l r p) y' := by
  simp only [Watch.Places, h, Sum.isRight_inl, Bool.false_eq_true, false_implies, and_true]
theorem filledAt_later (n : l.n ≠ 1) (T) : filledAt l T (List.lookup · []) = (List.lookup · []) := by funext j; simp [filledAt, n]
end MoulinHelped.Adaptive.OnBytes.Linking.Place

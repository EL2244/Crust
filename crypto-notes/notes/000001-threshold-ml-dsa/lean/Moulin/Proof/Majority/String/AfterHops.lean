import Moulin.Proof.Majority.String.AfterLoose
import Moulin.Proof.Majority.String.AfterNear
import MoulinUnaided.Proof.Whole.Channels.AfterTop
import MoulinUnaided.Proof.Whole.Channels.ComPlant
open Common.Hop Shared.Gauss Moulin.Engine MoulinUnaided.Whole.CheckLayer
noncomputable section
namespace MoulinUnaided.Whole.CheckKeys
open Classical Finset Function Shared.Games _root_.Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine (draws M)
open MoulinUnaided.Whole.LatticeCommit (ComKeys Trap Bound gap lemma4)
open MoulinUnaided.Whole.CheckLayer (Reading Reply Low Log Inner Notes Made real loose side serve_aside serve_both serve_draws val_draws)
open Common.Hop (val)
open _root_.Common (Layer Nothing)
open Shared.Gauss.Tool.Hyb (tab val_pure val_bind val_map val_sample val_draw val_ask val_ret avg_add avg_const avg_mono avg_map)
open scoped ENNReal
variable {G : Box.Setup} {α γ δ σ τ υ ι Y Q Q' : Type} {R : Q → Type} {R' : Q' → Type}

theorem served_map (h : (x : Q') → σ → Prog Q R (R' x × σ)) (f : γ → δ) (p : Prog Q' R' γ) (s : σ) :
    (f <$> p).serve h s = (fun r => (f r.1, r.2)) <$> p.serve h s := Law.serve_bind p _ s
variable (g : (x : Q) → υ → PMF (R x × υ))
theorem worth_congr {srv srv' : (ℕ → ComKeys (eng G)) → (x : CheckLayer.Low G) → σ → Prog Q R (x.Reply × σ)}
    (e : ∀ K x z F t, Hop.val g F (srv K x z) t = Hop.val g F (srv' K x z) t) (β key) (fin : α → σ → υ → ℝ≥0∞) (B) (l : Rings G ι) (log z t) :
    worth g srv β key fin B l log z t = worth g srv' β key fin B l log z t := by
  have m {γ : Type} (K) (p : Prog (CheckLayer.Low G) Low.Reply γ) (F z t) : CheckLayer.mean g (srv K) F p z t = CheckLayer.mean g (srv' K) F p z t := by
    induction p generalizing z t with
    | ret a => rw [mean_ret, mean_ret]
    | draw q f ih => simp only [mean_draw, ih]
    | ask x f ih => simp only [mean_ask, ih, e]
  induction B generalizing l log z t with
  | ret a => rw [worth_ret, worth_ret]
  | draw q k ih => simp only [worth_draw, ih]
  | ask x k ih =>
    obtain ⟨x, o⟩ := x
    by_cases hx : Keyless x
    · simp only [worth_keyless _ _ _ _ _ _ _ _ _ hx, ih, m]
    rcases x with _ | _ | ⟨rid, a, u, out⟩
    iterate 2 exact (hx trivial).elim
    rcases o with _ | i
    · simp only [worth_none, ih]
    · simp only [worth_gate, ih, m]
variable (h : CheckLayer.Inner G τ R) (fin : α → τ → υ → ℝ≥0∞) (ring : Y → ι → ComKeys (eng G) × Trap (eng G)) (k : M Y)
  (B : Caller G ι Y α) (w : τ) (t : υ)
def owned (y : Y) : ℝ≥0∞ := worth g (commits · false h) (·.values ring y) (ring y · |>.1) (fun a z => fin a z.2) (B (y, ()))
  [] [] (([], 0), w) t
def delayed (y : Y) : ℝ≥0∞ := worth g (lating h) (·.values ring y) (ring y · |>.1) (fun a z => fin a z.2) (B (y, ()))
  [] [] (([], 0), w) t
theorem late_host (x y l log n w) : ((late (α := α) ring k).host x (y, l, log, n)).serve (side h.answer) w =
    (fun r => ((r.1, y, r.2.1, r.2.2.1, r.2.2.2.1), r.2.2.2.2)) <$>
      served (lating h) (·.values ring y) (ring y · |>.1) x (l, log, n, w) := by
  have a {γ : Type} (K) (p : Prog (CheckLayer.Low G) Low.Reply γ) : (p.serve (opensLate K) n).serve (side h.answer) w =
      (fun r => ((r.1, r.2.1), r.2.2)) <$> p.serve (lating h K) (n, w) := by
    rw [← serve_both (a := opensLate K) (b := side h.answer) (c := lating h K) Prod.mk (fun x n w => by
      cases x <;> first | rfl | (show _ <$> (h.answer _ w >>= _) = _ <$> h.answer _ w; rw [_root_.map_bind, ← bind_pure_comp]; rfl)),
      Functor.map_map]
    exact (id_map _).symm
  obtain ⟨x, o⟩ := x
  rcases x with _ | _ | ⟨rid, b, u, out⟩ <;> rcases o with _ | i <;>
    first | rfl | (simp only [late, served, naming, served_map, a, Functor.map_map])
theorem late_eq : Hop.val g (fun r t => fin r.1 r.2 t) (((late ring k).run B ()).serve h.answer w) t =
    avg (distM 0 k) (delayed g h fin ring B w t) := by
  have e : ((late ring k).run B ()).serve h.answer w = draws k >>= fun y =>
      ((B (y, ())).serve (late (α := α) ring k).host (y, [], [], [], 0) >>= fun r => pure r.1).serve (side h.answer) w := by
    refine (serve_aside h.answer _ _ _ w).trans ((congrArg (Prog.serve _ · w) (bind_map_left ..)).trans ((Law.serve_bind ..).trans ?_))
    rw [serve_draws]
    exact bind_map_left (·, w) (draws k) _
  rw [e, val_bind, val_draws]
  refine congrArg _ (funext fun y => ?_)
  have b (B : Prog (Join.Ask G × Option ι) (fun x => CheckLayer.Reply x.1) α) (l log n w t) : Hop.val g (fun r t => fin r.1 r.2 t)
      ((B.serve (late (α := α) ring k).host (y, l, log, n) >>= fun r => pure r.1).serve (side h.answer) w) t =
      worth g (lating h) (·.values ring y) (ring y · |>.1) (fun a z => fin a z.2) B l log (n, w) t := by
    induction B generalizing l log n w t with
    | ret a => exact (Tool.Hyb.val_ret ..).trans (worth_ret g (lating h) _ _ (fun a z => fin a z.2) l log (n, w) t a).symm
    | draw q f ih => exact (Tool.Hyb.val_draw ..).trans ((congrArg _ (funext fun b => ih b l log n w t)).trans (worth_draw ..).symm)
    | ask x f ih =>
      refine (congrArg (fun p => Hop.val g (fun r t => fin r.1 r.2 t) (Prog.serve (side h.answer) p w) t)
        (LawfulMonad.bind_assoc ((late (α := α) ring k).host x (y, l, log, n)) _ _)).trans ?_
      refine (congrArg (Hop.val g _ · t) (Law.serve_bind ..)).trans ((Tool.Hyb.val_bind' ..).trans ?_)
      rw [late_host, worth_ask]
      exact (val_map ..).trans (congrArg (Hop.val g · _ t) (funext fun r => funext fun t => ih ..))
  exact b ..
variable {g h fin w} (hh : h.Fits) (hm : Moves h) (h1 : ∀ a w t, fin a w t ≤ 1) (h0 : h.get w = .init)
include hh hm h1 h0
theorem near (y) {c : ℝ≥0∞} (hc : ∀ i ρ, ∑ j ∈ G.on ρ \ G.C, .ofReal (gap ((ring y i).1 j)) ≤ c) :
    let d := (2 * G.R + G.B + 2 * G.Rh : ℕ) * c
    owned g h fin ring B w t y ≤ delayed g h fin ring B w t y + d ∧ delayed g h fin ring B w t y ≤ owned g h fin ring B w t y + d := by
  have e : owed (Rings.keys ([] : Rings G ι) (ring y · |>.1)) c (h.get w) = (2 * G.R + G.B + 2 * G.Rh : ℕ) * c := by
    simp [owed, h0, spare, State.init]
  have n : (h.get w).runs.length = 0 := by rw [h0]; rfl
  have i : Seated (([] : Rings G ι).map (·.1)) (h.get w) := h0 ▸ seated_init
  have l := loose_eq (g := g) (key := (ring y · |>.1)) (β := (·.values ring y)) hh hm.seats fin (B (y, ())) [] [] () [] 0 w t [] 0
    ⟨List.nodup_nil, fun p => iff_of_false nofun fun p => by rw [h0] at p; exact Nat.not_lt_zero _ p.1⟩ i
  rw [CheckLayer.fill, avg_pure] at l
  dsimp only at l ⊢
  have s (K x) (φ : _ × _ → ℝ≥0∞) (hφ : ∀ o, φ o ≤ 1) := lemma4.2.2.1 K x (fun u r => φ (u, r)) fun _ _ => hφ _
  rw [owned, worth_congr g (srv' := (making h · CheckLayer.real)) fun K x ⟨n, w⟩ F t => by
    cases x <;> try rfl
    simp only [commits, making, Inner.due, CheckLayer.real, val_bind, val_map, val_sample, val_pure, Tool.Hyb.avg_map], delayed, ← l, ← e]
  refine ⟨making_le hh hm (fun K x φ hφ => ?_) hc (fun _ _ _ => h1 ..) _ _ _ _ _ n,
    making_le hh hm (fun K x φ hφ => ?_) hc (fun _ _ _ => h1 ..) _ _ _ _ _ n⟩ <;>
    simp only [CheckLayer.real, loose, Tool.Hyb.avg_map, Tool.Hyb.avg_bind']
  exacts [(s K x φ hφ).1, (s K x φ hφ).2]
theorem means_near {ε : ℝ} (hg : Good ring k ε) : let μ := distM 0 k
    avg μ (owned g h fin ring B w t) ≤ avg μ (delayed g h fin ring B w t) + .ofReal (hides G ε) ∧
    avg μ (delayed g h fin ring B w t) ≤ avg μ (owned g h fin ring B w t) + .ofReal (hides G ε) := by
  obtain ⟨-, -, c, hc, hε⟩ := hg
  have m : avg (distM 0 k) (fun y => (2 * G.R + G.B + 2 * G.Rh : ℕ) * c y) ≤ .ofReal (hides G ε) := by
    refine le_of_eq_of_le (by simp only [avg, mul_left_comm, ENNReal.tsum_mul_left]; rfl)
      ((mul_le_mul' (le_refl ((2 * G.R + G.B + 2 * G.Rh : ℕ) : ℝ≥0∞)) hε).trans_eq ?_)
    rw [hides, ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast]
    push_cast; rfl
  exact ⟨(avg_mono _ fun y => (near ring B t hh hm h1 h0 y (hc y)).1).trans ((avg_add ..).trans_le (add_le_add le_rfl m)),
    (avg_mono _ fun y => (near ring B t hh hm h1 h0 y (hc y)).2).trans ((avg_add ..).trans_le (add_le_add le_rfl m))⟩
end MoulinUnaided.Whole.CheckKeys

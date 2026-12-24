import Moulin.Proof.Majority.Roster.HalfFill
import Moulin.Proof.Majority.String.AfterHops
open Common.Hop Shared.Gauss MoulinUnaided.Whole.CheckKeys MoulinUnaided.Whole.CheckLayer
noncomputable section
namespace Moulin.Proof.Half
open Classical Finset Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine (draws M)
open MoulinUnaided.Whole.LatticeCommit (ComKeys Trap gap lemma4)
open MoulinUnaided.Whole.CheckLayer (Reply Low Inner real loose side serve_aside serve_both serve_draws val_draws)
open MoulinUnaided.Whole.CheckKeys (Rings Caller Moves commits naming served_map worth worth_ret worth_draw worth_ask worth_congr owned hides spare seated_init)
open Common.Hop (val)
open Common.Hop (eval)
open Shared.Gauss.Tool.Hyb (val_pure val_bind val_map val_sample val_draw val_ask val_ret avg_add avg_mono avg_map)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {α γ δ τ υ ι Y Q : Type} {R : Q → Type} (g : (x : Q) → υ → PMF (R x × υ)) (h : MoulinUnaided.Whole.CheckLayer.Inner G τ R)

def through (K : ℕ → ComKeys (eng G)) (x : Low G) (z : Notes G × τ) : Prog Q R (x.Reply × Notes G × τ) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (opensLate K x z.1).serve (side h.answer) z.2
theorem noDraw_map {p : Box.X γ} (hp : NoDraw p) (f : γ → δ) : NoDraw (f <$> p) := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact hp.elim
  | ask z k ih => exact fun b => ih b (hp b)
theorem noDraw_follow (n : Notes G) (x m) : NoDraw (n.follow x m) := by
  unfold Notes.follow
  split
  · trivial
  · refine noDraw_map ?_ _
    unfold next
    split <;> first | trivial | exact fun _ => trivial | exact fun _ _ => trivial
  · trivial
variable (O : Table)
def Answers : Prop := ∀ z w t (F : MoulinUnaided.Whole.PadLayer.Reply (.up ⟨.ora z, trivial⟩ : MoulinUnaided.Join.Ask G) × τ → υ → ℝ≥0∞),
  Hop.val g F (h.answer (.up ⟨.ora z, trivial⟩) w) t = F ((O z, none), w) t
variable {g h O} (ho : Answers g h O)
include ho
theorem val_asked {p : Box.X γ} (hp : NoDraw p) (F : γ × τ → υ → ℝ≥0∞) (w t) :
    Hop.val g F ((p.via fun z => Prod.fst <$> pass (.up ⟨.ora z, trivial⟩)).serve (side h.answer) w) t = F (Hop.eval O p, w) t := by
  induction p with
  | ret a => exact Tool.Hyb.val_ret ..
  | draw q k ih => exact hp.elim
  | ask z k ih => exact (Tool.Hyb.val_bind' ..).trans ((ho z w t _).trans (ih _ (hp _)))
theorem val_through (K x z F t) : Hop.val g F (through h K x z) t = Hop.val g F (lating h O K x z) t := by
  obtain ⟨n, w⟩ := z
  cases x with
  | pass x =>
    refine (val_map ..).trans ((Tool.Hyb.val_bind' g _ (h.answer x w) _ t).trans (Eq.trans ?_ (val_map ..).symm))
    refine congrArg (Hop.val g · _ t) (funext₂ fun o t => ?_)
    exact (congrArg (Hop.val g _ · t) (served_map _ _ _ _)).trans ((val_map ..).trans (val_asked ho (noDraw_follow ..) _ _ _))
  | opening r j σ =>
    simp only [through, opensLate, lating]
    split_ifs
    · rfl
    · exact (val_pure ..).trans (by rw [val_map, val_sample, avg_pure])
  | _ => rfl
omit ho
variable (g h O) (fin : α → τ → υ → ℝ≥0∞) (ring : Y → ι → ComKeys (eng G) × Trap (eng G)) (k : M Y) (B : MoulinUnaided.Whole.CheckKeys.Caller G ι Y α) (w : τ) (t : υ)
def delayed (y : Y) : ℝ≥0∞ := worth g (lating h O) (·.values ring y) (ring y · |>.1) (fun a z => fin a z.2) (B (y, ()))
  [] [] (⟨[], 0, fun _ _ => .idle, 0⟩, w) t
theorem late_host (x y l log n w) : ((late (α := α) ring k).host x (y, l, log, n)).serve (side h.answer) w =
    (fun r => ((r.1, y, r.2.1, r.2.2.1, r.2.2.2.1), r.2.2.2.2)) <$>
      MoulinUnaided.Whole.CheckKeys.served (through h) (·.values ring y) (ring y · |>.1) x (l, log, n, w) := by
  have a {γ : Type} (K) (p : Prog (Low G) Low.Reply γ) : (p.serve (opensLate K) n).serve (side h.answer) w =
      (fun r => ((r.1, r.2.1), r.2.2)) <$> p.serve (through h K) (n, w) := by
    rw [← serve_both (a := opensLate K) (b := side h.answer) (c := through h K) Prod.mk (fun _ _ _ => rfl), Functor.map_map]
    exact (id_map _).symm
  obtain ⟨x, o⟩ := x
  rcases x with _ | _ | ⟨rid, b, u, out⟩ <;> rcases o with _ | i <;>
    first | rfl | (simp only [late, MoulinUnaided.Whole.CheckKeys.served, naming, served_map, a, Functor.map_map])
variable {g h O}
theorem late_eq (ho : Answers g h O) : Hop.val g (fun r t => fin r.1 r.2 t) (((late ring k).run B ()).serve h.answer w) t =
    avg (Engine.distM 0 k) (delayed g h O fin ring B w t) := by
  have e : ((late ring k).run B ()).serve h.answer w = draws k >>= fun y => ((B (y, ())).serve (late (α := α) ring k).host
      (y, [], [], ⟨[], 0, fun _ _ => .idle, 0⟩) >>= fun r => pure r.1).serve (side h.answer) w := by
    refine (serve_aside h.answer _ _ _ w).trans ((congrArg (Prog.serve _ · w) (bind_map_left ..)).trans ((Law.serve_bind ..).trans ?_))
    rw [serve_draws]
    exact bind_map_left (·, w) (draws k) _
  rw [e, val_bind, val_draws]
  refine congrArg _ (funext fun y => ?_)
  have b (B : Prog (MoulinUnaided.Join.Ask G × Option ι) (fun x => MoulinUnaided.Whole.CheckLayer.Reply x.1) α) (l log n w t) : Hop.val g (fun r t => fin r.1 r.2 t)
      ((B.serve (late (α := α) ring k).host (y, l, log, n) >>= fun r => pure r.1).serve (side h.answer) w) t =
      worth g (through h) (·.values ring y) (ring y · |>.1) (fun a z => fin a z.2) B l log (n, w) t := by
    induction B generalizing l log n w t with
    | ret a => exact (Tool.Hyb.val_ret ..).trans (worth_ret g (through h) _ _ (fun a z => fin a z.2) l log (n, w) t a).symm
    | draw q f ih => exact (Tool.Hyb.val_draw ..).trans ((congrArg _ (funext fun b => ih b l log n w t)).trans (worth_draw ..).symm)
    | ask x f ih =>
      refine (congrArg (fun p => Hop.val g (fun r t => fin r.1 r.2 t) (Prog.serve (side h.answer) p w) t)
        (LawfulMonad.bind_assoc ((late (α := α) ring k).host x (y, l, log, n)) _ _)).trans ?_
      refine (congrArg (Hop.val g _ · t) (Law.serve_bind ..)).trans ((Tool.Hyb.val_bind' ..).trans ?_)
      rw [late_host, worth_ask]
      exact (val_map ..).trans (congrArg (Hop.val g · _ t) (funext fun r => funext fun t => ih ..))
  exact (b ..).trans (worth_congr g (val_through ho) ..)
variable {fin w} {ok : (x : Q) → R x → Prop} {Hides : ι → Party G → Prop} (hh : h.Fits) (hm : Moves h) (ht : Tracks O h ok)
  (hg : ∀ x t, ∀ r ∈ (g x t).support, ok x r.1) (h1 : ∀ a w t, fin a w t ≤ 1) (h0 : h.get w = .init) (hB : Covered Hides B)
include hh hm ht hg h1 h0 hB
theorem near (y) {c : ℝ≥0∞} (hc : ∀ i j, Hides i j → .ofReal (gap ((ring y i).1 j)) ≤ c) :
    let d := (2 * G.R + G.B + 2 * G.Rh : ℕ) * c
    owned g h fin ring B w t y ≤ delayed g h O fin ring B w t y + d ∧ delayed g h O fin ring B w t y ≤ owned g h fin ring B w t y + d := by
  have e (e) : owed c e (h.get w) = (2 * G.R + G.B + 2 * G.Rh : ℕ) * c := by simp [owed, h0, spare, State.init]
  have n : (h.get w).runs.length = 0 := by rw [h0]; rfl
  have p (r j) : ¬ Pend (h.get w) r j := fun p => Nat.not_lt_zero _ (n ▸ p.1)
  have l := loose_eq (g := g) (key := (ring y · |>.1)) (β := (·.values ring y)) hh hm.seats ht hg fin (B (y, ())) [] [] ()
    ⟨[], 0, fun _ _ => .idle, 0⟩ w t [] 0 ⟨List.nodup_nil, ⟨h0 ▸ seated_init, fun r j _ b => by rw [h0] at b; exact (idle_calm b).elim,
      fun _ _ => False.elim⟩, fun q => ⟨iff_of_false nofun fun z => p _ _ z.1, fun z => (p _ _ z).elim⟩⟩ rfl
  rw [MoulinUnaided.Whole.CheckLayer.fill, avg_pure] at l
  dsimp only at l ⊢
  have s (K x) (φ : _ × _ → ℝ≥0∞) (hφ : ∀ o, φ o ≤ 1) := lemma4.2.2.1 K x (fun u r => φ (u, r)) fun _ _ => hφ _
  rw [owned, worth_congr g (srv' := (making h · real)) fun K x ⟨n, w⟩ F t => by
    cases x <;> try rfl
    simp only [MoulinUnaided.Whole.CheckKeys.commits, making, MoulinUnaided.Whole.CheckKeys.making, ite_self, Inner.due, real, val_bind, val_map, val_sample, val_pure, Tool.Hyb.avg_map],
    delayed, ← l, ← e]
  refine ⟨making_le hh hm (fun K x φ hφ => ?_) hc (fun _ _ _ => h1 ..) _ (hB _) [] [] () _ _ _ n,
    making_le hh hm (fun K x φ hφ => ?_) hc (fun _ _ _ => h1 ..) _ (hB _) [] [] () _ _ _ n⟩ <;>
    simp only [real, loose, Tool.Hyb.avg_map, Tool.Hyb.avg_bind']
  exacts [(s K x φ hφ).1, (s K x φ hφ).2]
theorem means_near {ε : ℝ} (good : Good ring k Hides ε) : let μ := Engine.distM 0 k
    avg μ (owned g h fin ring B w t) ≤ avg μ (delayed g h O fin ring B w t) + .ofReal (hides G ε) ∧
    avg μ (delayed g h O fin ring B w t) ≤ avg μ (owned g h fin ring B w t) + .ofReal (hides G ε) := by
  obtain ⟨-, -, c, hc, hε⟩ := good
  have m : avg (Engine.distM 0 k) (fun y => (2 * G.R + G.B + 2 * G.Rh : ℕ) * c y) ≤ .ofReal (hides G ε) := by
    refine le_of_eq_of_le (by simp only [avg, mul_left_comm, ENNReal.tsum_mul_left]; rfl)
      ((mul_le_mul' (le_refl ((2 * G.R + G.B + 2 * G.Rh : ℕ) : ℝ≥0∞)) hε).trans_eq ?_)
    rw [hides, ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast]
    push_cast; rfl
  exact ⟨(avg_mono _ fun y => (near ring B t hh hm ht hg h1 h0 hB y (hc y)).1).trans ((avg_add ..).trans_le (add_le_add le_rfl m)),
    (avg_mono _ fun y => (near ring B t hh hm ht hg h1 h0 hB y (hc y)).2).trans ((avg_add ..).trans_le (add_le_add le_rfl m))⟩
end Moulin.Proof.Half

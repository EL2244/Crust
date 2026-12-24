import Graupel.Turns.Crew.Proof.Pass.Base
import Graupel.Turns.Crew.Proof.Placed
/-! # Graupel by turns, the count at a pass: pads and coins may be read at Graupel's views -/
noncomputable section
namespace Graupel.Turns.Crew.Pass
open Classical Function Common Common.Threshold Common.Hop
open Common (via_call via_self)
open Graupel.Proof.Text (via_twice serve_then map_twice map_then then_assoc lazy_of_fixed)
open scoped ENNReal
variable {E : Evaluator} {F : Primitives E} {Z : Sizes} {C : Finset Party} {α Q Q' : Type} {R : Q → Type} {R' : Q' → Type}
  (aim : Aim F Z (α × Noted))

variable (C) in
def whole (route : (c : Cells) → Prog Q R c.Ans) (hidden : (c : PrfCall) → Digest → Prog Q R c.Ans) (A : Adversary F Z α) :
    Prog Q R Bool := Hop.play ((fun y => (y.1, (y.2, Late.start, Ghost.start), [])) <$> opening F Z C fun z => (oraCell z).via route)
  (keeping (hosting F Z (Ghost.answer F C route) fun r x s _ => Ghost.act F Z C route hidden r x s))
  (fun a g => Ghost.last F Z route aim (a, g.2) g.1) A
theorem whole_via {route hidden} (f : (x : Q) → Prog Q' R' (R x)) {route' hidden'} (e : ∀ c, Plain c → (route c).via f = route' c)
    (e' : ∀ c v, (hidden c v).via f = hidden' c v) (A) : (whole C aim route hidden A).via f = whole C aim route' hidden' A := by
  have plain {β : Type} {p : Here β} (h : Only Plain p) : (p.via route).via f = p.via route' := (via_twice ..).trans (h.via_eq e)
  have ora (z) : ((oraCell z).via route).via f = (oraCell z).via route' := plain (only_call trivial)
  simp only [whole, via_play, Hop.via_map, opening_via, keeping_via, hosting_via, ora]
  congr 1
  · funext x g
    congr 1
    funext x g
    congr 1
    · funext z s u; exact (Hop.via_map ..).trans (congrArg _ (plain (plain_answer ..)))
    · funext r x s _ ⟨u, γ⟩
      rcases x with _ | _ | x
      · exact (Hop.via_map ..).trans (congrArg _ (plain (plain_opening ..)))
      · exact (Hop.via_map ..).trans (congrArg _ (plain (plain_approval ..)))
      · refine (Hop.via_map ..).trans (congrArg _ ((Hop.via_serve ..).trans ?_))
        congr 1
        funext c l
        rcases c with z | y | ⟨j, y⟩
        · exact (Hop.via_map ..).trans (congrArg _ (ora z))
        · rfl
        · refine (Hop.via_map ..).trans (congrArg _ ?_)
          split_ifs; exacts [rfl, e' .., rfl]
  · funext a g
    unfold Ghost.last
    split_ifs; exacts [plain (plain_verdict ..), rfl]
theorem by_place (A : Adversary F Z α) : (lazy Wide.dist (boxed false (whole C aim aside' readAt A)) (fun _ => none) true).toReal ≤
    (placed F Z C aim).chance A := by
  have e : (placed F Z C aim).chance A = (lazy Cells.dist (whole C aim call lowCell A) (fun _ => none) true).toReal := by
    simp only [whole, via_self]; exact chance_on ..
  rw [e, ← seat_keeps false, whole_via aim _ (route' := fun c => (aside' c).via (unnoted false))
    (hidden' := fun c v => (readAt c v).via (unnoted false)), ← whole_via aim (unnoted false) (fun _ _ => rfl) fun _ _ => rfl]
  · exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_of_fixed _ fun g => boxed_le ..)
  · rintro ((_ | _) | _ | _) h <;> first | rfl | exact h.elim
  · rintro ⟨k, _ | _ | ⟨_, _, u, _⟩⟩ v <;> rfl
variable (g : (z : Wide) → z.Ans)
def namedRest (p : Prog (Move (scheme F Z)) (Moves F Z) α) (s : (Conf F Z × Late × Ghost E) × Noted) (log : List Entry) : ℝ≥0∞ :=
  avg (fixed g ((p.serve (keeping (namedHost F Z C)) s).serve naming log)) fun y =>
    fixed g ((Ghost.last F Z aside' aim (y.1.1, y.1.2.2) y.1.2.1).serve naming y.2 >>= fun r =>
      pure (r.1 && decide (Rename.Matched r.2))) true
theorem namedRest_ask (x k s l log) : namedRest (C := C) aim g (.ask x k) (s, l) log =
    avg (fixed g ((namedHost F Z C x s).serve naming log)) fun y =>
      namedRest (C := C) aim g (k y.1.1) (y.1.2, entries F Z s.1.state x y.1.1 ++ l) y.2 :=
  (congrArg (fun p => avg (fixed g p) _) ((serve_then ..).trans ((congrArg (· >>= _) (serve_map ..)).trans (map_then ..)))).trans
    ((congrArg (avg · _) (fixed_bind ..)).trans (avg_bind ..))
theorem frozen_rest (p) : ∀ c u γ l log, Frozen F γ log → 1 ≤ namedRest (C := C) aim g p ((c, u, γ), l) log := by
  induction p with
  | ret a =>
    intro c u γ l log h
    refine le_of_eq (Eq.symm ((avg_pure ..).trans ?_))
    simp only [Ghost.last, if_neg h.1]
    exact (congrArg (PMF.pure · true) (by simpa using h.2)).trans (PMF.pure_apply_self _)
  | draw q k ih =>
    exact fun c u γ l log h => ((avg_const q 1).ge.trans (avg_le_avg fun b _ => ih b c u γ l log h)).trans_eq (avg_bind ..).symm
  | ask x k ih =>
    intro c u γ l log h
    rw [namedRest_ask]
    exact (avg_const ..).ge.trans (avg_le_avg fun y m => ih _ _ _ _ _ _ (mem_fixed (h.move x) g y m))
theorem good_rest (one : OneSet) {handle} (p) : ∀ c u γ l log, Good C handle c u γ log →
    fixed (high g) (p.serve (keeping (lateHost F Z C)) ((c, u), l) >>= fun r => judged F Z aim r.1 r.2) true ≤
      namedRest (C := C) aim g p ((c, u, γ), l) log := by
  induction p with
  | ret a =>
    intro c u γ l log ⟨_, ap, z, _, src⟩
    refine le_of_eq (Eq.symm ((avg_pure ..).trans ?_))
    simp only [Ghost.last, if_pos ap, plain_serve, map_then, matched one z ap src, decide_true, Bool.and_true, bind_pure]
    exact congrArg (· true) (plain_fixed g (plain_verdict ..))
  | draw q k ih =>
    exact fun c u γ l log h => (bind_true ..).trans_le ((avg_le_avg fun b _ => ih b c u γ l log h).trans_eq (avg_bind ..).symm)
  | ask x k ih =>
    intro c u γ l log h
    rw [namedRest_ask]
    refine ((congrArg (fixed _ · true) ((then_assoc ..).trans (map_then ..))).trans
      ((congrArg (· true) (fixed_bind ..)).trans (bind_true ..))).trans_le ?_
    exact h.move g one x (fun _ => PMF.coe_le_one ..) (fun r c' u' γ' log' h' => ih r c' u' γ' _ log' h')
      fun y h' => frozen_rest aim g _ _ _ _ _ _ h'
theorem by_name (one : OneSet) (A : Adversary F Z α) : (late F Z C aim true).chance A ≤
    (lazy Wide.dist (boxed true (whole C aim aside' readAt A)) (fun _ => none) true).toReal := by
  refine (chance_on ..).trans_le ?_
  rw [← seat_keeps true]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_of_fixed _ fun g => ?_)
  have plain : Only Plain (opening F Z C oraCell) := ((only_true _).via fun _ _ => only_call trivial).map
  rw [fixed_route]
  unfold boxed whole Hop.play
  rw [← opening_via, serve_then, then_assoc, fixed_bind, fixed_bind g, bind_true, bind_true,
    plain_avg g plain, fixed_map, avg_map]
  refine avg_le_avg fun y m => ?_
  obtain ⟨⟨ev, share, K, st⟩, -⟩ := mem_fixed (leaves_opening F Z C _) _ y m
  refine (good_rest aim g one (handle := F.hash (.sharing y.2.log.pub.toPublished (Z.f + 1) Z.N)) _ _ _ Ghost.start [] []
    ⟨fun i m => (congrArg (_ ∈ ·) ev).mpr (List.mem_map.2 ⟨i, Finset.mem_toList.2 m, rfl⟩), nofun, ?_, fun _ _ => 0, nofun⟩).trans_eq ?_
  · rw [st]
    exact ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ _ _ => trivial, nofun, nofun, nofun, nofun, nofun, fun _ _ => .inl rfl⟩
  · rw [serve_then, then_assoc, fixed_bind, bind_true]; rfl
theorem placed_le (one : OneSet) (A : Adversary F Z α) : (late F Z C aim true).chance A ≤ (placed F Z C aim).chance A :=
  (by_name aim one A).trans ((boxed_eq Cells.dist (fun c : PrfCall => c.2.dist) _).trans_le (by_place aim A))
end Graupel.Turns.Crew.Pass

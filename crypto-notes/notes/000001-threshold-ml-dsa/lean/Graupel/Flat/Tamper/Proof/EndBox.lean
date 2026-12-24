import Graupel.Flat.Tamper.Proof.EndSteps
import Graupel.Proof.Tamper.Release.Ending
/-! # Flat Graupel after a change: the last step as two phases, over the box that draws points anew -/
noncomputable section
namespace Graupel.Flat.Signer.End.Moved
open Classical Function Common Common.Hop
open Graupel.Flat.Tamper (Turn waiting Parted)
open Graupel.Tamper (any upto upto_le own_late profile_late box_late fixed_late mm bm)
open Graupel.Tamper.Phase (phases fixed_phases upto_split chance_phases)
open Graupel.Proof.Sign (Caps Cover)
open Graupel.Proof.Hops.Core (avg_mul avg_add lazy_sample)
open Graupel.LastMessage (unseen)
open Graupel.LastMessage.End (tested vis yields_tested val_proj pure_decide real_le)
open Graupel.Lock (with_map)
open scoped ENNReal
attribute [local irreducible] offsetPoint firstGood bestOffset
variable {β : Type} (C : Caps) (law : Mat → PMF (Vec 6 Fq)) (B : Tamper.Below)

/-- The replies before the change, at a fixed table. -/
def heard (G : Answers) : (x : Call Inner (Fin 8)) → InReply x | .ora z => G z | x => any x
theorem fixed_waiting (G : Answers) (x) : fixed G (waiting x) = .pure (heard G x) := by cases x <;> rfl
theorem waiting_rest (x : Call Inner (Fin 8)) (h : ¬ x.isOra) : waiting x = pure (any x) := by
  cases x <;> first | rfl | exact (h rfl).elim
theorem reading_none {Q : Type} {R : Q → Type} (up : (z : Inner) → Prog Q R z.Ans) (z) : reading up z (fun _ => none) = up z := by
  rcases z with (_ | _) | _ <;> rfl
/-- The two phases on the data k, where rest runs the second. -/
def staged (rest : Plain → Caller → Prog Inner Inner.Ans β) (lost : β) (k : Plain) : Prog Inner Inner.Ans β :=
  phases waiting (fun d q => rest (d.plain k) q) lost (B k.1)
theorem fixed_staged (G : Answers) (rest k) : fixed G (staged B rest false k) true =
    upto (heard G) (fun d q => fixed G (rest (d.plain k) q) true) (B k.1) := fixed_phases G (fixed_waiting G) ..
/-- The chance of a forgery in the game that reads no key, for t from law. -/
def worth : ℝ≥0∞ := lazy Inner.dist (sample (plainsOn C law) >>= staged B (judged C) false) (fun _ => none) true
theorem plain_worth : (Tamper.plain C).chance B = (worth C (fun A => Stock.key.map (Common.image A)) B).toReal := by
  have e : plains C = plainsOn C fun A => Stock.key.map (Common.image A) :=
    congrArg (PMF.bind _) (funext fun x => (PMF.bind_map Stock.key (Common.image x.2.1) fun t =>
      (Rejection.gridGaussian C.bits).map ((⟨x.1, x.2.1, t, x.2.2.1, x.2.2.2⟩, ·) : _ → Plain)).symm)
  rw [worth, ← e]
  refine chance_phases Inner.dist (sample (plains C)) (·.1) (fun k => (k, outset)) (hosting C (simple C) (·.1.pk))
    (fun o s => (simple C s.1).forges s.1.1.pk o s.2) Call.isOra (fun (d : Turn) s => (d.plain s.1, s.2)) waiting
    (fun k x hx => ?_) waiting_rest B
  rcases x with z | _ | _ <;> try cases hx
  exact (mm ..).trans ((mm ..).trans (congrArg (_ <$> ·) (reading_none call z)))

/-! ## The box -/
/-- The layer over the box, whose last test does not read r. -/
def toBox : Layer Given InReply Output Unit (Redraw.Call.Reply (X := Bytes) (S := GateKey) Out) Bool :=
  { End.toBox C law with last := fun o s => (End.toBox C law).last o (level s.1, s.2) }
def turning := Graupel.Tamper.late (toBox C law) Call.isOra any false fun (d : Turn) s => pure (true, d.plain s.1, s.2)
def boxed (new : Bool) : ℝ := (Redraw.game Out new C.tries eGate).chance ((turning C law).run B)
theorem boxes (new : Bool) : ∃ P : Prog Both Both.Ans Bool, boxed C law B new = (lazy bothLaw P (fun _ => none) true).toReal ∧
    ∀ g, fixed g P true = avg (plainsOn C law) fun k => upto (heard (merged g))
      (fun d q => val (late C g new (d.plain k)) (ends g (level (d.plain k))) q onset) (B k.1) := by
  refine ⟨_, by
    rw [boxed, Proof.Hops.Core.Anew.game_eq, turning, box_late (toBox C law) fun (d : Turn) s => (d.plain s.1, s.2)]
    exact chance_on .., fun g => ?_⟩
  refine (bind_true ..).trans (congrArg _ (funext fun k => ?_))
  have host (k : Plain) (x) (s : Late) : fixed g (Law.nest (toBox C law).host (Hop.under Inner.Ans (box C new)) x ((k, s.1), s.2)) =
      (late C g new k x s).map fun r => (r.1, (k, r.2.1), r.2.2) := by
    refine (fixed_map ..).trans ((congrArg _ ((fixed_under ..).trans (with_map ..))).trans ?_)
    rw [late, PMF.map_comp, PMF.map_comp]; rfl
  refine (fixed_late (a := heard (merged g)) (s := ((k, outset), 0, fun _ => none)) g (fun x hx => ?_)
    (fun x hx => by cases x <;> first | rfl | exact (hx rfl).elim) _).trans
    (congrArg (upto _ · _) (funext fun d => funext fun q => (fixed_run g _ (fun a (s : (toBox C law).σ × ℕ × Cover) =>
      ((toBox C law).last a s.1).serve (Hop.under Inner.Ans (box C new)) s.2 >>= fun r => second (pure r.1)) ..).trans ?_))
  · rcases x with z | _ | _ <;> try cases hx
    refine (host k _ onset).trans ?_
    rw [onset, outset, late_calm C g new k (x := .ora z) nofun, look_none, PMF.map_comp]
    rcases z with (_ | _) | _ <;> exact PMF.pure_map ..
  refine (val_proj (h' := late C g new (d.plain k)) (fun s : Late => ((d.plain k, s.1), s.2)) (host _) _ _ onset).trans
    (congrArg (val _ · _ _) (funext fun o => funext fun s => ?_))
  have y := (yields_tested (ev := down (α := Bool) C g new s.2) (yields_boxed C g new s.2 s.1.2) k.1.pk []
    (s.1.2 · = none) o).map (· && decide (Fine (level (d.plain k))))
  refine (congrArg (· true) ((fixed_bind ..).trans ((congrArg (PMF.bind · _) ((fixed_under ..).trans
    (down_of C g new y))).trans (PMF.pure_bind ..)))).trans ?_
  show PMF.pure (decide _ && decide (Fine (level (d.plain k)))) true = _
  rw [← Bool.decide_and, pure_decide, ends, event]
  by_cases f : Fine (level (d.plain k)) <;> simp only [f, and_true, and_false, if_true, if_false]
  rfl
theorem redrawn (n : ℕ) (few : Tamper.Calls B n) : boxed C law B true ≤ boxed C law B false + (n + own C) * C.tries * eGate := by
  have pos : 0 ≤ eGate := by unfold eGate; positivity
  have owns : (turning C law).Own (onBelow Call.isOra) asks B (own C) := by
    refine own_late (L := toBox C law) (move := fun (d : Turn) s => pure (true, d.plain s.1, s.2)) (fun s => rest C s.2.1) (fun _ k _ => ?_)
      (fun x s n hx h => Law.spends_map.2 (serve_spends C s.1 x s.2 n hx h)) (fun _ _ _ h => h)
      (fun o s => Law.calls_map.2 (Law.calls_mono (calls_tested ..) (by unfold rest; omega))) B
    show (C.tries - 0) * 82 + load ahead Tries.start + 5 ≤ own C - 0
    rw [load_start _ rfl, own]; omega
  have pass := (Pass.passes _ _ _ _ _ _ _ _ (turning C law) (onBelow Call.isOra) isAsk _ (profile_late (L := toBox C law) (profile C law))).1
    ⟨(none, (plainsOn C law).support_nonempty.some, outset)⟩ B _ (own C) owns ((Pass.meets _ _ _ _ _).1 B n few)
  have := Rule.redraws fixes Bytes GateKey Out ((turning C law).run B) _ C.tries eGate true pos
    (by convert pass using 2 with x; cases x <;> rfl)
  simp only [Near, Gains.under, Gains.counted, max_self, one_mul, zero_add, add_zero, Nat.cast_one, Bool.not_true] at this
  exact (Real.sqrt_le_sqrt_iff (add_nonneg (Proof.Sign.chance_nonneg ..) (by positivity))).1 this
theorem worth_le (bits : C.bits = 400) {δ : ℝ} (pos : 0 ≤ δ) (parted : Parted B δ) :
    (worth C law B).toReal ≤ unseen * boxed C law B true + δ + 1 / 2 ^ 198 := by
  obtain ⟨P, eP, hP⟩ := boxes C law B true
  let bad := sample (plainsOn C law) >>= staged B (fun k _ => pure (decide (¬ Parting k.1.wMatrix))) false
  have few : (lazy bothLaw (bad.via route) (fun _ => none) true).toReal ≤ δ := by
    rw [lazy_route]
    exact ENNReal.toReal_le_of_le_ofReal pos ((bind_true ..).trans_le ((avg_le_avg fun k _ => parted k.1).trans (avg_const ..).le))
  rw [worth, eP, ← lazy_route]
  refine (real_le (y := 1 / 2 ^ 198) (lazy_le bothLaw _ P (bad.via route) (.ofReal unseen) _ fun g => ?_)
    (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _) unseen_nonneg (by positivity)).trans (by linarith)
  rw [fixed_route, fixed_route, hP]
  refine le_trans ?_ (add_le_add (add_le_add le_rfl (bind_true ..).ge) (keys parts C law bits))
  rw [← avg_mul, ← avg_add, ← avg_add]
  refine (bind_true ..).trans_le (avg_le_avg fun k _ => ?_)
  by_cases fine : Fine k
  swap; · rw [if_neg fine]; exact le_add_left (PMF.coe_le_one ..)
  refine le_add_right ((fixed_staged ..).trans_le ((upto_split (P := fun _ => True) (Ψ := fun d q => .ofReal unseen *
    val (late C g true (d.plain k)) (ends g (level (d.plain k))) q onset) (fun d q _ => ?_) (leaves_true _)).trans (add_le_add
      ((upto_le _ fun _ _ => le_self_add).trans_eq (add_zero _)) (fixed_staged ..).ge)))
  by_cases part : Parting d.wMatrix
  swap
  · refine le_add_left ((PMF.coe_le_one ..).trans_eq ?_)
    exact ((pure_decide _).trans (if_pos part)).symm
  have good : Fine (level (d.plain k)) := ⟨fine.1, part, fun _ => by simp⟩
  refine le_add_right (le_trans (le_of_eq ?_) ((split C (merged g) good (tilted fine d) q).trans ((twin C _ good q).trans
    (mul_le_mul_right (defer C g good q) _))))
  exact (congrArg (fixed (merged g) · true) ((congrArg (· >>= _) (serve_hosting ..)).trans (bind_map_left ..))).trans
    (fixed_run _ _ (fun o s => (simple C (d.plain k)).forges k.1.pk o s) _ _)
end Graupel.Flat.Signer.End.Moved

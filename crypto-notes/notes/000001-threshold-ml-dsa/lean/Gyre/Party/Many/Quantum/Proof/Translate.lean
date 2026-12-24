import Gyre.Party.Many.Quantum.Proof.Twins
import Gyre.Party.Many.Proof.All
import Gyre.Party.Quantum.Proof.Translate
/-! # The translator plays the game with drawn secrets, up to a collision among looks -/
noncomputable section
namespace Gyre.Party.Many.Lifted
open Common Classical Finset Prog Function MeasureTheory
open scoped ENNReal BigOperators
open Gyre.Engine (Setup)
open Gyre.Keyed.Typed (drawing lazily under_drawing)
open Gyre.Keyed.Typed.Lifted (split_off unif_any Route)
open Gyre.Records (Public Seeds Book)
open Gyre.Records.Typed (In Won)
open Gyre.Records.Typed.Givers (client serve_same)
open Gyre.Party.Bridge (digestOf up drawn_outer)
open Gyre.Party.Lifted (toReal_mean_unif)
variable {p : Setup} {κ : Fixed} {K : ℕ} {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop} {α β σ : Type} [Width]

def clear (d : Desk p) : Desk p := { d with signed := [] }
theorem hash_clear (y : Label × Input) (s : Desk p) :
    hashB κ K wd (y.1, y.2.1) s = (·, s) <$> Prod.fst <$> hashB κ K wd (y.1, y.2.1) (clear s) ∧
    hashB κ K wd (y.1, y.2.1) (clear s) = (·, clear s) <$> Prod.fst <$> hashB κ K wd (y.1, y.2.1) (clear s) := by
  unfold hashB fresh
  rw [dif_pos y.2.2]
  have c : disclosed (clear s) y.1 y.2.1 = disclosed s y.1 y.2.1 := rfl
  constructor <;> refine congrArg (Prog.ask _) (funext fun r => ?_) <;> show (_ : Tr p κ K _) _ = _ <$> _ <$> (_ : Tr p κ K _) (clear s) <;>
    rcases e : disclosed s y.1 y.2.1 with _ | k <;> simp only [c, e] <;> first | rfl | (cases decode (p := p) κ K wd (y.1, y.2.1) <;> rfl)
theorem quiet_eq (keys : Public p.N (primitives p κ K)) (P : Prog (Move p) Move.Reply α) :
    (fun r => (r.1, clear r.2)) <$> P.serve (fun x s => answerM κ K wd H E Ends keys x s) .empty =
      (fun r => (r.1, clear r.2)) <$> P.serve (answerQ κ K wd H E Ends keys) .empty := by
  let h : (x : Move p) → Desk p → Prog (Calls p κ K ⊕ Label × Input) (Inner p κ K) (x.Reply × Desk p) :=
    fun x s => (fun r => (r.1, clear r.2)) <$> answerQ κ K wd H E Ends keys x s
  have two (x s) : (fun r => (r.1, clear r.2)) <$> answerQ κ K wd H E Ends keys x s = h x (clear s) := by
    cases x
    case hash y => simp only [h, answerQ]; rw [(hash_clear y s).1, (hash_clear y s).2]; simp only [Functor.map_map]; rfl
    all_goals rfl
  refine (serve_abs clear (h' := h) (fun x s => ?_) P .empty).trans (serve_abs clear two P .empty).symm
  cases x
  case hash y =>
    have : answerM κ K wd H E Ends keys (.hash y) s = hashB κ K wd (y.1, y.2.1) (clear s) >>= fun r =>
      pure (r.1, { r.2 with twin := r.2.twin || s.twin }) := rfl
    simp only [h, answerQ, this]
    rw [(hash_clear y s).2]
    simp only [Functor.map_map, bind_map_left, _root_.map_bind, map_pure, bind_pure_comp, clear, Bool.or_self]
  all_goals exact two _ s
variable (z : Seeds p.N (primitives p κ K)) (𝒜 : Adversary p)
abbrev runQ := (𝒜 (keysOf κ K z.public)).serve (answerQ κ K wd H E Ends z.public) .empty
theorem split_private (φ : ((Bytes × Bytes × Sig) × Desk p) × Records.Typed.State p (primitives p κ K) → ℝ≥0∞) :
    mean (unif Table) (fun g => mean (lawWith (lazily In.law (realSvc z)) (((runQ (H := H) (E := E) (Ends := Ends) z 𝒜).via (onTable κ g)).serve
      (Records.Typed.answer enc (mat E) su H E z.public) ⟨[], [], [], [], []⟩) (.empty, fun _ => none)) fun r => φ r.1) =
    mean (lazy Point.law ((𝒜 (keysOf κ K z.public)).serve (whole H E Ends z) .start) fun _ => none) fun r => φ ((r.1, r.2.1.1), r.2.1.2) := by
  have e : (𝒜 (keysOf κ K z.public)).serve (whole H E Ends z) .start = (fun r => (r.1.1.1, (r.1.1.2, r.1.2), r.2)) <$>
      ((runQ (H := H) (E := E) (Ends := Ends) z 𝒜).serve (below H E z) ⟨[], [], [], [], []⟩).serve (drawing (realSvc z)) .empty := by
    rw [serve_serve_pair (answerQ κ K wd H E Ends z.public), serve_map, serve_serve_pair, Functor.map_map, Functor.map_map]; exact (id_map _).symm
  rw [e, split_off (V := fun x : Label × Input => x.1.Out) Point.law In.law (fun y => ⟨y, id⟩) (fun _ _ e => e)
    (by rintro (y | y) <;> exact PMF.map_id _)]
  refine unif_any fun g => ?_
  have v {γ : Type} (c : Records.Typed.Code p (primitives p κ K) γ) (b) : ((c.via up).serve (drawing (realSvc z)) b).via
      (Route.read (O := Point.Out) (V := fun x : Label × Input => x.1.Out) (fun y => ⟨y, id⟩) g) = c.serve (drawing (realSvc z)) b := by
    rw [serve_via, via_serve]; congr 1; funext x b; rcases x with x | x <;> rfl
  have w {γ : Type} (c : Prog (Calls p κ K ⊕ Label × Input) (Inner p κ K) γ) (s b) : ((c.serve (below H E z) s).serve (drawing (realSvc z)) b).via
      (Route.read (O := Point.Out) (V := fun x : Label × Input => x.1.Out) (fun y => ⟨y, id⟩) g) =
      ((c.via (onTable κ g)).serve (Records.Typed.answer enc (mat E) su H E z.public) s).serve (drawing (realSvc z)) b := by
    induction c using Prog.induction_do generalizing s b with
    | hp a => rfl
    | hs γ q k ih => exact congrArg (Prog.draw q) (funext fun a => ih a s b)
    | hc x k ih =>
      rcases x with x | x
      · simp only [serve_seq, serve_call, via_bind, via_call, onTable, ih, Bridge.joined, v]
      · exact ih _ s b
  rw [via_map, w, Late.Chain.lazy_ro, mean_map, mean_lawWith_map, mean_lawWith_serve, mean_lawWith_serve (ro _), under_drawing, mean_lawWith_serve]
omit [Width] in
theorem translatesBy : TranslatesBy := by
  intro wide p κ K H E Ends dec 𝒜 NG N a F G e₁ x e₂ e₃ cd sz gd he m
  letI : Width := ⟨wide⟩
  have _ : ∀ x : In p (primitives p κ K), Countable x.Out := fun x => by cases x <;> infer_instance
  have _ : ∀ x : In p (primitives p κ K), DiscreteMeasurableSpace x.Out := fun _ => ⟨fun _ => trivial⟩
  have pos : 0 ≤ alike p κ := mul_nonneg (by positivity) ENNReal.toReal_nonneg
  have pos' := ahead_nonneg p κ K a
  have real (g : Table) := chance_real (p := p) (enc := enc) (mat := mat E) (Γ := su) (H := H) (E := E) (NG := NG) (N := N) (translatorOn κ K wd H E Ends g 𝒜)
  show Drawn.game p κ K H E Ends dec wd NG N 𝒜 ≤ (𝔼 g, Records.chance p.C False (client enc (mat E) su H E NG N (translatorOn κ K wd H E Ends g 𝒜))) +
    e₁ + alike p κ + ahead p κ K a
  simp only [real]
  rw [game_eq, ← toReal_mean_unif _ fun _ => mean_ne_top _ fun _ => mean_le_one _ fun _ => ind_le_one _, add_assoc, add_assoc]
  refine toReal_le_add_ofReal (mean_ne_top _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => ind_le_one _) (add_nonneg he (add_nonneg pos pos')) ?_
  rw [Many.tables p κ K wd, ENNReal.ofReal_add he (add_nonneg pos pos'), ENNReal.ofReal_add pos pos', ← add_assoc, ← add_assoc]
  refine (lintegral_mono fun gt => mean_mono _ fun gp _ => drawn_le (couples_of moves starts wins) links 𝒜 cd sz gd (fun k => (m k).1.calls) gt gp).trans ?_
  simp only [mean_add_const]
  rw [lintegral_add_right _ measurable_const, lintegral_add_right _ measurable_const, lintegral_const, lintegral_const, measure_univ, mul_one, mul_one]
  refine add_le_add (add_le_add ?_ le_rfl) le_rfl
  have e := drawn_outer (In.law (p := p)) ((unif Table).bind fun gp => (Env.closed.law (Records.seeds (n := p.N) (primitives p κ K))).map (gp, ·))
    (fun y => realSvc y.2) (fun y => (tRun κ H E Ends y.1 y.2 𝒜).via drawnNonce) .empty
    fun r => Common.ind ((Won H E NG N (digestOf r.1.1.1.1, r.1.1.1.2) r.1.2.1 ∨ r.1.2.2) ∨ Twin κ r.1.2.1 ∨ r.1.1.2.twin)
  simp only [mean_bind, mean_map, ← law_fixedN, ← law_freshly] at e
  rw [e, mean_comm, mean_comm (unif Table), ← mean_add_const]
  refine mean_mono _ fun z _ => ?_
  obtain ⟨s, c, -⟩ := m (keysOf κ K z.public)
  refine le_trans ?_ (add_le_add le_rfl ((split_private (H := H) (E := E) (Ends := Ends) z 𝒜 fun r => Common.ind (Twin κ r.2 ∨ r.1.2.twin)).trans_le
    (twins_le z he s le_add_self c)))
  rw [← mean_add]
  refine mean_mono _ fun g _ => (fresh_le ((inner κ K wd H E Ends 𝒜 z.public).via (onTable κ g)) z.public _ (φ := fun r =>
    Common.ind ((Won H E NG N (digestOf r.1.1.1, r.1.1.2) r.2.1 ∨ r.2.2) ∨ Twin κ r.2.1 ∨ r.1.2.twin)) fun _ => ind_le_one _).trans ?_
  rw [lazily_eq]
  have q (h) (c : Prog (Calls p κ K ⊕ Label × Input) (Inner p κ K) ((Bytes × Bytes × Sig) × Desk p)) (u) :
      mean (lawWith h ((c.via (onTable κ g)).serve (Records.Typed.Givers.marked enc (mat E) su H E z.public) (⟨[], [], [], [], []⟩, False)) u)
        (fun r : _ × Book p.N (primitives p κ K) × Tab (In.Out (p := p) (π := primitives p κ K)) =>
          Common.ind ((Won H E NG N (digestOf r.1.1.1.1, r.1.1.1.2) r.1.2.1 ∨ r.1.2.2) ∨ Twin κ r.1.2.1 ∨ r.1.1.2.twin)) =
      mean (lawWith h ((((fun r => (r.1, clear r.2)) <$> c).via (onTable κ g)).serve (Records.Typed.Givers.marked enc (mat E) su H E z.public)
        (⟨[], [], [], [], []⟩, False)) u) fun r => Common.ind ((Won H E NG N (digestOf r.1.1.1.1, r.1.1.1.2) r.1.2.1 ∨ r.1.2.2) ∨ Twin κ r.1.2.1 ∨ r.1.1.2.twin) := by
    rw [via_map, serve_map, mean_lawWith_map]; rfl
  have fixedRun : translatorOn κ K wd H E Ends g 𝒜 z.public =
      (fun y => (digestOf y.1.1, y.1.2)) <$> (runQ (H := H) (E := E) (Ends := Ends) z 𝒜).via (onTable κ g) := by
    unfold translatorOn; congr 2
  rw [q, show (fun r => (r.1, clear r.2)) <$> Many.inner κ K wd H E Ends 𝒜 z.public = _ from quiet_eq z.public (𝒜 (keysOf κ K z.public)), ← q,
    fixedRun, serve_map, mean_lawWith_map, ← serve_same _ (⟨[], [], [], [], []⟩, False), mean_lawWith_map, ← mean_add]
  exact mean_mono _ fun r _ => ind_or_le _ _
end Gyre.Party.Many.Lifted

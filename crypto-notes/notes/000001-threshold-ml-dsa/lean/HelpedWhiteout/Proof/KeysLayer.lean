import HelpedWhiteout.Proof.PlanGame
import HelpedWhiteout.Proof.Base
import HelpedWhiteout.Proof.KeysBase
/-! # A caller of the secret parts as a caller of the box of hidden names -/
noncomputable section
namespace HelpedWhiteout.Keys
open Common Common.Hop Classical Finset Function Plan
open scoped ENNReal
variable {G : Setting} {Z α τ : Type} {V : Z → Type}

/-! ## The layer -/
abbrev Ends (G : Setting) := Party G × Party G
abbrev may (e : Ends G) (x : Cell G) : Prop := x.ends = e
abbrev Boxed (G : Setting) := Keyed.Call Key (may (G := G))
abbrev Replies (G : Setting) := Keyed.Call.Reply (N := Key) Cell.Ans (may (G := G))
abbrev Above (G : Setting) := Prog (Boxed G ⊕ Point G) (Two (Replies G) Point.Ans)
abbrev Held (G : Setting) := Keyed.Cell Key (Ends G) (Cell G)
abbrev Values (G : Setting) := Two (Point.Ans (G := G)) (Keyed.Cell.Ans (N := Key) (H := Ends G) (Cell.Ans (G := G)))
abbrev Below (G : Setting) := Prog (Point G ⊕ Held G) (Values G)
abbrev belowLaw (G : Setting) : (z : Point G ⊕ Held G) → PMF (Values G z) := laws Point.law (Keyed.Cell.law Cell.law)
instance (z : Point G ⊕ Held G) : Countable (Values G z) := by rcases z with z | _ | _ | _ <;> infer_instance
/-- The parties' own calls on a key go to the hidden name of the pair. -/
def ownBox : (y : Point G) → Above G y.Ans
  | .keyed _ x => call (Sum.inl (Keyed.Call.eval x.ends x rfl))
  | y => call (Sum.inr y)
def askBox : (y : Point G) → Above G y.Ans
  | .keyed k x => call (Sum.inl (Keyed.Call.ask k x))
  | y => call (Sum.inr y)
def showBox (e : Ends G) : Above G Key := call (Sum.inl (Keyed.Call.show e))
def boxHost : (x : Hook G) → Secrets G → Above G (x.Ans × Secrets G)
  | .ask y, s => (·, s) <$> askBox y
  | x, s => (real x s).via ownBox
/-- The pairs with a corrupt party. -/
def shown (G : Setting) : List (Ends G) := (univ.filter Known).toList
abbrev deal (G : Setting) : PMF (Input G × Secrets G) := unif _ >>= dealer
abbrev layer (G : Setting) : Layer (Input G) (Hook.Ans (G := G)) Bool Unit (Replies G) Bool :=
  ⟨Secrets G, Point G, Point.Ans, Point.law,
    fun _ => sample (deal G) >>= fun y => (fun key => ({ y.1 with key := key }, y.2)) <$> gather showBox (shown G), boxHost, fun b _ => pure b⟩
theorem ask_or (x : Hook G) : (∃ y, x = .ask y) ∨ ¬ Hook.isAsk x := by cases x <;> simp [Hook.isAsk]
theorem boxHost_other {x : Hook G} (h : ¬ Hook.isAsk x) (s) : boxHost x s = (real x s).via ownBox := by
  cases x <;> first | rfl | exact (h rfl).elim
theorem hiddenHost_other {x : Hook G} (h : ¬ Hook.isAsk x) (s) : hiddenHost x s = (real x s).via ownCall := by
  cases x <;> first | rfl | exact (h rfl).elim

/-! ## Gains pass through the layer -/
def isAsk : Boxed G → Bool | .ask .. => true | _ => false
theorem layer_gains {B : Input G → Code G Bool} {v : Gains} (hv : v.Bounds Hook.isAsk B) :
    (v.under (max · 1) 0).Bounds isAsk ((layer G).run B) := by
  have mine (p : Code G Bool) : ∀ s n, (layer G).Mine Hook.isAsk (onBelow isAsk) p s n := by
    induction p with
    | ret b => exact fun _ _ => trivial
    | draw q k ih => exact fun s n b _ => ih b s n
    | ask x k ih =>
      intro s n
      unfold Layer.Mine
      split_ifs with h
      · exact fun r => ih r s n
      · refine Law.spends_of_calls (k := 0) ?_ (Nat.zero_le _) fun r m _ => ih ..
        exact (congrArg (Law.Calls _ · 0) (boxHost_other h s)).mpr (free_via (fun y => by cases y <;> exact calls_call _ le_rfl) _)
  refine (passes _ _ _ _ _ _ _ _ (layer G) _ _ _ fun x s hx => ?_).1 ⟨⟨0, 0, 0, 0⟩⟩ B v 0 (fun _ y _ => ?_) hv
  · obtain ⟨y, rfl⟩ := (ask_or x).resolve_right (not_not.2 hx)
    refine ⟨askBox y, rfl, fun k => ?_⟩
    cases y <;> first | exact weigh_side _ (le_max_right ..) | exact weigh_below rfl (le_max_left ..)
  · exact Law.spends_of_calls (k := 0) (Law.calls_map.2 (free_gather (c := showBox) (fun _ => calls_call _ le_rfl) _)) le_rfl fun _ _ _ => mine ..

/-! ## The parties' code reads its keys in calls alone -/
def rekey (k : Ends G → Key) : (y : Point G) → Prog (Point G) Point.Ans y.Ans
  | .keyed _ x => call (Point.keyed (k x.ends) x)
  | y => call y
theorem real_key {x : Hook G} (h : ¬ Hook.isAsk x) (s : Secrets G) (k : Ends G → Key) :
    real x { s with key := k } = (fun r => (r.1, { r.2 with key := k })) <$> (real x s).via (rekey k) := by
  cases x with
  | ask y => exact (h rfl).elim
  | answer p i β rq sd =>
    simp only [real, challenged, Common.via_bind, Common.via_map, via_call, via_row, via_ite, via_challengeOf', Common.via_pure, rekey,
      _root_.map_bind]
    refine congrArg _ (funext fun o => ?_)
    rcases o with _ | ⟨ct, c⟩
    · rfl
    · simp only [via_ite, handsIn, Common.via_bind, via_row, via_call, Common.via_pure, rekey]
      split_ifs
      · simp only [_root_.map_bind, map_pure]
      · rfl
  | _ => simp only [real, lent, handsOut, Common.via_bind, Common.via_map, via_call, via_row, via_sample, Common.via_pure, rekey,
      _root_.map_bind, map_pure, Functor.map_map]

/-! ## The value of a run at fixed answers -/
def flat (own ask : (y : Point G) → y.Ans) : (x : Hook G) → Secrets G → PMF (x.Ans × Secrets G)
  | .ask y, s => .pure (ask y, s)
  | x, s => fixed own (real x s)
theorem flat_other {x : Hook G} (h : ¬ Hook.isAsk x) (own ask s) : flat own ask x s = fixed own (real x s) := by
  cases x <;> first | rfl | exact (h rfl).elim
/-- The chance of a true verdict, if own answers the parties and ask the caller. -/
def worth (own ask : (y : Point G) → y.Ans) (p : Code G Bool) (s : Secrets G) : ℝ≥0∞ := val (flat own ask) (fun b _ => indB b) p s
variable {own ask : (y : Point G) → y.Ans}
theorem vault_val {k : Ends G → Key} (ho : ∀ y, fixed ask (rekey k y) = .pure (own y)) (p : Code G Bool) (s : Secrets G) :
    val (fun x s => fixed ask (real x s)) (fun b _ => indB b) p { s with key := k } = worth own ask p s := by
  refine val_map (fun s : Secrets G => { s with key := k }) (fun x s => ?_) p s
  rcases ask_or x with ⟨y, rfl⟩ | h
  · exact (PMF.pure_map (fun r : y.Ans × Secrets G => (r.1, { r.2 with key := k })) (ask y, s)).symm
  · rw [real_key h, fixed_map, fixed_via _ ho, flat_other h]
theorem hidden_val {k : Ends G → Key} (g : (z : _) → Both G z) (ho : ∀ y, fixed g (ownCall y) = .pure (own y))
    (ha : ∀ y, fixed g (askCall k y) = .pure (ask y)) (p : Code G Bool) (s : Secrets G) :
    val (fun x s => fixed g (hiddenHost x s)) (fun b _ => indB b) p { s with key := k } = worth own ask p s := by
  refine val_map (fun s : Secrets G => { s with key := k }) (fun x s => ?_) p s
  rcases ask_or x with ⟨y, rfl⟩ | h
  · rw [hiddenHost, fixed_map, ha, flat, PMF.pure_map, PMF.pure_map]
  · rw [hiddenHost_other h, real_key h, Common.via_map, via_via, fixed_map, fixed_via _ (γ := own), flat_other h]
    intro y; rw [← ho]; cases y <;> exact congrArg _ (via_call ..)
variable (h : (x : Boxed G) → τ → Prog (Held G) (Keyed.Cell.Ans Cell.Ans) (Replies G x × τ))
theorem box_val (g : (z : _) → Values G z) {t : τ} (ho : ∀ y, fixed g ((ownBox y).serve (under _ h) t) = .pure (own y, t))
    (ha : ∀ y, fixed g ((askBox y).serve (under _ h) t) = .pure (ask y, t)) (p : Code G Bool) (s : Secrets G) :
    val (fun x s => fixed g (Law.nest boxHost (under _ h) x s)) (fun b _ => indB b) p (s, t) = worth own ask p s := by
  refine val_map (fun s : Secrets G => (s, t)) (fun x s => ?_) p s
  rcases ask_or x with ⟨y, rfl⟩ | n
  · rw [Law.nest, boxHost, serve_map, fixed_map, fixed_map, ha, flat, PMF.pure_map, PMF.pure_map, PMF.pure_map]
  · rw [Law.nest, boxHost_other n, fixed_map, fixed_through _ ho, flat_other n, PMF.map_comp]; rfl

/-! ## Whole runs -/
theorem pure_true (b : Bool) : (PMF.pure b : PMF Bool) true = indB b := by cases b <;> simp [indB]
theorem fixed_play {σ : Type} (g : (z : Z) → V z) (first : Prog Z V (Input G × σ)) (host : (x : Hook G) → σ → Prog Z V (x.Ans × σ))
    (B : Input G → Code G Bool) : fixed g (play first host (fun b _ => pure b) B) true =
      mean (fixed g first) fun y => val (fun x s => fixed g (host x s)) (fun b _ => indB b) (B y.1) y.2 := by
  rw [play, fixed_bind, bind_true]
  refine congrArg _ (funext fun y => (fixed_run g host (fun b _ => pure b) ..).trans ?_)
  simp only [fixed_pure, pure_true]
/-- The layer over a box, as one program. -/
def boxed (t : τ) (B : Input G → Code G Bool) : Below G Bool :=
  play ((fun r => (r.1.1, r.1.2, r.2)) <$> ((layer G).first ()).serve (under _ h) t) (Law.nest boxHost (under _ h)) (fun b _ => pure b) B
theorem box_chance (t : τ) (B : Input G → Code G Bool) : (box (Keyed.Cell.law Cell.law) t h fun _ => True).chance ((layer G).run B) =
    (lazy (belowLaw G) (boxed h t B) (fun _ => none) true).toReal := by
  rw [Hop.box, comp_on, chance_on]
  simp only [decide_true, Bool.and_true]; rfl
theorem fixed_boxed (g : (z : _) → Values G z) (t : τ) (B : Input G → Code G Bool) : fixed g (boxed h t B) true =
    mean (deal G) fun y => mean (fixed g ((gather showBox (shown G)).serve (under _ h) t)) fun r =>
      val (fun x s => fixed g (Law.nest boxHost (under _ h) x s)) (fun b _ => indB b) (B { y.1 with key := r.1 }) (y.2, r.2) := by
  have s : fixed g (sample (deal G) : Below G _) = deal G := PMF.bind_pure _
  rw [boxed, fixed_play]
  simp only [fixed_map, serve_seq, serve_sample, fixed_bind, serve_map, s, mean_map, mean_bind]
/-- The dealer's values with the keys key. -/
def rekeyed (key : Ends G → Key) (y : Input G × Secrets G) : Input G × Secrets G :=
  ({ y.1 with key := mask (shown G) key }, { y.2 with key := key })
theorem mask_shown (key : Ends G → Key) : mask (shown G) key = fun e => if Known e then key e else 0 :=
  funext fun e => by simp [mask, shown]
theorem deal_rekeyed (φ : Input G × Secrets G → ℝ≥0∞) :
    mean (deal G) φ = mean (unif _) fun key => mean (deal G) fun y => φ (rekeyed key y) := by
  rw [mean_comm]
  simp only [dealer, mean_bind', mean_pure', rekeyed, mask_shown, mean_const]
end HelpedWhiteout.Keys

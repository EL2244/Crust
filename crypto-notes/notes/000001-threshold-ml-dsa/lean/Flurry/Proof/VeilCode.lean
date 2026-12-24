import Flurry.Proof.VeilServe
import Flurry.Proof.PathsEarlyMove
import Common.MLDSA
import Common.OracleGames.Statement.Hide
import Common.Oracle
import Common.Prog
import Common.Basic
import Common.OracleGames.Proof.Relabel
import Common.OracleGames.Proof.Move
import Common.Dist
import Common.Tools.Mean
import Common.OracleGames.Proof.Mean
import Common.OracleGames.Proof.Law
import Common.Laws
/-! # The code that takes digests, pads and openings from the box of commitments, and one family of fixed oracles for both
sides -/
noncomputable section
open Common
namespace Flurry.Veiled
open Classical Finset Function
open scoped ENNReal
variable {G : Setting} {σ α β : Type}

abbrev Cell (G : Setting) : Label G → Type := fun _ => Dig × Cover
abbrev VeilCall (G : Setting) := Hide.Call (Box.Msg (Label G)) (Label G × Seed)
abbrev VeilReply (G : Setting) : VeilCall G → Type := Hide.Call.Reply (Box.Msg.Reply Seed (Cell G)) (Box.Ans Seed (Cell G))
abbrev Above (G : Setting) := Two (VeilReply G) (Plain G)
abbrev VeilProg (G : Setting) := Prog (VeilCall G ⊕ Bytes ⊕ Own G) (Above G)
abbrev Box (G : Setting) := Box.Box Seed (Cell G)
def toSide (z : Bytes ⊕ Own G) : VeilProg G (Plain G z) := call (Sum.inr z)
def closed (st : Label G) (n : ℕ) : VeilProg G (Dig × Cover) :=
  (fun r : Option (Dig × Cover) => r.getD 0) <$> call (Sum.inl (Hide.Call.send (Box.Msg.close st n)))
def shown (n : ℕ) : VeilProg G Seed :=
  (fun r : Option Seed => r.getD 0) <$> call (Sum.inl (Hide.Call.send (Box.Msg.reveal n)))
def shutBox (m : Mem G) (st : Label G) (x : Pair) (v : Cover) : Act (Mid G) (Above G) (Dig × Cover) := do
  let o ← up (closed st m.next)
  modify fun K => { K with fresh := o.1 :: K.fresh, x := update K.x m.next x }; pure (o.1, v + o.2)
def veilH : (x : GIn G) → VeilProg G x.Ans
  | .commit st sd => call (Sum.inl (Hide.Call.ask (st, sd)))
  | x => toSide (.inr (.g x))
variable (A : Mat)
/-- The code opened False, with digests, pads and openings from the box. -/
def veiling : Code G (Mid G) (Above G) := { (masked A).via toSide with
  g := fun x _ => veilH x
  offer := fun m grp i => do
    let x ← up (sample G.piece); let sent ← shutBox m (.piece grp i) x (ofPlain (image A x))
    pure (sent, padded G.T i 0 (← (pointsOf m grp i sent.1).via toSide))
  «open» := fun _ o k => do
    let sp ← up (shown o)
    modify fun K => (K.write False (.piece k.grp k.i) sp (k.ds k.i, k.body - ofPlain (image A (K.x o)))).piece o k (K.x o)
    pure sp
  commit := fun m k => do let x ← up (sample k.row.nonce); shutBox m (k.token k.i) x (tokenPad A k x)
  reveal := fun _ τ k a _ => do
    let sd ← up (shown τ)
    modify fun K => K.write False (k.token k.i) sd (a.cm, a.sw - tokenPad A k (K.x τ)); pure sd }

/-! ## The family of oracles -/
abbrev Joint (G : Setting) := (Label G × Seed) ⊕ Bytes ⊕ Own G
abbrev JointAns (G : Setting) : Joint G → Type := Two (Box.Ans Seed (Cell G)) (Plain G)
def jointLaw : (z : Joint G) → PMF (JointAns G z) | .inl _ => unif _ | .inr z => plainLaw z
instance (z : Joint G) : Countable (JointAns G z) := by rcases z with _ | _ | _ <;> infer_instance
def place : Bytes ⊕ Own G → Joint G | .inr (.g (.commit st sd)) => .inl (st, sd) | z => .inr z
def back : (z : Bytes ⊕ Own G) → JointAns G (place z) → Plain G z
  | .inr (.g (.commit ..)), v => v | .inr (.g (.key _)), v => v | .inr (.g (.turn _)), v => v
  | .inr (.g (.spin ..)), v => v | .inr (.g (.bind ..)), v => v | .inr (.g (.pair ..)), v => v
  | .inr (.pad ..), v => v | .inr (.hidden ..), v => v | .inl _, v => v
/-- The plain oracles that a fixed oracle of the family gives. G at a context and opening is a point of the box. -/
def under (g : (z : Joint G) → JointAns G z) : (z : Bytes ⊕ Own G) → Plain G z := fun z => back z (g (place z))
theorem place_injective : Injective (place (G := G)) := by
  rintro (_ | (_ | _ | _ | _ | _ | _) | _ | _) (_ | (_ | _ | _ | _ | _ | _) | _ | _) h <;> simp_all [place]
theorem chance_joint (p : Prog (Bytes ⊕ Own G) (Plain G) Prop) :
    chance p = lazy jointLaw (renamed place back p) (fun _ => none) True := by
  rw [chance, lazy_renamed place_injective ?_ p (fun _ => none) _ fun _ => rfl]
  rintro (_ | (_ | _ | _ | _ | _ | _) | _ | _) <;> exact PMF.map_id _
/-- The box beside the side oracles. -/
abbrev veilHost (n : ℕ) (late : Bool) :=
  Paths.beside (Z' := Bytes ⊕ Own G) (V' := Plain G) (Box.world (Y := Cell G) (Sd := Seed) (fun _ => unif _) n late)
def verdict (late : Bool) (r : Bool × Box G) : Prop := r.1 = true ∨ late = false ∧ ¬ r.2.shown.Nodup
theorem veil_joint (n : ℕ) (late : Bool) (P : VeilProg G Bool) :
    Box.chance (fun _ => unif _) n late (aside plainLaw P) =
      (lazy jointLaw (verdict late <$> P.serve (veilHost n late) .empty) (fun _ => none) True).toReal := by
  unfold Box.chance
  erw [Paths.serve_aside, Paths.aside_map]
  refine congrArg ENNReal.toReal (congrFun (congrArg _ ((Common.moved _ _ _ _ _ _ _ _ _ _).trans ?_)) _)
  congr 1 <;> funext z <;> cases z <;> rfl
theorem averaged_joint {p p' : Prog (Joint G) (JointAns G) Prop}
    (h : ∀ g, mean (Common.fixed g p) ind ≤ mean (Common.fixed g p') ind) :
    (lazy jointLaw p (fun _ => none) True).toReal ≤ (lazy jointLaw p' (fun _ => none) True).toReal := by
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  rw [← mean_ind_true, ← mean_ind_true]
  exact averaged _ _ _ _ jointLaw p p' ind ind h

/-! ## The code over the box -/
variable (g : (z : Joint G) → JointAns G z) (n : ℕ) (late : Bool)
theorem serve_side (p : Prog (Bytes ⊕ Own G) (Plain G) α) (B : Box G) :
    (p.via toSide).serve (veilHost n late) B = (·, B) <$> p.via (R' := JointAns G) fun z => call (Sum.inr z) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask z k ih => exact congrArg (Prog.ask (R := JointAns G) (Sum.inr z)) (funext ih)
theorem serve_ask (p : Label G × Seed) (B : Box G) : (veilH (.commit p.1 p.2)).serve (veilHost n late) B =
    (·, B) <$> (B.cells p).elim (call (R := JointAns G) (Sum.inl p)) pure := by
  show (Prog.via _ (Box.world _ n late (.ask p) B)).bind _ = _
  simp only [Box.world]
  cases B.cells p <;> rfl
theorem still : Unmoved (veilHost n late) (guard (veiling (G := G) A)) := by
  refine ⟨fun x _ B => ?_, fun y _ B => rfl⟩
  cases x with
  | commit st sd =>
    show (veilH (.commit st sd)).serve (veilHost n late) B = _ <$> _ <$> (veilH (.commit st sd)).serve (veilHost n late) B
    rw [serve_ask n late (st, sd)]; simp only [Functor.map_map]
  | _ => rfl
abbrev boxed : Code G (Mid G × Box G) (JointAns G) := (veiling A).serve (veilHost n late)
def goal (E : Event G) : Forgery G → Prop → Read → Mem G → Mid G → Prop := fun f ok _ m K => K.Good ∧ E f ok m
def boxGoal (E : Event G) : Forgery G → Prop → Read → Mem G → Mid G × Box G → Prop :=
  fun f ok x m s => goal E f ok x m s.1 ∨ late = false ∧ ¬ s.2.shown.Nodup
def player (E : Event G) (𝒜 : Attacker G) : Box.Player Seed (Cell G) Bool :=
  aside plainLaw ((fun p : Prop => decide p) <$> game (fun A => guard (veiling A)) (pure (.empty 0)) (goal E) 𝒜)
theorem mean_player (E : Event G) (𝒜 : Attacker G) :
    mean (Common.fixed g (verdict late <$> Prog.serve (veilHost n late) ((fun p : Prop => decide p) <$>
      game (fun A => guard (veiling A)) (pure (.empty 0)) (goal E) 𝒜) .empty)) ind =
    mean (Common.fixed g (game (fun A => guard (boxed A n late)) (pure (.empty 0, .empty)) (boxGoal late E) 𝒜)) ind := by
  rw [served_map, Functor.map_map, fx_map, mean_map]
  simp only [verdict, decide_eq_true_eq, ← guard_serve]
  exact serve_game (fun A => still A n late) g _ (goal E) (fun B => late = false ∧ ¬ B.shown.Nodup) 𝒜 _
theorem chance_le_veil (E : Event G) (𝒜 : Attacker G) (p : Prog (Bytes ⊕ Own G) (Plain G) Prop)
    (h : ∀ g, mean (Common.fixed (under g) p) ind ≤ mean (Common.fixed g
      (game (fun A => guard (boxed A n late)) (pure (.empty 0, .empty)) (boxGoal late E) 𝒜)) ind) :
    (chance p).toReal ≤ Box.chance (fun _ => unif _) n late (player E 𝒜) := by
  rw [chance_joint, player, veil_joint]
  exact averaged_joint fun g => by rw [Paths.fixed_renamed, mean_player]; exact h g
theorem veil_le_chance (E : Event G) (𝒜 : Attacker G) (p : Prog (Bytes ⊕ Own G) (Plain G) Prop)
    (h : ∀ g, mean (Common.fixed g (game (fun A => guard (boxed A n late)) (pure (.empty 0, .empty)) (boxGoal late E) 𝒜)) ind ≤
      mean (Common.fixed (under g) p) ind) :
    Box.chance (fun _ => unif _) n late (player E 𝒜) ≤ (chance p).toReal := by
  rw [chance_joint, player, veil_joint]
  exact averaged_joint fun g => by rw [Paths.fixed_renamed, mean_player]; exact h g

/-! ## The parts at a fixed oracle -/
def isHide : Bytes ⊕ Own G → Bool | .inr (.g (.commit ..)) => true | _ => false
theorem fixed_side {p : Prog (Bytes ⊕ Own G) (Plain G) α} (h : Law.Calls isHide p 0) :
    Common.fixed g (p.via (R' := JointAns G) fun z => call (Sum.inr z)) = Common.fixed (under g) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact Common.bind_congr_on fun b hb => ih b (h b hb)
  | ask z k ih =>
    have e : g (.inr z) = under g z := by
      have := h.1
      rcases z with _ | (_ | _ | _ | _ | _ | _) | _ | _ <;> first | rfl | cases this
    show Common.fixed g ((k (g (.inr z))).via _) = Common.fixed (under g) (k (under g z))
    rw [e]; exact ih _ (by simpa using h.2 _)
/-- An act that calls side oracles alone runs as on the plain oracles, and the box stays. -/
theorem run_side {p : Act σ (Plain G) α} (h : ACalls isHide p 0) (K : σ) (B : Box G) :
    Common.fixed g (((p.via toSide).serve (veilHost n late)).run (K, B)) =
      (Common.fixed (under g) (p.run K)).map fun r => (r.1, r.2, B) := by
  show Common.fixed g (_ <$> ((p.run K).via toSide).serve (veilHost n late) B) = _
  rw [serve_side, Functor.map_map, fx_map, fixed_side g (h K)]
theorem boxed_h (x : GIn G) (K : Mid G) (B : Box G) (K' : Kept G) (e : K'.cells = B.cells) :
    Common.fixed g ((boxed A n late).g x (K, B)) = Common.fixed (under g) (readWhole x K') := by
  cases x with
  | commit st sd =>
    show Common.fixed g (_ <$> (veilH _).serve _ B) = Common.fixed (under g) ((K'.cells (st, sd)).elim _ _)
    rw [serve_ask n late (st, sd), e]; cases B.cells (st, sd) <;> rfl
  | _ => rfl
theorem run_closed (st : Label G) {j : ℕ} (K : σ) {B : Box G} (h1 : B.next ≤ j) (h2 : j < n) :
    Common.fixed g (((up (closed st j) : Act σ _ _).serve (veilHost n late)).run (K, B)) = (unif Seed).bind fun sd =>
      (if late then unif (Dig × Cover) else .pure (g (.inl (st, sd)))).map fun v =>
        (some v, K, { B with next := j + 1, made := update B.made j (some ⟨st, sd, v⟩) }) := by
  show Common.fixed g (_ <$> (Prog.via _ (Box.world _ n late (.send (.close st j)) B)).bind _) = _
  simp only [Box.world]
  rw [if_pos ⟨h1, h2⟩]
  cases late
  · simp only [Bool.false_eq_true, if_false, PMF.pure_map]; rfl
  · simp only [if_true]; rfl
theorem run_shown {j : ℕ} (K : σ) {B : Box G} {st sd v} (h : B.made j = some ⟨st, sd, v⟩) :
    Common.fixed g (((up (shown j) : Act σ _ _).serve (veilHost n late)).run (K, B)) =
      (if late then unif Seed else .pure sd).map fun sd => (some sd, K, { B with
        made := update B.made j none, shown := (st, sd) :: B.shown
        cells := if late then update B.cells (st, sd) (some v) else B.cells }) := by
  show Common.fixed g (_ <$> (Prog.via _ (Box.world _ n late (.send (.reveal j)) B)).bind _) = _
  simp only [Box.world]
  rw [h]
  cases late
  · simp only [Bool.false_eq_true, if_false, PMF.pure_map]; rfl
  · simp only [if_true, Option.elim]; generalize unif Seed = l
    exact congrArg l.bind (funext fun sd => congrArg PMF.pure (by dsimp only [Option.getD]; congr!))
theorem serve_modify (e : σ → σ) {τ Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → τ → Prog Q' R' (R x × τ)) :
    (modify e : Act σ R PUnit).serve h = modify fun s => (e s.1, s.2) := rfl
theorem serve_sample (l : PMF α) {τ Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → τ → Prog Q' R' (R x × τ)) :
    (up (sample l) : Act σ R α).serve h = up (sample l) := rfl
end Flurry.Veiled

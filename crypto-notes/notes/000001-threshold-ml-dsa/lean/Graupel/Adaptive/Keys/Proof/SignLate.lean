import Graupel.Adaptive.Keys.Proof.SignLateTools
import Graupel.Adaptive.Keys.Proof.SignLock
import Graupel.Adaptive.Whole.Proof.SignLate
open Common.Hop
/-! # After influenced keys: unlock strings are hidden names, and the static simulator answers the lock -/
noncomputable section
namespace Graupel.Adaptive.After
open Classical Finset Function Common Graupel.Falls Graupel.Proof Graupel.Proof.Games Graupel.Proof.Sign
open Common.Hop.Key (avg_mono avg_add earlyCall lateCall shownAt)
open Common (Game onBelow)
open Graupel.Tamper (any late passing)
open scoped ENNReal
set_option maxRecDepth 8000
namespace Strings
export Graupel.IdealKeygen (sampled drawOn hostD late_on box_late late_live)
export Graupel.Falls.Signer (Caps Engine Handle Cells Rest Masks Low hosting forges closer quiet naming begun toKeys side joined beneath
  lower lowHost lowered recorded fitted target Joins Ready lazy_add mean_swap avg_push fixed_drawn lazy_drawn forges_eq set_forges)
open Locks (Now moved setAt calls_late)
variable {Δ τ : Type} (C : Caps) (E : Engine) (rel : Bool) (gamma : Δ → Pair → Gamma → PMF Gamma)

/-- The signer over the games on hidden names, which draws the holder at the change. -/
def onKeys := sampled (toKeys C E rel) Signer.Call.isOra any false (fun d (s : Now E) => moved gamma d s.1) fun _ k s => (k, s.2)
theorem keys_calls (B) (n : ℕ) (b : ∀ i, Law.Calls (fun _ => true) (B i) n) (i) :
    Law.Calls (· matches .ask ..) ((onKeys C E rel gamma).run B i) (0 + 1 * n + 0) := by
  have none {α : Type} (p : Prog Inner Sign.Inner.Ans α) (k) : Law.Calls (onBelow (· matches .ask ..)) (p.via side) k := by
    refine Law.calls_mono (Lock.calls_none (fun z => ?_) p) k.zero_le
    rcases z with (_ | _) | _
    exacts [⟨le_rfl, fun _ => trivial⟩, trivial, ⟨le_rfl, fun _ => trivial⟩]
  have all (τ) (l : List Party) : ∀ sd, Law.Calls (onBelow (· matches .ask ..)) (Signer.showAll τ l sd) 0 := by
    induction l with
    | nil => exact fun _ => trivial
    | cons j l ih => exact fun sd => ⟨le_rfl, fun _ => ih _⟩
  unfold onKeys
  refine calls_late (toKeys C E rel) (fun _ => calls_sample _) (fun x s => ?_) (fun _ _ => none ..)
    (fun _ _ => Law.calls_map.2 (calls_sample _)) b i
  rcases x with ((_ | _) | _) | _ | _ | x
  case ora.inl.hide => exact ⟨le_rfl, fun _ => trivial⟩
  case round =>
    refine Law.calls_map.2 (Law.calls_mono (n := 0) ?_ zero_le_one)
    rcases x with ⟨τ, H⟩ | ⟨τ, j⟩ | ⟨τ, l', S, H⟩ <;> simp only [Signer.keyed] <;> split
    · split
      · refine Law.calls_map.2 (calls_each (n := 0) fun j => ?_)
        split; exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
      · trivial
    · trivial
    · split; exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
    · trivial
    · split
      · refine Law.calls_map.2 ?_
        split; exacts [calls_add (m := 0) (all ..) fun _ => Law.calls_map.2 (calls_sample _), calls_sample _]
      · trivial
    · trivial
  all_goals exact none ..
variable (t : τ) (h : (x : Signer.Named) → τ → Prog (Keyed.Cell Key Handle Handle) (Keyed.Cell.Ans fun _ : Handle => Fine) (x.Reply × τ))
  (B : Sign.Given → Prog (Signer.Call Inner (Fin 8) ⊕ Δ) (Named (Signer.InReply C) Δ) Sign.Output)
/-- The run of a caller on this layer over a game on names with the host h. -/
def boxed : Prog Cells Signer.Cells.Ans Bool :=
  play ((fun y => (y.1, none, y.2)) <$> (fun y => (y.1, y.2, t)) <$> sample (begun E))
    (hostD (Law.nest (naming C E) (Hop.under Signer.Rest.Ans h)) Signer.Call.isOra any (fun d s => moved gamma d s.1.1)
      fun _ k s => ((k, s.1.2), s.2))
    (Tamper.lastL fun o s => ((forges (quiet C E s.1.1) s.1.1.pk rel o s.1.2).via side).serve (Hop.under Signer.Rest.Ans h) s.2 >>=
      fun r => pure r.1) B
theorem box_chance : (Hop.box (V := Keyed.Cell.Ans fun _ : Handle => Fine) (Keyed.Cell.law fun _ => unif Fine) t h fun _ => True).chance
    ((onKeys C E rel gamma).run B) = (lazy Sign.Inner.dist (Signer.drawn (boxed C E rel gamma t h B)) (fun _ => none) true).toReal := by
  rw [Hop.box, ← lazy_drawn]
  simp only [decide_true, Bool.and_true]
  exact (box_late (toKeys C E rel) _ _).trans (chance_on ..)
theorem fixed_box (G K U) : fixed (joined G K U) (boxed C E rel gamma t h B) true = avg (Two.Sign.holders E) fun k =>
    val (lateP Signer.Call.isOra any (fun x s => (beneath (joined G K U) h (naming C E x s.1) s.2).map fun r => (r.1.1, r.1.2, r.2))
        (fun d (s : Now E × τ) => moved gamma d s.1.1) fun _ k s => ((k, s.1.2), s.2))
      (finP fun o s => fixed G (forges (quiet C E s.1.1) s.1.1.pk rel o s.1.2) true) (B k.given)
      (none, (k, (.start, fun _ => none), .start), t) := by
  rw [boxed, fixed_drawOn, fixed_map, Labels.fixed_sample, Lock.avg_push, begun, Lock.avg_push]
  refine congrArg _ (funext fun y => congrArg₂ (fun a b => val (lateP _ _ a _ _) (finP b) _ _)
    (funext₂ fun x s => (fixed_map ..).trans (congrArg _ (Lock.fixed_serve ..))) (funext₂ fun o s => ?_))
  rw [fixed_bind, Lock.fixed_serve]
  refine (congrArg (fun p : PMF _ => p.bind _ true) (Signer.beneath_side ..)).trans ?_
  rw [PMF.bind_map, forges_eq, Signer.blind_forges]
  simp only [comp_def, fixed_pure]
  exact congrArg (· true) (PMF.bind_pure _)
omit t h
theorem set_on : Game.chance (setAt C E rel gamma true) B =
    (drawOn Sign.Inner.dist ((fun k => (k.given, k, (.start, fun _ => none), .start)) <$> sample (Two.Sign.holders E))
      (hosting C (code C E .set) (closer C E true) (·.pk)) (fun o s => forges (code C E .set s.1) s.1.pk rel o s.2)
      Signer.Call.isOra any (fun d (s : Now E) => moved gamma d s.1) fun _ k s => (k, s.2)).chance B := by
  refine late_on.trans ?_
  simp only [decide_true, Bool.and_true, id_map']; rfl
theorem early_run (G U k p) :
    val (lateP Signer.Call.isOra any (fun x s => fixed G (hosting C (code C E .set) (closer C E true) (·.pk) x s))
      (fun d (s : Now E) => moved gamma d s.1) fun _ k s => (k, s.2))
      (finP fun o s => fixed G (forges (code C E .set s.1) s.1.pk rel o s.2) true) p (none, k, (.start, fun _ => none), .start) ≤
    avg (unif (Handle → Key)) fun K =>
      val (lateP Signer.Call.isOra any (fun x s => (beneath (joined G K U) (earlyCall Eq) (naming C E x s.1) s.2).map fun r => (r.1.1, r.1.2, r.2))
        (fun d (s : Now E × Unit) => moved gamma d s.1.1) fun _ k s => ((k, s.1.2), s.2))
      (finP fun o s => fixed G (forges (quiet C E s.1.1) s.1.1.pk rel o s.1.2) true) p (none, (k, (.start, fun _ => none), .start), ()) := by
  have step := Signer.early_step (C := C) (E := E) G U
  have := late_le_mean (R := Signer.InReply C) Signer.Call.isOra any (μ := fun d (s : Now E) => moved gamma d s.1) (put := fun _ k s => (k, s.2))
    (μ' := fun d (s : Now E × Unit) => moved gamma d s.1.1) (put' := fun _ k s => ((k, s.1.2), s.2))
    (fin := fun o s => fixed G (forges (code C E .set s.1) s.1.pk rel o s.2) true)
    (fin' := fun o s => fixed G (forges (quiet C E s.1.1) s.1.1.pk rel o s.1.2) true) (unif (Handle → Key))
    (h := fun x s => fixed G (hosting C (code C E .set) (closer C E true) (·.pk) x s))
    (h' := fun K x s => (beneath (joined G K U) (earlyCall Eq) (naming C E x s.1) s.2).map fun r => (r.1.1, r.1.2, r.2))
    (fun s : Now E => ((s.1, s.2.1, s.2.2.bare), ())) (fun s => s.2.2.fit)
    (fun o s => by simp only [forges_eq, set_forges]; exact le_rfl) (fun x s F F' u => by dsimp only; exact step x s F F' u)
    (fun _ _ => ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩) p
    (k, (.start, fun _ => none), .start)
  exact this
theorem early_le : Game.chance (setAt C E rel gamma true) B ≤
    (Keyed.early (N := Key) Eq fun _ : Handle => unif Fine).chance ((onKeys C E rel gamma).run B) := by
  have e : Keyed.early (N := Key) Eq (fun _ : Handle => unif Fine) =
      Hop.box (Keyed.Cell.law fun _ => unif Fine) () (earlyCall Eq) fun _ => True := by unfold Keyed.early; congr 1
  rw [e, box_chance, set_on, drawOn, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ((lazy_add _ fun G => le_add_right ?_).trans_eq (add_zero _))
  rw [fixed_drawn, fixed_drawOn, fixed_map, Labels.fixed_sample, avg_push]
  simp only [fixed_box]
  refine (avg_const _ _).symm.trans_le (avg_mono _ fun U => ?_)
  rw [mean_swap]
  exact avg_mono _ fun k => early_run C E rel gamma G U k _

omit B
/-- The static game with the record, as a game on oracles that draws the holder at the change. -/
def lowGame : Game Sign.Given (Named Sign.InReply Δ) Sign.Output :=
  drawOn Sign.Inner.dist ((fun k => (k.given, (k, .start, fun _ => none), .start)) <$> sample (Two.Sign.holders E)) (lowHost C E)
    (fun o s => (code C E .hidden s.1.1).forges s.1.1.pk o (if rel then Release.read s else s.1.2)) Sign.Call.isOra any
    (fun d (s : Low E) => moved gamma d s.1.1) fun _ k s => ((k, s.1.2), s.2)
/-- The static game in which a shut lock shows nothing. -/
def shut : Game Sign.Given (Named Sign.InReply Δ) Sign.Output :=
  if rel then sampled (Release.tried C E .hidden) Sign.Call.isOra any false (fun d s => moved gamma d s.1.1) fun _ k s => ((k, s.1.2), s.2)
  else sampled (Two.Sign.tried C E .hidden) Sign.Call.isOra any false (fun d s => moved gamma d s.1) fun _ k s => (k, s.2)
theorem low_eq (X) : (lowGame C E rel gamma).chance X = (shut C E rel gamma).chance X := by
  cases rel
  · have e : Game.chance (sampled (Two.Sign.tried C E .hidden) Sign.Call.isOra any false (fun d s => moved gamma d s.1) fun _ k s => (k, s.2)) X =
        (drawOn Sign.Inner.dist ((fun k => (k.given, k, Sign.Tries.start, fun _ => none)) <$> sample (Two.Sign.holders E))
          (Sign.hosting C (code C E .hidden) (·.pk)) (fun o s => (code C E .hidden s.1).forges s.1.pk o s.2) Sign.Call.isOra any
          (fun d (s : Holder × Tries E.Block × Cover) => moved gamma d s.1) fun _ k s => (k, s.2)).chance X := by
      refine late_on.trans ?_
      simp only [decide_true, Bool.and_true, id_map']; rfl
    rw [shut, if_neg nofun, e, lowGame]
    refine Eq.symm (late_live Prod.fst (fun _ => True) (fun g => ?_) (fun g x t _ => ?_) (fun g o t => rfl)
      (fun _ _ _ n => (n trivial).elim) (fun _ _ _ n => (n trivial).elim) (fun _ _ _ n => (n trivial).elim) (fun _ _ => rfl)
      (fun _ _ _ => rfl) fun _ _ _ n => (n trivial).elim)
    · rw [fixed_map, fixed_map, PMF.map_comp]; rfl
    · rw [lowHost, Release.noting, fixed_map, PMF.map_comp]; exact (PMF.map_id _).symm
  · rw [shut, if_pos rfl, lowGame]
    refine Eq.symm (late_on.trans ?_)
    simp only [decide_true, Bool.and_true, id_map', if_true]; rfl
theorem only_late (x s) (o : Signer.Call.isOra x) : Tamper.Only Sign.Call.isOra ((Signer.late C E).host x s) := by
  rcases x with ((y | ⟨τ, j, sd⟩) | z) | x | x | x
  · exact ⟨rfl, fun _ => trivial⟩
  · simp only [Signer.late]
    split
    · split
      exacts [trivial, ⟨rfl, fun _ => trivial⟩]
    · exact ⟨rfl, fun _ => trivial⟩
  · exact ⟨rfl, fun _ => trivial⟩
  all_goals cases o
theorem late_run (G K k p) (n : ℕ) (b : Law.Calls (fun _ => true) p n) : avg (unif Masks) (fun U =>
    val (lateP Signer.Call.isOra any (fun x s => (beneath (joined G K U) (lateCall Eq) (naming C E x s.1) s.2).map fun r => (r.1.1, r.1.2, r.2))
        (fun d (s : Now E × List (Handle × Key)) => moved gamma d s.1.1) fun _ k s => ((k, s.1.2), s.2))
      (finP fun o s => fixed G (forges (quiet C E s.1.1) s.1.1.pk rel o s.1.2) true) p (none, (k, (.start, fun _ => none), .start), [])) ≤
    val (lateP Signer.Call.isOra any (fun x t => (lower C E G ((Signer.late C E).host x t.1) t.2).map fun r => (r.1.1, r.1.2, r.2))
        (fun d (t : Signer.Late × Low E) => moved gamma d t.2.1.1) fun _ k t => (t.1, (k, t.2.1.2), t.2.2))
      (finP fun o t => fixed G ((code C E .hidden t.2.1.1).forges t.2.1.1.pk o (if rel then Release.read t.2 else t.2.1.2)) true) p
      (none, ⟨fun _ => false, fun _ => none, fun _ _ => none, fun _ => ∅, fun _ => false, 0⟩, (k, .start, fun _ => none), .start) +
      n * (2 ^ 960)⁻¹ := by
  have step := Signer.late_step (C := C) (E := E) G K
  have main := mean_le_late (R := Signer.InReply C) Signer.Call.isOra any
    (μ := fun d (s : Now E × List (Handle × Key)) => moved gamma d s.1.1) (put := fun _ k s => ((k, s.1.2), s.2))
    (μ' := fun d (t : Signer.Late × Low E) => moved gamma d t.2.1.1) (put' := fun _ k t => (t.1, (k, t.2.1.2), t.2.2))
    (fin := fun o s => fixed G (forges (quiet C E s.1.1) s.1.1.pk rel o s.1.2) true)
    (fin' := fun o t => fixed G ((code C E .hidden t.2.1.1).forges t.2.1.1.pk o (if rel then Release.read t.2 else t.2.1.2)) true)
    (unif Masks)
    (h := fun U x s => (beneath (joined G K U) (lateCall Eq) (naming C E x s.1) s.2).map fun r => (r.1.1, r.1.2, r.2))
    (h' := fun x t => (lower C E G ((Signer.late C E).host x t.1) t.2).map fun r => (r.1.1, r.1.2, r.2))
    Joins (fun s t d => fitted (target s.1.2.1.1) t.1 d) (2 ^ 960)⁻¹ (fun _ _ => PMF.coe_le_one ..)
    (fun o s t d j => by rw [j.1]; cases rel <;> exact le_rfl)
    (fun x s t d F F' j one u => by exact step x s t d F F' j one u)
    (fun c s ⟨L, _⟩ d ⟨e, tr, g⟩ => by cases e; exact ⟨rfl, fun _ => ⟨⟨rfl, tr, g⟩, rfl⟩⟩) p n ((k, (.start, fun _ => none), .start), [])
    (⟨fun _ => false, fun _ => none, fun _ _ => none, fun _ => ∅, fun _ => false, 0⟩, (k, .start, fun _ => none), .start) 0 b
    ⟨rfl, ⟨by simp [Ready, Sign.Tries.start], fun _ => rfl, rfl, rfl, fun _ n => (n rfl).elim, nofun, fun _ => .inl fun _ n => (n rfl).elim⟩,
      by simp, nofun, fun _ _ _ => rfl⟩
  refine le_of_eq_of_le (congrArg _ (funext fun U => ?_)) main
  refine congrArg (fun a => val (lateP _ _ a _ _) _ _ _) (funext₂ fun x s => congrArg _ (Signer.late_diagonal G K ?_ ..))
  exact fun _ => rfl
theorem late_le (B) (n : ℕ) (b : ∀ i, Law.Calls (fun _ => true) (B i) n) :
    (Keyed.late (N := Key) Eq fun _ : Handle => unif Fine).chance ((onKeys C E rel gamma).run B) ≤ (shut C E rel gamma).chance
      ((passing (Signer.late C E) Signer.Call.isOra any none (id : Δ → Δ) fun _ s => pure s).run B) + n / 2 ^ 960 := by
  have e : Keyed.late (N := Key) Eq (fun _ : Handle => unif Fine) =
      Hop.box (Keyed.Cell.law fun _ => unif Fine) [] (lateCall Eq) fun _ => True := by
    unfold Keyed.late; congr 1; funext c s
    rcases c with ⟨n, x⟩ | _ | h
    · simp only [lateCall, shownAt]; split <;> simp only [*] <;> rfl
    · rfl
    · rfl
  rw [e, box_chance, ← low_eq, lowGame]
  refine le_of_le_of_eq ?_ (congrArg (· + _) ((bare_pass (fun e => e.elim) (Signer.late C E).first (Signer.late C E).host
    (Signer.late C E).last _ _ (fun _ => trivial) (only_late C E) B).trans (chance_on ..)).symm)
  rw [show (n / 2 ^ 960 : ℝ) = (n * (2 ^ 960)⁻¹ : ℝ≥0∞).toReal by simp [div_eq_mul_inv]]
  refine toReal_le_add (PMF.apply_ne_top _ _) (by finiteness) (lazy_add _ fun G => ?_)
  rw [fixed_drawn, mean_swap, fixed_drawOn]
  refine mean_le _ fun K _ => ?_
  simp only [fixed_box]
  rw [mean_swap]
  refine ((avg_mono _ fun k => ?_).trans_eq (avg_add _ _ fun _ => n * (2 ^ 960)⁻¹)).trans_eq
    (congrArg₂ _ (avg_push ..).symm (avg_const ..))
  refine (late_run C E rel gamma G K k _ n (b _)).trans_eq (congrArg (fun a => val (lateP _ _ a _ _) _ _ _ + _) (funext₂ fun x t => ?_))
  exact ((fixed_map ..).trans (congrArg _ (Lock.fixed_serve ..))).symm
set_option exponentiation.threshold 1000 in
theorem hides (B) (n : ℕ) (b : ∀ i, Law.Calls (fun _ => true) (B i) n) : Game.chance (setAt C E rel gamma true) B ≤ (shut C E rel gamma).chance
    ((passing (Signer.late C E) Signer.Call.isOra any none (id : Δ → Δ) fun _ s => pure s).run B) + (n / 2 ^ 256 + n / 2 ^ 960) := by
  have near := keysApart Key Handle Handle (fun _ => Fine) Eq (fun _ => unif Fine) ((onKeys C E rel gamma).run B) (Gains.counted n)
    (fun _ _ _ a b => a.trans b.symm) ((Pass.meets _ _ _ _ _).1 _ _ fun i => by
      convert keys_calls C E rel gamma B n b i using 2 with x
      · cases x <;> rfl
      · omega)
  have card : (Fintype.card Key : ℝ) = 2 ^ 256 := by
    rw [Fintype.card_pi]; norm_num
  simp only [Gains.counted, card, Nat.cast_one, one_mul, Nat.cast_zero, add_zero] at near
  have a := Signer.near_le near (Hop.chance_nonneg ..) (add_nonneg (Hop.chance_nonneg ..) (by positivity))
  have c := early_le C E rel gamma B
  have d := late_le C E rel gamma B n b
  rw [mul_one_div] at a
  linarith
end Strings
theorem hop10 : Hop10 := fun _ D rel B n b => Strings.hides caps engine rel D.gamma B n b
end Graupel.Adaptive.After

import Graupel.Adaptive.Quantum.Proof.StrongAfter.SignBase
open Common.Hop
/-! # After influenced keys, with the record of picked points: unlock strings are drawn when they are shown -/
noncomputable section
namespace Graupel.Falls.Signer.Pointed.Shifted
open Classical Finset Function Common Graupel.Adaptive Graupel.Proof Graupel.Proof.Games Graupel.Proof.Sign
open Graupel.Adaptive.After.Strings (lateP finP fixed_drawOn late_le_mean mean_le_moved bare_pass only_late)
open Graupel.Adaptive.Strong (next pointed)
open Graupel.Falls.Signer.Steady (past past_layer someHolder late_sent isAsk profile_keys)
open Graupel.IdealKeygen (sampled drawOn hostD late_on box_late late_live)
open Graupel.Release.Marks (Points via_ending)
open Graupel.Lock (with_map with_call)
open Graupel.Tamper (any passing)
open Common.Hop.Key (avg_add earlyCall lateCall shownAt avg_mono)
open Common (Game Gains Sends onBelow)
open scoped ENNReal
set_option maxRecDepth 8000
variable {Δ τ : Type} (mv : Δ → Holder → PMF Holder) (C : Caps) (E : Engine)

/-- The state of the signer with its record. -/
abbrev Now := State Holder E.Block Cover × Points
/-- The game on set values, and the signer over the games on hidden names. Both draw the holder at the change. -/
def setAt := sampled (tried C E .set true) Call.isOra any false (fun d (s : Now E) => mv d s.1.1) fun _ k s => ((k, s.1.2), s.2)
def onKeys := sampled (toKeys C E) Call.isOra any false (fun d (s : Now E) => mv d s.1.1) fun _ k s => ((k, s.1.2), s.2)
section
variable (t : τ) (h : (x : Named) → τ → Prog (Keyed.Cell Key Handle Handle) (Keyed.Cell.Ans fun _ : Handle => Fine) (x.Reply × τ))
  (B : Given → Prog (Call Inner (Fin 8) ⊕ Δ) (Tamper.Named (InReply C) Δ) Output)
/-- The run of a caller on this layer over a game on names with the host h. -/
def boxedAt : Prog Cells Cells.Ans Bool :=
  play ((fun y => (y.1, none, y.2)) <$> (fun y => (y.1, (y.2, Points.start), t)) <$> sample (begun E))
    (hostD (Law.nest (named C E) (Hop.under Rest.Ans h)) Call.isOra any (fun d s => mv d s.1.1.1) fun _ k s => (((k, s.1.1.2), s.1.2), s.2))
    (Tamper.lastL fun o s => ((ending (quiet C E) (·.pk) o s.1).via side).serve (Hop.under Rest.Ans h) s.2 >>= fun r => pure r.1) B
theorem box_chance : (Hop.box (V := Keyed.Cell.Ans fun _ : Handle => Fine) (Keyed.Cell.law fun _ => unif Fine) t h fun _ => True).chance
    ((onKeys mv C E).run B) = (lazy Sign.Inner.dist (Signer.drawn (boxedAt mv C E t h B)) (fun _ => none) true).toReal := by
  rw [Hop.box, ← lazy_drawn]
  simp only [decide_true, Bool.and_true]
  exact (box_late (toKeys C E) _ _).trans (chance_on ..)
theorem fixed_box (G K U) : fixed (joined G K U) (boxedAt mv C E t h B) true = avg (holders E) fun k =>
    val (lateP Call.isOra any (fun x s => (beneath (joined G K U) h (named C E x s.1) s.2).map fun r => (r.1.1, r.1.2, r.2))
        (fun d (s : Now E × τ) => mv d s.1.1.1) fun _ k s => (((k, s.1.1.2), s.1.2), s.2))
      (finP fun o s => fixed G (ending (quiet C E) (·.pk) o s.1) true) (B k.given) (none, ((k, (.start, fun _ => none), .start), .start), t) := by
  rw [boxedAt, fixed_drawOn, fixed_map, Labels.fixed_sample, Lock.avg_push, begun, Lock.avg_push]
  refine congrArg _ (funext fun y => congrArg₂ (fun a b => val (lateP _ _ a _ _) (finP b) _ _)
    (funext₂ fun x s => (fixed_map ..).trans (congrArg _ (Lock.fixed_serve ..))) (funext₂ fun o s => ?_))
  rw [fixed_bind, Lock.fixed_serve]
  refine (congrArg (fun p : PMF _ => p.bind _ true) (beneath_side ..)).trans ?_
  rw [PMF.bind_map, ← fixed_blank, via_ending, routed_quiet]
  simp only [comp_def, fixed_pure]
  exact congrArg (· true) (PMF.bind_pure _)
end
theorem early_run (G U k p) :
    val (lateP Call.isOra any (fun x s => fixed G (keeping C (code C E .set) (closer C E true) (·.pk) x s))
      (fun d (s : Now E) => mv d s.1.1) fun _ k s => ((k, s.1.2), s.2))
      (finP fun o s => fixed G (ending (code C E .set) (·.pk) o s) true) p (none, (k, (.start, fun _ => none), .start), .start) ≤
    avg (unif (Handle → Key)) fun K =>
      val (lateP Call.isOra any (fun x s => (beneath (joined G K U) (earlyCall Eq) (named C E x s.1) s.2).map fun r => (r.1.1, r.1.2, r.2))
        (fun d (s : Now E × Unit) => mv d s.1.1.1) fun _ k s => (((k, s.1.1.2), s.1.2), s.2))
      (finP fun o s => fixed G (ending (quiet C E) (·.pk) o s.1) true) p (none, ((k, (.start, fun _ => none), .start), .start), ()) := by
  have step (x) (s : Now E) (F : InReply C x × Now E → ℝ≥0∞) (F' : (Handle → Key) → InReply C x × Now E × Unit → ℝ≥0∞)
      (h : ∀ r s', F (r, s') ≤ avg (unif (Handle → Key)) fun K => F' (s'.1.2.2.fit K) (r, ((s'.1.1, s'.1.2.1, s'.1.2.2.bare), s'.2), ())) :
      avg (fixed G (keeping C (code C E .set) (closer C E true) (·.pk) x s)) F ≤ avg (unif (Handle → Key)) fun K =>
        avg ((beneath (joined G (s.1.2.2.fit K) U) (earlyCall Eq) (named C E x ((s.1.1, s.1.2.1, s.1.2.2.bare), s.2)) ()).map
          fun r => (r.1.1, r.1.2, r.2)) (F' (s.1.2.2.fit K)) := by
    have := early_step G U x s.1 (fun r => F (r.1, r.2, next s.2 s.1.1.pk.A s.1.2.1.1 r.2.2.1.1 x r.1))
      (fun K r => F' K (r.1, (r.2.1, next s.2 s.1.1.pk.A s.1.2.1.1 r.2.1.2.1.1 x r.1), r.2.2)) fun r s' => h r (s', _)
    simp only [keeping, named, fixed_map, with_map, avg_push] at this ⊢
    exact this
  have := late_le_mean (R := InReply C) Call.isOra any (μ := fun d (s : Now E) => mv d s.1.1) (put := fun _ k s => ((k, s.1.2), s.2))
    (μ' := fun d (s : Now E × Unit) => mv d s.1.1.1) (put' := fun _ k s => (((k, s.1.1.2), s.1.2), s.2))
    (fin := fun o s => fixed G (ending (code C E .set) (·.pk) o s) true)
    (fin' := fun o s => fixed G (ending (quiet C E) (·.pk) o s.1) true) (unif (Handle → Key))
    (h := fun x s => fixed G (keeping C (code C E .set) (closer C E true) (·.pk) x s))
    (h' := fun K x s => (beneath (joined G K U) (earlyCall Eq) (named C E x s.1) s.2).map fun r => (r.1.1, r.1.2, r.2))
    (fun s : Now E => (((s.1.1, s.1.2.1, s.1.2.2.bare), s.2), ())) (fun s => s.1.2.2.fit) (fun o s => le_rfl)
    (fun x s F F' u => by dsimp only; exact step x s F F' u)
    (fun _ _ => ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩) p ((k, (.start, fun _ => none), .start), .start)
  exact this
theorem early_le (B) : Game.chance (setAt mv C E) B ≤
    (Keyed.early (N := Key) Eq fun _ : Handle => unif Fine).chance ((onKeys mv C E).run B) := by
  have e : Keyed.early (N := Key) Eq (fun _ : Handle => unif Fine) =
      Hop.box (Keyed.Cell.law fun _ => unif Fine) () (earlyCall Eq) fun _ => True := by unfold Keyed.early; congr 1
  have set : Game.chance (setAt mv C E) B = (drawOn Sign.Inner.dist
      ((fun k => (k.given, (k, (.start, fun _ => none), .start), .start)) <$> sample (holders E)) (keeping C (code C E .set) (closer C E true) (·.pk))
      (ending (code C E .set) (·.pk)) Call.isOra any (fun d (s : Now E) => mv d s.1.1) fun _ k s => ((k, s.1.2), s.2)).chance B := by
    refine late_on.trans ?_
    simp only [decide_true, Bool.and_true, id_map']; rfl
  rw [e, box_chance, set, drawOn, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ((lazy_add _ fun G => le_add_right ?_).trans_eq (add_zero _))
  rw [fixed_drawn, fixed_drawOn, fixed_map, Labels.fixed_sample, avg_push]
  simp only [fixed_box]
  refine (avg_const _ _).symm.trans_le (avg_mono _ fun U => ?_)
  rw [mean_swap]
  exact avg_mono _ fun k => early_run mv C E G U k _

/-! ## The static game with both records -/
def twiceAt : Game Given (Tamper.Named Sign.InReply Δ) Output :=
  drawOn Sign.Inner.dist ((fun k => (k.given, ((k, .start, fun _ => none), .start), .start)) <$> sample (holders E)) (both C E)
    (fun o s => Release.Marks.ending (code C E .hidden) (·.pk) o (s.1.1, s.2)) Sign.Call.isOra any
    (fun d (s : Low E × Points) => mv d s.1.1.1) fun _ k s => (((k, s.1.1.2), s.1.2), s.2)
/-- The static game in which a shut lock shows nothing. -/
def shut := sampled (Release.Marks.tried C E .hidden) Sign.Call.isOra any false (fun d s => mv d s.1.1) fun _ k s => ((k, s.1.2), s.2)
theorem twice_eq (X) : (twiceAt mv C E).chance X = Game.chance (shut mv C E) X := by
  refine Eq.symm (late_on.trans (late_live (fun s : Low E × Points => (s.1.1, s.2)) (fun _ => True) (fun g => ?_) (fun g x t _ => ?_)
    (fun g o t => ?_) (fun _ _ _ n => (n trivial).elim) (fun _ _ _ n => (n trivial).elim) (fun _ _ _ n => (n trivial).elim) (fun _ _ => rfl)
    (fun _ _ _ => rfl) fun _ _ _ n => (n trivial).elim))
  · rw [fixed_map, fixed_map, PMF.map_comp]; rfl
  · rw [both, lowHost, Release.noting, Release.Marks.noting, fixed_map, fixed_map, fixed_map, PMF.map_comp, PMF.map_comp]; rfl
  · simp only [decide_true, Bool.and_true, id_map']
theorem sent_run (G K k p) (n : ℕ) (b : Law.Calls (!onBelow Call.isOra ·) p n) : avg (unif Masks) (fun U =>
    val (lateP Call.isOra any (fun x s => (beneath (joined G K U) (lateCall Eq) (named C E x s.1) s.2).map fun r => (r.1.1, r.1.2, r.2))
        (fun d (s : Now E × List (Handle × Key)) => mv d s.1.1.1) fun _ k s => (((k, s.1.1.2), s.1.2), s.2))
      (finP fun o s => fixed G (ending (quiet C E) (·.pk) o s.1) true) p (none, ((k, (.start, fun _ => none), .start), .start), [])) ≤
    val (lateP Call.isOra any (fun x t => (lowest C E G ((late C E).host x t.1) t.2).map fun r => (r.1.1, r.1.2, r.2))
        (fun d (t : Late × Low E × Points) => mv d t.2.1.1.1) fun _ k t => (t.1, ((k, t.2.1.1.2), t.2.1.2), t.2.2))
      (finP fun o t => fixed G (Release.Marks.ending (code C E .hidden) (·.pk) o (t.2.1.1, t.2.2)) true) p
      (none, ⟨fun _ => false, fun _ => none, fun _ _ => none, fun _ => ∅, fun _ => false, 0⟩, ((k, .start, fun _ => none), .start), .start) +
      n * (2 ^ 960)⁻¹ := by
  refine le_of_eq_of_le (congrArg _ (funext fun U => ?_)) (mean_le_moved (R := InReply C) Call.isOra any
    (μ := fun d (s : Now E × List (Handle × Key)) => mv d s.1.1.1) (put := fun _ k s => (((k, s.1.1.2), s.1.2), s.2))
    (μ' := fun d (t : Late × Low E × Points) => mv d t.2.1.1.1) (put' := fun _ k t => (t.1, ((k, t.2.1.1.2), t.2.1.2), t.2.2))
    (fin := fun o s => fixed G (ending (quiet C E) (·.pk) o s.1) true)
    (fin' := fun o t => fixed G (Release.Marks.ending (code C E .hidden) (·.pk) o (t.2.1.1, t.2.2)) true) (unif Masks)
    (h := fun U x s => (beneath (joined G K U) (lateCall Eq) (named C E x s.1) s.2).map fun r => (r.1.1, r.1.2, r.2))
    (h' := fun x t => (lowest C E G ((late C E).host x t.1) t.2).map fun r => (r.1.1, r.1.2, r.2))
    (fun s t d => Joins (s.1.1, s.2) (t.1, t.2.1) d ∧ s.1.2 = t.2.2) (fun s t d => fitted (target s.1.1.2.1.1) t.1 d) (2 ^ 960)⁻¹
    (fun _ _ => PMF.coe_le_one ..) ?_ ?_ ?_ p n (((k, (.start, fun _ => none), .start), .start), [])
    (⟨fun _ => false, fun _ => none, fun _ _ => none, fun _ => ∅, fun _ => false, 0⟩, ((k, .start, fun _ => none), .start), .start) 0 b
    ⟨⟨rfl, ⟨by simp [Ready, Sign.Tries.start], fun _ => rfl, rfl, rfl, fun _ n => (n rfl).elim, nofun, fun _ => .inl fun _ n => (n rfl).elim⟩,
      by simp, nofun, fun _ _ _ => rfl⟩, rfl⟩)
  · refine congrArg (fun a => val (lateP _ _ a _ _) _ _ _) (funext₂ fun x s => congrArg _ (late_diagonal G K ?_ ..))
    exact fun _ => rfl
  · rintro o ⟨⟨s, p⟩, l⟩ ⟨L, _, _⟩ d ⟨⟨rfl, -⟩, rfl⟩
    exact le_rfl
  · rintro x ⟨⟨s, p⟩, l⟩ ⟨L, u, _⟩ d F F' ⟨j, rfl⟩ one h
    have := late_sent G K x (s, l) (L, u) d (fun U r => F U (r.1, (r.2.1, aloft p s r.2.1 x r.1), r.2.2))
      (fun r => F' (r.1, r.2.1, r.2.2, under p L u r.2.2.1.2.1 x r.1)) j (fun _ _ => one ..)
      fun r s' t' d' j' => h r ((s'.1, _), s'.2) (t'.1, t'.2, _) d' ⟨j', aloft_under j j' p x r⟩
    simp only [named_aloft x s p fun τ l => j.2.1.ready τ (j.2.1.after τ l), with_map, avg_push] at this ⊢
    rw [lowest_late G x L u p, avg_push]
    exact this
  · rintro c ⟨⟨s, p⟩, l⟩ ⟨L, _, _⟩ d ⟨⟨rfl, tr, g⟩, rfl⟩
    exact ⟨rfl, fun _ => ⟨⟨⟨rfl, tr, g⟩, rfl⟩, rfl⟩⟩
theorem sent_le (B) (n : ℕ) (b : Sends (onBelow Call.isOra) B n) :
    (Keyed.late (N := Key) Eq fun _ : Handle => unif Fine).chance ((onKeys mv C E).run B) ≤ Game.chance (shut mv C E)
      ((passing (late C E) Call.isOra any none (id : Δ → Δ) fun _ s => pure s).run B) + n / 2 ^ 960 := by
  have e : Keyed.late (N := Key) Eq (fun _ : Handle => unif Fine) =
      Hop.box (Keyed.Cell.law fun _ => unif Fine) [] (lateCall Eq) fun _ => True := by
    unfold Keyed.late; congr 1; funext c s
    rcases c with ⟨n, x⟩ | _ | h
    · simp only [lateCall, shownAt]; split <;> simp only [*] <;> rfl
    · rfl
    · rfl
  rw [e, box_chance, ← twice_eq, twiceAt]
  refine le_of_le_of_eq ?_ (congrArg (· + _) ((bare_pass (fun e => e.elim) (late C E).first (late C E).host
    (late C E).last _ _ (fun _ => trivial) (only_late C E) B).trans (chance_on ..)).symm)
  rw [show (n / 2 ^ 960 : ℝ) = (n * (2 ^ 960)⁻¹ : ℝ≥0∞).toReal by simp [div_eq_mul_inv]]
  refine toReal_le_add (PMF.apply_ne_top _ _) (by finiteness) (lazy_add _ fun G => ?_)
  rw [fixed_drawn, mean_swap, fixed_drawOn]
  refine mean_le _ fun K _ => ?_
  simp only [fixed_box]
  rw [mean_swap]
  refine ((avg_mono _ fun k => ?_).trans_eq (avg_add _ _ fun _ => n * (2 ^ 960)⁻¹)).trans_eq
    (congrArg₂ _ (avg_push ..).symm (avg_const ..))
  refine (sent_run mv C E G K k _ n (b _)).trans_eq (congrArg (fun a => val (lateP _ _ a _ _) _ _ _ + _) (funext₂ fun x t => ?_))
  exact ((fixed_map ..).trans (congrArg _ (Lock.fixed_serve ..))).symm
theorem own_keys {B n} (b : Sends (onBelow Call.isOra) B n) : (onKeys mv C E).Own (onBelow Call.isOra) (onBelow isAsk) B (0 + 0 * n + 0) := by
  have none {α : Type} (p : Prog Inner Sign.Inner.Ans α) : Law.Calls (onBelow isAsk) (p.via side) 0 := by
    refine Lock.calls_none (fun z => ?_) p
    rcases z with (_ | _) | _
    exacts [⟨le_rfl, fun _ => trivial⟩, trivial, ⟨le_rfl, fun _ => trivial⟩]
  have all (τ) (l : List Party) : ∀ sd, Law.Calls (onBelow isAsk) (showAll τ l sd) 0 := by
    induction l with
    | nil => exact fun _ => trivial
    | cons j l ih => exact fun sd => ⟨le_rfl, fun _ => ih _⟩
  unfold onKeys
  refine After.Steady.Low.own_moved (toKeys C E) (fun _ => Law.calls_map.2 (calls_sample _)) (fun x s hx => Law.calls_map.2 ?_)
    (fun _ _ => none ..) (fun _ _ => Law.calls_map.2 (calls_sample _)) b
  rcases x with _ | _ | _ | x
  · exact (hx rfl).elim
  · exact none ..
  · exact none ..
  refine Law.calls_map.2 ?_
  rcases x with ⟨τ, H⟩ | ⟨τ, j⟩ | ⟨τ, l', S, H⟩ <;> simp only [keyed] <;> split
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
set_option exponentiation.threshold 1000 in
theorem hop10 {B} {v : Gains} {m : ℕ} (g : (past v 0).Bounds (onBelow Call.isOra) B) (s : Sends (onBelow Call.isOra) B m) :
    Common.Near (Game.chance (setAt mv C E) B) (Game.chance (shut mv C E)
      ((passing (late C E) Call.isOra any none (id : Δ → Δ) fun _ s => pure s).run B)) (v.hideX 1 0 eSeed) (v.hideE 1 0 eSeed + m / 2 ^ 960) := by
  have near := keysApart Key Handle Handle (fun _ => Fine) Eq (fun _ => unif Fine) ((onKeys mv C E).run B) (past v 0)
    (fun _ _ _ a b => a.trans b.symm) (by
      convert past_layer (L := onKeys mv C E) (b := 0) (Tamper.profile_late (pointed_profile (profile_keys C E true)))
        (none, (someHolder E, (.start, fun _ => none), .start), .start) (own_keys mv C E s) g (by omega) using 2 with x
      cases x <;> rfl)
  have card : (Fintype.card Key : ℝ) = 2 ^ 256 := by
    rw [Fintype.card_pi]; norm_num
  simp only [Gains.under, card, max_self, mul_zero, add_zero] at near
  have d := sent_le mv C E B m s
  exact (Real.sqrt_le_sqrt (early_le mv C E B)).trans (chains.2.2.1 _ _ _ _ _ _ _ (by unfold eSeed; linarith) le_rfl near)
end Graupel.Falls.Signer.Pointed.Shifted

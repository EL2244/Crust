import Graupel.Adaptive.Quantum.Proof.After.SignGains
open Common.Hop
/-! # After influenced keys, below the ideal signer, with gains: unlock strings are drawn when they are shown -/
noncomputable section
namespace Graupel.Adaptive.After.Strings
open Classical Finset Function Common Graupel.Falls Graupel.Proof Graupel.Proof.Games Graupel.Proof.Sign
open Common.Hop.Key (avg_mono avg_add lateCall shownAt)
open Common (Game Gains Sends onBelow)
open Graupel.Tamper (any passing profile_late)
open Graupel.Falls.Signer.Steady (past past_layer mean_le_sent late_sent isAsk profile_keys someHolder)
open Locks (Now moved setAt)
open scoped ENNReal
set_option maxRecDepth 8000

/-- A host that reads a fitted table, against a host with no table, where both take a change. Each message costs δ. -/
theorem mean_le_moved {Q α D σ τ β γ W : Type} {R : Q → Type} (o : Q → Bool) (no : (x : Q) → R x)
    {μ : D → σ → PMF β} {put : D → β → σ → σ} {μ' : D → τ → PMF β} {put' : D → β → τ → τ} {fin : α → σ → ℝ≥0∞} {fin' : α → τ → ℝ≥0∞}
    (w : PMF W) {h : W → (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)}
    (Rel : σ → τ → γ → Prop) (fit : σ → τ → γ → W → W) (δ : ℝ≥0∞) (one : ∀ a s, fin a s ≤ 1) (last : ∀ a s t d, Rel s t d → fin a s ≤ fin' a t)
    (step : ∀ x s t d (F : W → R x × σ → ℝ≥0∞) (F' : R x × τ → ℝ≥0∞), Rel s t d → (∀ U r, F U r ≤ 1) →
      (∀ r s' t' d', Rel s' t' d' → avg w (fun U => F (fit s' t' d' U) (r, s')) ≤ F' (r, t')) →
      avg w (fun U => avg (h (fit s t d U) x s) (F (fit s t d U))) ≤ avg (h' x t) F' + (!o x).toNat * δ)
    (moved : ∀ c s t d, Rel s t d → μ' c t = μ c s ∧ ∀ b, Rel (put c b s) (put' c b t) d ∧ fit (put c b s) (put' c b t) d = fit s t d)
    (p) (n : ℕ) (s t d) (few : Law.Calls (!onBelow o ·) p n) (r : Rel s t d) :
    avg w (fun U => val (lateP o no (h (fit s t d U)) μ put) (finP fin) p (none, s)) ≤
      val (lateP o no h' μ' put') (finP fin') p (none, t) + n * δ := by
  refine mean_le_sent (onBelow o) w (h := fun U => lateP o no (h U) μ put) (h' := lateP o no h' μ' put') (fin := finP fin) (fin' := finP fin')
    (fun (s : Option Bool × σ) (t : Option Bool × τ) d => s.1 = t.1 ∧ Rel s.2 t.2 d) (fun s t => fit s.2 t.2) δ
    (fun a s => ?_) (fun a s t d r => ?_) ?_ p n (none, s) (none, t) d few ⟨rfl, r⟩
  · unfold finP; split_ifs; exacts [one .., zero_le]
  · unfold finP; rw [← r.1]; split_ifs; exacts [last _ _ _ _ r.2, le_rfl]
  rintro (x | c) ⟨b, s⟩ ⟨_, t⟩ d F F' ⟨rfl, r⟩ top u <;> simp only [lateP] <;> split_ifs
  · simp only [avg_push]
    exact step x s t d (fun K r => F K (r.1, b, r.2)) (fun r => F' (r.1, b, r.2)) r (fun _ _ => top ..)
      fun y s' t' d' r' => u y (b, s') (b, t') d' ⟨rfl, r'⟩
  · simpa only [avg_pure] using le_add_right (u _ (b, s) (b, t) d ⟨rfl, r⟩)
  · simpa only [avg_pure] using le_add_right (u _ (b, s) (b, t) d ⟨rfl, r⟩)
  · simp only [avg_push, (moved c s t d r).1]
    rw [mean_swap]
    refine le_add_right (avg_mono _ fun y => le_of_eq_of_le ?_ (u _ (some true, put c y s) (some true, put' c y t) d
      ⟨rfl, ((moved c s t d r).2 y).1⟩))
    simp only [((moved c s t d r).2 y).2]
variable {Δ : Type} (C : Sign.Caps) (E : Two.Sign.Engine) (rel : Bool) (gamma : Δ → Pair → Gamma → PMF Gamma)
theorem sent_run (G K k p) (n : ℕ) (b : Law.Calls (!onBelow Signer.Call.isOra ·) p n) : avg (unif Masks) (fun U =>
    val (lateP Signer.Call.isOra any (fun x s => (beneath (joined G K U) (lateCall Eq) (naming C E x s.1) s.2).map fun r => (r.1.1, r.1.2, r.2))
        (fun d (s : Now E × List (Handle × Key)) => moved gamma d s.1.1) fun _ k s => ((k, s.1.2), s.2))
      (finP fun o s => fixed G (forges (quiet C E s.1.1) s.1.1.pk rel o s.1.2) true) p (none, (k, (.start, fun _ => none), .start), [])) ≤
    val (lateP Signer.Call.isOra any (fun x t => (lower C E G ((Signer.late C E).host x t.1) t.2).map fun r => (r.1.1, r.1.2, r.2))
        (fun d (t : Signer.Late × Low E) => moved gamma d t.2.1.1) fun _ k t => (t.1, (k, t.2.1.2), t.2.2))
      (finP fun o t => fixed G ((code C E .hidden t.2.1.1).forges t.2.1.1.pk o (if rel then Release.read t.2 else t.2.1.2)) true) p
      (none, ⟨fun _ => false, fun _ => none, fun _ _ => none, fun _ => ∅, fun _ => false, 0⟩, (k, .start, fun _ => none), .start) +
      n * (2 ^ 960)⁻¹ := by
  have step := late_sent (C := C) (E := E) G K
  have main := mean_le_moved (R := Signer.InReply C) Signer.Call.isOra any
    (μ := fun d (s : Now E × List (Handle × Key)) => moved gamma d s.1.1) (put := fun _ k s => ((k, s.1.2), s.2))
    (μ' := fun d (t : Signer.Late × Low E) => moved gamma d t.2.1.1) (put' := fun _ k t => (t.1, (k, t.2.1.2), t.2.2))
    (fin := fun o s => fixed G (forges (quiet C E s.1.1) s.1.1.pk rel o s.1.2) true)
    (fin' := fun o t => fixed G ((code C E .hidden t.2.1.1).forges t.2.1.1.pk o (if rel then Release.read t.2 else t.2.1.2)) true)
    (unif Masks)
    (h := fun U x s => (beneath (joined G K U) (lateCall Eq) (naming C E x s.1) s.2).map fun r => (r.1.1, r.1.2, r.2))
    (h' := fun x t => (lower C E G ((Signer.late C E).host x t.1) t.2).map fun r => (r.1.1, r.1.2, r.2))
    Signer.Joins (fun s t d => fitted (target s.1.2.1.1) t.1 d) (2 ^ 960)⁻¹ (fun _ _ => PMF.coe_le_one ..)
    (fun o s t d j => by rw [j.1]; cases rel <;> exact le_rfl)
    (fun x s t d F F' j one u => by exact step x s t d F F' j one u)
    (fun c s ⟨L, _⟩ d ⟨e, tr, g⟩ => by cases e; exact ⟨rfl, fun _ => ⟨⟨rfl, tr, g⟩, rfl⟩⟩) p n ((k, (.start, fun _ => none), .start), [])
    (⟨fun _ => false, fun _ => none, fun _ _ => none, fun _ => ∅, fun _ => false, 0⟩, (k, .start, fun _ => none), .start) 0 b
    ⟨rfl, ⟨by simp [Ready, Sign.Tries.start], fun _ => rfl, rfl, rfl, fun _ n => (n rfl).elim, nofun, fun _ => .inl fun _ n => (n rfl).elim⟩,
      by simp, nofun, fun _ _ _ => rfl⟩
  refine le_of_eq_of_le (congrArg _ (funext fun U => ?_)) main
  refine congrArg (fun a => val (lateP _ _ a _ _) _ _ _) (funext₂ fun x s => congrArg _ (Signer.late_diagonal G K ?_ ..))
  exact fun _ => rfl
theorem sent_le (B) (n : ℕ) (b : Sends (onBelow Signer.Call.isOra) B n) :
    (Keyed.late (N := Key) Eq fun _ : Handle => unif Sign.Fine).chance ((onKeys C E rel gamma).run B) ≤ (shut C E rel gamma).chance
      ((passing (Signer.late C E) Signer.Call.isOra any none (id : Δ → Δ) fun _ s => pure s).run B) + n / 2 ^ 960 := by
  have e : Keyed.late (N := Key) Eq (fun _ : Handle => unif Sign.Fine) =
      Hop.box (Keyed.Cell.law fun _ => unif Sign.Fine) [] (lateCall Eq) fun _ => True := by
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
  refine (sent_run C E rel gamma G K k _ n (b _)).trans_eq (congrArg (fun a => val (lateP _ _ a _ _) _ _ _ + _) (funext₂ fun x t => ?_))
  exact ((fixed_map ..).trans (congrArg _ (Lock.fixed_serve ..))).symm
theorem own_keys {B n} (b : Sends (onBelow Signer.Call.isOra) B n) :
    (onKeys C E rel gamma).Own (onBelow Signer.Call.isOra) (onBelow isAsk) B (0 + 0 * n + 0) := by
  have none {α : Type} (p : Prog Inner Sign.Inner.Ans α) : Law.Calls (onBelow isAsk) (p.via side) 0 := by
    refine Lock.calls_none (fun z => ?_) p
    rcases z with (_ | _) | _
    exacts [⟨le_rfl, fun _ => trivial⟩, trivial, ⟨le_rfl, fun _ => trivial⟩]
  have all (τ) (l : List Party) : ∀ sd, Law.Calls (onBelow isAsk) (Signer.showAll τ l sd) 0 := by
    induction l with
    | nil => exact fun _ => trivial
    | cons j l ih => exact fun sd => ⟨le_rfl, fun _ => ih _⟩
  unfold onKeys
  refine Steady.Low.own_moved (toKeys C E rel) (fun _ => calls_sample _) (fun x s hx => ?_) (fun _ _ => none ..)
    (fun _ _ => Law.calls_map.2 (calls_sample _)) b
  rcases x with _ | _ | _ | x
  · exact (hx rfl).elim
  · exact none ..
  · exact none ..
  refine Law.calls_map.2 ?_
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
set_option exponentiation.threshold 1000 in
theorem hides_near {B} {v : Gains} {m : ℕ} (g : (past v 0).Bounds (onBelow Signer.Call.isOra) B) (s : Sends (onBelow Signer.Call.isOra) B m) :
    Common.Near (Game.chance (setAt C E rel gamma true) B) ((shut C E rel gamma).chance
      ((passing (Signer.late C E) Signer.Call.isOra any none (id : Δ → Δ) fun _ s => pure s).run B)) (v.hideX 1 0 eSeed)
      (v.hideE 1 0 eSeed + m / 2 ^ 960) := by
  have near := keysApart Key Handle Handle (fun _ => Sign.Fine) Eq (fun _ => unif Sign.Fine) ((onKeys C E rel gamma).run B) (past v 0)
    (fun _ _ _ a b => a.trans b.symm) (by
      convert past_layer (L := onKeys C E rel gamma) (b := 0) (profile_late (profile_keys C E rel))
        (none, someHolder E, (.start, fun _ => none), .start) (own_keys C E rel gamma s) g (by omega) using 2 with x
      cases x <;> rfl)
  have card : (Fintype.card Key : ℝ) = 2 ^ 256 := by
    rw [Fintype.card_pi]; norm_num
  simp only [Gains.under, card, max_self, mul_zero, add_zero] at near
  have d := sent_le C E rel gamma B m s
  exact (Real.sqrt_le_sqrt (early_le C E rel gamma B)).trans (chains.2.2.1 _ _ _ _ _ _ _ (by unfold eSeed; linarith) le_rfl near)
end Graupel.Adaptive.After.Strings

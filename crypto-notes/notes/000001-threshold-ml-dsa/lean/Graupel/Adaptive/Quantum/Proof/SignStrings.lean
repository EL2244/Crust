import Graupel.Adaptive.Quantum.Proof.SignGains
open Common.Hop
/-! # Below the ideal signer, with gains: unlock strings are drawn when they are shown -/
noncomputable section
namespace Graupel.Falls.Signer.Steady
open Classical Finset Function Common Graupel.Adaptive Graupel.Proof Graupel.Proof.Games Graupel.Proof.Sign
open Graupel.Lock (Stage with_map with_call)
open Common.Hop.Key (avg_add lateCall shownAt avg_mono)
open Common (Gains Sends onBelow)
open scoped ENNReal
set_option maxRecDepth 8000

/-- A host that reads a table drawn from w and fitted to the states, against a host with no table. Each message costs δ,
and an oracle call costs nothing. -/
theorem mean_le_sent {Q α σ τ γ W : Type} {R : Q → Type} (o : Q → Bool) (w : PMF W) {h : W → (x : Q) → σ → PMF (R x × σ)}
    {h' : (x : Q) → τ → PMF (R x × τ)} {fin : α → σ → ℝ≥0∞} {fin' : α → τ → ℝ≥0∞} (Rel : σ → τ → γ → Prop)
    (fit : σ → τ → γ → W → W) (δ : ℝ≥0∞) (one : ∀ a s, fin a s ≤ 1) (last : ∀ a s t d, Rel s t d → fin a s ≤ fin' a t)
    (step : ∀ x s t d (F : W → R x × σ → ℝ≥0∞) (F' : R x × τ → ℝ≥0∞), Rel s t d → (∀ U r, F U r ≤ 1) →
      (∀ r s' t' d', Rel s' t' d' → avg w (fun U => F (fit s' t' d' U) (r, s')) ≤ F' (r, t')) →
      avg w (fun U => avg (h (fit s t d U) x s) (F (fit s t d U))) ≤ avg (h' x t) F' + (!o x).toNat * δ) (p : Prog Q R α) :
    ∀ (n : ℕ) s t d, Law.Calls (!o ·) p n → Rel s t d →
      avg w (fun U => val (h (fit s t d U)) fin p s) ≤ val h' fin' p t + n * δ := by
  induction p with
  | ret a => intro n s t d _ r; simp only [val_ret, avg_const]; exact le_add_right (last a s t d r)
  | draw q k ih =>
    intro n s t d c r; simp only [val_draw]
    rw [mean_swap, ← avg_const q (n * δ), ← avg_add]
    exact avg_le_avg fun b hb => ih b n s t d (c b hb) r
  | ask x k ih =>
    intro n s t d c r; simp only [val_ask]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' c.1
    refine (step x s t d (fun U r => val (h U) fin (k r.1) r.2) (fun r => val h' fin' (k r.1) r.2 + m * δ) r
      (fun _ _ => mean_le_one _ fun _ => one ..) fun y s' t' d' r' => ih y m s' t' d' (by simpa using c.2 y) r').trans_eq ?_
    rw [avg_add, avg_const, Nat.cast_add, add_mul, add_assoc]
variable {C : Caps} {E : Engine} (G : (z : Inner) → z.Ans) (K : Handle → Key)
theorem late_sent (x) (s : State Holder E.Block Cover × List (Handle × Key)) (t : Late × Low E) (d)
    (F : Masks → InReply C x × _ → ℝ≥0∞) (F' : InReply C x × _ → ℝ≥0∞) (j : Joins s t d) (one : ∀ U r, F U r ≤ 1)
    (h : ∀ r s' t' d', Joins s' t' d' → avg (unif Masks) (fun U => F (fitted (target s'.1.2.1.1) t'.1 d' U) (r, s')) ≤ F' (r, t')) :
    avg (unif Masks) (fun U => avg ((beneath (joined G K (fitted (target s.1.2.1.1) t.1 d U)) (lateCall Eq) (naming C E x s.1) s.2).map
      fun r => (r.1.1, r.1.2, r.2)) (F (fitted (target s.1.2.1.1) t.1 d U))) ≤
    avg ((lower C E G ((late C E).host x t.1) t.2).map fun r => (r.1.1, r.1.2, r.2)) F' + (!x.isOra).toNat * (2 ^ 960)⁻¹ := by
  by_cases hx : x.isOra
  swap; · simpa only [hx, Bool.not_false, Bool.toNat_true, Nat.cast_one, one_mul] using late_step G K x s t d F F' j one h
  refine le_add_right ?_
  obtain ⟨s, l⟩ := s
  obtain ⟨L, _⟩ := t
  obtain ⟨rfl, tr, g⟩ := j
  have still (y : Sign.Call Inner (Fin 8)) (v : Sign.InReply y) (n : ∀ τ, ¬ Picks y v τ) :
      L = { L with picked := L.picked } ∧ ∀ τ, L.picked τ ↔ L.picked τ ∨ Picks y v τ := ⟨rfl, fun τ => (or_iff_left (n τ)).symm⟩
  rcases x with ((y | ⟨τ, i, sd⟩) | c) | x | x | x
  · exact late_plain G K tr g (y := .ora (.inl (.h y))) trivial (fun _ => L) (fun v => still _ v fun _ => id) F F' h
  · simp only [naming, with_map, late_ask G K g, PMF.pure_map, avg_pure]
    refine (h _ (s, l) (L, lowered s) d ⟨rfl, tr, g⟩).trans_eq ?_
    have pass : lower C E G (.ask (.inl (.ora (.inl (.hide τ i sd)))) fun v => .ret (v, L)) (lowered s) =
        .pure ((maskAt G τ i sd, L), lowered s) := PMF.pure_bind ..
    simp only [late]
    rcases L.fixed τ i with _ | ⟨sd', m⟩
    · dsimp only
      rw [pass, PMF.pure_map, avg_pure]
    · dsimp only
      split
      · rw [show lower C E G (.ret (m, L)) (lowered s) = .pure ((m, L), lowered s) from rfl, PMF.pure_map, avg_pure]
      · rw [pass, PMF.pure_map, avg_pure]
  · exact late_plain G K tr g (y := .ora (.inr c)) trivial (fun _ => L) (fun v => still _ v fun _ => id) F F' h
  all_goals cases hx
omit G K
variable (C E) (rel : Bool)
theorem late_le (B) (n : ℕ) (b : Sends Call.isOra B n) :
    (Keyed.late (N := Key) Eq fun _ : Handle => unif Fine).chance ((toKeys C E rel).run B) ≤
      (hidden C E rel).chance ((late C E).run B) + n / 2 ^ 960 := by
  have e : Keyed.late (N := Key) Eq (fun _ : Handle => unif Fine) =
      Hop.box (Keyed.Cell.law fun _ => unif Fine) [] (lateCall Eq) fun _ => True := by
    unfold Keyed.late; congr 1; funext c s
    rcases c with ⟨n, x⟩ | _ | h
    · simp only [lateCall, shownAt]; split <;> simp only [*] <;> rfl
    · rfl
    · rfl
  rw [e, box_chance, ← recorded_eq, recorded]
  refine le_of_le_of_eq ?_ (congrArg (· + _) ((Boxed.bare_on (fun e => e.elim) (late C E).first (late C E).host (late C E).last
    _ _ _ B).trans (chance_on ..)).symm)
  rw [show (n / 2 ^ 960 : ℝ) = (n * (2 ^ 960)⁻¹ : ℝ≥0∞).toReal by simp [div_eq_mul_inv]]
  refine toReal_le_add (PMF.apply_ne_top _ _) (by finiteness) (lazy_add _ fun G => ?_)
  rw [fixed_drawn, mean_swap, Lock.fixed_play]
  refine mean_le _ fun K _ => ?_
  simp only [fixed_box]
  rw [mean_swap]
  refine ((avg_mono _ fun k => ?_).trans_eq (avg_add _ _ fun _ => n * (2 ^ 960)⁻¹)).trans_eq
    (congrArg₂ _ (avg_push ..).symm (avg_const ..))
  refine le_of_eq_of_le (congrArg _ (funext fun U => ?_)) ((mean_le_sent Call.isOra (unif Masks)
    (h := fun U x s => (beneath (joined G K U) (lateCall Eq) (naming C E x s.1) s.2).map fun r => (r.1.1, r.1.2, r.2))
    (h' := fun x t => (lower C E G ((late C E).host x t.1) t.2).map fun r => (r.1.1, r.1.2, r.2))
    (fin := fun o s => fixed G (forges (quiet C E s.1.1) s.1.1.pk rel o s.1.2) true)
    (fin' := fun o t => fixed G ((code C E .hidden t.2.1.1).forges t.2.1.1.pk o (if rel then Release.read t.2 else t.2.1.2)) true)
    Joins (fun s t d => fitted (target s.1.2.1.1) t.1 d) _ (fun _ _ => PMF.coe_le_one ..) (fun o s t d j => ?_) (late_sent G K)
    (B k.given) n ((k, (.start, fun _ => none), .start), [])
    (⟨fun _ => false, fun _ => none, fun _ _ => none, fun _ => ∅, fun _ => false, 0⟩, (k, .start, fun _ => none), .start) 0 (b _)
    ⟨rfl, ⟨by simp [Ready, Sign.Tries.start], fun _ => rfl, rfl, rfl, fun _ n => (n rfl).elim, nofun, fun _ => .inl fun _ n => (n rfl).elim⟩,
      by simp, nofun, fun _ _ _ => rfl⟩).trans_eq (congrArg (· + _) (Lock.val_congr (fun x t => ?_) (fun _ _ => rfl) ..)))
  · refine Lock.val_congr (fun x s => congrArg _ (late_diagonal G K ?_ ..)) (fun _ _ => rfl) ..
    exact fun _ => rfl
  · rw [j.1]; cases rel <;> exact le_rfl
  · exact ((fixed_map ..).trans (congrArg _ (Lock.fixed_serve ..))).symm
/-- Marks the calls at a name. -/
def isAsk : Named → Bool | .ask .. => true | _ => false
theorem profile_keys : (toKeys C E rel).Profile Call.isOra isAsk (max · 1) := fun x s hx => by
  rcases x with ((y | ⟨τ, j, sd⟩) | c) | _ | _ | _
  · refine ⟨(Sign.read call s.2.1.2 y).via side, ?_, fun k => ?_⟩
    · show (noting C (quiet C E) (·.pk) (.ora (.inl (.h y))) s).via side = _
      simp only [noting, Code.serve, Hop.via_map, Functor.map_map]; rfl
    · unfold Sign.read; cases s.2.1.2 y; exacts [weigh_side _ (le_max_right ..), trivial]
  · exact ⟨_, rfl, fun _ => weigh_below rfl (le_max_left ..)⟩
  · exact ⟨side (.inr c), rfl, fun _ => weigh_side _ (le_max_right ..)⟩
  all_goals cases hx
theorem own_keys {B n} (b : Sends Call.isOra B n) : (toKeys C E rel).Own Call.isOra (onBelow isAsk) B (0 + 0 * n + 0) := by
  have none {α : Type} (p : Prog Inner Sign.Inner.Ans α) : Law.Calls (onBelow isAsk) (p.via side) 0 := by
    refine Lock.calls_none (fun z => ?_) p
    rcases z with (_ | _) | _
    exacts [⟨le_rfl, fun _ => trivial⟩, trivial, ⟨le_rfl, fun _ => trivial⟩]
  have all (τ) (l : List Party) : ∀ sd, Law.Calls (onBelow isAsk) (showAll τ l sd) 0 := by
    induction l with
    | nil => exact fun _ => trivial
    | cons j l ih => exact fun sd => ⟨le_rfl, fun _ => ih _⟩
  refine own_steps (toKeys C E rel) (fun _ => calls_sample _) (fun x s hx => ?_) (fun _ _ => none ..) b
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
theorem hop10 {B} {v : Gains} {m : ℕ} (g : (past v 0).Bounds Call.isOra B) (s : Sends Call.isOra B m) :
    Common.Near ((tried C E rel .set true).chance B) ((hidden C E rel).chance ((late C E).run B)) (v.hideX 1 0 eSeed)
      (v.hideE 1 0 eSeed + m / 2 ^ 960) := by
  have near := keysApart Key Handle Handle (fun _ => Fine) Eq (fun _ => unif Fine) ((toKeys C E rel).run B) (past v 0)
    (fun _ _ _ a b => a.trans b.symm) (by
      convert past_layer (b := 0) (profile_keys C E rel) (someHolder E, (.start, fun _ => none), .start) (own_keys C E rel s) g
        (by omega) using 2 with x
      cases x <;> rfl)
  have card : (Fintype.card Key : ℝ) = 2 ^ 256 := by
    rw [Fintype.card_pi]; norm_num
  simp only [Gains.under, card, max_self, mul_zero, add_zero] at near
  have d := late_le C E rel B m s
  exact (Real.sqrt_le_sqrt (early_le C E rel B)).trans (chains.2.2.1 _ _ _ _ _ _ _ (by unfold eSeed; linarith) le_rfl near)
end Graupel.Falls.Signer.Steady

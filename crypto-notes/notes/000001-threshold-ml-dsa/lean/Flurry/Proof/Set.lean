import Flurry.Proof.SetHost
import Common.OracleGames.Proof.Count
import Common.Basic
import Common.MLDSA
import Common.Prog
import Common.Oracle
import Common.Tools.Prog
import Common.OracleGames.Statement.Base
import Common.OracleGames.Proof.Law
import Common.OracleGames.Proof.CountLaw
import Common.OracleGames.Proof.RelayTop
import Common.Dist
import Common.Tools.Mean
import Common.OracleGames.Proof.ReprogramTop
import Common.Laws
import Common.OracleGames.Statement.Rules
import Common.OracleGames.Statement.Relay
import Common.OracleGames.Statement.ReprogramForms
/-! # The step Sets: a last binder sets the hash at its point -/
noncomputable section
namespace Flurry
open Classical Finset Function
open Common hiding map_bind bind_assoc
open scoped ENNReal
namespace Planting
variable {G : Setting} {α φ : Type} {ε : ℝ≥0∞} {g : (z : Bytes ⊕ Own G) → Plain G z} {new : Bool} {A : Mat}

abbrev above (A : Mat) : Code G (Mid G) (Above G Pair) := guard (setting A)
abbrev below (new : Bool) (A : Mat) : MidCode G := guard (ahead A new)
theorem light_top (A : Mat) : Light G ⊤ A := fun _ _ _ _ _ _ _ => le_top
theorem tracks_step (rho : Rho) (x : Call G) (s : Mem G × Mid G) : Tracks g new s.2.set (fun r => r.2.2.set)
    ((step (above A) rho A x).run s) ((step (below new A) rho A x).run s) := by
  rw [show s = (s.1, s.2) from rfl, step_run, step_run]
  exact ((fine_inner A (light_top A) rho s.1 x).along s.2 g new).map _ fun _ => rfl
theorem tracks_serve (rho : Rho) (p : Prog (Call G) Call.Reply φ) (s : Mem G × Mid G) :
    Tracks g new s.2.set (fun r => r.2.2.set) (p.serve (fun x => (step (above A) rho A x).run) s)
      (p.serve (fun x => (step (below new A) rho A x).run) s) := by
  induction p generalizing s with
  | ret a => exact .pure rfl
  | draw q k ih =>
    exact (tracks_sample q).bind (f := fun b => (k b).serve _ s) (f' := fun b => (k b).serve _ s) fun b _ => ih b s
  | ask x k ih => exact (tracks_step rho x s).bind fun r _ => ih r.1 r.2
theorem tracks_fips (y : Bytes) (K : Mid G) :
    Tracks g new K.set (fun r => r.2.set) ((above A).callH y K) ((below new A).callH y K) :=
  (tracks_read y K.toKept).map _ fun _ => rfl
variable (W : Forgery G → Prop → Read → Mem G → Mid G → Prop)
theorem tracks_reading (rho : Rho) (f : Forgery G) (K : Mid G) : Tracks g new K.set (fun r => r.2.set)
    (reading (above A) A W rho f K) (reading (below new A) A W rho f K) := by
  rw [reading_eq, reading_eq]
  exact (tracks_fips _ K).bind fun r _ => (tracks_fips _ r.2).bind fun r _ => (tracks_fips _ r.2).bind fun r _ =>
    (tracks_fips _ r.2).bind fun r _ => (tracks_fips _ r.2).bind fun r _ => (tracks_fips _ r.2).bind fun r _ =>
    (tracks_fips _ r.2).bind fun r _ => .pure rfl
/-- The game, which also gives its last table of set points. -/
def withTable {Q : Type} {R : Q → Type} (c : Mat → Code G (Mid G) R) (𝒜 : Attacker G) : Prog Q R (Prop × Seen) := do
  let A ← sample (unif Mat); let s ← sample (pure (Mid.empty 0)); let rho ← sample (unif _)
  let r ← (𝒜 rho A).serve (fun x => (step (c A) rho A x).run) (.empty, s)
  let e ← reading (c A) A W rho r.1 r.2.2; pure (e.1 r.2.1 e.2, e.2.set)
theorem game_eq {Q : Type} {R : Q → Type} (c : Mat → Code G (Mid G) R) (𝒜 : Attacker G) :
    game c (pure (.empty 0)) W 𝒜 = Prod.fst <$> withTable W c 𝒜 := by
  simp only [withTable, game, play, map_bind, map_pure]
theorem fixed_game (𝒜 : Attacker G) :
    Common.fixed g (Prod.fst <$> (game above (pure (.empty 0)) W 𝒜).serve (laying new) fun _ => none) =
      Common.fixed g (game (below new) (pure (.empty 0)) W 𝒜) := by
  have start : (fun _ => none) = lay new fun _ => none := by cases new <;> rfl
  have t : Tracks g new (fun _ => none) Prod.snd (withTable W above 𝒜) (withTable W (below new) 𝒜) :=
    (tracks_sample _).bind fun A _ => (tracks_sample _).bind fun s hs => (tracks_sample _).bind fun rho _ => by
      rw [fx_sample] at hs
      obtain rfl := (PMF.mem_support_pure_iff _ _).1 hs
      exact (tracks_serve rho _ (.empty, .empty 0)).bind fun _ _ => (tracks_reading W ..).bind fun _ _ => .pure rfl
  rw [game_eq, game_eq, map_eq_pure_bind Prod.fst (withTable W above 𝒜), Common.serve_seq, fx_map, fx_bind, start, t, fx_map,
    PMF.bind_map, PMF.map_bind]
  exact congrArg _ (funext fun a => PMF.pure_map _ _)
theorem chance_above (new : Bool) (𝒜 : Attacker G) :
    Common.Reprogram.chance new (aside Own.law ((fun p : Prop => decide p) <$> game above (pure (.empty 0)) W 𝒜)) =
      (chance (game (below new) (pure (.empty 0)) W 𝒜)).toReal := by
  have e : Prod.fst <$> ((fun p : Prop => decide p) <$> game above (pure (.empty 0)) W 𝒜).serve (laying new) (fun _ => none) =
      (fun p : Prop => decide p) <$> Prod.fst <$> (game above (pure (.empty 0)) W 𝒜).serve (laying new) fun _ => none := by
    rw [map_eq_pure_bind _ (game above _ W 𝒜), Common.serve_seq, map_bind, Functor.map_map, map_eq_pure_bind]; rfl
  rw [Common.Reprogram.chance, law_over, e, lazy_map, Paths.map_decide]
  refine congrArg ENNReal.toReal (show chance _ = chance _ from le_antisymm ?_ ?_)
  · simpa using chance_le 1 0 fun g => by rw [fixed_game, one_mul, add_zero]
  · simpa using chance_le 1 0 fun g => by rw [fixed_game, one_mul, add_zero]

/-! ## Counts and masses -/
theorem step_counts (mass : Light G ε A) (rho : Rho) (x : Call G) (s : Mem G × Mid G) :
    Law.Calls isAsk ((step (above A) rho A x).run s) 4 ∧ Law.Calls isSet ((step (above A) rho A x).run s) x.isReveal.toNat ∧
      ((step (above A) rho A x).run s).Only (Small ε) := by
  have h := fine_inner A mass rho s.1 x
  rw [show s = (s.1, s.2) from rfl, step_run]
  exact ⟨Law.calls_map.2 (h.asks _), Law.calls_map.2 (h.sets _), Only.map _ (h.small _)⟩
theorem few_serve (mass : Light G ε A) (rho : Rho) (p : Prog (Call G) Call.Reply φ) : ∀ (s : Mem G × Mid G) n,
    p.Calls Call.isReveal n → Law.Calls isSet (p.serve (fun x => (step (above A) rho A x).run) s) n ∧
      (p.serve (fun x => (step (above A) rho A x).run) s).Only (Small ε) := by
  induction p with
  | ret a => exact fun _ _ _ => ⟨trivial, trivial⟩
  | draw q k ih => exact fun s n h => ⟨fun b _ => (ih b s n (h b)).1, fun b => (ih b s n (h b)).2⟩
  | ask x k ih =>
    refine fun s n h => ⟨Law.calls_mono (calls_add (step_counts mass rho x s).2.1 fun r => (ih r.1 r.2 _ (h.2 r.1)).1) ?_,
      Only.bind (step_counts mass rho x s).2.2 fun r => (ih r.1 r.2 _ (h.2 r.1)).2⟩
    have := h.1; omega
theorem only_reading (rho : Rho) (f : Forgery G) (K : Mid G) : (reading (above A) A W rho f K).Only (Small ε) := by
  have k (y) (K : Mid G) : ((above A).callH y K).Only (Small ε) := ⟨trivial, fun _ => trivial⟩
  rw [reading_eq]
  exact Only.bind (k ..) fun _ => Only.bind (k ..) fun _ => Only.bind (k ..) fun _ => Only.bind (k ..) fun _ =>
    Only.bind (k ..) fun _ => Only.bind (k ..) fun _ => Only.bind (k ..) fun _ => trivial
/-- The player after its draw of A. -/
def atMatrix (𝒜 : Attacker G) (A : Mat) : Common.Reprogram.Player Bytes Pair Out Bool := Prod.fst <$> down Own.law
  ((fun p : Prop => decide p) <$> (sample (pure (Mid.empty 0)) >>= fun s => play (above A) A s 𝒜 (reading (above A) A W)))
  fun _ => none
theorem aside_game (𝒜 : Attacker G) : aside Own.law ((fun p : Prop => decide p) <$> game above (pure (.empty 0)) W 𝒜) =
    .draw (unif Mat) (atMatrix W 𝒜) := by
  rw [aside, serve_keeps]; rfl
theorem few_at (mass : Light G ε A) (𝒜 : Attacker G) {v : ℕ} (h : ∀ rho, (𝒜 rho A).Calls Call.isReveal v) :
    Common.Reprogram.Sets ε (atMatrix W 𝒜 A) v ∧ Law.Calls setMark (atMatrix W 𝒜 A) v := by
  have k (y) (K : Mid G) : Law.Calls isSet ((above A).h y K) 0 := ⟨le_rfl, fun _ => trivial⟩
  refine few_down (Law.calls_map.2 ?_) (Only.map _ ?_) _
  · intro s _ rho _
    show Law.Calls isSet ((𝒜 rho A).serve (fun x => (step (above A) rho A x).run) (Mem.empty, s) >>= fun r =>
      reading (above A) A W rho r.1 r.2.2 >>= fun e => pure (e.1 r.2.1 e.2)) v
    refine calls_add (b := 0) (few_serve mass rho _ (.empty, s) v (h rho)).1 fun r => ?_
    refine calls_add (a := 7 * 0) (b := 0) (reading_calls k A W rho r.1 r.2.2) fun _ => ?_
    trivial
  · intro s rho
    show Prog.Only (Small ε) ((𝒜 rho A).serve (fun x => (step (above A) rho A x).run) (Mem.empty, s) >>= fun r =>
      reading (above A) A W rho r.1 r.2.2 >>= fun e => pure (e.1 r.2.1 e.2))
    refine Only.bind (few_serve mass rho _ (.empty, s) v (h rho)).2 fun r => ?_
    refine Only.bind (only_reading W rho r.1 r.2.2) fun _ => ?_
    trivial
/-- One bound for the rows of all sizes up to n, whose mean over A is small. -/
theorem light {eS : ℝ} (fit : G.Fit eS) :
    ∃ μ : Mat → ℝ≥0∞, (∀ A, Light G (16 * μ A) A) ∧ mean (unif Mat) μ ≤ (G.N + 1 : ℕ) * 2⁻¹ ^ 1000 := by
  have hm (T) : mean (unif Mat) (G.row T).mass ≤ 2⁻¹ ^ 1000 := mean_mass (by linarith [(fit.row T).2.2.1])
  refine ⟨fun A => ∑ T ∈ range (G.N + 1), (G.row T).mass A, fun A k a ct w pads y hi => ?_, ?_⟩
  · have := point_mass A (ρ := k.row) (le_trans (by norm_num) (fit.row #k.D).1) (fit.row #k.D).2.1 ct w pads hi a.sw y
    unfold spot padAt
    refine le_trans this ?_
    refine mul_le_mul_right (single_le_sum (f := fun T => (G.row T).mass A) (fun _ _ => zero_le) (mem_range.2 ?_)) _
    exact Nat.lt_succ_of_le ((card_le_univ _).trans_eq (Fintype.card_fin _))
  · rw [mean_sum]
    exact (sum_le_sum fun T _ => hm T).trans_eq (by rw [sum_const, card_range, nsmul_eq_mul])
theorem plain_readH (x : GIn G) (K : Kept G) {a : SetCall Pair → Bool} :
    Law.Plain (Sum.elim a fun _ : Own G => true) ((readG x K : Down G _).via route) 2 := by
  cases x with
  | commit st sd =>
    show Law.Plain _ (((K.cells (st, sd)).elim _ pure : Down G _).via route) 2
    cases K.cells (st, sd) with
    | none => exact ⟨rfl, Nat.two_pos, fun _ => ⟨rfl, Nat.one_pos, fun _ => trivial⟩⟩
    | some v => trivial
  | _ => exact ⟨rfl, Nat.two_pos, fun _ => trivial⟩
theorem calls_congr {Q : Type} {R : Q → Type} {o o' : Q → Bool} {p : Prog Q R α} {n : ℕ} (h : Law.Calls o p n)
    (e : ∀ x, o' x = o x) : Law.Calls o' p n := (funext e : o' = o) ▸ h
end Planting
open Planting in
theorem sets (h : Relays) : Sets := by
  intro G eS fit E 𝒜 qS qD v e hS hR
  let W : Forgery G → Prop → Read → Mem G → Mid G → Prop := fun f ok _ m K => K.Good ∧ E f ok m
  obtain ⟨run, fits⟩ := h G _ _ _ (SetReply Pair) _ Own.law above (pure (.empty 0)) W 𝒜
  obtain ⟨μ, hμ, hm⟩ := light fit
  have few (A : Mat) := few_at W (hμ A) 𝒜 fun rho => (hS rho A).2.2
  have gap := hR Bytes Pair Out (relay Own.law above (pure (.empty 0)) W)
    (fits _ _ 2 qS qD v hS fun A => ⟨fun x K => plain_readH x K.toKept, fun y K => ⟨rfl, Nat.two_pos, fun _ => trivial⟩,
      fun y K => ⟨le_rfl, fun _ => trivial⟩,
      fun rho x s _ => calls_congr (Law.calls_mono (step_counts (hμ A) rho x s).1 (by omega)) (by rintro ((_ | _) | _) <;> rfl)⟩)
    (by rw [run, aside_game]; exact fun A _ => calls_congr (few A).2 (by rintro (_ | _) <;> rfl)) ?_
  · rw [Common.Reprogram.gap, run, chance_above, chance_above] at gap
    exact sub_le_iff_le_add'.1 ((le_abs_self _).trans gap)
  · rw [run, aside_game]
    calc _ ≤ mean (unif Mat) fun A => v * (16 * μ A) :=
          ENNReal.tsum_le_tsum fun A => mul_le_mul_right (Common.Reprogram.massesLe _ _ _ _ _ _ _ _ (few A).1) _
      _ ≤ v * (16 * ((G.N + 1 : ℕ) * 2⁻¹ ^ 1000)) := by rw [mean_mul, mean_mul]; gcongr
      _ = _ := by
          rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_mul (by positivity), ← Nat.cast_succ (R := ℝ), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
            ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat, div_eq_mul_inv, ENNReal.inv_pow]
          ring
end Flurry

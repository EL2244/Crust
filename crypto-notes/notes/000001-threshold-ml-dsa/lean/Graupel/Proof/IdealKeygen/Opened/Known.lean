import Graupel.Proof.IdealKeygen.Opened.Waits
open Common.Hop Graupel.Proof Graupel.Proof.Up
/-! # Graupel after the ideal key generation, first online round: from stored shares down to the ideal signer -/
noncomputable section
namespace Graupel.IdealKeygen.Opened
open Classical Function Common Graupel.Proof.Hops.Tool
open Common (Layer)
open Graupel.Proof.Hops.Tool.Hyb (val_pure)
open Graupel.Proof.Sign (Top Caps Holder)
open Graupel.Proof.Two Graupel.Proof.Two.Whole Graupel.Proof.Two.Up Graupel.Proof.Two.Up.Held
open Graupel.Proof.Up.Held (Ends)
open Graupel.Tamper (any passing early_all early_at mm hands Lifted stock stock_first relay_first stock_ora relay_ora relayed_val
  floodMove flooded_ora layered_ora flooded_lost)
variable {α D D' D₀ ρ : Type} [Nonempty ρ] {E : Two.Sign.Engine} {C : Caps} {S : Two.Up.Setup E} (R : Rosters S) (H : ℕ) (v : Ends E α)
  (pass : D → Up.Keys E → Bool) (low : D → Up.Keys E → Up.Keys E) (disks : D → Up.Keys E → Disks S → Disks S) (disks₀ : D → Disks S → Disks S)
  (tab : D → Up.Table E → Up.Table E) (μ : D₀ → Up.Keys E → PMF (Up.Keys E)) (cut : Up.Keys E → ρ) (refill : ρ → Up.Table E → Up.Table E)
/-- The layer toHeld, which takes the choice and the change. -/
abbrev moving (lost : α) := relayed (D := D₀) (passing (Reductions.toHeld R α) Ask.isOra any lost id
  fun d s => pure ⟨tab d s.T, disks₀ d s.d, s.y⟩) (onBelow Ask.isOra) any id id fun (b : ρ) s => (s.1, ⟨refill b s.2.T, s.2.d, s.2.y⟩)
omit [Nonempty ρ] in
theorem relay_fix (G) : Game.fix ((Reductions.toHeld R α).comp (Up.Held.held R C H v)) ((relayPart R C H (fun (a : α) _ _ => a) v).pull G) =
    Tamper.relay R C H v G := fix_comp ..
theorem relayed_le (fits : R.Fits) (lost : α) (table : ∀ d κ, (low d κ).table = tab d κ.table)
    (whole : ∀ d κ, S.whole (low d κ) = S.whole κ)
    (keep : ∀ d κ x x₀, Lifted R (S.whole κ) x x₀ → Lifted R (S.whole κ) (disks d κ x) (disks₀ d x₀))
    (filled : ∀ c κ, ∀ k ∈ (μ c κ).support, refill (cut k) (blank κ.table) = k.table ∧ S.whole k = S.whole κ) (B)
    (free : ∀ i, Law.Calls (onBelow (onBelow hands)) (B i) 0) :
    let L := handedWith R C H (fun (a : α) _ _ => a) v; let L' := Up.Held.held R C H v
    Game.chance (keyed pass low μ (ν := L.ν) (f := L.first) (h := L.host) (l := L.last) Ask.isOra (Prod.map bare id) cut
      fun d κ s => (s.1, disks d κ s.2)) B ≤
      Game.chance (keyed pass low μ (ν := L'.ν) (f := L'.first) (h := L'.host) (l := L'.last) Up.Held.Call.isOra bare cut fun _ _ s => s)
        ((moving R disks₀ tab refill lost).run B) := by
  intro L L'
  have := @Up.Sums.top_countable E
  have : ∀ z, Countable (Both S z) := by rintro (z | z) <;> infer_instance
  refine le_of_le_of_eq ?_ (chance_relayed' (no := any) (no' := any) (Reductions.toHeld R α) L'
    (counts_held (R := R) (look := fun (a : α) _ _ => a)).profile (fun _ => ⟨rfl, fun _ => ⟨rfl, fun _ => ⟨rfl, fun _ _ => trivial⟩⟩⟩)
    (fun _ _ => trivial) lost id (fun d s => ⟨tab d s.T, disks₀ d s.d, s.y⟩)
    (fun d s => (pass d s.1, low d s.1, s.2)) id id (fun b s => ⟨refill b s.T, s.d, s.y⟩) (fun y => (bare y.1, (), y.2))
    (fun c _ s => μ c s.1) (fun κ s => (cut κ, κ, s.2))
    (fun y => (Prod.map bare id y.1, (), ⟨blank y.2.1.T, y.2.1.d, y.2.1.y⟩, y.2.2)) (fun y => ?_) B).symm
  swap
  · have e : (Reductions.toHeld R α).first (bare y.1) = (fun r => (Prod.map bare id r.1, ⟨blank r.2.T, r.2.d, r.2.y⟩)) <$>
        (Reductions.toHeld R α).first y.1 := rfl
    refine (congrArg (fun p => _ <$> Prog.serve _ p _) e).trans ((congrArg _ (Common.serve_map ..)).trans (mm ..))
  refine twice_le (V := Both S) B _ _ (Δ := L) (Δ' := (Reductions.toHeld R α).comp L') (.self L) (relayPart R C H (fun (a : α) _ _ => a) v)
    (fun G => worth_mapped (M := stock R C H v G) rfl rfl
      (fun d s => (pass d s.1, low d s.1, s.2.1, disks d s.1 s.2.2)) _ _ _ .rfl .rfl .rfl .rfl B)
    (fun G => worth_mapped (M := Tamper.relay R C H v G) (relay_fix R H v G) rfl
      (fun d s => (pass d s.2.1, ⟨tab d s.1.T, disks₀ d s.1.d, s.1.y⟩, low d s.2.1, s.2.2)) _ _ _ .rfl .rfl .rfl .rfl B) fun G => ?_
  have targets : R.targets.Fits := ⟨(fits.each 0).roster.unit, (fits.each 0).roster.apart, fun r => (fits.each r).room.1,
    fun r => (fits.each r).few⟩
  refine (stock_first ..).trans_le (le_of_le_of_eq (avg_le_avg fun κ m => ?_) (relay_first ..).symm)
  rw [(Sums.start_keys _ m).1, Up.avg_shift fun k => (R.targets.away 0).coeff (k.val + 1) • S.whole κ]
  refine Hyb.avg_mono _ fun a => ?_
  have e := targets.shared_add (S.whole κ) (fun _ => 0) a
  have lift : Lifted R (S.whole κ) (R.targets.shared (S.whole κ) (a + fun k => (R.targets.away 0).coeff (k.val + 1) • S.whole κ)).2
      (R.targets.shared 0 a).2 := by rw [e]; rfl
  dsimp only
  rw [congrArg Prod.fst e]
  refine ahead_at (M := stock R C H v G) (M' := Tamper.relay R C H v G) (Law.Calls (onBelow (onBelow hands)) · 0) (fun _ _ _ h => h)
    (fun _ _ h r => by simpa using h.2 r) (fun x F F' hx le => ?_) (fun _ => rfl) (fun c k mk => ⟨rfl, fun q hq => ?_⟩) _ (free _)
  swap
  refine early_at (M := stock R C H v G) (M' := Tamper.relay R C H v G) (Law.Calls (onBelow hands) · 0) (fun _ _ _ h => h)
    (fun _ _ h r => by simpa using h.2 r) (fun x F F' hx le => ?_) (fun d q h u => ⟨u, ?_⟩) _ (calls_erase hq)
  swap
  · have := relayed_val R C H v G (low d k) ((congrArg (Lifted R · _ _) (whole d k)).mpr (keep d k _ _
      ((congrArg (Lifted R · _ _) (filled c κ k mk).2).mpr lift))) (fun _ => none) _ (Tamper.calls_erase h)
    rw [table, ← (filled c κ k mk).1] at this
    exact this
  all_goals
    rcases x with _ | ⟨z | _ | _ | _ | _, r, name⟩ | _ | _ <;> try cases hx
    exact (stock_ora R C H v G z r name _ _ F).trans_le ((le _).trans_eq (relay_ora R C H v G z r name _ _ F').symm)
omit [Nonempty ρ] in
open Graupel.Proof.Sign in
theorem five_le (fits : R.Fits) (cap : C.tries ≤ 2 ^ 60) {e : ℝ} (pos : 0 ≤ e)
    (rare : chance (Two.Actual.keys E) (fun κ => ∃ c, ∃ k ∈ (μ c κ).support, ∃ d, pass d k ∧ ¬ R.Exact (low d k)) ≤ .ofReal e) (B) :
    let L := Up.Held.held R C H v; let L' := Up.Held.asks R C H v
    Game.chance (keyed pass low μ (ν := L.ν) (f := L.first) (h := L.host) (l := L.last) Up.Held.Call.isOra bare cut fun _ _ s => s) B ≤
      (floods (Top.dist E) R.most H SumRequest.real).chance ((keyed pass low μ (ν := L'.ν) (f := L'.first) (h := L'.host) (l := L'.last)
        Up.Held.Call.isOra bare cut fun _ _ s => s).run B) + e := by
  intro L L'
  have := @Up.Sums.top_countable E
  refine le_of_le_of_eq ?_ (congrArg (· + e) (chance_boxed' (no := any) L' (floods (Top.dist E) R.most H SumRequest.real) (fun b _ => b)
    (fun _ _ => rfl) (fun _ => rfl) (fun d s => (pass d s.1, low d s.1, s.2)) bare (fun c _ s => μ c s.1) (fun κ s => (cut κ, κ, s.2)) B).symm)
  refine le_trans (b := _ + (lazy (Top.dist E) ((fun κ => decide (∃ c, ∃ k ∈ (μ c κ).support, ∃ d, pass d k ∧ ¬ R.Exact (low d k))) <$> start E)
    (fun _ => none) true).toReal) ?_ (add_le_add_right ?_ _)
  refine twice_compare (ν := Top.dist E) B ((fun κ => decide (∃ c, ∃ k ∈ (μ c κ).support, ∃ d, pass d k ∧ ¬ R.Exact (low d k))) <$> start E)
    _ _ (Δ := L) (Δ' := L'.comp (floods (Top.dist E) R.most H SumRequest.real)) (.self L) (floodedPart C R H SumRequest.real v)
    (fun g => worth_mapped (M := (Up.Held.held R C H v).fix g) rfl rfl
      (fun d s => (pass d s.1, low d s.1, s.2)) _ _ _ .rfl .rfl .rfl .rfl B)
    (fun g => worth_mapped (M := flooded C R H SumRequest.real g v) (flooded_eq ..) rfl
      (floodMove R C H v pass low _ g) _ _ _ .rfl .rfl .rfl .rfl B) fun g => ?_
  · rw [fixed_map, map_true]
    refine (held_first ..).trans_le (le_of_le_of_eq ?_ (congrArg (· + _) (flooded_first ..).symm))
    rw [← Hyb.avg_add]
    refine Hyb.avg_mono _ fun κ => ?_
    by_cases bad : ∃ c, ∃ k ∈ (μ c κ).support, ∃ d, pass d k ∧ ¬ R.Exact (low d k)
    · refine (ahead_le_one (fun _ _ => PMF.coe_le_one _ _) _).trans ?_
      rw [decide_eq_true bad]; exact le_add_self
    refine le_trans (ahead_all (M := (Up.Held.held R C H v).fix g) (M' := flooded C R H SumRequest.real g v)
      (fun x F F' hx le => ?_) (fun _ => rfl) (fun c k m => ⟨rfl, fun q => ?_⟩) _) le_self_add
    swap
    refine early_all (M := (Up.Held.held R C H v).fix g) (M' := flooded C R H SumRequest.real g v)
      (fun x F F' hx le => ?_) (fun d q h => ⟨h, ?_⟩) _
    swap; · exact held_le H g v fitted Held.listed fits cap (not_not.1 fun n => bad ⟨c, k, m, d, h, n⟩) q
    all_goals
      rcases x with _ | ⟨z | _ | _ | _ | _, r, off⟩ | _ <;> try cases hx
      exact ((held_host ..).trans ((val_sum ..).trans (val_ora reads_still ..))).trans_le ((le _).trans_eq (flooded_ora ..).symm)
  · refine ENNReal.toReal_le_of_le_ofReal pos (le_of_eq_of_le ?_ rare)
    rw [lazy_map, chance, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    congr 1; ext κ; simp
omit [Nonempty ρ] in
theorem signer_first (g) (F) :
    avg (fixed ((layeredPart C R H v).pull g) (raise (right ((fun κ => (bare κ.table.toPublic, κ,
        (κ.k, E.key κ.x), Sign.Tries.start, ())) <$> (Up.start E).via fun z => call (Sum.inr z)) >>= fun y =>
        (fun r => (id r.1.1, y.2.1, r.1.2, r.2)) <$>
        ((Reductions.toSign R C H α).first y.1).serve ((signed C E v).inner _) y.2.2))) F =
      avg (fixed g (Up.start E)) fun κ => F (bare κ.table.toPublic, κ,
        (Sums.tableOf g (bare κ.table.toPublic), Held.State.start), (κ.k, E.key κ.x), Sign.Tries.start, ()) := by
  refine (avg_first (signed C E v) ((layeredPart C R H v).pull g)
    (M := (signed C E v).fix g) rfl (β := Sign.Public E.toEngine × Up.Keys E × (signed C E v).σ)
    (δ := Sign.Public E.toEngine × Up.Keys E × ((Reductions.toSign R C H α).comp (signed C E v)).σ) _
    (fun y => (Reductions.toSign R C H α).first y.1) (·.2.2)
    (fun y r => (id r.1.1, y.2.1, r.1.2, r.2)) (·.2.2) (fun y r => (id r.1.1, y.2.1, r.1.2, r.2)) .rfl .rfl _).trans ?_
  refine (congrArg (avg · _) ((congrArg _ (raise_map ..)).trans ((fixed_map ..).trans (congrArg _ (congrArg _ (raise_lower (Up.start E)))))))
    |>.trans ((Hyb.avg_map ..).trans (congrArg _ (funext fun κ => ?_)))
  have y {δ} (f : δ → _ → ENNReal) := (Sums.reads_below C g).yields f
  refine (congrArg (fun u => val (Up.beside u _) _ _ _) (show _ = fun e => e.elim from funext fun e => e.elim)).trans ?_
  exact (y _ _ _ _).trans ((y _ _ _ _).trans ((y _ _ _ _).trans (val_pure ..)))
variable (down : D → D') (shift : D' → Holder × GeneratorSeed → Holder × GeneratorSeed)
theorem known_le (fits : R.Fits) (cap : C.tries ≤ 2 ^ 60) (lost : α) (table : ∀ d κ, (low d κ).table = tab d κ.table)
    (keys : ∀ d κ, shift (down d) (κ.k, E.key κ.x) = ((low d κ).k, E.key (low d κ).x))
    (pk : ∀ d κ, κ.k.pk = κ.table.pk → (low d κ).k.pk = (low d κ).table.pk)
    (filled : ∀ c κ, ∀ k ∈ (μ c κ).support, refill (cut k) (blank κ.table) = k.table ∧ (κ.k.pk = κ.table.pk → k.k.pk = k.table.pk)) (B) :
    let L := Up.Held.asks R C H v
    (floods (Top.dist E) R.most H (SumRequest.ideal (2 ^ C.bits))).chance ((keyed pass low μ (ν := L.ν) (f := L.first) (h := L.host) (l := L.last)
      Up.Held.Call.isOra bare cut fun _ _ s => s).run B) ≤
    Game.chance (twice (I₀ := Unit) (signed C E v) Sign.Call.isOra any false (fun d s => (true, shift d s.1, s.2))
      (fun _ => (fun κ => (bare κ.table.toPublic, κ, (κ.k, E.key κ.x), .start, ())) <$> (Up.start E).via fun z => call (Sum.inr z))
      (fun c κ _ => μ c κ) fun κ s => (cut κ, (κ.k, E.key κ.x), s.2))
      ((relayed (passing (Reductions.toSign R C H α) Up.Held.Call.isOra any lost down fun d s => pure (tab d s.1, s.2))
        (onBelow Up.Held.Call.isOra) any id id fun b s => (s.1, refill b s.2.1, s.2.2)).run B) := by
  intro L
  have := @Up.Sums.top_countable E
  refine (chance_boxed' (no := any) L (floods (Top.dist E) R.most H (SumRequest.ideal (2 ^ C.bits))) (fun b _ => b) (fun _ _ => rfl)
    (fun _ => rfl) (fun d s => (pass d s.1, low d s.1, s.2)) bare (fun c _ s => μ c s.1) (fun κ s => (cut κ, κ, s.2)) _).trans_le ?_
  refine le_of_le_of_eq ?_ (chance_relayed (no := any) (no' := any) (Reductions.toSign R C H α) (signed C E v)
    (counts_sign R C H α).profile (fun _ => ⟨rfl, fun _ => ⟨rfl, fun _ => ⟨rfl, fun _ => trivial⟩⟩⟩)
    (fun _ _ => trivial) _ _ _ _ _ _ (fun b s => (refill b s.1, s.2)) _ _ _ _).symm
  refine twice_le (ν := Top.dist E) B _ _ (floodedPart C R H _ v) (layeredPart C R H v)
    (fun g => worth_mapped (M := flooded C R H _ g v) (flooded_eq ..) rfl (floodMove R C H v pass low _ g) _ _ _ .rfl .rfl .rfl .rfl B)
    (fun g => worth_twice (M := Held.layered C R H g v) (layered_eq ..)
      (fun d s => (true, (tab d s.1.1, s.1.2), shift (down d) s.2.1, s.2.2)) _ _ _ .rfl .rfl .rfl .rfl B) fun g => ?_
  refine (flooded_first ..).trans_le (le_of_le_of_eq (avg_le_avg fun κ hκ => ?_) (signer_first R H v g _).symm)
  obtain ⟨same, pk₀⟩ := Two.Up.Sums.start_keys g hκ
  rw [show Sums.tableOf g (bare κ.table.toPublic) = blank κ.table from congrArg blank same]
  refine ahead_all (M := flooded C R H _ g v) (M' := Held.layered C R H g v) (fun x F F' hx le => ?_) (fun _ => rfl)
    (fun c k mk => ⟨rfl, fun q => ?_⟩) _
  swap
  refine early_all (M := flooded C R H _ g v) (M' := Held.layered C R H g v) (fun x F F' hx le => ?_) (fun d q _ => ⟨rfl, ?_⟩) _
  swap
  · obtain ⟨f₁, f₂⟩ := filled c κ k mk
    by_cases ex : R.Exact (low d k)
    · have := flooded_le H g v fitted Held.listed fits cap ex (pk d k (f₂ pk₀)) q
      rw [table, ← keys, ← f₁] at this
      exact this
    · exact (flooded_lost R C H v _ g ex ..).trans zero_le
  all_goals
    rcases x with _ | ⟨z | _ | _ | _ | _, r, off⟩ | _ <;> try cases hx
    exact (flooded_ora ..).trans_le ((le _).trans_eq (layered_ora ..).symm)
end Graupel.IdealKeygen.Opened

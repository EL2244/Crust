import Graupel.Turns.Keys.Proof.Tokens.Avoids
import Graupel.Turns.Keys.Proof.Tokens.Low
import Graupel.Turns.Whole.Proof.HeldCount
import Graupel.Turns.Whole.Proof.Pass.Sums
open Common.Hop Graupel.Proof Graupel.Proof.Up
/-! # After key generation, Graupel with tokens: from stored shares to offsets

The caller sends no step of resharing and no list. A stored share is then the value on a sharing of 0 plus a public
multiple of the key. A value that is added to the share is added to the offset, and a named offset replaces it. -/
noncomputable section
namespace Graupel.Turns.Keys.WithTokens
open Classical Function Common Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Sign (Top)
open Graupel.Proof.Two Graupel.Proof.Two.Up.Tokens.Held
open Graupel.Release (shown first_shown fix_showing first_passing)
open Graupel.Tamper (Change any early_at val_le_free fixed_up)
open Graupel.IdealKeygen (halves blank chance_relayed' twice_le worth_mapped ahead_at)
open Avoids (hands)
namespace Relayed
variable {α D D₀ ρ : Type} {E : Two.Sign.Engine} {S : Two.Up.Setup E} (R : Rosters S) (C : Sign.Caps) (H : ℕ) (v : Up.Held.Ends E α)
section
variable (G : (z : Sign.Top ⊕ Offsets.Cell 128) → Both S z)
abbrev stock := (handedWith R C H (fun (a : α) _ _ => a) v).fix G
abbrev moved := relayedAt R C H (fun z => G (.inl z)) (fun c => G (.inr c)) (fun (a : α) _ _ => a) v
theorem stock_host (x κ s F) : avg ((stock R C H v G).host x (κ, s)) F = avg (fixed G (handing R C (modq κ.k.s.1) κ.table
    (fun z => call (Sum.inl z)) (fun c => call (Sum.inr c)) (fun c => sample c.dist) x s)) fun y => F (y.1, κ, y.2) :=
  (congrArg (avg · _) ((host_on ..).trans (fixed_map ..))).trans (Hyb.avg_map ..)
theorem stock_sum (x r name κ s d F) : avg ((stock R C H v G).host (.sum x r name) (κ, s, d)) F = avg (fixed G (guarded R d r name (s, d) x
    ((fun y => (y.1, y.2, d)) <$> (s.sum R C (added κ.table s.e) (direct R (modq κ.k.s.1) (added κ.table s.e)) x r (Up.Held.stored d r name)).via
      fun z => call (Sum.inl z)))) fun y => F (y.1, κ, y.2) := by
  rw [← sum_via]; exact stock_host ..
theorem stock_fin (a κ s d) : (stock R C H v G).fin a (κ, s, d) = ((fixed (fun z => G (.inl z)) (v a κ.table.pk s.t.mus)).map
    (· && decide (R.Short κ (added κ.table s.e) ∧ s.lists ≤ H))) true :=
  (fin_on ..).trans (congrArg (· true) ((fixed_map ..).trans (congrArg _ (fixed_up G _))))
theorem moved_fin (a b κ s) : (moved R C H v G).fin a (b, κ, s) = ((fixed (fun z => G (.inl z)) (v a κ.table.pk s.t.mus)).map
    (· && decide (R.Short κ (added κ.table s.e)))) true := (val_pure ..).trans ((fin_on ..).trans (congrArg (· true) (fixed_map ..)))
theorem moved_host (x b s F) : avg ((moved R C H v G).host x (b, s)) F =
    val (K₄ R C H (fun z => G (.inl z)) (fun c => G (.inr c)) v) (fun r u => F (r.1, r.2, u)) (relaying R x b) s := avg_under ..
theorem stock_ora (z r name κ d F) : avg ((stock R C H v G).host (.sum (.ora z) r name) (κ, Up.Tokens.Held.State.start, d)) F =
    F (G (.inl z), κ, Up.Tokens.Held.State.start, d) := by
  refine (stock_sum ..).trans ((congrArg (avg · _) (fixed_map ..)).trans ((Hyb.avg_map ..).trans ?_))
  exact (congrArg (avg · _) (fixed_up G _)).trans ((fixed_still ..).trans ((val_map ..).trans ((Up.Tokens.val_ora reads_still ..).trans rfl)))
theorem moved_ora (z r name b κ F) : avg ((moved R C H v G).host (.sum (.ora z) r name) (b, κ, Up.Tokens.Held.State.start)) F =
    F (G (.inl z), b, κ, Up.Tokens.Held.State.start) :=
  (avg_under ..).trans ((val_map ..).trans ((val_held R C H _ κ _ v (.sum (.ora z) ..) _ .start).trans ((fixed_still ..).trans
    ((val_map ..).trans ((Up.Tokens.val_ora reads_still ..).trans rfl)))))
theorem sum_step (κ : Up.Keys E) {d d₀} (lift : Tamper.Lifted R (S.whole κ) d d₀) (y x r name s s') (l : Like R (S.whole κ) s s') (F F')
    (same : ∀ z, F (z, κ, s, d) ≤ F' (z, ⟨added κ.table s.e, d₀, y⟩, κ, s'))
    (le : ∀ z u u', Like R (S.whole κ) u u' → u.e = s.e → u.lists = s.lists → u.fixed = (s.fixed || !x.isOra) →
      F (z, κ, u, d) ≤ F' (z, ⟨added κ.table s.e, d₀, y⟩, κ, u')) :
    avg ((stock R C H v G).host (.sum x r name) (κ, s, d)) F ≤
      avg ((moved R C H v G).host (.sum x r name) (⟨added κ.table s.e, d₀, y⟩, κ, s')) F' := by
  refine (stock_sum ..).trans_le (le_of_le_of_eq ?_ (moved_host ..).symm)
  have eq (j) : (d.disk r (name j) j).isSome = (d₀.disk r (name j) j).isSome := by rw [lift]; exact Option.isSome_map
  simp only [relaying]
  rcases guarded_cases (R := R) d₀ r name x with ⟨m, rfl, n⟩ | ⟨n, u⟩
  · rw [guarded, guarded, if_neg (by simpa only [eq] using n), if_neg n, val_pure]; exact (avg_pure ..).trans_le (same _)
  obtain ⟨_, rfl, n'⟩ | ⟨-, u'⟩ := guarded_cases (R := R) d r name x
  · exact (n' (by simpa only [eq] using n _ rfl)).elim
  rw [u, u', val_map, fixed_map, Hyb.avg_map, fixed_up]
  refine le_of_le_of_eq ?_ (val_held R C H _ κ _ v (.sum ..) _ s').symm
  rw [serve, ← l.e]
  refine sum_le _ l x r _ _ (fun z e j m => ?_) _ _ le
  obtain ⟨z, e⟩ := Option.isSome_iff_exists.1 (n z e j m)
  rw [Up.Held.stored, lift]
  simp [Up.Held.stored, e, Up.Held.Rosters.share, add_comm]
theorem rest (κ : Up.Keys E) {d d₀} (lift : Tamper.Lifted R (S.whole κ) d d₀) (y p) (free : Law.Calls hands p 0) :
    val (stock R C H v G).host (stock R C H v G).fin p (κ, Up.Tokens.Held.State.start, d) ≤
      val (moved R C H v G).host (moved R C H v G).fin p (⟨κ.table, d₀, y⟩, κ, Up.Tokens.Held.State.start) := by
  refine val_le_free (σ := Up.Keys E × Up.Tokens.Held.State S (Vec 5 Fq) × Disks S) (τ := Relays S) (fun a b => ∃ s s', a = (κ, s, d) ∧
    b = (⟨added κ.table s.e, d₀, y⟩, κ, s') ∧ Like R (S.whole κ) s s' ∧ (s.fixed = false → s.e = 0)) ?_ ?_ p free _ _
    ⟨.start, .start, rfl, congrArg (fun T => ((⟨T, d₀, y⟩ : Bare S), κ, Up.Tokens.Held.State.start)) (by simp [added, Up.Tokens.Held.State.start]),
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => trivial, rfl, rfl, rfl⟩, fun _ => rfl⟩
  · rintro a _ _ ⟨s, s', rfl, rfl, l, -⟩
    refine (stock_fin ..).trans_le (le_of_le_of_eq ?_ (moved_fin ..).symm)
    rw [l.mus, l.e, PMF.map_apply, PMF.map_apply]
    exact ENNReal.tsum_le_tsum fun b => by split_ifs <;> first | exact le_rfl | exact zero_le | simp_all
  rintro x _ _ F F' hx ⟨s, s', rfl, rfl, l, zero⟩ le
  have same (r) := le r (κ, s, d) _ ⟨s, s', rfl, rfl, l, zero⟩
  rcases x with e | ⟨x, r, name⟩ | q | ⟨p, ρ⟩ | ⟨r, i, n⟩
  case hand => exact (hx rfl).elim
  case list => exact (hx rfl).elim
  case sum =>
    exact sum_step R C H v G κ lift y x r name s s' l F F' same fun z u u' k e1 _ e3 => le z (κ, u, d) _
      ⟨u, u', rfl, by rw [e1]; rfl, k, fun f => e1.trans (zero (by rw [e3] at f; exact (Bool.or_eq_false_iff.1 f).1))⟩
  case token =>
    refine (stock_host ..).trans_le (le_of_le_of_eq ?_ ((moved_host ..).trans ((val_map ..).trans (val_sample ..))).symm)
    simp only [handing]
    rw [fixed_still, val_map]
    exact (val_sample ..).trans_le (avg_le_avg fun y _ => same y)
  refine ((stock_host R C H v G (.add e) κ (s, d) F).trans (avg_pure ..)).trans_le (le_of_le_of_eq ?_ ((moved_host ..).trans ((val_map ..).trans
    ((val_held R C H _ κ _ v (.add e) _ s').trans (avg_pure ..)))).symm)
  rw [Up.Tokens.Held.State.add, Up.Tokens.Held.State.add, ← l.fixed]
  by_cases n : ¬ s.fixed ∧ R.spare e
  · rw [if_pos n, if_pos n]
    refine le _ (κ, _, d) _ ⟨_, { s' with e := e, fixed := true }, rfl, ?_,
      ⟨rfl, rfl, l.lists, l.blocks, l.used, l.mus, l.stage, l.rest⟩, nofun⟩
    simp [added, zero (by simpa using n.1)]; rfl
  · rw [if_neg n, if_neg n]; exact same _
theorem stock_first (F) : avg (stock R C H v G).first F = avg (fixed (fun z => G (.inl z)) (Two.Up.start E)) fun κ => avg (unif _) fun a =>
    let y := R.targets.shared (S.whole κ) a; F ((κ.table.toPublic, y.1), κ, Up.Tokens.Held.State.start, y.2) := by
  refine (congrArg (avg · _) ((first_on ..).trans (fixed_bind ..))).trans ((Hyb.avg_bind' ..).trans ?_)
  refine (congrArg (avg · _) (fixed_up G _)).trans ?_
  exact congrArg _ (funext fun κ => (Hyb.avg_bind' ..).trans (congrArg _ (funext fun a => avg_pure ..)))
/-- The game below the layer on offsets, for a caller that is shown the keys. -/
abbrev seen := (shown ((Up.Tokens.Held.held R C H v).fix fun z => G (.inl z)) (·.1)).under
  (Graupel.Release.passing (Up.Tokens.Held.toHeld R α) (Up.Keys E)) fun c => G (.inr c)
theorem seen_first (F) : avg (seen R C H v G).first F = avg (fixed (fun z => G (.inl z)) (Two.Up.start E)) fun κ => avg (unif _) fun a =>
    let y := R.targets.shared (0 : S.Share) a
    F ((κ, κ.table.toPublic, y.1), ⟨Up.Sums.tableOf (fun z => G (.inl z)) κ.table.toPublic, y.2, fun _ => none⟩, κ, Up.Tokens.Held.State.start) := by
  refine ((first_passing ..).trans (held_first ..)).trans (congrArg _ (funext fun κ => ?_))
  have read (z fin) := (val_held R C H (fun z => G (.inl z)) κ (fun c => G (.inr c)) v (.sum (.ora z) 0 0) fin .start).trans
    ((fixed_still ..).trans ((val_map ..).trans (Up.Tokens.val_ora reads_still ..)))
  exact (val_bind ..).trans ((read ..).trans ((val_bind ..).trans ((read ..).trans ((val_bind ..).trans
    ((read ..).trans ((val_bind ..).trans ((val_sample ..).trans (congrArg _ (funext fun a => val_pure ..)))))))))
theorem seen_fix : Game.fix _ ((Whole.Pass.relayPart R C H v).pull G) = seen R C H v G :=
  (Graupel.Release.side_eq ..).trans (congrArg (Up.Fix.under · (Graupel.Release.passing (Up.Tokens.Held.toHeld R α) _) fun c => G (.inr c))
    (fix_showing (Up.Tokens.Held.held R C H v) (·.1) fun z => G (.inl z)))
end
theorem profile_held : (Up.Tokens.Held.toHeld R α).Profile Ask.isOra Call.isOra id :=
  (counts_held (R := R) (look := fun (a : α) _ _ => a)).profile
theorem only_held (i) : Tamper.Only Call.isOra ((Up.Tokens.Held.toHeld R α).first i) := ⟨rfl, fun _ => ⟨rfl, fun _ => ⟨rfl, fun _ _ => trivial⟩⟩⟩
variable [Nonempty (Up.Keys E)] (pass : D → Up.Keys E → Bool) (low : D → Up.Keys E → Up.Keys E) (disks : D → Up.Keys E → Disks S → Disks S)
  (disks₀ : D → Disks S → Disks S) (tab : D → Up.Table E → Up.Table E) (μ : D₀ → Up.Keys E → PMF (Up.Keys E)) (cut : Up.Keys E → ρ)
  (refill : ρ → Up.Table E → Up.Table E)
abbrev moving (α : Type) (lost : α) := IdealKeygen.relayed (D := D₀) (Tamper.passing (Graupel.Release.passing (Up.Tokens.Held.toHeld R α)
  (Up.Keys E)) Ask.isOra any lost id fun d s => pure ⟨tab d s.T, disks₀ d s.d, s.y⟩) (onBelow Ask.isOra) any id id
    fun (κ : Up.Keys E) s => (s.1, ⟨refill (cut κ) s.2.T, s.2.d, s.2.y⟩)
theorem relayed_le (fits : Fits R) (lost : α) (table : ∀ d κ, (low d κ).table = tab d κ.table)
    (whole : ∀ d κ, S.whole (low d κ) = S.whole κ)
    (keep : ∀ d κ x x₀, Tamper.Lifted R (S.whole κ) x x₀ → Tamper.Lifted R (S.whole κ) (disks d κ x) (disks₀ d x₀))
    (filled : ∀ c κ, ∀ k ∈ (μ c κ).support, refill (cut k) κ.table = k.table ∧ S.whole k = S.whole κ) (B)
    (free : ∀ i, Law.Calls (onBelow (onBelow hands)) (B i) 0) :
    let L := Whole.Pass.handed R C H v; let L' := Whole.Pass.held R C H v
    Game.chance (IdealKeygen.keyed pass low μ (ν := L.ν) (f := L.first) (h := L.host) (l := L.last) Ask.isOra id id fun d κ s => (s.1, disks d κ s.2)) B ≤
      Game.chance (IdealKeygen.keyed pass low μ (ν := L'.ν) (f := L'.first) (h := L'.host) (l := L'.last) Call.isOra id id fun _ _ s => s)
        ((moving R disks₀ tab cut refill α lost).run B) := by
  intro L L'
  have := @Up.Sums.top_countable E
  have : ∀ z, Countable (Both S z) := by rintro (z | z) <;> infer_instance
  refine le_of_le_of_eq ?_ (chance_relayed' (no := any) (no' := any) (Graupel.Release.passing (Up.Tokens.Held.toHeld R α) (Up.Keys E)) L'
    (profile_held (α := α) R) (fun _ => only_held (α := α) R _) (fun _ _ => trivial) lost id (fun d s => ⟨tab d s.T, disks₀ d s.d, s.y⟩)
    (fun d s => (pass d s.1, low d s.1, s.2)) id id (fun κ s => ⟨refill (cut κ) s.T, s.d, s.y⟩) (fun y => (y.1, (), y.2))
    (fun c _ s => μ c s.1) (fun κ s => (κ, κ, s.2))
    (fun y => (y.1, (), y.2)) (fun _ => rfl) B).symm
  refine twice_le (V := Both S) B _ _ (Δ := L) (Δ' := (Graupel.Release.passing (Up.Tokens.Held.toHeld R α) (Up.Keys E)).comp L') (.self L)
    (Whole.Pass.relayPart R C H v)
    (fun G => worth_mapped (M := shown (stock R C H v G) (·.1)) (fix_showing (Up.Tokens.Held.handed R C H v) (·.1) G) rfl
      (fun d s => (pass d s.1, low d s.1, s.2.1, disks d s.1 s.2.2)) _ _ _ .rfl .rfl .rfl .rfl B)
    (fun G => worth_mapped (M := seen R C H v G) (seen_fix R C H v G) rfl
      (fun d s => (pass d s.2.1, ⟨tab d s.1.T, disks₀ d s.1.d, s.1.y⟩, low d s.2.1, s.2.2)) _ _ _ .rfl .rfl .rfl .rfl B) fun G => ?_
  have targets : R.targets.Fits := ⟨(fits.base.each 0).roster.unit, (fits.base.each 0).roster.apart, fun r => (fits.base.each r).room.1,
    fun r => (fits.base.each r).few⟩
  refine ((first_shown ..).trans (stock_first ..)).trans_le (le_of_le_of_eq (avg_le_avg fun κ m => ?_) (seen_first ..).symm)
  rw [(Two.Up.Sums.start_keys _ m).1, Up.avg_shift fun k => (R.targets.away 0).coeff (k.val + 1) • S.whole κ]
  refine Hyb.avg_mono _ fun a => ?_
  have e := targets.shared_add (S.whole κ) (fun _ => 0) a
  have lift : Tamper.Lifted R (S.whole κ) (R.targets.shared (S.whole κ) (a + fun k => (R.targets.away 0).coeff (k.val + 1) • S.whole κ)).2
      (R.targets.shared 0 a).2 := by rw [e]; rfl
  dsimp only
  rw [congrArg Prod.fst e]
  refine ahead_at (M := shown (stock R C H v G) (·.1)) (M' := seen R C H v G) (Law.Calls (onBelow (onBelow hands)) · 0) (fun _ _ _ h => h)
    (fun _ _ h r => by simpa using h.2 r) (fun x F F' hx le => ?_) (fun _ => rfl) (fun c k mk => ⟨rfl, fun q hq => ?_⟩) _ (free _)
  swap
  refine early_at (M := shown (stock R C H v G) (·.1)) (M' := seen R C H v G) (Law.Calls (onBelow hands) · 0) (fun _ _ _ h => h)
    (fun _ _ h r => by simpa using h.2 r) (fun x F F' hx le => ?_) (fun d q h u => ⟨u, ?_⟩) _ (IdealKeygen.calls_erase hq)
  swap
  · have := rest R C H v G (low d k) ((congrArg (Tamper.Lifted R · _ _) (whole d k)).mpr (keep d k _ _
      ((congrArg (Tamper.Lifted R · _ _) (filled c κ k mk).2).mpr lift))) (fun _ => none) _ (Tamper.calls_erase h)
    rw [table, ← (filled c κ k mk).1] at this
    exact this
  all_goals
    rcases x with _ | ⟨z | _ | _ | _ | _ | _ | _, r, name⟩ | _ | _ | _ <;> try cases hx
    exact (stock_ora R C H v G z r name _ _ F).trans_le ((le _).trans_eq (moved_ora R C H v G z r name _ _ F').symm)
end Relayed
theorem relays : Relayed := fun E _ Z o C fits B free => Relayed.relayed_le (rosters E Z C) caps 0 Graupel.Release.given Change.passes
  Change.low (Change.records E (Z.f + 1) Z.N C) (·.disks E (Z.f + 1) Z.N C 0) Change.below (low o) halves IdealKeygen.below fits (none, [])
  (fun _ _ => rfl) (fun _ _ => rfl) Tamper.lifted_records
  (fun _ _ _ m => ⟨(low_facts m).1, congrArg (setup E Z C).secret (low_facts m).2.1⟩) B (Avoids.resharing_eq ▸ free)
end Graupel.Turns.Keys.WithTokens

import Graupel.Proof.IdealKeygen.Waits
import Graupel.Proof.Tamper.Release.Known
open Common.Hop Graupel.Proof Graupel.Proof.Up
/-! # Graupel after the ideal key generation: from stored shares down to the ideal signer -/
noncomputable section
namespace Graupel.IdealKeygen
open Classical Function Common Graupel.Proof.Hops.Tool
open Common (Layer)
open Graupel.Proof.Hops.Tool.Hyb (val_pure)
open Graupel.Proof.Sign (Top Caps Holder)
open Graupel.Proof.Two Graupel.Proof.Two.Whole Graupel.Proof.Two.Up Graupel.Proof.Two.Up.Held
open Graupel.Release (Freed left_host val_mapped val_start sums_reads signer_reads first_passing left_eq right_eq shown
  first_shown reads_marked)
open Graupel.Tamper hiding widen erase host_live host_refused serve_widen val_live Waits Fresh Hop5 Rare Always control toHanded holders handed held
  shares middle asks Known Relayed Avoids toWide toHeld toSign sign
theorem Free.relayed {I Q α I' Q' α' D ρ ρ' : Type} {R : Q → Type} {R' : Q' → Type} {L : Layer I R α I' R' α'} {m m'} [Nonempty ρ']
    (h : Free L m m') {o no shown} {up : ρ' → ρ} {store} : Free (relayed (D := D) L o no shown up store) (onBelow m) (onBelow m') := by
  have wide {β : Type} {p : Prog (Q' ⊕ L.Z) (Two R' L.V) β} (u : Law.Calls (onBelow m') p 0) :
      Law.Calls (onBelow (onBelow m')) (p.via (widen (D := D) (ρ' := ρ'))) 0 := Law.calls_iff.2 (spends_widen (Law.calls_iff.1 u))
  refine ⟨fun i => Law.calls_map.2 (Law.calls_map.2 (wide (h.first i))), fun x s hx => ?_, fun a s => wide (h.last ..)⟩
  rcases x with x | d
  · exact calls_ite (Law.calls_map.2 (wide (h.host x _ hx))) trivial
  · obtain ⟨_ | t, s⟩ := s
    exacts [trivial, ⟨le_rfl, fun _ => trivial⟩]
theorem calls_erase {Q D ρ α : Type} {R : Q → Type} {m} {p : Prog (Q ⊕ D) (Drawn R D ρ) α} (h : Law.Calls (onBelow m) p 0) :
    Law.Calls m (erase p) 0 := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask y k ih =>
    rcases y with x | d
    exacts [⟨h.1, fun r => (Nat.zero_sub _).symm ▸ ih r (by simpa using h.2 r)⟩, ih none (h.2 none)]
theorem avoids : Avoids := fun E F T N C A _ _ _ i => by
  have a : Free (Tamper.toWide F T N C) (onBelow fun _ => false) (onBelow handsCall) := by
    refine free_silent.passing fun _ _ => ?_; exact ⟨le_rfl, fun _ => trivial⟩
  have b : Free (Tamper.control F T N C) (onBelow handsCall) (onBelow handsOp) := by
    refine (free_control ..).passing fun _ _ => ?_; trivial
  have c : Free (Tamper.toHanded F T N C) (onBelow handsOp) (onBelow hands) := by
    refine (free_toHanded ..).passing fun _ _ => ?_; trivial
  have d : Free (Tamper.Release.guard E T N C) (onBelow hands) (onBelow hands) := by
    refine (Tamper.Release.Avoids.free_guard _).passing fun _ _ => ?_; trivial
  rw [resharing_eq]
  exact (Free.relayed d).run ((Free.relayed c).run ((Free.relayed b).run ((Free.relayed a).run fun i =>
    Whole.calls_unmarked (by rintro ((_ | _) | _) <;> exact Bool.false_ne_true) (A i)))) i
section
variable {D D' D₀ ρ : Type} [Nonempty ρ] {E : Two.Sign.Engine} [Nonempty (Up.Keys E)] {C : Caps} {S : Two.Up.Setup E} (R : Rosters S) (H : ℕ)
  (pass : D → Up.Keys E → Bool) (low : D → Up.Keys E → Up.Keys E) (disks : D → Up.Keys E → Disks S → Disks S) (disks₀ : D → Disks S → Disks S)
  (tab : D → Up.Table E → Up.Table E) (μ : D₀ → Up.Keys E → PMF (Up.Keys E)) (cut : Up.Keys E → ρ) (refill : ρ → Up.Table E → Up.Table E)
abbrev moving (α : Type) (lost : α) := relayed (D := D₀) (passing (Graupel.Release.passing (Reductions.toHeld R α) (Up.Keys E)) Ask.isOra any lost id
  fun d s => pure ⟨tab d s.T, disks₀ d s.d, s.y⟩) (onBelow Ask.isOra) any id id
    fun (κ : Up.Keys E) s => (s.1, ⟨refill (cut κ) s.2.T, s.2.d, s.2.y⟩)
omit [Nonempty ρ] in
open Graupel.Tamper.Release.Relayed (moved moved_first stock_fix moved_fix profile_moved only_moved) in
theorem relayed_le {α : Type} (v : Up.Held.Ends E α) (fits : R.Fits) (lost : α) (table : ∀ d κ, (low d κ).table = tab d κ.table)
    (whole : ∀ d κ, S.whole (low d κ) = S.whole κ)
    (keep : ∀ d κ x x₀, Lifted R (S.whole κ) x x₀ → Lifted R (S.whole κ) (disks d κ x) (disks₀ d x₀))
    (filled : ∀ c κ, ∀ k ∈ (μ c κ).support, refill (cut k) κ.table = k.table ∧ S.whole k = S.whole κ) (B)
    (free : ∀ i, Law.Calls (onBelow (onBelow hands)) (B i) 0) :
    let L := Graupel.Release.handed R C H v; let L' := Graupel.Release.held R C H v
    Game.chance (keyed pass low μ (ν := L.ν) (f := L.first) (h := L.host) (l := L.last) Ask.isOra id id fun d κ s => (s.1, disks d κ s.2)) B ≤
      Game.chance (keyed pass low μ (ν := L'.ν) (f := L'.first) (h := L'.host) (l := L'.last) Up.Held.Call.isOra id id fun _ _ s => s)
        ((moving R disks₀ tab cut refill α lost).run B) := by
  intro L L'
  have := @Up.Sums.top_countable E
  have : ∀ z, Countable (Both S z) := by rintro (z | z) <;> infer_instance
  refine le_of_le_of_eq ?_ (chance_relayed' (no := any) (no' := any) (Graupel.Release.passing (Reductions.toHeld R α) (Up.Keys E)) L'
    (profile_moved R) (only_moved R) (fun _ _ => trivial) lost id (fun d s => ⟨tab d s.T, disks₀ d s.d, s.y⟩)
    (fun d s => (pass d s.1, low d s.1, s.2)) id id (fun κ s => ⟨refill (cut κ) s.T, s.d, s.y⟩) (fun y => (y.1, (), y.2))
    (fun c _ s => μ c s.1) (fun κ s => (κ, κ, s.2))
    (fun y => (y.1, (), y.2)) (fun _ => rfl) B).symm
  refine twice_le (V := Both S) B _ _ (Δ := L) (Δ' := (Graupel.Release.passing (Reductions.toHeld R α) (Up.Keys E)).comp L') (.self L)
    (Graupel.Release.relayPart R C H v)
    (fun G => worth_mapped (M := shown (stock R C H v G) (·.1)) (stock_fix R C H v G) rfl
      (fun d s => (pass d s.1, low d s.1, s.2.1, disks d s.1 s.2.2)) _ _ _ .rfl .rfl .rfl .rfl B)
    (fun G => worth_mapped (M := moved R C H v G) (moved_fix R C H v G) rfl
      (fun d s => (pass d s.2.1, ⟨tab d s.1.T, disks₀ d s.1.d, s.1.y⟩, low d s.2.1, s.2.2)) _ _ _ .rfl .rfl .rfl .rfl B) fun G => ?_
  have targets : R.targets.Fits := ⟨(fits.each 0).roster.unit, (fits.each 0).roster.apart, fun r => (fits.each r).room.1,
    fun r => (fits.each r).few⟩
  refine ((first_shown ..).trans (stock_first ..)).trans_le (le_of_le_of_eq (avg_le_avg fun κ m => ?_) (moved_first ..).symm)
  rw [(Sums.start_keys _ m).1, Up.avg_shift fun k => (R.targets.away 0).coeff (k.val + 1) • S.whole κ]
  refine Hyb.avg_mono _ fun a => ?_
  have e := targets.shared_add (S.whole κ) (fun _ => 0) a
  have lift : Lifted R (S.whole κ) (R.targets.shared (S.whole κ) (a + fun k => (R.targets.away 0).coeff (k.val + 1) • S.whole κ)).2
      (R.targets.shared 0 a).2 := by rw [e]; rfl
  dsimp only
  rw [congrArg Prod.fst e]
  refine ahead_at (M := shown (stock R C H v G) (·.1)) (M' := moved R C H v G) (Law.Calls (onBelow (onBelow hands)) · 0) (fun _ _ _ h => h)
    (fun _ _ h r => by simpa using h.2 r) (fun x F F' hx le => ?_) (fun _ => rfl) (fun c k mk => ⟨rfl, fun q hq => ?_⟩) _ (free _)
  swap
  refine early_at (M := shown (stock R C H v G) (·.1)) (M' := moved R C H v G) (Law.Calls (onBelow hands) · 0) (fun _ _ _ h => h)
    (fun _ _ h r => by simpa using h.2 r) (fun x F F' hx le => ?_) (fun d q h u => ⟨u, ?_⟩) _ (calls_erase hq)
  swap
  · have := relayed_val R C H v G (low d k) ((congrArg (Lifted R · _ _) (whole d k)).mpr (keep d k _ _ ((congrArg (Lifted R · _ _) (filled c κ k mk).2).mpr lift)))
      (fun _ => none) _ (Tamper.calls_erase h)
    rw [table, ← (filled c κ k mk).1] at this
    exact this
  all_goals
    rcases x with _ | ⟨z | _ | _ | _ | _, r, name⟩ | _ | _ <;> try cases hx
    exact (stock_ora R C H v G z r name _ _ F).trans_le ((le _).trans_eq (relay_ora R C H v G z r name _ _ F').symm)
omit [Nonempty (Up.Keys E)] in
theorem second (t) (g h) (hg : (fun z => t (.inl z)) = g) (hh : (fun z => t (.inr z)) = h) (F) :
    avg (fixed ((Graupel.Release.rightPart C R H).pull t) (raise (right (right ((fun κ => (bare κ.table.toPublic, κ,
        ((κ.k, E.key κ.x), Sign.Tries.start, ()), Freed.start)) <$> (Up.start E).via fun z => call (Sum.inr z)) >>= fun y =>
        (fun r => (id r.1.1, y.2.1, r.1.2, r.2)) <$>
        ((Graupel.Release.toSign R C H Sign.Output).first y.1).serve ((Graupel.Release.sign C E).inner _) y.2.2) >>= fun y =>
        (fun r => (id r.1.1, y.2.1, r.1.2, r.2)) <$> ((Reductions.toHeld R Sign.Output).first y.1).serve
          (((Graupel.Release.toSign R C H Sign.Output).comp (Graupel.Release.sign C E)).inner _) y.2.2))) F =
      avg (fixed g (Up.start E)) fun κ => avg (unif _) fun a => F ((bare κ.table.toPublic, (R.targets.shared 0 a).1), κ,
        ⟨Sums.tableOf g (bare κ.table.toPublic), (R.targets.shared 0 a).2, fun _ => none⟩,
        (Sums.tableOf g (bare κ.table.toPublic), Held.State.start), ((κ.k, E.key κ.x), Sign.Tries.start, ()), Freed.start) := by
  subst hg hh
  have e : Game.fix ((Graupel.Release.toSign R C H Sign.Output).comp (Graupel.Release.sign C E))
      (fun z => (Graupel.Release.rightPart C R H).pull t (.inr z)) = Graupel.Release.signer C R H fun z => t (.inl z) :=
    (fix_comp ..).trans (congrArg _ (funext fun e => e.elim))
  refine (avg_first ((Graupel.Release.toSign R C H Sign.Output).comp (Graupel.Release.sign C E)) ((Graupel.Release.rightPart C R H).pull t) e
    (β := Sign.Public E.toEngine × Up.Keys E × ((Graupel.Release.toSign R C H Sign.Output).comp (Graupel.Release.sign C E)).σ)
    (δ := Up.Given S × Up.Keys E × Bare S × ((Graupel.Release.toSign R C H Sign.Output).comp (Graupel.Release.sign C E)).σ) _
    (fun y => (Reductions.toHeld R Sign.Output).first y.1) (·.2.2) (fun y r => (id r.1.1, y.2.1, r.1.2, r.2)) (·.2.2)
    (fun y r => (id r.1.1, y.2.1, r.1.2, r.2)) .rfl .rfl F).trans ?_
  refine (avg_first (Graupel.Release.sign C E) (fun z => (Graupel.Release.rightPart C R H).pull t (.inr z))
    (M := (Graupel.Release.sign C E).fix fun z => t (.inl z)) rfl (β := Sign.Public E.toEngine × Up.Keys E × (Graupel.Release.sign C E).σ)
    (δ := Sign.Public E.toEngine × Up.Keys E × ((Graupel.Release.toSign R C H Sign.Output).comp (Graupel.Release.sign C E)).σ) _
    (fun y => (Graupel.Release.toSign R C H Sign.Output).first y.1) (·.2.2)
    (fun y r => (id r.1.1, y.2.1, r.1.2, r.2)) (·.2.2) (fun y r => (id r.1.1, y.2.1, r.1.2, r.2)) .rfl .rfl _).trans ?_
  refine (congrArg (avg · _) ((congrArg _ (raise_map ..)).trans ((fixed_map ..).trans (congrArg _ (congrArg _ (raise_lower (Up.start E)))))))
    |>.trans ((Hyb.avg_map ..).trans (congrArg _ (funext fun κ => ?_)))
  have y {δ} (f : δ → _ → ENNReal) := (reads_marked C fun z => t (.inl z)).yields f
  refine (congrArg (fun u => val (Up.beside u _) _ _ _) (show _ = fun e => e.elim from funext fun e => e.elim)).trans ?_
  exact (y _ _ _ _).trans ((y _ _ _ _).trans ((y _ _ _ _).trans ((val_pure ..).trans (val_start R _ _ _ (signer_reads R H _ · 0 0) ..))))
variable (down : D → D') (shift : D' → Holder × GeneratorSeed → Holder × GeneratorSeed)
open Graupel.Tamper.Release.Known (above beneath aboveMove beneathMove rest) in
theorem known_le (fits : R.Fits) (cap : C.tries ≤ 2 ^ 60) (table : ∀ d κ, (low d κ).table = tab d κ.table)
    (keys : ∀ d κ, shift (down d) (κ.k, E.key κ.x) = ((low d κ).k, E.key (low d κ).x))
    (pk : ∀ d κ, κ.k.pk = κ.table.pk → (low d κ).k.pk = (low d κ).table.pk)
    (filled : ∀ c κ, ∀ k ∈ (μ c κ).support, refill (cut k) κ.table = k.table ∧ refill (cut k) (blank κ.table) = k.table ∧
      (κ.k.pk = κ.table.pk → k.k.pk = k.table.pk)) (B) :
    let L := Graupel.Release.asks R C H Graupel.Release.given
    (floods (Top.dist E) R.most H (SumRequest.ideal (2 ^ C.bits))).chance ((keyed pass low μ (ν := L.ν) (f := L.first) (h := L.host) (l := L.last)
      Up.Held.Call.isOra id id fun _ _ s => s).run ((moving R disks₀ tab cut refill _ (none, [])).run ((relayed (passing (Graupel.Release.guard R)
        Ask.isOra any (none, []) id fun (d : D) s => pure (low d s.1, s.2)) (onBelow Ask.isOra) any (Prod.map bare id) cut
          fun κ s => (s.1, κ, s.2.2)).run B))) ≤
    Game.chance (twice (I₀ := Unit) (Graupel.Release.sign C E) Sign.Call.isOra any false (fun d s => (true, (shift d s.1.1, s.1.2), s.2))
      (fun _ => (fun κ => (bare κ.table.toPublic, κ, ((κ.k, E.key κ.x), .start, ()), Freed.start)) <$> (Up.start E).via fun z => call (Sum.inr z))
      (fun c κ _ => μ c κ) fun κ s => (cut κ, ((κ.k, E.key κ.x), s.1.2), s.2))
      ((relayed (passing (Graupel.Release.toSign R C H Sign.Output) Up.Held.Call.isOra any none down fun d s => pure (tab d s.1, s.2))
        (onBelow Up.Held.Call.isOra) any id id fun b s => (s.1, refill b s.2.1, s.2.2)).run
        ((relayed (passing (Reductions.toHeld R Sign.Output) Ask.isOra any none id fun d s => pure ⟨tab d s.T, disks₀ d s.d, s.y⟩)
          (onBelow Ask.isOra) any id id fun b s => (s.1, ⟨refill b s.2.T, s.2.d, s.2.y⟩)).run B)) := by
  intro L
  have := @Up.Sums.top_countable E
  have : ∀ z : Sign.Top ⊕ Offsets.Cell 128, Countable (Two (Top.Ans E) (fun _ => S.Share × Values) z) := by
    rintro (z | z) <;> infer_instance
  refine (chance_boxed' (no := any) L (floods (Top.dist E) R.most H (SumRequest.ideal (2 ^ C.bits))) (fun b _ => b) (fun _ _ => rfl)
    (fun _ => rfl) (fun d s => (pass d s.1, low d s.1, s.2)) id (fun c _ s => μ c s.1) (fun κ s => (κ, κ, s.2)) _).trans_le ?_
  refine (chance_relayed' (no := any) (no' := any) (Graupel.Release.passing (Reductions.toHeld R _) (Up.Keys E)) _
    (Tamper.Release.Relayed.profile_moved R) (Tamper.Release.Relayed.only_moved R) (fun _ _ => trivial) _ _ _ _ _ _
    (fun κ s => ⟨refill (cut κ) s.T, s.d, s.y⟩) _ _ _ (fun y => (y.1, (), y.2)) (fun _ => rfl) _).trans_le ?_
  refine (chance_relayed' (no := any) (no' := any) (Graupel.Release.guard R) _ (Tamper.Release.Avoids.profile_guard R)
    (fun _ => trivial) (fun _ _ => trivial) _ _ _ _ _ _ (fun κ s => (κ, s.2)) _ _ _ (fun y => (Prod.map bare id y.1, (), y.2)) (fun _ => rfl) B).trans_le ?_
  refine le_of_le_of_eq ?_ (chance_relayed (no := any) (no' := any) (Graupel.Release.toSign R C H Sign.Output) (Graupel.Release.sign C E)
    (Graupel.Release.counts_toSign R C H Sign.Output).profile (fun _ => ⟨rfl, fun _ => ⟨rfl, fun _ => ⟨rfl, fun _ => trivial⟩⟩⟩)
    (fun _ _ => trivial) _ _ _ _ _ _ (fun b s => (refill b s.1, s.2)) _ _ _ _).symm
  refine le_of_le_of_eq ?_ (chance_relayed (no := any) (no' := any) (Reductions.toHeld R Sign.Output) _
    (counts_held (R := R) (look := fun (a : Sign.Output) _ _ => a)).profile (fun _ => ⟨rfl, fun _ => ⟨rfl, fun _ => ⟨rfl, fun _ _ => trivial⟩⟩⟩)
    (fun _ _ => trivial) _ _ _ _ _ _ (fun b s => ⟨refill b s.T, s.d, s.y⟩) _ _ _ B).symm
  refine twice_le B _ _ (Graupel.Release.leftPart C R H) (Graupel.Release.rightPart C R H)
    (fun t => worth_mapped (M := above C R H (fun z => t (.inl z)) fun z => t (.inr z)) (left_eq C R H t) rfl
      (aboveMove R H pass low disks₀ tab _ _) _ _ _ .rfl .rfl .rfl .rfl B)
    (fun t => worth_twice (M := beneath C R H (fun z => t (.inl z)) fun z => t (.inr z)) (right_eq C R H t)
      (beneathMove R H disks₀ tab down shift _ _) _ _ _ .rfl .rfl .rfl .rfl B) fun t => ?_
  generalize hg : (fun z => t (.inl z)) = g; generalize hh : (fun z => t (.inr z)) = h
  refine ((first_under ..).trans ((first_passing ..).trans (flooded_first ..))).trans_le
    (le_of_le_of_eq (avg_le_avg fun κ hκ => ?_) (second R H t g h hg hh _).symm)
  obtain ⟨same, pk₀⟩ := Two.Up.Sums.start_keys g hκ
  refine (val_start R g h _ (sums_reads R H g · 0 0) ..).trans_le (avg_le_avg fun a _ => (val_pure ..).trans_le ?_)
  rw [same, show Sums.tableOf g (bare κ.table.toPublic) = blank κ.table from congrArg blank same]
  refine ahead_all (M := above C R H g h) (M' := beneath C R H g h) (fun x F F' hx le => ?_) (fun _ => rfl) (fun c k mk => ⟨rfl, fun q => ?_⟩) _
  swap
  refine early_all (M := above C R H g h) (M' := beneath C R H g h) (fun x F F' hx le => ?_) (fun d q _ => ⟨rfl, ?_⟩) _
  swap
  · obtain ⟨f₁, f₂, f₃⟩ := filled c κ k mk
    have := rest R H g h fits cap (low d k) (pk d k (f₃ pk₀)) ⟨tab d k.table, disks₀ d (R.targets.shared 0 a).2, fun _ => none⟩ q
    rw [table, ← keys] at this
    dsimp only [id]
    rw [f₁, f₂]
    exact this
  all_goals
    rcases x with _ | ⟨z | _ | _ | _ | _, r, name⟩ | _ | _ <;> try cases hx
    refine (left_host ..).trans_le ((Graupel.Release.held_host ..).trans_le (le_of_le_of_eq ?_ (Graupel.Release.held_host ..).symm))
    refine (val_mapped ..).trans_le (le_of_le_of_eq ?_ (val_mapped ..).symm)
    refine (sums_reads ..).trans_le (le_of_le_of_eq ?_ (signer_reads ..).symm)
    exact le _
end
theorem relays : Relayed := fun E _ T N C fits B free => relayed_le (C := caps) (rosters E T N C) 0 Change.passes Change.low
  (Change.records E T N C) (·.disks E T N C 0) Change.below Choice.low halves below Graupel.Release.given fits (none, [])
  (fun _ _ => rfl) (fun _ _ => rfl) lifted_records
  (fun _ _ _ m => ⟨(low_facts m).1, congrArg (setup E T N C).secret (low_facts m).2.1⟩) B (resharing_eq ▸ free)
theorem known : Known := fun E _ T N C fits B => known_le (C := caps) (rosters E T N C) 0 Change.passes Change.low (·.disks E T N C 0)
  Change.below Choice.low halves below Change.shift Tamper.shifted fits le_rfl (fun _ _ => rfl)
  (fun d κ => congrArg (Prod.mk (d.gamma.move κ.k)) (seedOf_add κ.x d.seed).symm) (fun _ _ h => h)
  (fun _ _ _ m => ⟨(low_facts m).1, (low_facts m).1, fun h => (low_facts m).2.2.1.trans (h.trans ((low_facts m).1 ▸ rfl))⟩) B
end Graupel.IdealKeygen

import Graupel.Turns.Keys.Proof.Tokens.Relayed
import Graupel.Turns.Whole.Proof.Pass.Known
open Common.Hop Graupel.Proof Graupel.Proof.Up
/-! # After key generation, Graupel with tokens: a lock that opens belongs to an attempt that the layer guard lists -/
noncomputable section
namespace Graupel.Turns.Keys.WithTokens
open Classical Function Common Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_pure)
open Graupel.Proof.Sign (Top Caps Holder)
open Graupel.Proof.Two
open Graupel.Proof.Two.Up.Tokens.Held (Rosters Fits Ask Call Disks Bare Values floods flooded_first val_le_lost counts_sign)
open Graupel.Turns.Whole.Pass (signer reads_marked)
open Graupel.Turns.Whole.Pass.Below (left_lost left_stays left_fin right_fin left_host held_host guarded_step val_mapped val_start
  sums_reads signer_reads rightPart left_eq right_eq)
open Graupel.Release (Freed first_passing)
open Graupel.Tamper (Change any early_all)
open Graupel.IdealKeygen (halves bare blank chance_boxed' chance_relayed chance_relayed' twice_le worth_mapped worth_twice avg_first
  ahead_all)
namespace Known
variable {D D' D₀ ρ : Type} {E : Two.Sign.Engine} {C : Caps} {S : Two.Up.Setup E} (R : Rosters S) (H : ℕ)
section
variable (g : (z : Sign.Top) → z.Ans E) (h : Offsets.Cell 128 → S.Share × Values)
variable (C) in
abbrev upper := Whole.Pass.Below.left C R H g h
variable (C) in
abbrev beneath := Whole.Pass.Below.right C R H g h
theorem rest (fits : Fits R) (cap : C.tries ≤ 2 ^ 60) (κ : Up.Keys E) (pk : κ.k.pk = κ.table.pk) (d : Bare S) (p) :
    val (upper C R H g h).host (upper C R H g h).fin p ((κ, ⟨0, [], fun _ => none, []⟩), d, (κ, Up.Tokens.Held.State.start), (0 : SmudgeStep → ℕ)) ≤
      val (beneath C R H g h).host (beneath C R H g h).fin p
        (d, (κ.table, Up.Tokens.Held.State.start), ((κ.k, E.key κ.x), (Sign.Tries.start, ()), fun _ => none), Freed.start) := by
  by_cases ex : R.Exact κ
  swap; · exact ((left_stays C R H g h).zero (left_lost C R H g h) _ _ (.inl ex)).trans_le zero_le
  refine val_le_lost (fun s t => ∃ γ d a b, s = ((κ, γ), d, a) ∧ t = (d, b) ∧ Whole.Pass.Below.Joined C R H g κ γ a b) _ (left_lost C R H g h)
    (left_stays C R H g h) ?_ ?_ _ _ _ ⟨_, _, _, _, rfl, rfl, .start, (0 : SmudgeStep → ℕ), .start, 0, .start, rfl, rfl,
      .start, .start, fun _ _ e => e.elim nofun nofun, .start, List.Subset.refl _⟩
  · rintro o _ _ ⟨γ, d, _, _, rfl, rfl, s, c, u, zs, n, rfl, rfl, -, -, -, -, sub⟩
    refine (left_fin ..).trans_le (le_of_le_of_eq (le_trans ?_ ((Graupel.fair E).1 g o _ _ _ sub)) (right_fin ..).symm)
    rw [pk, ← Hyb.avg_ind]
    exact Hyb.avg_mono _ fun b => by
      cases b
      exacts [by simp, PMF.coe_le_one _ _]
  · rintro x _ _ F F' ⟨γ, d, a, b, rfl, rfl, l⟩ next zero
    exact (left_host ..).trans_le (guarded_step H h fits cap ex pk l x d _ F' (fun _ _ _ _ l => next _ _ _ ⟨_, _, _, _, rfl, rfl, l⟩)
      fun _ _ _ d => zero _ _ (.inr d))
end
/-- The first step of the game below, before the choice. -/
theorem second (t) (g h) (hg : (fun z => t (.inl z)) = g) (_ : (fun z => t (.inr z)) = h) (F) :
    avg (fixed ((rightPart C R H).pull t) (raise (right (right ((fun κ => (bare κ.table.toPublic, κ,
        ((κ.k, E.key κ.x), (Sign.Tries.start, ()), fun _ => none), Freed.start)) <$> (Up.start E).via fun z => call (Sum.inr z)) >>= fun y =>
        (fun r => (id r.1.1, y.2.1, r.1.2, r.2)) <$>
        ((Up.Tokens.Held.toSign R C H Sign.Output).first y.1).serve ((Whole.Pass.tokens C E).inner _) y.2.2) >>= fun y =>
        (fun r => (id r.1.1, y.2.1, r.1.2, r.2)) <$> ((Up.Tokens.Held.toHeld R Sign.Output).first y.1).serve
          (((Up.Tokens.Held.toSign R C H Sign.Output).comp (Whole.Pass.tokens C E)).inner _) y.2.2))) F =
      avg (fixed g (Up.start E)) fun κ => avg (unif _) fun a => F ((bare κ.table.toPublic, (R.targets.shared 0 a).1), κ,
        ⟨Sums.tableOf g (bare κ.table.toPublic), (R.targets.shared 0 a).2, fun _ => none⟩,
        (Sums.tableOf g (bare κ.table.toPublic), Up.Tokens.Held.State.start), ((κ.k, E.key κ.x), (Sign.Tries.start, ()), fun _ => none), Freed.start) := by
  subst hg h
  let L := Up.Tokens.Held.toSign R C H Sign.Output; let Γ := Whole.Pass.tokens C E
  have e : Game.fix (L.comp Γ) (fun z => (rightPart C R H).pull t (.inr z)) = signer C R H fun z => t (.inl z) :=
    (fix_comp ..).trans (congrArg _ (funext fun e => e.elim))
  refine (avg_first (L.comp Γ) ((rightPart C R H).pull t) e (β := Sign.Public E.toEngine × Up.Keys E × (L.comp Γ).σ)
    (δ := Two.Up.Given S × Up.Keys E × Bare S × (L.comp Γ).σ) _
    (fun y => (Up.Tokens.Held.toHeld R Sign.Output).first y.1) (·.2.2) (fun y r => (id r.1.1, y.2.1, r.1.2, r.2)) (·.2.2)
    (fun y r => (id r.1.1, y.2.1, r.1.2, r.2)) .rfl .rfl F).trans ?_
  refine (avg_first Γ (fun z => (rightPart C R H).pull t (.inr z)) (M := Γ.fix fun z => t (.inl z)) rfl
    (β := Sign.Public E.toEngine × Up.Keys E × Γ.σ) (δ := Sign.Public E.toEngine × Up.Keys E × (L.comp Γ).σ) _
    (fun y => L.first y.1) (·.2.2) (fun y r => (id r.1.1, y.2.1, r.1.2, r.2)) (·.2.2) (fun y r => (id r.1.1, y.2.1, r.1.2, r.2))
    .rfl .rfl _).trans ?_
  refine (congrArg (avg · _) ((congrArg _ (raise_map ..)).trans ((fixed_map ..).trans (congrArg _ (congrArg _ (raise_lower (Up.start E)))))))
    |>.trans ((Hyb.avg_map ..).trans (congrArg _ (funext fun κ => ?_)))
  have y {δ} (f : δ → _ → ENNReal) := (reads_marked C fun z => t (.inl z)).yields f
  refine (congrArg (fun u => val (Up.beside u _) _ _ _) (show _ = fun e => e.elim from funext fun e => e.elim)).trans ?_
  exact (y _ _ _ _).trans ((y _ _ _ _).trans ((y _ _ _ _).trans ((val_pure ..).trans (val_start R _ _ _ (signer_reads R H _ · 0 0) ..))))
variable [Nonempty ρ] [Nonempty (Up.Keys E)] (pass : D → Up.Keys E → Bool) (low : D → Up.Keys E → Up.Keys E) (disks : D → Disks S → Disks S)
  (tab : D → Up.Table E → Up.Table E) (μ : D₀ → Up.Keys E → PMF (Up.Keys E)) (cut : Up.Keys E → ρ) (refill : ρ → Up.Table E → Up.Table E)
  (down : D → D') (shift : D' → Holder × GeneratorSeed → Holder × GeneratorSeed)
open Relayed (moving profile_held only_held) in
theorem known_le (fits : Fits R) (cap : C.tries ≤ 2 ^ 60) (table : ∀ d κ, (low d κ).table = tab d κ.table)
    (keys : ∀ d κ, shift (down d) (κ.k, E.key κ.x) = ((low d κ).k, E.key (low d κ).x))
    (pk : ∀ d κ, κ.k.pk = κ.table.pk → (low d κ).k.pk = (low d κ).table.pk)
    (filled : ∀ c κ, ∀ k ∈ (μ c κ).support, refill (cut k) κ.table = k.table ∧ refill (cut k) (blank κ.table) = k.table ∧
      (κ.k.pk = κ.table.pk → k.k.pk = k.table.pk)) (B) :
    let L := Whole.Pass.asks R C H Graupel.Release.given
    (floods (Top.dist E) R.most H (SumRequest.ideal (2 ^ C.bits))).chance ((IdealKeygen.keyed pass low μ (ν := L.ν) (f := L.first) (h := L.host) (l := L.last)
      Call.isOra id id fun _ _ s => s).run ((moving R disks tab cut refill _ (none, [])).run ((IdealKeygen.relayed (Tamper.passing
        (Whole.Pass.guard R) Ask.isOra any (none, []) id fun (d : D) s => pure (low d s.1, s.2)) (onBelow Ask.isOra) any (Prod.map bare id) cut
          fun κ s => (s.1, κ, s.2.2)).run B))) ≤
    Game.chance (IdealKeygen.twice (I₀ := Unit) (Whole.Pass.tokens C E) Sign.Tokens.Call.isOra any false
      (fun d s => (true, (shift d s.1.1, s.1.2), s.2))
      (fun _ => (fun κ => (bare κ.table.toPublic, κ, ((κ.k, E.key κ.x), (.start, ()), fun _ => none), Freed.start)) <$>
        (Up.start E).via fun z => call (Sum.inr z)) (fun c κ _ => μ c κ) fun κ s => (cut κ, ((κ.k, E.key κ.x), s.1.2), s.2))
      ((IdealKeygen.relayed (Tamper.passing (Up.Tokens.Held.toSign R C H Sign.Output) Call.isOra any none down
        fun d s => pure (tab d s.1, s.2)) (onBelow Call.isOra) any id id fun b s => (s.1, refill b s.2.1, s.2.2)).run
        ((IdealKeygen.relayed (Tamper.passing (Up.Tokens.Held.toHeld R Sign.Output) Ask.isOra any none id
          fun d s => pure ⟨tab d s.T, disks d s.d, s.y⟩) (onBelow Ask.isOra) any id id
          fun b s => (s.1, ⟨refill b s.2.T, s.2.d, s.2.y⟩)).run B)) := by
  intro L
  have := @Up.Sums.top_countable E
  have : ∀ z : Sign.Top ⊕ Offsets.Cell 128, Countable (Two (Top.Ans E) (fun _ => S.Share × Values) z) := by
    rintro (z | z) <;> infer_instance
  refine (chance_boxed' (no := any) L (floods (Top.dist E) R.most H (SumRequest.ideal (2 ^ C.bits))) (fun b _ => b) (fun _ _ => rfl)
    (fun _ => rfl) (fun d s => (pass d s.1, low d s.1, s.2)) id (fun c _ s => μ c s.1) (fun κ s => (κ, κ, s.2)) _).trans_le ?_
  refine (chance_relayed' (no := any) (no' := any) (Graupel.Release.passing (Up.Tokens.Held.toHeld R _) (Up.Keys E)) _
    (profile_held (α := Sign.Output) R) (fun _ => only_held (α := Sign.Output) R _) (fun _ _ => trivial) _ _ _ _ _ _
    (fun κ s => ⟨refill (cut κ) s.T, s.d, s.y⟩) _ _ _ (fun y => (y.1, (), y.2)) (fun _ => rfl) _).trans_le ?_
  refine (chance_relayed' (no := any) (no' := any) (Whole.Pass.guard R) _ (Avoids.profile_guard R) (fun _ => trivial) (fun _ _ => trivial)
    _ _ _ _ _ _ (fun κ s => (κ, s.2)) _ _ _ (fun y => (Prod.map bare id y.1, (), y.2)) (fun _ => rfl) B).trans_le ?_
  refine le_of_le_of_eq ?_ (chance_relayed (no := any) (no' := any) (Up.Tokens.Held.toSign R C H Sign.Output) (Whole.Pass.tokens C E)
    (counts_sign R C H Sign.Output).profile (fun _ => ⟨rfl, fun _ => ⟨rfl, fun _ => ⟨rfl, fun _ => trivial⟩⟩⟩)
    (fun _ _ => trivial) _ _ _ _ _ _ (fun b s => (refill b s.1, s.2)) _ _ _ _).symm
  refine le_of_le_of_eq ?_ (chance_relayed (no := any) (no' := any) (Up.Tokens.Held.toHeld R Sign.Output) _ (profile_held R) (only_held R)
    (fun _ _ => trivial) _ _ _ _ _ _ (fun b s => ⟨refill b s.T, s.d, s.y⟩) _ _ _ B).symm
  refine twice_le B _ _ (Whole.Pass.Below.leftPart C R H) (rightPart C R H)
    (fun t => worth_mapped (M := upper C R H (fun z => t (.inl z)) fun z => t (.inr z)) (left_eq C R H t) rfl
      (fun d s => (pass d s.2.2.1.1, (low d s.1.1, s.1.2), ⟨tab d s.2.1.T, disks d s.2.1.d, s.2.1.y⟩, (low d s.2.2.1.1, s.2.2.1.2), s.2.2.2))
      _ _ _ .rfl .rfl .rfl .rfl B)
    (fun t => worth_twice (M := beneath C R H (fun z => t (.inl z)) fun z => t (.inr z)) (right_eq C R H t)
      (fun d s => (true, ⟨tab d s.1.T, disks d s.1.d, s.1.y⟩, (tab d s.2.1.1, s.2.1.2), (shift (down d) s.2.2.1.1, s.2.2.1.2), s.2.2.2))
      _ _ _ .rfl .rfl .rfl .rfl B) fun t => ?_
  generalize hg : (fun z => t (.inl z)) = g; generalize hh : (fun z => t (.inr z)) = h
  refine ((first_under ..).trans ((first_passing ..).trans (flooded_first ..))).trans_le
    (le_of_le_of_eq (avg_le_avg fun κ hκ => ?_) (second R H t g h hg hh _).symm)
  obtain ⟨same, pk₀⟩ := Two.Up.Sums.start_keys g hκ
  refine (val_start R g h _ (sums_reads R H g · 0 0) ..).trans_le (avg_le_avg fun a _ => (val_pure ..).trans_le ?_)
  rw [same, show Sums.tableOf g (bare κ.table.toPublic) = blank κ.table from congrArg blank same]
  refine ahead_all (M := upper C R H g h) (M' := beneath C R H g h) (fun x F F' hx le => ?_) (fun _ => rfl) (fun c k mk => ⟨rfl, fun q => ?_⟩) _
  swap
  refine early_all (M := upper C R H g h) (M' := beneath C R H g h) (fun x F F' hx le => ?_) (fun d q _ => ⟨rfl, ?_⟩) _
  swap
  · obtain ⟨f₁, f₂, f₃⟩ := filled c κ k mk
    have := rest R H g h fits cap (low d k) (pk d k (f₃ pk₀)) ⟨tab d k.table, disks d (R.targets.shared 0 a).2, fun _ => none⟩ q
    rw [table, ← keys] at this
    dsimp only [id]
    rw [f₁, f₂]
    exact this
  all_goals
    rcases x with _ | ⟨z | _ | _ | _ | _ | _ | _, r, name⟩ | _ | _ | _ <;> try cases hx
    refine (left_host ..).trans_le ((held_host ..).trans_le (le_of_le_of_eq ?_ (held_host ..).symm))
    refine (val_mapped ..).trans_le (le_of_le_of_eq ?_ (val_mapped ..).symm)
    refine (sums_reads ..).trans_le (le_of_le_of_eq ?_ (signer_reads ..).symm)
    exact le _
end Known
theorem known : Known := fun E _ Z o C fits B => Known.known_le (C := caps) (rosters E Z C) 0 Change.passes Change.low
  (·.disks E (Z.f + 1) Z.N C 0) Change.below (low o) halves IdealKeygen.below Change.shift Tamper.shifted fits le_rfl (fun _ _ => rfl)
  (fun d κ => congrArg (Prod.mk (d.gamma.move κ.k)) (Tamper.seedOf_add κ.x d.seed).symm) (fun _ _ h => h)
  (fun _ _ _ m => ⟨(low_facts m).1, (low_facts m).1, fun h => (low_facts m).2.2.1.trans (h.trans ((low_facts m).1 ▸ rfl))⟩) B
end Graupel.Turns.Keys.WithTokens

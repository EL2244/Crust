import Graupel.Proof.Strong.Release.Known
import Graupel.Turns.Keys.Strong.Proof.Plain.Avoids
import Graupel.Turns.Keys.Strong.Proof.Plain.Packed
import Graupel.Turns.Keys.Strong.Proof.Tokens.Known
open Common.Hop Graupel.Proof Graupel.Proof.Up
/-! # After key generation, the strong forms of Graupel: a list beyond that of the layer guard holds a point that is not spent -/
noncomputable section
namespace Graupel.Turns.Keys.Strong.Plain
open Classical Function Common Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_pure)
open Graupel.Proof.Sign (Top Caps Holder)
open Graupel.Proof.Two Graupel.Proof.Two.Whole
open Graupel.Proof.Two.Up.Held (Rosters Ask Disks Bare Values floods flooded_first counts_held)
open Graupel.Release (first_passing val_mapped val_start)
open Graupel.Release.Marks (Points Linked fixed_against yields_beaten left_host left_fin right_fin left_stays left_lost left_true
  guarded_step sums_reads signer_reads reads_marked rightPart right_eq)
open Graupel.Tamper (Change any early_all)
open Graupel.IdealKeygen (halves bare blank chance_boxed' chance_relayed chance_relayed' twice_le worth_mapped worth_twice avg_first
  ahead_all)
open WithTokens (low low_facts)
open Tokens.Known (only ahead_gives)
namespace Known
variable {D D' D₀ ρ : Type} {E : Two.Sign.Engine} {C : Caps} {S : Two.Up.Setup E} (R : Rosters S) (H : ℕ)
section
variable (g : (z : Sign.Top) → z.Ans E) (h : Offsets.Cell 128 → S.Share × Values)
variable (C) in
abbrev above := Release.Marks.left C R H g h
variable (C) in
abbrev beneath := Release.Marks.right C R H g h
theorem rest (fits : R.Fits) (cap : C.tries ≤ 2 ^ 60) (κ : Up.Keys E) {pk : PK} (own : κ.k.pk = pk) (key : κ.table.pk = pk) (d : Bare S) (p) :
    val (above C R H g h).host (only (above C R H g h) (Sign.Low.Sound (hashOf g) pk)).fin p
        ((κ, ⟨0, [], fun _ => none, fun _ => none, []⟩), d, (κ, Two.Up.Held.State.start), (0 : SmudgeStep → ℕ)) ≤
      val (beneath C R H g h).host (beneath C R H g h).fin p
        (d, (κ.table, Two.Up.Held.State.start), ((κ.k, E.key κ.x), Sign.Tries.start, ()), Points.start) := by
  subst key
  have lost (o s) (u : ¬ R.Exact s.2.2.1.1 ∨ Two.Up.Held.Long R s.2.2.1.1 s.2.2.1.2) :
      (only (above C R H g h) (Sign.Low.Sound (hashOf g) κ.table.pk)).fin o s = 0 := by simp only [left_lost C R H g h o s u, ite_self]
  by_cases ex : R.Exact κ
  swap; · exact (Release.Stays.zero (M := only ..) (left_stays C R H g h) lost _ _ (.inl ex)).trans_le zero_le
  refine Up.Held.val_le_lost (fun s t => ∃ γ d a b, s = ((κ, γ), d, a) ∧ t = (d, b) ∧ Linked C R H g κ γ a b) _ lost
    (left_stays C R H g h) ?_ ?_ _ _ _ ⟨_, _, _, _, rfl, rfl, .start, (0 : SmudgeStep → ℕ), .start, .start, rfl, rfl, .start, .start,
      ⟨fun _ _ e => by simp [Two.Up.Held.State.start, Up.Tries.start] at e, nofun⟩, .start, nofun, nofun⟩
  · rintro o _ _ ⟨γ, d, _, _, rfl, rfl, s, c, u, n, rfl, rfl, -, -, -, -, -, sub⟩
    dsimp only
    split_ifs with ok
    swap; · exact zero_le
    have hash (y) : Sign.Yields (fixed g : Prog _ _ Bool → _) (hashing call y) (hashOf g y) := fun _ => rfl
    refine (left_fin ..).trans_le (le_of_le_of_eq ?_ (right_fin ..).symm)
    rw [fixed_against, avg_pure, (yields_beaten n _ hash o).fixed, own]
    refine Hops.Core.pure_le fun u => decide_eq_true ?_
    obtain ⟨f, rfl, out⟩ := of_decide_eq_true (Bool.and_eq_true_iff.1 u).1
    exact sub.beaten ok out
  · rintro x _ _ F F' ⟨γ, d, a, b, rfl, rfl, l⟩ next zero
    exact (left_host ..).trans_le (guarded_step H h fits cap ex own l x d _ F' (fun _ _ _ _ l => next _ _ _ ⟨_, _, _, _, rfl, rfl, l⟩)
      fun _ _ _ d => zero _ _ (.inr d))
end
/-- The first step of the game below, before the choice. -/
theorem second (t) (g h) (hg : (fun z => t (.inl z)) = g) (_ : (fun z => t (.inr z)) = h) (F) :
    avg (fixed ((rightPart C R H).pull t) (raise (Common.right (Common.right ((fun κ => (bare κ.table.toPublic, κ,
        ((κ.k, E.key κ.x), Sign.Tries.start, ()), Points.start)) <$> (Up.start E).via fun z => call (Sum.inr z)) >>= fun y =>
        (fun r => (id r.1.1, y.2.1, r.1.2, r.2)) <$>
        ((Release.toSign R C H Sign.Output).first y.1).serve ((Release.Marks.sign C E).inner _) y.2.2) >>= fun y =>
        (fun r => (id r.1.1, y.2.1, r.1.2, r.2)) <$> ((Reductions.toHeld R Sign.Output).first y.1).serve
          (((Release.toSign R C H Sign.Output).comp (Release.Marks.sign C E)).inner _) y.2.2))) F =
      avg (fixed g (Up.start E)) fun κ => avg (unif _) fun a => F ((bare κ.table.toPublic, (R.targets.shared 0 a).1), κ,
        ⟨Sums.tableOf g (bare κ.table.toPublic), (R.targets.shared 0 a).2, fun _ => none⟩,
        (Sums.tableOf g (bare κ.table.toPublic), Two.Up.Held.State.start), ((κ.k, E.key κ.x), Sign.Tries.start, ()), Points.start) := by
  subst hg h
  let L := Release.toSign R C H Sign.Output; let Γ := Release.Marks.sign C E
  have e : Game.fix (L.comp Γ) (fun z => (rightPart C R H).pull t (.inr z)) = Release.Marks.signer C R H fun z => t (.inl z) :=
    (fix_comp ..).trans (congrArg _ (funext fun e => e.elim))
  refine (avg_first (L.comp Γ) ((rightPart C R H).pull t) e (β := Sign.Public E.toEngine × Up.Keys E × (L.comp Γ).σ)
    (δ := Two.Up.Given S × Up.Keys E × Bare S × (L.comp Γ).σ) _
    (fun y => (Reductions.toHeld R Sign.Output).first y.1) (·.2.2) (fun y r => (id r.1.1, y.2.1, r.1.2, r.2)) (·.2.2)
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
theorem known_le (fits : R.Fits) (cap : C.tries ≤ 2 ^ 60) (table : ∀ d κ, (low d κ).table = tab d κ.table)
    (keys : ∀ d κ, shift (down d) (κ.k, E.key κ.x) = ((low d κ).k, E.key (low d κ).x))
    (pk : ∀ d κ, (low d κ).k.pk = κ.k.pk ∧ (low d κ).table.pk = κ.table.pk)
    (filled : ∀ c κ, ∀ k ∈ (μ c κ).support, refill (cut k) κ.table = k.table ∧ refill (cut k) (blank κ.table) = k.table ∧
      k.k.pk = κ.k.pk ∧ k.table.pk = κ.table.pk) (B) (sound : Plain.Sound B) :
    let L := Release.asks R C H Release.Marks.given
    (floods (Top.dist E) R.most H (SumRequest.ideal (2 ^ C.bits))).chance ((IdealKeygen.keyed pass low μ (ν := L.ν) (f := L.first)
      (h := L.host) (l := L.last) Two.Up.Held.Call.isOra id id fun _ _ s => s).run ((IdealKeygen.moving R disks tab cut refill _ (none, [])).run
        ((IdealKeygen.relayed (Tamper.passing (Release.Marks.guard R) Ask.isOra any (none, []) id fun (d : D) s => pure (low d s.1, s.2))
          (onBelow Ask.isOra) any (Prod.map bare id) cut fun κ s => (s.1, κ, s.2.2)).run B))) ≤
    Game.chance (IdealKeygen.twice (I₀ := Unit) (Release.Marks.sign C E) Sign.Call.isOra any false
      (fun d s => (true, (shift d s.1.1, s.1.2), s.2))
      (fun _ => (fun κ => (bare κ.table.toPublic, κ, ((κ.k, E.key κ.x), .start, ()), Points.start)) <$>
        (Up.start E).via fun z => call (Sum.inr z)) (fun c κ _ => μ c κ) fun κ s => (cut κ, ((κ.k, E.key κ.x), s.1.2), s.2))
      ((IdealKeygen.relayed (Tamper.passing (Release.toSign R C H Sign.Output) Two.Up.Held.Call.isOra any none down
        fun d s => pure (tab d s.1, s.2)) (onBelow Two.Up.Held.Call.isOra) any id id fun b s => (s.1, refill b s.2.1, s.2.2)).run
        ((IdealKeygen.relayed (Tamper.passing (Reductions.toHeld R Sign.Output) Ask.isOra any none id
          fun d s => pure ⟨tab d s.T, disks d s.d, s.y⟩) (onBelow Ask.isOra) any id id
          fun b s => (s.1, ⟨refill b s.2.T, s.2.d, s.2.y⟩)).run B)) := by
  intro L
  have := @Up.Sums.top_countable E
  have : ∀ z : Sign.Top ⊕ Offsets.Cell 128, Countable (Two (Top.Ans E) (fun _ => S.Share × Values) z) := by
    rintro (z | z) <;> infer_instance
  refine (chance_boxed' (no := any) L (floods (Top.dist E) R.most H (SumRequest.ideal (2 ^ C.bits))) (fun b _ => b) (fun _ _ => rfl)
    (fun _ => rfl) (fun d s => (pass d s.1, low d s.1, s.2)) id (fun c _ s => μ c s.1) (fun κ s => (κ, κ, s.2)) _).trans_le ?_
  refine (chance_relayed' (no := any) (no' := any) (Release.passing (Reductions.toHeld R _) (Up.Keys E)) _
    (Tamper.Release.Relayed.profile_moved R) (Tamper.Release.Relayed.only_moved R) (fun _ _ => trivial) _ _ _ _ _ _
    (fun κ s => ⟨refill (cut κ) s.T, s.d, s.y⟩) _ _ _ (fun y => (y.1, (), y.2)) (fun _ => rfl) _).trans_le ?_
  refine (chance_relayed' (no := any) (no' := any) (Release.Marks.guard R) _ (profile_guard R) (fun _ => trivial) (fun _ _ => trivial)
    _ _ _ _ _ _ (fun κ s => (κ, s.2)) _ _ _ (fun y => (Prod.map bare id y.1, (), y.2)) (fun _ => rfl) B).trans_le ?_
  refine le_of_le_of_eq ?_ (chance_relayed (no := any) (no' := any) (Release.toSign R C H Sign.Output) (Release.Marks.sign C E)
    (Release.counts_toSign R C H Sign.Output).profile (fun _ => ⟨rfl, fun _ => ⟨rfl, fun _ => ⟨rfl, fun _ => trivial⟩⟩⟩)
    (fun _ _ => trivial) _ _ _ _ _ _ (fun b s => (refill b s.1, s.2)) _ _ _ _).symm
  refine le_of_le_of_eq ?_ (chance_relayed (no := any) (no' := any) (Reductions.toHeld R Sign.Output) _
    (counts_held (R := R) (look := fun (a : Sign.Output) _ _ => a)).profile (fun _ => ⟨rfl, fun _ => ⟨rfl, fun _ => ⟨rfl, fun _ _ => trivial⟩⟩⟩)
    (fun _ _ => trivial) _ _ _ _ _ _ (fun b s => ⟨refill b s.T, s.d, s.y⟩) _ _ _ B).symm
  refine twice_le B _ _ (Release.Marks.leftPart C R H) (rightPart C R H)
    (fun t => worth_mapped (M := above C R H (fun z => t (.inl z)) fun z => t (.inr z)) (Release.Marks.left_eq C R H t) rfl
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
  have key : κ.table.pk = ⟨κ.table.rho, g (.inr (.a κ.table.rho)), high κ.table.T⟩ := congrArg Up.Table.pk same.symm
  refine (ahead_gives (M := above C R H g h) (P := Sign.Low.Sound (hashOf g) κ.table.pk) (left_true H g h κ.table.rho)
    (by rintro (_ | ⟨_ | _ | _ | _ | _, _, _⟩ | _ | _) _ n <;> first | exact (n rfl).elim | trivial)
    (key ▸ trueAsk_eq .. ▸ sound _ _ (bare κ.table.toPublic, _))).trans ?_
  let M := only (above C R H g h) (Sign.Low.Sound (hashOf g) κ.table.pk)
  refine ahead_all (M := M) (M' := beneath C R H g h) (fun x F F' hx le => ?_) (fun _ => rfl) (fun c k mk => ⟨rfl, fun q => ?_⟩) _
  swap
  refine early_all (M := M) (M' := beneath C R H g h) (fun x F F' hx le => ?_) (fun d q _ => ⟨rfl, ?_⟩) _
  swap
  · obtain ⟨f₁, f₂, f₃, f₄⟩ := filled c κ k mk
    have := rest R H g h fits cap (low d k) ((pk d k).1.trans (f₃.trans pk₀)) ((pk d k).2.trans f₄)
      ⟨tab d k.table, disks d (R.targets.shared 0 a).2, fun _ => none⟩ q
    rw [table, ← keys] at this
    dsimp only [id]
    rw [f₁, f₂]
    exact this
  all_goals
    rcases x with _ | ⟨z | _ | _ | _ | _, r, name⟩ | _ | _ <;> try cases hx
    refine (left_host ..).trans_le ((Release.held_host ..).trans_le (le_of_le_of_eq ?_ (Release.held_host ..).symm))
    refine (val_mapped ..).trans_le (le_of_le_of_eq ?_ (val_mapped ..).symm)
    refine (sums_reads ..).trans_le (le_of_le_of_eq ?_ (signer_reads ..).symm)
    exact le _
end Known
/-- If no output is a win by itself, the game with stages is unchanged. -/
theorem twice_raised {I Q D D₀ τ κ ρ : Type} {R : Q → Type} (Γ : Game I R Sign.Output) {o no} {mv : D → Γ.σ → _} {first : Unit → _}
    {μ : D₀ → τ → Γ.σ → PMF κ} {put : κ → Γ.σ → ρ × Γ.σ} : IdealKeygen.twice Γ o no false mv first μ put =
      IdealKeygen.twice (raised (fun _ => False) Γ) o no false mv first μ put :=
  congrArg (fun l => IdealKeygen.twice (Release.relast Γ l) o no false mv first μ put) (funext fun _ => funext fun _ => (if_neg id).symm)
theorem known : Known := fun E _ T N o C fits B sound => (Known.known_le (C := caps) (rosters E T N C) 0 Change.passes Change.low
  (·.disks E T N C 0) Change.below (low o) halves IdealKeygen.below Change.shift Tamper.shifted fits le_rfl (fun _ _ => rfl)
  (fun d κ => congrArg (Prod.mk (d.gamma.move κ.k)) (Tamper.seedOf_add κ.x d.seed).symm) (fun _ _ => ⟨rfl, rfl⟩)
  (fun _ _ _ m => ⟨(low_facts m).1, (low_facts m).1, (low_facts m).2.2.1, (low_facts m).1 ▸ rfl⟩) B sound).trans_eq
    (congrArg (Game.chance · _) (twice_raised _))
end Graupel.Turns.Keys.Strong.Plain

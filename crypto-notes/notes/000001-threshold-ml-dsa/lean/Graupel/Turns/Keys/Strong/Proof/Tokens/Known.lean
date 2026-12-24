import Graupel.Turns.Keys.Proof.Tokens.Relayed
import Graupel.Turns.Keys.Strong.Proof.Tokens.Avoids
import Graupel.Turns.Keys.Strong.Proof.Tokens.KnownRun
import Graupel.Turns.Keys.Strong.Proof.Tokens.Packed
open Common.Hop Graupel.Proof Graupel.Proof.Up
/-! # After key generation, the strong forms with tokens: a list beyond that of the layer guard holds a point that is not spent -/
noncomputable section
namespace Graupel.Turns.Keys.Strong.Tokens
open Classical Function Common Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_pure)
open Graupel.Proof.Sign (Top Caps Holder)
open Graupel.Proof.Sign.Low (Gives)
open Graupel.Proof.Two
open Graupel.Proof.Two.Up.Tokens.Held (Rosters Fits Ask Call Disks Bare Values floods flooded_first val_le_lost counts_sign)
open Graupel.Turns.Whole.Pass.Below (val_mapped val_start)
open Graupel.LastMessage (Does sideOk)
open Graupel.Release (first_passing)
open Graupel.Release.Marks (Points fixed_against yields_beaten)
open Graupel.Tamper (Change any early_all)
open Graupel.IdealKeygen (halves bare blank chance_boxed' chance_relayed chance_relayed' twice_le worth_mapped worth_twice avg_first
  ahead ahead_all)
open WithTokens (low_facts)
namespace Known
section
variable {I Q α D D₀ τ κ ρ : Type} {R : Q → Type}
/-- The game M, in which an output counts only if it meets P. -/
abbrev only (M : Up.Fix I R α) (P : α → Prop) : Up.Fix I R α := ⟨M.σ, M.first, M.host, fun a s => if P a then M.fin a s else 0⟩
theorem ahead_gives {M : Up.Fix I R α} {ok : (x : Q) → R x → Prop} {P : α → Prop} {o : Q → Bool} {no} {mv : D → M.σ → Bool × M.σ}
    {μ : D₀ → τ → M.σ → PMF κ} {put : κ → M.σ → ρ × M.σ} (live : ∀ x s, ∀ r ∈ (M.host x s).support, ok x r.1)
    (free : ∀ x r, ¬ o x → ok x r) {p t s} (h : Gives (sideOk (sideOk ok)) P p) :
    ahead M o no mv μ put p t s ≤ ahead (only M P) o no mv μ put p t s := by
  have e {a b} : IdealKeygen.hostDrawn (D := D₀) (τ := τ) (ρ := ρ) ((only M P).late o (fun x => no (.inl x)) a) (onBelow o) no b =
      IdealKeygen.hostDrawn (M.late o (fun x => no (.inl x)) a) (onBelow o) no b := by
    funext x s; rcases x with (_ | _) | _ <;> rfl
  unfold ahead IdealKeygen.before
  rw [e]
  refine avg_le_avg fun r m => ?_
  have : P r.1 := by
    refine Does.support ?_ h _ r m
    rintro ((x | _) | _) s r m <;> try trivial
    by_cases u : o x
    · obtain ⟨z, a, rfl⟩ := (PMF.mem_support_map_iff ..).1 ((congrArg (r ∈ PMF.support ·) (if_pos (.inr u))).mp m)
      obtain ⟨y, b, rfl⟩ := (PMF.mem_support_map_iff ..).1 ((congrArg (z ∈ PMF.support ·) (if_pos (.inr u))).mp a)
      exact live x _ y b
    · exact free x _ u
  simp only [if_pos this, le_refl]
end
variable {D D' D₀ ρ : Type} {E : Two.Sign.Engine} {C : Caps} {S : Two.Up.Setup E} (R : Rosters S) (H : ℕ)
section
variable (g : (z : Sign.Top) → z.Ans E) (h : Offsets.Cell 128 → S.Share × Values)
theorem left_true (rho) (x s) : ∀ r ∈ ((left C R H g h).host x s).support, trueSum (hashOf g) rho (g (.inr (.a rho))) x r.1 := by
  obtain ⟨⟨κ, γ⟩, d, t⟩ := s
  rcases x with _ | ⟨z | _ | _ | _ | _ | _ | _, k, n⟩ | _ | _ | _ <;> try exact fun _ _ => trivial
  have e : (left C R H g h).host (.sum (.ora z) k n) ((κ, γ), d, t) = .pure (g z, (κ, γ), d, t) := Sign.Once.pmf_ext fun F =>
    (left_host ..).trans (((Whole.Pass.Below.held_host ..).trans ((val_mapped ..).trans (sums_reads ..))).trans (avg_pure ..).symm)
  intro r m
  obtain rfl := (PMF.mem_support_pure_iff ..).1 (e ▸ m)
  exact Sign.Low.true_of g rho z
theorem rest (fits : Fits R) (cap : C.tries ≤ 2 ^ 60) (κ : Up.Keys E) {pk : PK} (own : κ.k.pk = pk) (key : κ.table.pk = pk) (d : Bare S) (p) :
    val (left C R H g h).host (only (left C R H g h) (Sign.Low.Sound (hashOf g) pk)).fin p
        ((κ, ⟨0, [], fun _ => none, fun _ => none, []⟩), d, (κ, Up.Tokens.Held.State.start), (0 : SmudgeStep → ℕ)) ≤
      val (right C R H g h).host (right C R H g h).fin p
        (d, (κ.table, Up.Tokens.Held.State.start), ((κ.k, E.key κ.x), (Sign.Tries.start, ()), fun _ => none), Points.start) := by
  subst key
  have lost (o s) (u : ¬ R.Exact s.2.2.1.1 ∨ Up.Tokens.Held.Long R s.2.2.1.1 s.2.2.1.2) :
      (only (left C R H g h) (Sign.Low.Sound (hashOf g) κ.table.pk)).fin o s = 0 := by simp only [left_lost C R H g h o s u, ite_self]
  by_cases ex : R.Exact κ
  swap; · exact (Release.Stays.zero (M := only ..) (left_stays C R H g h) lost _ _ (.inl ex)).trans_le zero_le
  refine val_le_lost (fun s t => ∃ γ d a b, s = ((κ, γ), d, a) ∧ t = (d, b) ∧ Joined C R H g κ γ a b) _ lost
    (left_stays C R H g h) ?_ ?_ _ _ _ ⟨_, _, _, _, rfl, rfl, .start, (0 : SmudgeStep → ℕ), .start, 0, .start, rfl, rfl,
      .start, .start, ⟨fun _ _ e => e.elim nofun nofun, nofun⟩, .start, fun _ _ _ => rfl, nofun⟩
  · rintro o _ _ ⟨γ, d, _, _, rfl, rfl, s, c, u, zs, n, rfl, rfl, -, -, -, -, -, sub⟩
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
        ((κ.k, E.key κ.x), (Sign.Tries.start, ()), fun _ => none), Points.start)) <$> (Up.start E).via fun z => call (Sum.inr z)) >>= fun y =>
        (fun r => (id r.1.1, y.2.1, r.1.2, r.2)) <$>
        ((Up.Tokens.Held.toSign R C H Sign.Output).first y.1).serve ((tokens₀ C E).inner _) y.2.2) >>= fun y =>
        (fun r => (id r.1.1, y.2.1, r.1.2, r.2)) <$> ((Up.Tokens.Held.toHeld R Sign.Output).first y.1).serve
          (((Up.Tokens.Held.toSign R C H Sign.Output).comp (tokens₀ C E)).inner _) y.2.2))) F =
      avg (fixed g (Up.start E)) fun κ => avg (unif _) fun a => F ((bare κ.table.toPublic, (R.targets.shared 0 a).1), κ,
        ⟨Sums.tableOf g (bare κ.table.toPublic), (R.targets.shared 0 a).2, fun _ => none⟩,
        (Sums.tableOf g (bare κ.table.toPublic), Up.Tokens.Held.State.start), ((κ.k, E.key κ.x), (Sign.Tries.start, ()), fun _ => none), Points.start) := by
  subst hg h
  let L := Up.Tokens.Held.toSign R C H Sign.Output; let Γ := tokens₀ C E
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
open WithTokens.Relayed (moving profile_held only_held) in
theorem known_le (fits : Fits R) (cap : C.tries ≤ 2 ^ 60) (table : ∀ d κ, (low d κ).table = tab d κ.table)
    (keys : ∀ d κ, shift (down d) (κ.k, E.key κ.x) = ((low d κ).k, E.key (low d κ).x))
    (pk : ∀ d κ, (low d κ).k.pk = κ.k.pk ∧ (low d κ).table.pk = κ.table.pk)
    (filled : ∀ c κ, ∀ k ∈ (μ c κ).support, refill (cut k) κ.table = k.table ∧ refill (cut k) (blank κ.table) = k.table ∧
      k.k.pk = κ.k.pk ∧ k.table.pk = κ.table.pk) (B) (sound : Tokens.Sound B) :
    let L := Whole.Pass.asks R C H Graupel.Release.Marks.given
    (floods (Top.dist E) R.most H (SumRequest.ideal (2 ^ C.bits))).chance ((IdealKeygen.keyed pass low μ (ν := L.ν) (f := L.first) (h := L.host) (l := L.last)
      Call.isOra id id fun _ _ s => s).run ((moving R disks tab cut refill _ (none, [])).run ((IdealKeygen.relayed (Tamper.passing
        (guard₀ R) Ask.isOra any (none, []) id fun (d : D) s => pure (low d s.1, s.2)) (onBelow Ask.isOra) any (Prod.map bare id) cut
          fun κ s => (s.1, κ, s.2.2)).run B))) ≤
    Game.chance (IdealKeygen.twice (I₀ := Unit) (tokens₀ C E) Sign.Tokens.Call.isOra any false
      (fun d s => (true, (shift d s.1.1, s.1.2), s.2))
      (fun _ => (fun κ => (bare κ.table.toPublic, κ, ((κ.k, E.key κ.x), (.start, ()), fun _ => none), Points.start)) <$>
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
  refine (chance_relayed' (no := any) (no' := any) (guard₀ R) _ (profile_guard R) (fun _ => trivial) (fun _ _ => trivial)
    _ _ _ _ _ _ (fun κ s => (κ, s.2)) _ _ _ (fun y => (Prod.map bare id y.1, (), y.2)) (fun _ => rfl) B).trans_le ?_
  refine le_of_le_of_eq ?_ (chance_relayed (no := any) (no' := any) (Up.Tokens.Held.toSign R C H Sign.Output) (tokens₀ C E)
    (counts_sign R C H Sign.Output).profile (fun _ => ⟨rfl, fun _ => ⟨rfl, fun _ => ⟨rfl, fun _ => trivial⟩⟩⟩)
    (fun _ _ => trivial) _ _ _ _ _ _ (fun b s => (refill b s.1, s.2)) _ _ _ _).symm
  refine le_of_le_of_eq ?_ (chance_relayed (no := any) (no' := any) (Up.Tokens.Held.toHeld R Sign.Output) _ (profile_held R) (only_held R)
    (fun _ _ => trivial) _ _ _ _ _ _ (fun b s => ⟨refill b s.T, s.d, s.y⟩) _ _ _ B).symm
  refine twice_le B _ _ (leftPart C R H) (rightPart C R H)
    (fun t => worth_mapped (M := left C R H (fun z => t (.inl z)) fun z => t (.inr z)) (left_eq C R H t) rfl
      (fun d s => (pass d s.2.2.1.1, (low d s.1.1, s.1.2), ⟨tab d s.2.1.T, disks d s.2.1.d, s.2.1.y⟩, (low d s.2.2.1.1, s.2.2.1.2), s.2.2.2))
      _ _ _ .rfl .rfl .rfl .rfl B)
    (fun t => worth_twice (M := right C R H (fun z => t (.inl z)) fun z => t (.inr z)) (right_eq C R H t)
      (fun d s => (true, ⟨tab d s.1.T, disks d s.1.d, s.1.y⟩, (tab d s.2.1.1, s.2.1.2), (shift (down d) s.2.2.1.1, s.2.2.1.2), s.2.2.2))
      _ _ _ .rfl .rfl .rfl .rfl B) fun t => ?_
  generalize hg : (fun z => t (.inl z)) = g; generalize hh : (fun z => t (.inr z)) = h
  refine ((first_under ..).trans ((first_passing ..).trans (flooded_first ..))).trans_le
    (le_of_le_of_eq (avg_le_avg fun κ hκ => ?_) (second R H t g h hg hh _).symm)
  obtain ⟨same, pk₀⟩ := Two.Up.Sums.start_keys g hκ
  refine (val_start R g h _ (sums_reads R H g · 0 0) ..).trans_le (avg_le_avg fun a _ => (val_pure ..).trans_le ?_)
  rw [same, show Sums.tableOf g (bare κ.table.toPublic) = blank κ.table from congrArg blank same]
  have key : κ.table.pk = ⟨κ.table.rho, g (.inr (.a κ.table.rho)), high κ.table.T⟩ := congrArg Up.Table.pk same.symm
  refine (ahead_gives (M := left C R H g h) (P := Sign.Low.Sound (hashOf g) κ.table.pk) (left_true R H g h κ.table.rho)
    (by rintro (_ | ⟨_ | _ | _ | _ | _ | _ | _, _, _⟩ | _ | _ | _) _ n <;> first | exact (n rfl).elim | trivial)
    (key ▸ trueAsk_eq .. ▸ sound _ _ (bare κ.table.toPublic, _))).trans ?_
  let M := only (left C R H g h) (Sign.Low.Sound (hashOf g) κ.table.pk)
  refine ahead_all (M := M) (M' := right C R H g h) (fun x F F' hx le => ?_) (fun _ => rfl) (fun c k mk => ⟨rfl, fun q => ?_⟩) _
  swap
  refine early_all (M := M) (M' := right C R H g h) (fun x F F' hx le => ?_) (fun d q _ => ⟨rfl, ?_⟩) _
  swap
  · obtain ⟨f₁, f₂, f₃, f₄⟩ := filled c κ k mk
    have := rest R H g h fits cap (low d k) ((pk d k).1.trans (f₃.trans pk₀)) ((pk d k).2.trans f₄) ⟨tab d k.table, disks d (R.targets.shared 0 a).2, fun _ => none⟩ q
    rw [table, ← keys] at this
    dsimp only [id]
    rw [f₁, f₂]
    exact this
  all_goals
    rcases x with _ | ⟨z | _ | _ | _ | _ | _ | _, r, name⟩ | _ | _ | _ <;> try cases hx
    refine (left_host ..).trans_le ((Whole.Pass.Below.held_host ..).trans_le (le_of_le_of_eq ?_ (Whole.Pass.Below.held_host ..).symm))
    refine (val_mapped ..).trans_le (le_of_le_of_eq ?_ (val_mapped ..).symm)
    refine (sums_reads ..).trans_le (le_of_le_of_eq ?_ (signer_reads ..).symm)
    exact le _
end Known
theorem known : Known := fun E _ Z o C fits B sound => Known.known_le (C := caps) (rosters E Z C) 0 Change.passes Change.low
  (·.disks E (Z.f + 1) Z.N C 0) Change.below (low o) halves IdealKeygen.below Change.shift Tamper.shifted fits le_rfl (fun _ _ => rfl)
  (fun d κ => congrArg (Prod.mk (d.gamma.move κ.k)) (Tamper.seedOf_add κ.x d.seed).symm) (fun _ _ => ⟨rfl, rfl⟩)
  (fun _ _ _ m => ⟨(low_facts m).1, (low_facts m).1, (low_facts m).2.2.1, (low_facts m).1 ▸ rfl⟩) B sound
end Graupel.Turns.Keys.Strong.Tokens

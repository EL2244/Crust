import Graupel.Proof.IdealKeygen.Known
import Graupel.Proof.IdealKeygen.Strong.Plan
import Graupel.Proof.Tamper.Strong.Known
open Common.Hop Graupel.Proof Graupel.Proof.Up
/-! # Graupel after the ideal key generation: a lock that opens belongs to an attempt that the layer guard lists, with its point -/
noncomputable section
namespace Graupel.IdealKeygen.Strong
open Classical Function Common Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_pure)
open Graupel.Proof.Sign (Top Caps Holder)
open Graupel.Proof.Sign.Low (Gives Sound trueAsk)
open Graupel.Proof.Two Graupel.Proof.Two.Whole Graupel.Proof.Two.Up Graupel.Proof.Two.Up.Held
open Graupel.LastMessage (Does)
open Graupel.Release (val_start first_passing)
open Graupel.Release.Marks (Points left_true sums_reads signer_reads left_eq right_eq reads_marked)
open Graupel.Tamper (Change Named any passing)
open Graupel.Tamper.Strong (okBelow)
open Graupel.Tamper.Strong.Known (tested late_true above beneath aboveMove beneathMove true_any ora_le)
namespace Known
section
variable {I Q α D D₀ τ ρ κ : Type} {R : Q → Type} {M : Up.Fix I R α} {o : Q → Bool} {ok : (x : Q) → R x → Prop} {P : α → Prop}
theorem drawn_true {no : (x : Q) → R x} (good : ∀ x s, ∀ r ∈ (M.host x s).support, ok x r.1) (rest : ∀ x, ¬ o x → ok x (no x))
    (mv : D → τ → M.σ → PMF (ρ × M.σ)) (x s) : ∀ r ∈ (hostDrawn M o no mv x s).support, okBelow ok x r.1 := by
  rcases x with x | d
  swap; · exact fun _ _ => trivial
  intro r m
  by_cases h : s.1.isNone ∨ o x
  · obtain ⟨u, mu, rfl⟩ := (PMF.mem_support_map_iff ..).1 ((congrArg (r ∈ PMF.support ·) (if_pos h)).mp m)
    exact good x _ u mu
  · obtain rfl := (PMF.mem_support_pure_iff ..).1 ((congrArg (r ∈ PMF.support ·) (if_neg h)).mp m)
    exact rest x fun u => h (.inr u)
/-- The test costs nothing if all replies meet ok and the program gives P under such replies. -/
theorem ahead_tested {no : (x : Q ⊕ D) → Named R D x} (good : ∀ x s, ∀ r ∈ (M.host x s).support, ok x r.1)
    (rest : ∀ x, ¬ o x → ok x (no (.inl x))) (mv : D → M.σ → Bool × M.σ) (μ : D₀ → τ → M.σ → PMF κ) (put : κ → M.σ → ρ × M.σ) {p}
    (h : Gives (okBelow (okBelow ok)) P p) (t s) : ahead M o no mv μ put p t s ≤ ahead (tested M P) o no mv μ put p t s := by
  let L := M.late o (fun x => no (.inl x)) fun d s => .pure (mv d s)
  let L' := (tested M P).late o (fun x => no (.inl x)) fun d s => .pure (mv d s)
  let m (c : D₀) (t : τ) (s : L.σ) : PMF (ρ × L.σ) := (μ c t s.2).map fun k => ((put k s.2).1, s.1, (put k s.2).2)
  have e : hostDrawn L (onBelow o) no m = hostDrawn L' (onBelow o) no m := funext fun x => by rcases x with (x | d) | c <;> rfl
  refine le_of_le_of_eq (avg_le_avg fun r u => ?_)
    (congrArg (val · (fun a (s : Option τ × L.σ) => L'.fin a s.2) p (some t, none, s)) e)
  refine le_of_eq (if_congr .rfl (if_pos (Does.support (drawn_true (late_true good rest _) (fun x u => ?_) _) h _ r u)).symm rfl)
  rcases x with x | d
  exacts [rest x u, trivial]
end
variable {D D' D₀ ρ : Type} [Nonempty ρ] {E : Two.Sign.Engine} [Nonempty (Up.Keys E)] {C : Caps} {S : Two.Up.Setup E} (R : Rosters S) (H : ℕ)
  (pass : D → Up.Keys E → Bool) (low : D → Up.Keys E → Up.Keys E) (disks : D → Disks S → Disks S)
  (tab : D → Up.Table E → Up.Table E) (μ : D₀ → Up.Keys E → PMF (Up.Keys E)) (cut : Up.Keys E → ρ) (refill : ρ → Up.Table E → Up.Table E)
omit [Nonempty (Up.Keys E)] in
theorem second (t) (g h) (hg : (fun z => t (.inl z)) = g) (_hh : (fun z => t (.inr z)) = h) (F) :
    avg (fixed ((Graupel.Release.Marks.rightPart C R H).pull t) (raise (right (right ((fun κ => (bare κ.table.toPublic, κ,
        ((κ.k, E.key κ.x), Sign.Tries.start, ()), Points.start)) <$> (Up.start E).via fun z => call (Sum.inr z)) >>= fun y =>
        (fun r => (id r.1.1, y.2.1, r.1.2, r.2)) <$>
        ((Graupel.Release.toSign R C H Sign.Output).first y.1).serve ((Graupel.Release.Marks.sign C E).inner _) y.2.2) >>= fun y =>
        (fun r => (id r.1.1, y.2.1, r.1.2, r.2)) <$> ((Reductions.toHeld R Sign.Output).first y.1).serve
          (((Graupel.Release.toSign R C H Sign.Output).comp (Graupel.Release.Marks.sign C E)).inner _) y.2.2))) F =
      avg (fixed g (Up.start E)) fun κ => avg (unif _) fun a => F ((bare κ.table.toPublic, (R.targets.shared 0 a).1), κ,
        ⟨Sums.tableOf g (bare κ.table.toPublic), (R.targets.shared 0 a).2, fun _ => none⟩,
        (Sums.tableOf g (bare κ.table.toPublic), Held.State.start), ((κ.k, E.key κ.x), Sign.Tries.start, ()), Points.start) := by
  subst hg _hh
  let Γ := Graupel.Release.Marks.sign C E
  let L := Graupel.Release.toSign R C H Sign.Output
  have e : Game.fix (L.comp Γ) (fun z => (Graupel.Release.Marks.rightPart C R H).pull t (.inr z)) =
      Graupel.Release.Marks.signer C R H fun z => t (.inl z) :=
    (fix_comp ..).trans (congrArg _ (funext fun e => e.elim))
  refine (avg_first (L.comp Γ) ((Graupel.Release.Marks.rightPart C R H).pull t) e (β := Sign.Public E.toEngine × Up.Keys E × (L.comp Γ).σ)
    (δ := Up.Given S × Up.Keys E × Bare S × (L.comp Γ).σ) _
    (fun y => (Reductions.toHeld R Sign.Output).first y.1) (·.2.2) (fun y r => (id r.1.1, y.2.1, r.1.2, r.2)) (·.2.2)
    (fun y r => (id r.1.1, y.2.1, r.1.2, r.2)) .rfl .rfl F).trans ?_
  refine (avg_first Γ (fun z => (Graupel.Release.Marks.rightPart C R H).pull t (.inr z)) (M := Γ.fix fun z => t (.inl z)) rfl
    (β := Sign.Public E.toEngine × Up.Keys E × Γ.σ) (δ := Sign.Public E.toEngine × Up.Keys E × (L.comp Γ).σ) _
    (fun y => L.first y.1) (·.2.2) (fun y r => (id r.1.1, y.2.1, r.1.2, r.2)) (·.2.2) (fun y r => (id r.1.1, y.2.1, r.1.2, r.2))
    .rfl .rfl _).trans ?_
  refine (congrArg (avg · _) ((congrArg _ (raise_map ..)).trans ((fixed_map ..).trans (congrArg _ (congrArg _ (raise_lower (Up.start E)))))))
    |>.trans ((Hyb.avg_map ..).trans (congrArg _ (funext fun κ => ?_)))
  have y {δ} (f : δ → _ → ENNReal) := (reads_marked C fun z => t (.inl z)).yields f
  refine (congrArg (fun u => val (Up.beside u _) _ _ _) (show _ = fun e => e.elim from funext fun e => e.elim)).trans ?_
  exact (y _ _ _ _).trans ((y _ _ _ _).trans ((y _ _ _ _).trans ((val_pure ..).trans (val_start R _ _ _ (signer_reads R H _ · 0 0) ..))))
variable (down : D → D') (shift : D' → Holder × GeneratorSeed → Holder × GeneratorSeed)
theorem known_le (fits : R.Fits) (cap : C.tries ≤ 2 ^ 60) (table : ∀ d κ, (low d κ).table = tab d κ.table)
    (keys : ∀ d κ, shift (down d) (κ.k, E.key κ.x) = ((low d κ).k, E.key (low d κ).x))
    (pk : ∀ d κ, (low d κ).k.pk = κ.k.pk ∧ (low d κ).table.pk = κ.table.pk)
    (filled : ∀ c κ, ∀ k ∈ (μ c κ).support, refill (cut k) κ.table = k.table ∧ refill (cut k) (IdealKeygen.blank κ.table) = k.table ∧
      k.k.pk = κ.k.pk ∧ k.table.pk = κ.table.pk) (B)
    (sound : ∀ v A i, Gives (okBelow (okBelow (trueAsk v i.1.rho A))) (Sound v ⟨i.1.rho, A, high i.1.T⟩) (B i)) :
    let L := Graupel.Release.asks R C H Graupel.Release.Marks.given
    (floods (Top.dist E) R.most H (SumRequest.ideal (2 ^ C.bits))).chance ((IdealKeygen.keyed pass low μ (ν := L.ν) (f := L.first)
      (h := L.host) (l := L.last) Up.Held.Call.isOra id id fun _ _ s => s).run
        ((IdealKeygen.moving R disks tab cut refill _ (none, [])).run ((relayed (passing (Graupel.Release.Marks.guard R)
          Ask.isOra any (none, []) id fun (d : D) s => pure (low d s.1, s.2)) (onBelow Ask.isOra) any (Prod.map bare id) cut
            fun κ s => (s.1, κ, s.2.2)).run B))) ≤
    Game.chance (twice (I₀ := Unit) (Graupel.Release.Marks.sign C E) Sign.Call.isOra any false
      (fun d s => (true, (shift d s.1.1, s.1.2), s.2))
      (fun _ => (fun κ => (bare κ.table.toPublic, κ, ((κ.k, E.key κ.x), .start, ()), Points.start)) <$> (Up.start E).via fun z => call (Sum.inr z))
      (fun c κ _ => μ c κ) fun κ s => (cut κ, ((κ.k, E.key κ.x), s.1.2), s.2))
      ((relayed (passing (Graupel.Release.toSign R C H Sign.Output) Up.Held.Call.isOra any none down fun d s => pure (tab d s.1, s.2))
        (onBelow Up.Held.Call.isOra) any id id fun b s => (s.1, refill b s.2.1, s.2.2)).run
        ((relayed (passing (Reductions.toHeld R Sign.Output) Ask.isOra any none id fun d s => pure ⟨tab d s.T, disks d s.d, s.y⟩)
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
  refine (chance_relayed' (no := any) (no' := any) (Graupel.Release.Marks.guard R) _ (Tamper.Strong.profile_guard R)
    (fun _ => trivial) (fun _ _ => trivial) _ _ _ _ _ _ (fun κ s => (κ, s.2)) _ _ _ (fun y => (Prod.map bare id y.1, (), y.2))
    (fun _ => rfl) B).trans_le ?_
  refine le_of_le_of_eq ?_ (chance_relayed (no := any) (no' := any) (Graupel.Release.toSign R C H Sign.Output)
    (Graupel.Release.Marks.sign C E) (Graupel.Release.counts_toSign R C H Sign.Output).profile
    (fun _ => ⟨rfl, fun _ => ⟨rfl, fun _ => ⟨rfl, fun _ => trivial⟩⟩⟩) (fun _ _ => trivial) _ _ _ _ _ _
    (fun b s => (refill b s.1, s.2)) _ _ _ _).symm
  refine le_of_le_of_eq ?_ (chance_relayed (no := any) (no' := any) (Reductions.toHeld R Sign.Output) _
    (counts_held (R := R) (look := fun (a : Sign.Output) _ _ => a)).profile (fun _ => ⟨rfl, fun _ => ⟨rfl, fun _ => ⟨rfl, fun _ _ => trivial⟩⟩⟩)
    (fun _ _ => trivial) _ _ _ _ _ _ (fun b s => ⟨refill b s.T, s.d, s.y⟩) _ _ _ B).symm
  refine twice_le B _ _ (Graupel.Release.Marks.leftPart C R H) (Graupel.Release.Marks.rightPart C R H)
    (fun t => worth_mapped (M := above C R H (fun z => t (.inl z)) fun z => t (.inr z)) (left_eq C R H t) rfl
      (aboveMove R H pass low disks tab _ _) _ _ _ .rfl .rfl .rfl .rfl B)
    (fun t => worth_twice (M := beneath C R H (fun z => t (.inl z)) fun z => t (.inr z)) (right_eq C R H t)
      (beneathMove R H disks tab down shift _ _) _ _ _ .rfl .rfl .rfl .rfl B) fun t => ?_
  generalize hg : (fun z => t (.inl z)) = g; generalize hh : (fun z => t (.inr z)) = h
  refine ((first_under ..).trans ((first_passing ..).trans (flooded_first ..))).trans_le
    (le_of_le_of_eq (avg_le_avg fun κ hκ => ?_) (second R H t g h hg hh _).symm)
  obtain ⟨same, pk₀⟩ := Two.Up.Sums.start_keys g hκ
  refine (val_start R g h _ (sums_reads R H g · 0 0) ..).trans_le (avg_le_avg fun a _ => (val_pure ..).trans_le ?_)
  have key : κ.table.pk = ⟨κ.table.rho, g (.inr (.a κ.table.rho)), high κ.table.T⟩ := congrArg Up.Table.pk same.symm
  rw [same, show Sums.tableOf g (bare κ.table.toPublic) = IdealKeygen.blank κ.table from congrArg IdealKeygen.blank same]
  refine (ahead_tested (M := above C R H g h) (P := Sound (hashOf g) κ.table.pk) (left_true H g h κ.table.rho) (true_any _ _ _) _ _ _
    (key ▸ sound _ _ (bare κ.table.toPublic, _)) _ _).trans ?_
  refine ahead_all (M := tested (above C R H g h) _) (M' := beneath C R H g h) (fun x F F' hx le => ora_le R H g h x hx _ _ F F' le)
    (fun _ => rfl) (fun c k mk => ⟨rfl, fun q => ?_⟩) _
  obtain ⟨f₁, f₂, f₃, f₄⟩ := filled c κ k mk
  have := Tamper.Strong.Known.early R H pass low disks tab down shift g h fits cap table keys pk k (f₃.trans (pk₀.trans f₄.symm))
    (R.targets.shared 0 a).2 q
  rw [f₄] at this
  dsimp only [id]
  rw [f₁, f₂]
  exact this
end Known
theorem known : Known := fun E _ T N C fits B sound => Known.known_le (C := caps) (rosters E T N C) 0 Change.passes Change.low
  (·.disks E T N C 0) Change.below Choice.low halves below Change.shift Tamper.shifted fits le_rfl (fun _ _ => rfl)
  (fun d κ => congrArg (Prod.mk (d.gamma.move κ.k)) (Tamper.seedOf_add κ.x d.seed).symm) (fun _ _ => ⟨rfl, rfl⟩)
  (fun _ _ _ m => ⟨(low_facts m).1, (low_facts m).1, (low_facts m).2.2.1, (low_facts m).1 ▸ rfl⟩) B sound
end Graupel.IdealKeygen.Strong

import Graupel.Proof.IdealKeygen.Plan
import Graupel.Proof.Tamper.Release.Agrees
import Graupel.Proof.Tamper.Release.Five
import Graupel.Proof.Tamper.Release.Fresh
open Common.Hop Graupel.Proof Graupel.Proof.Commit
/-! # Graupel after the ideal key generation: from the commitments down to the noisy sums -/
noncomputable section
namespace Graupel.IdealKeygen
open Classical Function Common Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Two Graupel.Proof.Two.Whole Graupel.Proof.Two.Up Graupel.Proof.Two.Whole.Wide Graupel.Proof.Two.Whole.Wide.Wait
open Graupel.Proof.Two.Up.Held (Rosters Ask Disks floods)
open Graupel.Release (against freed shown first_shown fix_showing asksPart asks_eq)
open Graupel.Tamper hiding widen erase host_live host_refused serve_widen val_live Waits Fresh Hop5 Rare Always control toHanded holders handed held
  shares middle asks
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)
theorem low_facts {c : Choice} {κ κ' : Up.Keys engine} (h : κ' ∈ (c.low κ).support) :
    below (halves κ') (blank κ.table) = κ'.table ∧ κ'.x' = κ.x' ∧ κ'.k.pk = κ.k.pk ∧ κ'.k.T = κ.k.T := by
  obtain ⟨k, m, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
  iterate 4 obtain ⟨_, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  cases (PMF.mem_support_pure_iff ..).1 m
  exact ⟨rfl, rfl, rfl, rfl⟩
section
variable {D D₀ ρ : Type} [Nonempty ρ] {E : Two.Sign.Engine} {S : Two.Up.Setup E} (R : Rosters S) (N : Links S) {C : Sign.Caps} (H : ℕ)
  (pass : D → Up.Keys E → Bool) (low : D → Up.Keys E → Up.Keys E) (tab : D → Up.Table E → Up.Table E)
  (μ : D₀ → Up.Keys E → PMF (Up.Keys E)) (cut : Up.Keys E → ρ) (refill : ρ → Up.Table E → Up.Table E)
/-- A layer that holds the keys, in the general form of drawing. -/
abbrev keyed {I Q α I' Q' ρ σ Z : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} [∀ x, Nonempty (R x)] {ν f h l} (o : Q → Bool)
    (shown : I → I) (reply : Up.Keys E → ρ) (move : D → Up.Keys E → σ → σ) :=
  twice (⟨Up.Keys E × σ, Z, V, ν, f, h, l⟩ : Layer I R α I' R' Bool) o any false (fun d s => (pass d s.1, low d s.1, move d s.1 s.2))
    (fun i => (fun y => (shown y.1, (), y.2)) <$> f i) (fun (c : D₀) _ s => μ c s.1) fun κ s => (reply κ, κ, s.2)
abbrev lists (C : Sign.Caps) := relayed (D := D₀) (Tamper.Release.Waits.lists R N tab C) (onBelow Wide.Call.isOra) any id id
  fun (b : ρ) s => (s.1, (refill b s.2.1.1, s.2.1.2), s.2.2)
open Graupel.Tamper.Release.Waits (soon tardy soonMove tardyMove rest) in
theorem waits_le (store : D → Up.Keys E → Store S → Store S) (B) : let L := Graupel.Release.shares R N C H; let L' := Graupel.Release.middle R N C H
    (Commit.last (Up.seals C E)).chance ((keyed pass low μ (ν := L.ν) (f := L.first) (h := L.host) (l := L.last) Op.isOra (Prod.map blank id) cut
      fun d κ s => (store d κ s.1, s.2)).run ((lists R N tab refill C).run B)) ≤
    (Up.Pad.real (pads R N)).chance ((keyed pass low μ (ν := L'.ν) (f := L'.first) (h := L'.host) (l := L'.last) Op.isOra (Prod.map blank id) cut
      fun d κ s => (store d κ s.1, s.2)).run ((lists R N tab refill C).run B)) := by
  intro L L'
  have := both_countable (C := C) (S := S)
  have : IsEmpty (Graupel.Release.control R N C).Z := inferInstanceAs (IsEmpty Empty)
  have pr := (Graupel.Release.counts_control R N C).profile
  refine (chance_boxed' L (Commit.last (Up.seals C E)) (fun b s => b && !s.1.clash) (fun _ _ => rfl) (fun _ => rfl) _ _ _ _ _).trans_le
    (le_of_le_of_eq ?_ (chance_boxed' L' (Up.Pad.real (pads R N)) (fun b s => b && decide (Up.Pad.Clear (pads R N) s)) (fun _ _ => rfl)
      (fun _ => rfl) _ _ _ _ _).symm)
  refine (chance_relayed' (no := any) (no' := any) (Graupel.Release.control R N C) _ pr (fun _ => trivial) (fun _ _ => trivial) _ _ _ _ _ _ (fun b s => ((refill b s.1.1, s.1.2), s.2)) _ _ _
    (fun y => (((blank y.2.1.1.1).toPublic, y.1.2), (), ((blank y.2.1.1.1, y.2.1.1.2), y.2.1.2), y.2.2)) (fun _ => rfl) B).trans_le (le_of_le_of_eq ?_
    (chance_relayed' (no := any) (no' := any) (Graupel.Release.control R N C) _ pr (fun _ => trivial) (fun _ _ => trivial) _ _ _ _ _ _ (fun b s => ((refill b s.1.1, s.1.2), s.2)) _ _ _
    (fun y => (((blank y.2.1.1.1).toPublic, y.1.2), (), ((blank y.2.1.1.1, y.2.1.1.2), y.2.1.2), y.2.2)) (fun _ => rfl) B).symm)
  have none {W : Empty → Type} (f : (e : Empty) → W e) : f = fun e => e.elim := funext fun e => e.elim
  let p := part R N C H given (against [])
  let q : Up.Part (L'.comp (Up.Pad.real (pads R N))) (L.comp (Commit.last (Up.seals C E))).ν := ⟨p.e, p.m, p.inj, p.law⟩
  refine twice_le (V := Both.Ans (C := C) S) B _ _ ((Up.Part.self _).bare _) (q.bare _)
    (fun g => worth_mapped (M := soon R N H g) ?_ rfl
      (soonMove R N H pass low store tab g) _ _ _ .rfl .rfl .rfl .rfl B)
    (fun g => worth_mapped (M := tardy R N H g) ?_ rfl
      (tardyMove R N H pass low store tab g) _ _ _ .rfl .rfl .rfl .rfl B)
    fun g => ?_
  · have l := (fix_comp L (Commit.last (Up.seals C E)) g).trans
      (congrArg (Up.Fix.under · _ _) (show (Commit.last (Up.seals C E)).fix _ = earlyBox g from fix_on ..))
    exact (fix_comp ..).trans (congrArg₂ (Up.Fix.under · _ ·) l (none _))
  · have e : (fun z => q.pull g (.inl z)) = cells g := funext (by rintro (_ | (_ | _) | _) <;> rfl)
    have r := (fix_comp L' (Up.Pad.real (pads R N)) (q.pull g)).trans
      (congrArg₂ (Up.Fix.under · _ ·) (show (Up.Pad.real (pads R N)).fix _ = lateBox R N g from fix_on ..) e)
    exact (fix_comp ..).trans (congrArg₂ (Up.Fix.under · _ ·) r (none _))
  have a := serves_early R N g; have b := serves_late R N g
  refine ((first_under ..).trans (first_under ..)).trans_le (le_trans ?_ ((first_under ..).trans (first_under ..)).ge)
  refine (avg_pure ..).trans_le (le_trans ?_ (Eq.ge (avg_pure ..)))
  refine (val_bind ..).trans_le (le_trans ?_ (val_bind ..).ge)
  refine (a.up.via ..).trans_le (le_trans (avg_le_avg fun κ _ => ?_) (b.up.via ..).ge)
  refine ((val_bind ..).trans (val_sample ..)).trans_le (le_trans (avg_le_avg fun y _ => ?_) ((val_bind ..).trans (val_sample ..)).ge)
  refine (val_pure ..).trans_le (le_trans ?_ (Eq.ge (val_pure ..)))
  refine (val_pure ..).trans_le (le_trans ?_ (Eq.ge (val_pure ..)))
  refine ahead_all (M := soon R N H g) (M' := tardy R N H g) (fun x F F' hx le => ?_) (fun _ => rfl) (fun c k _ => ⟨rfl, fun q => ?_⟩) _
  swap
  refine early_all (M := soon R N H g) (M' := tardy R N H g) (fun x F F' hx le => ?_) (fun d q h => ⟨h, rest R N H g q _ _ _⟩) _
  all_goals cases x <;> first | exact Tamper.Release.Waits.ora R N H g _ _ _ _ _ _ _ _ _ _ _ _ le | cases hx
open Graupel.Release.Above (leftTop rightTop step_left step_right first_right) in
open Graupel.Tamper.Release.Agrees (leftMove rightMove rest ora_val) in
theorem agrees_le [Nonempty (Up.Keys E)] (disks : D → Up.Keys E → Disks S → Disks S)
    (table : ∀ d κ, (low d κ).table = tab d κ.table) (keep : ∀ d κ x, Begun R x → Begun R (disks d κ x))
    (filled : ∀ c κ, ∀ k ∈ (μ c κ).support, refill (cut k) (blank κ.table) = k.table) (B) :
    let L := Graupel.Release.middle R N C H; let L' := Graupel.Release.holders R C H Graupel.Release.given
    (Up.Pad.ideal (pads R N)).chance ((keyed pass low μ (ν := L.ν) (f := L.first) (h := L.host) (l := L.last) Op.isOra (Prod.map blank id) cut
      fun d κ s => ((s.1.1, disks d κ s.1.2), s.2)).run ((lists R N tab refill C).run B)) ≤
    (once Up.Draws.dist false).chance ((keyed pass low μ (ν := L'.ν) (f := L'.first) (h := L'.host) (l := L'.last) Ask.isOra id id
      fun d κ s => (s.1, disks d κ s.2)).run ((relayed (passing (Graupel.Release.guard R) Ask.isOra any (none, []) id
        fun (d : D) s => pure (low d s.1, s.2)) (onBelow Ask.isOra) any (Prod.map bare id) cut fun κ s => (s.1, κ, s.2.2)).run
        ((relayed (passing (Reductions.toHanded R N C Sign.Output) Op.isOra any none id fun (d : D) s => pure (tab d s.1, s.2))
          (onBelow Op.isOra) any id id fun b s => (s.1, refill b s.2.1, s.2.2)).run
          ((relayed (controlling R N tab C none) (onBelow Wide.Call.isOra) any id id fun b s => (s.1, refill b s.2.1, s.2.2)).run B)))) := by
  intro L L'
  have := @Ground.cells_countable E S C
  have : IsEmpty (Reductions.control R N C Sign.Output).Z := inferInstanceAs (IsEmpty Empty)
  have : IsEmpty (Graupel.Release.control R N C).Z := inferInstanceAs (IsEmpty Empty)
  refine (chance_boxed' L (Up.Pad.ideal (pads R N)) (fun b s => b && decide (Up.Pad.Clear (pads R N) s.1)) (fun _ _ => rfl)
    (fun _ => rfl) _ _ _ _ _).trans_le (le_of_le_of_eq ?_
    (chance_boxed' L' (once Up.Draws.dist false) (fun b s => b && decide s.Nodup) (fun _ _ => rfl) (fun _ => rfl) _ _ _ _ _).symm)
  refine le_of_le_of_eq ?_ (chance_relayed' (no := any) (no' := any) (Graupel.Release.guard R) _ (Tamper.Release.Avoids.profile_guard R)
    (fun _ => trivial) (fun _ _ => trivial) _ _ _ _ _ _ (fun κ s => (κ, s.2)) _ _ _ (fun y => (Prod.map bare id y.1, (), y.2)) (fun _ => rfl) _).symm
  refine le_of_le_of_eq ?_ (chance_relayed' (no := any) (no' := any) (Reductions.toHanded R N C Sign.Output) _ (counts_toHanded R N C Sign.Output).profile
    (fun _ => ⟨rfl, fun _ => ⟨rfl, fun _ => ⟨rfl, fun _ => trivial⟩⟩⟩) (fun _ _ => trivial) _ _ _ _ _ _ (fun b s => (refill b s.1, s.2)) _ _ _
    (fun y => (Prod.map blank id y.1, (), (blank y.2.1.1, y.2.1.2), y.2.2)) (fun y => ?_) _).symm
  swap
  · have e : (Reductions.toHanded R N C Sign.Output).first (bare y.1.1, y.1.2) = (fun r => (Prod.map blank id r.1, blank r.2.1, r.2.2)) <$>
        (Reductions.toHanded R N C Sign.Output).first y.1 := rfl
    refine (congrArg (fun p => _ <$> Prog.serve _ p _) e).trans ((congrArg _ (Common.serve_map ..)).trans (mm ..))
  refine (chance_relayed' (no := any) (no' := any) (Graupel.Release.control R N C) _ (Graupel.Release.counts_control R N C).profile
    (fun _ => trivial) (fun _ _ => trivial) _ _ _ _ _ _ (fun b s => ((refill b s.1.1, s.1.2), s.2)) _ _ _
    (fun y => (((blank y.2.1.1.1).toPublic, y.1.2), (), ((blank y.2.1.1.1, y.2.1.1.2), y.2.1.2), y.2.2)) (fun _ => rfl) B).trans_le
    (le_of_le_of_eq ?_ (chance_relayed' (no := any) (no' := any) (Reductions.control R N C Sign.Output) _ (counts_control R N C Sign.Output).profile
    (fun _ => trivial) (fun _ _ => trivial) _ _ _ _ _ _ (fun b s => (refill b s.1, s.2)) _ _ _
    (fun y : _ × (_ × _) × (_ × _) × _ => (((blank y.2.1.1).toPublic, y.1.2), (), (blank y.2.1.1, y.2.1.2), (blank y.2.2.1.1, y.2.2.1.2), y.2.2.2)) (fun _ => rfl) B).symm)
  have none {W : Empty → Type} (f : (e : Empty) → W e) : f = fun e => e.elim := funext fun e => e.elim
  let p := Ground.leftPart C R N H given (against [])
  let p' := Ground.notedPart C H R N
  refine twice_le B _ _ (Up.Part.bare (Γ := L.comp (Up.Pad.ideal (pads R N))) ⟨p.e, p.m, p.inj, p.law⟩ _)
    (Up.Part.bare (Γ := (Reductions.toHanded R N C Sign.Output).comp ((Graupel.Release.guard R).comp (L'.comp (once Up.Draws.dist false))))
      ⟨p'.e, p'.m, p'.inj, p'.law⟩ _)
    (fun g => worth_mapped (M := leftTop R N g H) ?_ rfl (leftMove R N H pass low disks tab g) _ _ _ .rfl .rfl .rfl .rfl B)
    (fun g => worth_mapped (M := rightTop R N g H) ?_ rfl (rightMove R N H pass low disks tab g) _ _ _ .rfl .rfl .rfl .rfl B) fun g => ?_
  · exact (fix_comp ..).trans (congrArg₂ (Up.Fix.under · _ ·) ((fix_comp ..).trans (congrArg (Up.Fix.under · _ _)
      (congrArg _ (none _)))) (none _))
  · exact (fix_comp ..).trans (congrArg₂ (Up.Fix.under · _ ·) ((fix_comp ..).trans (congrArg (Up.Fix.under · _ _)
      ((fix_comp ..).trans (congrArg₂ (Up.Fix.under · _ ·) (fix_comp ..) (none _))))) (none _))
  refine ((first_under ..).trans ((congrArg _ (funext fun _ => val_map ..)).trans ((first_under ..).symm.trans
    (Ground.left_first R N g H given (against []) fun y => ahead (leftTop R N g H) Whole.Wide.Call.isOra any
      (leftMove R N H pass low disks tab g) _ _ (B ((blank y.2.1.1).toPublic, y.1.2)) () (((blank y.2.1.1, y.2.1.2), []), y.2.2))))).trans_le
    (le_of_le_of_eq ?_ (first_right ..).symm)
  refine avg_le_avg fun κ m => avg_le_avg fun a _ => ?_
  simp only [Ground.start_table g m]
  have ora (κ₁ T T' x F F') (hx : Whole.Wide.Call.isOra x) (le : ∀ r, F (r, ((T, Ground.empty Option.none), []), Ground.left₀ κ₁ (R.targets.shared (S.whole κ) a).2) ≤
      F' (r, (T, Ground.empty Option.none), (T', Ground.early 0), (κ₁, ⟨0, [], fun _ => Option.none, []⟩), (κ₁, .start, (R.targets.shared (S.whole κ) a).2), [])) :
      avg ((leftTop R N g H).host x (((T, Ground.empty Option.none), []), Ground.left₀ κ₁ (R.targets.shared (S.whole κ) a).2)) F ≤
      avg ((rightTop R N g H).host x ((T, Ground.empty Option.none), (T', Ground.early 0), (κ₁, ⟨0, [], fun _ => Option.none, []⟩),
        (κ₁, .start, (R.targets.shared (S.whole κ) a).2), [])) F' := by
    refine (step_left ⟨R, N, g, κ₁, 0⟩ H ..).trans_le (le_of_le_of_eq ?_ (step_right ⟨R, N, g, κ₁, 0⟩ H ..).symm)
    cases x <;> try cases hx
    rw [Whole.Wide.answer]
    refine (val_map ..).trans_le (le_of_le_of_eq ?_ ((val_map ..).trans (ora_val ..)).symm)
    exact Ground.ora_le _ _ _ rfl le
  refine ahead_all (M := leftTop R N g H) (M' := rightTop R N g H) (ora κ _ _) (fun _ => rfl) (fun c k mk => ⟨rfl, fun q => ?_⟩) _
  refine early_all (M := leftTop R N g H) (M' := rightTop R N g H) (ora k _ _) (fun d q h => ⟨h, ?_⟩) _
  have := rest R N H g (low d k) (keep d k _ (begun_shared R (S.whole κ) a)) q
  rw [table, ← filled c κ k mk] at this
  exact this
open Graupel.Proof.Two.Up.Held in
theorem fresh_le {α : Type} (v : Up.Held.Ends E α) (move : D → Up.Keys E → Store S → Store S) (B) :
    let L := Graupel.Release.holders R C H v; let L' := Graupel.Release.handed R C H v
    (once Up.Draws.dist true).chance ((keyed pass low μ (ν := L.ν) (f := L.first) (h := L.host) (l := L.last) Ask.isOra id id move).run B) ≤
      Game.chance (keyed pass low μ (ν := L'.ν) (f := L'.first) (h := L'.host) (l := L'.last) Ask.isOra id id move) B := by
  intro L L'
  refine (Up.once_le Up.Draws.dist _ B).trans (le_of_eq ?_)
  have start : ((Wide.holders R C H (fun a _ _ => a) v).first ()).via (Up.drawing Up.Draws.dist) =
      raise ((handedWith R C H (fun a _ _ => a) v).first ()) := by
    simp only [Wide.holders, handedWith, Game.on, raise_lower, Hop.via_bind, Sign.Table.via_via, Sign.Table.via_call,
      Sign.Table.via_sample, Hop.via_pure]; rfl
  have first : (L.first ()).via (Up.drawing Up.Draws.dist) = raise (L'.first ()) :=
    ((Hop.via_map ..).trans (congrArg _ start)).trans (raise_map ..).symm
  have host (x s) : ((Wide.holders R C H (fun a _ _ => a) v).host x s).via (Up.drawing Up.Draws.dist) =
      raise ((handedWith R C H (fun a _ _ => a) v).host x s) := by
    simp only [Wide.holders, handedWith, Game.on, raise_lower, Hop.via_map, Wide.via_handing, Sign.Table.via_call]; rfl
  have last (a s) : ((Wide.holders R C H (fun a _ _ => a) v).last a s).via (Up.drawing Up.Draws.dist) =
      raise ((handedWith R C H (fun a _ _ => a) v).last a s) := by
    simp only [Wide.holders, handedWith, Game.on, raise_lower, Hop.via_map, Sign.Table.via_via, Sign.Table.via_call]; rfl
  have map {β γ : Type} {p : Prog (Up.Draws ⊕ L.Z) (Two Up.Draws.Ans L.V) β} {q} (f : β → γ) (e : p.via (Up.drawing Up.Draws.dist) = raise (V := L'.V) q) :
      (f <$> p).via (Up.drawing Up.Draws.dist) = raise (f <$> q) := ((Hop.via_map ..).trans (congrArg _ e)).trans (raise_map ..).symm
  have both {β : Type} {c : Prop} {_ : Decidable c} {p p' : Prog (Up.Draws ⊕ L.Z) (Two Up.Draws.Ans L.V) β} {q q'}
      (e' : p'.via (Up.drawing Up.Draws.dist) = raise (V := L'.V) q') (e : p.via (Up.drawing Up.Draws.dist) = raise q) :
      (if c then p else p').via (Up.drawing Up.Draws.dist) = raise (if c then q else q') := by
    by_cases h : c
    · exact (congrArg _ (if_pos h)).trans (e.trans (congrArg raise (if_pos h).symm))
    · exact (congrArg _ (if_neg h)).trans (e'.trans (congrArg raise (if_neg h).symm))
  rw [chance_on, chance_eq]
  refine congrArg (fun p => (lazy _ p _ true).toReal) (congrFun (congr (congr (congrArg play ?_)
    (funext fun x => funext fun ⟨t, b, s⟩ => ?_)) (funext fun a => funext fun ⟨t, b, s⟩ => ?_)) B)
  · exact map _ (map _ (map _ first))
  · rcases x with (x | d) | c
    · exact both rfl (map _ (both rfl (map _ (host ..))))
    · cases b <;> exact both rfl rfl
    · cases t <;> rfl
  · cases b
    exacts [rfl, map _ (last ..)]
open Graupel.Proof.Two.Up.Held Graupel.Proof.Sign in
theorem five_le {α : Type} (v : Up.Held.Ends E α) (fits : R.Fits) (cap : C.tries ≤ 2 ^ 60) {e : ℝ} (pos : 0 ≤ e)
    (rare : chance (Two.Actual.keys E) (fun κ => ∃ c, ∃ k ∈ (μ c κ).support, ∃ d, pass d k ∧ ¬ R.Exact (low d k)) ≤ .ofReal e) (B) :
    let L := Graupel.Release.held R C H v; let L' := Graupel.Release.asks R C H v
    Game.chance (keyed pass low μ (ν := L.ν) (f := L.first) (h := L.host) (l := L.last) Up.Held.Call.isOra id id fun _ _ s => s) B ≤
      (floods (Top.dist E) R.most H SumRequest.real).chance ((keyed pass low μ (ν := L'.ν) (f := L'.first) (h := L'.host) (l := L'.last)
        Up.Held.Call.isOra id id fun _ _ s => s).run B) + e := by
  intro L L'
  have := @Up.Sums.top_countable E
  refine le_of_le_of_eq ?_ (congrArg (· + e) (chance_boxed' (no := any) L' (floods (Top.dist E) R.most H SumRequest.real) (fun b _ => b) (fun _ _ => rfl)
    (fun _ => rfl) (fun d s => (pass d s.1, low d s.1, s.2)) id (fun c _ s => μ c s.1) (fun κ s => (κ, κ, s.2)) B).symm)
  refine le_trans (b := _ + (lazy (Top.dist E) ((fun κ => decide (∃ c, ∃ k ∈ (μ c κ).support, ∃ d, pass d k ∧ ¬ R.Exact (low d k))) <$> start E)
    (fun _ => none) true).toReal) ?_ (add_le_add_right ?_ _)
  refine twice_compare (ν := Top.dist E) B ((fun κ => decide (∃ c, ∃ k ∈ (μ c κ).support, ∃ d, pass d k ∧ ¬ R.Exact (low d k))) <$> start E)
    _ _ (Δ := L) (Δ' := L'.comp (floods (Top.dist E) R.most H SumRequest.real)) (.self L) (asksPart R C H SumRequest.real v)
    (fun g => worth_mapped (M := shown ((Up.Held.held R C H v).fix g) (·.1)) (fix_showing (Up.Held.held R C H v) (·.1) g) rfl
      (fun d s => (pass d s.1, low d s.1, s.2)) _ _ _ .rfl .rfl .rfl .rfl B)
    (fun g => worth_mapped (M := shown (flooded C R H SumRequest.real g v) (·.1.1)) (asks_eq ..) rfl
      (floodMove R C H v pass low _ g) _ _ _ .rfl .rfl .rfl .rfl B) fun g => ?_
  · rw [fixed_map, map_true]
    refine ((first_shown ..).trans (held_first ..)).trans_le (le_of_le_of_eq ?_
      (congrArg (· + _) ((first_shown ..).trans (flooded_first ..)).symm))
    rw [← Hyb.avg_add]
    refine Hyb.avg_mono _ fun κ => ?_
    by_cases bad : ∃ c, ∃ k ∈ (μ c κ).support, ∃ d, pass d k ∧ ¬ R.Exact (low d k)
    · refine (ahead_le_one (fun _ _ => PMF.coe_le_one _ _) _).trans ?_
      rw [decide_eq_true bad]; exact le_add_self
    refine le_trans (ahead_all (M := shown ((Up.Held.held R C H v).fix g) (·.1))
      (M' := shown (flooded C R H SumRequest.real g v) (·.1.1)) (fun x F F' hx le => ?_) (fun _ => rfl) (fun c k m => ⟨rfl, fun q => ?_⟩) _) le_self_add
    swap
    refine early_all (M := shown ((Up.Held.held R C H v).fix g) (·.1)) (M' := shown (flooded C R H SumRequest.real g v) (·.1.1))
      (fun x F F' hx le => ?_) (fun d q h => ⟨h, ?_⟩) _
    swap; · exact held_le H g v fitted listed fits cap (not_not.1 fun n => bad ⟨c, k, m, d, h, n⟩) q
    all_goals
      rcases x with _ | ⟨z | _ | _ | _ | _, r, off⟩ | _ <;> try cases hx
      exact ((held_host ..).trans ((val_sum ..).trans (val_ora reads_still ..))).trans_le ((le _).trans_eq (flooded_ora ..).symm)
  · refine ENNReal.toReal_le_of_le_ofReal pos (le_of_eq_of_le ?_ rare)
    rw [lazy_map, chance, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    congr 1; ext κ; simp
end
theorem freshly : Fresh := fun E _ T N C _ B => fresh_le (C := caps) (rosters E T N C) 0 Change.passes Change.low Choice.low
  Graupel.Release.given (fun d κ s => d.store E T N C κ s) B
theorem hop5 : Hop5 := fun E _ T N C fits _ pos rare B => five_le (C := caps) (rosters E T N C) 0 Change.passes Change.low Choice.low
  Graupel.Release.given fits le_rfl pos rare B
theorem agrees : Agrees := fun E F T N C _ B => agrees_le (rosters E T N C) (links F T N C) 0 Change.passes Change.low Change.below
  Choice.low halves below (Change.records E T N C) (fun _ _ => rfl)
  (fun _ _ _ h => ⟨fun r name j => (iff_of_eq (congrArg (· = true) Option.isSome_map)).trans (h.1 r name j), h.2⟩)
  (fun _ _ _ m => (low_facts m).1) B
theorem waits : Waits := fun E F T N C _ B => waits_le (rosters E T N C) (links F T N C) 0 Change.passes Change.low Change.below Choice.low halves
  below (Change.store E T N C) B
end Graupel.IdealKeygen

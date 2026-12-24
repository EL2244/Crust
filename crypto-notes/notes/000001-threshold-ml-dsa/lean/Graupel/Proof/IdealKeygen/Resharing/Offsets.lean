import Graupel.Proof.IdealKeygen.Known
import Graupel.Proof.IdealKeygen.Resharing.Plan
open Common.Hop Common.PadGame Graupel.Proof Graupel.Proof.Up
/-! # Graupel across resharing after the ideal key generation: from stored shares to offsets -/
noncomputable section
namespace Graupel.Proof.Offsets.Setting
open Classical Function Common
variable {K M N : Type} [CommRing K] [AddCommGroup M] [Module K M] [Fintype M] [AddCommGroup N] [Module K N] [Fintype N] {n : ℕ}
  (G : Setting K N n) (x : M)
/-- No process runs, and no run has taken weights. -/
def Idle (d : State K M N n) : Prop := (∀ p, d.proc p = .gone) ∧ ∀ ρ, d.echo ρ = none
/-- The game on resharing from the state d. -/
def resumed (d : State K M N n) (flood : Rid n → Fin n → PMF N) : Game (Fin n → M) (Call.Reply (K := K) (M := M) (N := N) (n := n)) Bool :=
  Game.on (fun _ => unif (M × N)) ((fun _ => (0, d)) <$> sample (.pure ())) (G.answer .nothing call fun ρ j => sample (flood ρ j))
    fun a _ => pure a
variable {G}
theorem Fits.resumed (h : G.Fits) {d : State K M N n} (idle : Idle d) (A : (Fin n → M) → Prog (Call K M N n) Call.Reply Bool) :
    (G.resumed (G.lift x 0 d) fun _ _ => G.flood).chance A = (G.resumed d fun ρ j => if G.Head ρ.task j then .pure 0 else G.flood).chance
      ((G.outer x fun w => G.flood.map (w.at x + ·)).run A) := by
  let μ : PMF (M × N) := G.flood.map (0, ·)
  let low := G.answer (M := M) (m := Prog (Cell n) fun _ => M × N) .nothing call
    fun ρ j => sample (if G.Head ρ.task j then .pure 0 else G.flood)
  have any (φ) : G.lift x 0 d = G.lift x φ d :=
    congrArg (State.mk _ · _ _) (funext fun p => by simp only [comp, idle.1 p, liftProc])
  rw [Setting.resumed, Setting.resumed, chance_on, chance_on, funext (G.outer_run x _ A), play_nest, nest_adds]
  refine congrArg ENNReal.toReal ?_
  rw [play_congr _ _ (h' := fun q s => (G.celled q s).via (freshly μ)) fun g q s => ?_,
    ← once_play _ μ _ _ (Inv := G.Spent) (fun _ => ⟨fun p _ => congrArg (G.liftProc x 0) (idle.1 p), fun _ c => c.elim⟩) once_celled,
    shear (π := Cell.rid) (δ := fun z v => G.shift x z v.2) μ
      (p' := play ((fun _ => (0, fun _ => none, d)) <$> sample (.pure ()))
        (G.joint x (fun ρ w => (w.at x + ·.2) <$> call (.inr ρ)) fun q s => (low q s).via fun z => call (.inl z))
        (fun a _ => pure a) A) fun g => ?_,
    once_play _ μ _ _ (Inv := fun t S => ∀ ρ ∈ S, t.1 ρ ≠ none) (fun _ _ c => c.elim) (once_joint low)]
  · refine play_congr _ _ (fun g q t => ?_) A
    rw [G.joint_keeps x (keeps_via _), G.joint_keeps x (keeps_fixed g), G.joint_keeps x (keeps_fixed g)]
    simp only [via_back]
    congr 1; funext ρ w
    rw [Hop.via_map, fixed_map, fixed_sample]
    exact (congrArg (PMF.map _) (fixed_sample g μ)).trans (PMF.map_comp ..)
  · have same (φ : Rid n → N) (g : Cell n → M × N) : verdict ((PMF.pure ()).map fun _ => (0, G.lift x 0 d)) (G.realAt x φ g) A =
        verdict ((PMF.pure ()).map fun _ => (0, fun _ => none, d)) (G.jointAt x φ g) A := by
      simp only [verdict, PMF.pure_map, PMF.pure_bind, any φ]
      exact lawWith_follow (fun t => G.lift x φ t.2) (G.Sound x φ) (h.step x φ g) joint_sound _
        (t := (fun _ => none, d)) ⟨fun p _ _ e => (by cases (idle.1 p).symm.trans e), fun ρ => by rw [idle.2 ρ]; rfl⟩
    rw [fixed_play, fixed_play, fixed_map, fixed_map, fixed_sample, fixed_sample]
    refine Eq.trans (congrArg (verdict _ · A true) ?_) ((congrArg (· true)
      (same (fun ρ => (g (.inr ρ)).2) fun z => g (.inl z))).trans (congrArg (verdict _ · A true) ?_))
    · funext q s
      rw [(keeps_fixed _).answer]
      congr 1; funext ρ j; split
      · exact (fixed_map ..).trans (PMF.pure_map ..)
      · exact fixed_sample ..
    · funext q t
      rw [G.joint_keeps x (keeps_fixed g), jointAt]
      congr 1
      funext q s; rw [fixed_left, (keeps_fixed _).answer]; simp only [fixed_sample]; rfl
  · rw [(keeps_via _).answer, (keeps_fixed g).answer, (keeps_fixed g).answer]
    congr 1; funext ρ j; split
    · rw [Hop.via_map, fixed_map, fixed_sample]
      exact ((congrArg (PMF.map Prod.snd) (fixed_sample g μ)).trans ((PMF.map_comp ..).trans (PMF.map_id _))).symm
    · rfl
end Graupel.Proof.Offsets.Setting
namespace Graupel.IdealKeygen.Resumed
open Classical Function Common Graupel.Proof.Hops.Tool
open Common (Layer)
open Graupel.Proof.Hops.Tool.Hyb (val_pure)
open Graupel.Proof.Two Graupel.Proof.Two.Up Graupel.Proof.Two.Up.Held
open Graupel.Proof.Offsets.Setting (Idle)
open Graupel.Release (shown first_shown)
open Graupel.Tamper (Named upto any stock stock_first stock_ora relay_ora)
open Graupel.Tamper.Phase (phases)
open Graupel.Tamper.Release.Relayed (moved moved_first stock_fix moved_fix profile_moved only_moved)
open scoped ENNReal
section
variable {I Q α D D₀ Z τ ρ κ : Type} {R : Q → Type} {V : Z → Type} (a : (x : Q ⊕ D) → Named R D x) (μ : D₀ → PMF κ) (reply : κ → ρ)
/-- The value of a program whose calls before the change get the answers a, with a draw from μ at the choice. -/
def value (Φ : κ → D → Prog Q R α → ℝ≥0∞) : Prog ((Q ⊕ D) ⊕ D₀) (Drawn (Named R D) D₀ ρ) α → ℝ≥0∞
  | .ret _ => 0
  | .draw p f => avg p fun b => value Φ (f b)
  | .ask (.inl x) f => value Φ (f (a x))
  | .ask (.inr c) f => avg (μ c) fun k => upto (fun x => a (.inl x)) (Φ k) (erase (f (some (reply k))))
/-- The run of such a program, where Φ takes over at the change. -/
def staged (Φ : κ → D → Prog Q R α → Prog Z V Bool) : Prog ((Q ⊕ D) ⊕ D₀) (Drawn (Named R D) D₀ ρ) α → Prog Z V Bool :=
  early (fun x => pure (a x)) fun c f => sample (μ c) >>= fun k =>
    phases (fun x => pure (a (.inl x))) (Φ k) false (erase (f (some (reply k))))
theorem value_mono {Φ Ψ : κ → D → Prog Q R α → ℝ≥0∞} (h : ∀ c, ∀ k ∈ (μ c).support, ∀ d q, Φ k d q ≤ Ψ k d q) (p) :
    value a μ reply Φ p ≤ value a μ reply Ψ p := by
  induction p with
  | ret b => exact le_rfl
  | draw q f ih => exact Hyb.avg_mono _ ih
  | ask y f ih => rcases y with x | c; exacts [ih _, avg_le_avg fun k m => Tamper.upto_mono _ (h c k m)]
theorem staged_value (ev : Prog Z V Bool → ℝ≥0∞) (lost : ev (pure false) = 0)
    (draw : ∀ β (p : PMF β) f, ev (.draw p f) = avg p fun b => ev (f b)) (Φ : κ → D → Prog Q R α → Prog Z V Bool) (p) :
    ev (staged a μ reply Φ p) = value a μ reply (fun k d q => ev (Φ k d q)) p := by
  have second (k q) : ev (phases (fun x => pure (a (.inl x))) (Φ k) false q) = upto (fun x => a (.inl x)) (fun d q => ev (Φ k d q)) q := by
    induction q with
    | ret b => exact lost
    | draw q f ih => exact (draw ..).trans (congrArg _ (funext ih))
    | ask y f ih => rcases y with x | d; exacts [ih _, rfl]
  induction p with
  | ret b => exact lost
  | draw q f ih => exact (draw ..).trans (congrArg _ (funext ih))
  | ask y f ih => rcases y with x | c; exacts [ih _, (draw ..).trans (congrArg _ (funext fun k => second ..))]
theorem fixed_staged (g : (z : Z) → V z) (Φ : κ → D → Prog Q R α → Prog Z V Bool) (p) :
    fixed g (staged a μ reply Φ p) true = value a μ reply (fun k d q => fixed g (Φ k d q) true) p :=
  staged_value a μ reply (fixed g · true) (PMF.pure_apply_of_ne _ _ nofun) (fun _ _ _ => bind_true ..) Φ p
theorem lazy_staged (ν : (z : Z) → PMF (V z)) (T) (Φ : κ → D → Prog Q R α → Prog Z V Bool) (p) :
    lazy ν (staged a μ reply Φ p) T true = value a μ reply (fun k d q => lazy ν (Φ k d q) T true) p :=
  staged_value a μ reply (lazy ν · T true) (PMF.pure_apply_of_ne _ _ nofun) (fun _ _ _ => bind_true ..) Φ p
theorem ahead_value {M : Up.Fix I R α} {o : Q → Bool} {no : (x : Q ⊕ D) → Named R D x} {mv : D → M.σ → Bool × M.σ}
    {μ' : D₀ → τ → M.σ → PMF κ} {put : κ → M.σ → ρ × M.σ} {t : τ} {s : M.σ} (rest : ∀ x, ¬ onBelow o x → a x = no x)
    (ora : ∀ x, o x → M.host x s = .pure (a (.inl x), s) ∧ ∀ k, M.host x (put k s).2 = .pure (a (.inl x), (put k s).2)) (p) :
    ahead M o no mv μ' put p t s =
      value a (μ' · t s) (fun k => (put k s).1) (fun k d q => Tamper.after M q (mv d (put k s).2)) p := by
  unfold ahead before
  induction p with
  | ret b => exact val_ret ..
  | draw q f ih => rw [val_draw, funext ih]; rfl
  | ask y f ih =>
    rw [val_ask]
    rcases y with x | c
    · by_cases hx : onBelow o x
      · rcases x with x | d
        swap; · cases hx
        refine (congrArg (avg · _) ((if_pos (.inr hx)).trans (congrArg _ (if_pos (.inr hx))))).trans ?_
        rw [(ora x hx).1, PMF.pure_map, PMF.pure_map, avg_pure]; exact ih _
      · refine (congrArg (avg · _) (if_neg (by simpa using hx))).trans ((avg_pure ..).trans ?_)
        rw [← rest x hx]; exact ih _
    · refine (Hyb.avg_map ..).trans ((Hyb.avg_map ..).trans (congrArg _ (funext fun k => (IdealKeygen.val_live ..).trans ?_)))
      refine (Tamper.val_early M o _ _ (fun x hx => (ora x hx).2 k) (fun x hx => rest (.inl x) hx) _).trans ?_
      simp only [avg_pure]
/-- A comparison through programs on the second family of oracles. -/
theorem twice_two {Z' τ' κ' : Type} {V' : Z' → Type} [∀ z, Countable (V z)] [∀ z, Countable (V' z)] {ν : (z : Z) → PMF (V z)}
    {ν' : (z : Z') → PMF (V' z)} {Δ Δ' : Game I R α} {o no mv μ put mv' μ' put'} {first : Unit → _} {first' : Unit → _}
    (P : Up.Part Δ (laws ν ν')) (P' : Up.Part Δ' (laws ν ν')) (A) (m m' : ((z : Z) → V z) → Prog Z' V' Bool)
    (h₁ : ∀ g g', (Game.fix (twice (D := D) (D₀ := D₀) (τ := τ) (κ := κ) (ρ := ρ) Δ o no false mv first μ put) (P.pull (both' g g'))).worth A ≤
      fixed g' (m g) true) (h₂ : ∀ g, lazy ν' (m g) (fun _ => none) true ≤ lazy ν' (m' g) (fun _ => none) true)
    (h₃ : ∀ g g', fixed g' (m' g) true ≤
      (Game.fix (twice (τ := τ') (κ := κ') Δ' o no false mv' first' μ' put') (P'.pull (both' g g'))).worth A) :
    Game.chance (twice Δ o no false mv first μ put) A ≤ Game.chance (twice Δ' o no false mv' first' μ' put') A :=
  compare_two (partTwice P ..) (partTwice P' ..) A A m m' h₁ h₂ h₃
end

/-! ## The run after the change -/
section
variable {α : Type} {E : Two.Sign.Engine} {S : Two.Up.Setup E} (R : Rosters S) (C : Sign.Caps) (H : ℕ) (v : Up.Held.Ends E α)
  (g : (z : Sign.Top) → z.Ans E) (κ : Up.Keys E) (d : Disks S)
/-- The records of the key's sharing, from the records d of the sharing of 0. -/
abbrev lifted : Disks S := R.targets.lift (S.whole κ) 0 d
/-- The layer that keeps a copy of the records, from a copy of these records. -/
def copy := let L := copied R C H g κ (fun (a : α) _ _ => a) v
  (⟨L.σ, L.Z, L.V, L.ν, fun i => pure ((κ.table.toPublic, i), ⟨.start, fun _ => false, 0, (lifted R κ d).disk⟩), L.host, L.last⟩ :
    Layer (Two.Up.Given S) (Ask.Reply (S := S)) α (Party → S.Share) Proof.Offsets.Call.Reply Bool)
theorem empty {W : Empty → Type} (f : (e : Empty) → W e) : f = fun e => e.elim := funext fun e => e.elim
instance : IsEmpty (copy R C H v g κ d).Z := inferInstanceAs (IsEmpty Empty)
def realPart : Up.Part ((copy R C H v g κ d).comp (R.targets.resumed (lifted R κ d) fun _ _ => blind)) (cells S) :=
  (Up.Part.self _).bare _
def barePart : Up.Part ((copy R C H v g κ d).comp ((R.targets.outer (S.whole κ) (covered (S.whole κ))).comp
    (R.targets.resumed d (Two.Up.Held.thin R)))) (cells S) :=
  have : IsEmpty (R.targets.outer (S.whole κ) (covered (S.whole κ))).Z := inferInstanceAs (IsEmpty Empty)
  ((Up.Part.self _).bare _).bare _
variable {d} (idle : Idle d) (h : Proof.Offsets.Cell 128 → S.Share × Values) (q : Prog (Ask S) Ask.Reply α)
include idle
theorem real_le : val (stock R C H v (both' g h)).host (stock R C H v (both' g h)).fin q (κ, Held.State.start, lifted R κ d) ≤
    fixed h ((realPart R C H v g κ d).flat fun _ => q) true := by
  refine (copy_le R C H g κ h _ v q (lifted R κ d) ⟨.start, fun _ => false, 0, _⟩ rfl (fun k => ?_) fun p ρ i x e => ?_).trans_eq (Eq.symm ?_)
  · simp [Proof.Offsets.Setting.lift, idle.2 k]
  · cases (congrArg (R.targets.liftProc (S.whole κ) 0) (idle.1 p)).symm.trans e
  refine (Up.Part.fixed_flat ..).trans ((congrArg (Up.Fix.worth · _) ((fix_comp ..).trans (congrArg _ (empty _)))).trans ?_)
  refine (first_under ..).trans ((congrArg (avg · _) ((first_on ..).trans ((fixed_map ..).trans (congrArg _ (fix_sample' ..))))).trans ?_)
  exact (Hyb.avg_map ..).trans ((avg_pure ..).trans (val_pure ..))
theorem bare_le : fixed h ((barePart R C H v g κ d).flat fun _ => q) true ≤
    val (moved R C H v (both' g h)).host (moved R C H v (both' g h)).fin q (⟨κ.table, d, fun _ => none⟩, κ, Held.State.start) := by
  have e : Up.Held.added κ.table 0 = κ.table := by simp [Up.Held.added]
  refine le_of_eq_of_le ?_ (le_of_le_of_eq (mask_le R C H g κ h (fun a _ _ => a) v q ⟨.start, fun _ => false, 0, (lifted R κ d).disk⟩ (fun _ => none) d .start
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => trivial⟩, fun _ => rfl, fun _ => rfl, fun p ρ i x e => ?_, rfl⟩) (congrArg (fun T => val _ _ q ((⟨T, d, fun _ => none⟩ : Bare S), κ, Held.State.start)) e))
  swap; · cases (idle.1 p).symm.trans e
  refine (Up.Part.fixed_flat ..).trans ((congrArg (Up.Fix.worth · _) ((fix_comp ..).trans (congrArg₂ (Up.Fix.under · _ ·)
    ((fix_comp ..).trans (congrArg _ (empty _))) (empty _)))).trans ?_)
  refine (first_under ..).trans ((first_under ..).trans ((congrArg (avg · _) ((first_on ..).trans ((fixed_map ..).trans
    (congrArg _ (fix_sample' ..))))).trans ?_))
  exact (Hyb.avg_map ..).trans ((avg_pure ..).trans ((val_pure ..).trans (val_pure ..)))
theorem same (fits : R.targets.Fits) : lazy (cells S) ((realPart R C H v g κ d).flat fun _ => q) (fun _ => none) true =
    lazy (cells S) ((barePart R C H v g κ d).flat fun _ => q) (fun _ => none) true := by
  rw [Up.Part.lazy_flat, Up.Part.lazy_flat, chance_comp, chance_comp, chance_comp]
  exact congrArg _ (fits.resumed _ idle _)
end

/-! ## The hop -/
section
variable {α D D₀ ρ : Type} {E : Two.Sign.Engine} {S : Two.Up.Setup E}
/-- The replies before the change. -/
def heard (g : (z : Sign.Top) → z.Ans E) : (x : Ask S ⊕ D) → Named Ask.Reply D x
  | .inl (.sum (.ora z) ..) => g z
  | x => any x
theorem heard_rest (g : (z : Sign.Top) → z.Ans E) (x : Ask S ⊕ D) (h : ¬ onBelow Ask.isOra x) : heard g x = any x := by
  rcases x with (_ | ⟨_ | _ | _ | _ | _, _, _⟩ | _ | _) | _ <;> first | rfl | exact (h rfl).elim
variable [Nonempty (Up.Keys E)] {C : Sign.Caps} (R : Rosters S) (H : ℕ) (pass : D → Up.Keys E → Bool) (low : D → Up.Keys E → Up.Keys E)
  (disks : D → Up.Keys E → Disks S → Disks S) (disks₀ : D → Disks S → Disks S) (tab : D → Up.Table E → Up.Table E)
  (μ : D₀ → Up.Keys E → PMF (Up.Keys E)) (cut : Up.Keys E → ρ) (refill : ρ → Up.Table E → Up.Table E)
omit [Nonempty (Up.Keys E)] in
/-- The set-up on a sharing of 0 and the two phases, where Φ runs the rest from the new keys and records. -/
def middle (B : Up.Keys E × Two.Up.Given S → Prog ((Ask S ⊕ D) ⊕ D₀) (Drawn (Named Ask.Reply D) D₀ (Up.Keys E)) α)
    (g : (z : Sign.Top) → z.Ans E) (Φ : Up.Keys E → Disks S → Prog (Ask S) Ask.Reply α → Prog (Proof.Offsets.Cell 128) (fun _ => S.Share × Values) Bool) :
    Prog (Proof.Offsets.Cell 128) (fun _ => S.Share × Values) Bool :=
  sample (fixed g (start E)) >>= fun κ => sample (unif _) >>= fun a => let y := R.targets.shared (0 : S.Share) a
    staged (heard g) (μ · κ) id (fun k d q => if pass d k then Φ (low d k) (disks₀ d y.2) q else pure false) (B (κ, κ.table.toPublic, y.1))
theorem relayed_le (v : Up.Held.Ends E α) (fits : R.Fits) (lost : α) (table : ∀ d κ, (low d κ).table = tab d κ.table)
    (whole : ∀ d κ, S.whole (low d κ) = S.whole κ) (idle : ∀ d a, Idle (disks₀ d (R.targets.shared 0 a).2))
    (keep : ∀ d κ a, disks d κ (lifted R κ (R.targets.shared 0 a).2) = lifted R κ (disks₀ d (R.targets.shared 0 a).2))
    (filled : ∀ c κ, ∀ k ∈ (μ c κ).support, refill (cut k) κ.table = k.table ∧ S.whole k = S.whole κ) (B) :
    let L := Graupel.Release.handed R C H v; let L' := Graupel.Release.held R C H v
    Game.chance (keyed pass low μ (ν := L.ν) (f := L.first) (h := L.host) (l := L.last) Ask.isOra id id fun d κ s => (s.1, disks d κ s.2)) B ≤
      Game.chance (keyed pass low μ (ν := L'.ν) (f := L'.first) (h := L'.host) (l := L'.last) Up.Held.Call.isOra id id fun _ _ s => s)
        ((moving R disks₀ tab cut refill α lost).run B) := by
  intro L L'
  have := @Up.Sums.top_countable E
  have targets : R.targets.Fits := ⟨(fits.each 0).roster.unit, (fits.each 0).roster.apart, fun r => (fits.each r).room.1,
    fun r => (fits.each r).few⟩
  refine le_of_le_of_eq ?_ (chance_relayed' (no := any) (no' := any) (Graupel.Release.passing (Reductions.toHeld R α) (Up.Keys E)) L'
    (profile_moved R) (only_moved R) (fun _ _ => trivial) lost id (fun d s => ⟨tab d s.T, disks₀ d s.d, s.y⟩)
    (fun d s => (pass d s.1, low d s.1, s.2)) id id (fun κ s => ⟨refill (cut κ) s.T, s.d, s.y⟩) (fun y => (y.1, (), y.2))
    (fun c _ s => μ c s.1) (fun κ s => (κ, κ, s.2))
    (fun y => (y.1, (), y.2)) (fun _ => rfl) B).symm
  refine twice_two (ν := Sign.Top.dist E) (ν' := cells S) (Δ := L) (Δ' := (Graupel.Release.passing (Reductions.toHeld R α) (Up.Keys E)).comp L')
    (.self L) (Graupel.Release.relayPart R C H v) B
    (fun g => middle R pass low disks₀ μ B g fun κ d q => (realPart R C H v g κ d).flat fun _ => q)
    (fun g => middle R pass low disks₀ μ B g fun κ d q => (barePart R C H v g κ d).flat fun _ => q) (fun g h => ?_) (fun g => ?_) fun g h => ?_
  · refine (worth_mapped (M := shown (stock R C H v (both' g h)) (·.1)) (stock_fix R C H v (both' g h)) rfl
      (fun d s => (pass d s.1, low d s.1, s.2.1, disks d s.1 s.2.2)) _ _ _ .rfl .rfl .rfl .rfl B).trans_le ?_
    refine ((first_shown ..).trans (stock_first ..)).trans_le (le_of_le_of_eq (Hyb.avg_mono _ fun κ => ?_) (fixed_first ..).symm)
    rw [fixed_first, Up.avg_shift fun k => (R.targets.away 0).coeff (k.val + 1) • S.whole κ]
    refine Hyb.avg_mono _ fun a => ?_
    dsimp only
    rw [targets.shared_add (S.whole κ) 0 a, fixed_staged]
    refine (ahead_value (heard g) (heard_rest g) (fun x hx => ?_) _).trans_le (value_mono _ _ _ (fun c k m d q => ?_) _)
    · rcases x with _ | ⟨z | _ | _ | _ | _, r, name⟩ | _ | _ <;> try cases hx
      exact ⟨Sign.Once.pmf_ext fun F => (stock_ora R C H v _ z r name ..).trans (avg_pure ..).symm,
        fun k => Sign.Once.pmf_ext fun F => (stock_ora R C H v _ z r name ..).trans (avg_pure ..).symm⟩
    unfold Tamper.after
    dsimp only
    split_ifs; swap; · exact zero_le
    have e := keep d k a
    rw [lifted, lifted, (filled c κ k m).2] at e
    rw [e, ← (filled c κ k m).2, ← whole d k]
    exact real_le R C H v g (low d k) (idle d a) h q
  · refine (lazy_first ..).trans_le (le_of_le_of_eq (Hyb.avg_mono _ fun κ => ?_) (lazy_first ..).symm)
    refine (lazy_first ..).trans_le (le_of_le_of_eq (Hyb.avg_mono _ fun a => ?_) (lazy_first ..).symm)
    refine (lazy_staged ..).trans_le (le_of_le_of_eq (value_mono _ _ _ (fun c k m d q => ?_) _) (lazy_staged ..).symm)
    split_ifs; exacts [(same R C H v g _ (idle d a) q targets).le, le_rfl]
  · refine le_of_le_of_eq ?_ (worth_mapped (M := moved R C H v (both' g h)) (moved_fix R C H v (both' g h)) rfl
      (fun d s => (pass d s.2.1, ⟨tab d s.1.T, disks₀ d s.1.d, s.1.y⟩, low d s.2.1, s.2.2)) _ _ _ .rfl .rfl .rfl .rfl B).symm
    refine le_of_le_of_eq ?_ (moved_first R C H v (both' g h) _).symm
    refine (fixed_first ..).trans_le (avg_le_avg fun κ m => ?_)
    rw [(Sums.start_keys (fun z => both' g h (.inl z)) m).1]
    refine (fixed_first ..).trans_le (Hyb.avg_mono _ fun a => (fixed_staged ..).trans_le ?_)
    refine le_of_le_of_eq ?_ (ahead_value (heard g) (heard_rest g) (fun x hx => ?_) _).symm
    swap
    · rcases x with _ | ⟨z | _ | _ | _ | _, r, name⟩ | _ | _ <;> try cases hx
      exact ⟨Sign.Once.pmf_ext fun F => (relay_ora R C H v _ z r name ..).trans (avg_pure ..).symm,
        fun k => Sign.Once.pmf_ext fun F => (relay_ora R C H v _ z r name ..).trans (avg_pure ..).symm⟩
    refine value_mono _ _ _ (fun c k m d q => ?_) _
    unfold Tamper.after
    dsimp only
    split_ifs; swap; · exact (PMF.pure_apply_of_ne false true nofun).le
    rw [(filled c κ k m).1, ← table]
    exact bare_le R C H v g (low d k) (idle d a) h q
end
end Graupel.IdealKeygen.Resumed
namespace Graupel.Reshare.AfterKeygen
open Classical Common
open Graupel.Proof.Two
open Graupel.Tamper (Change)
open Graupel.IdealKeygen (Choice halves low_facts Resumed.lifted Resumed.relayed_le)
variable {E : Evaluator} {L : Line} (C : Finset (Seat L))
theorem away_first (i) : (rosters E C).targets.ell 0 i = Tamper.away (bad C 0) i := by
  simp [Offsets.Setting.ell, Offsets.Setting.away, Polynomial.eval_prod, rosters, Two.Up.Held.Rosters.targets, Tamper.away, kept]
theorem lifted_first (d : Change) (κ a) : d.records E (L.t 0) (L.n 0) (bad C 0) κ (Resumed.lifted (rosters E C) κ ((rosters E C).targets.shared 0 a).2) =
    Resumed.lifted (rosters E C) κ (d.disks E (L.t 0) (L.n 0) (bad C 0) 0 ((rosters E C).targets.shared 0 a).2) := by
  refine congrArg (Offsets.State.mk _ _ · _) (funext fun r => funext fun n => funext fun i => ?_)
  simp only [Offsets.Setting.lift, Offsets.Setting.shared, Change.disks]
  split_ifs with c
  swap; · rfl
  rw [c.1, away_first]
  exact congrArg some (Tamper.share_lift d _ (ringElement κ.x') i _)
theorem relayed : Relayed := fun E L _ _ C fits B => Resumed.relayed_le (C := caps) (rosters E C) (2 ^ 32) Change.passes Change.low
  (Change.records E (L.t 0) (L.n 0) (bad C 0)) (·.disks E (L.t 0) (L.n 0) (bad C 0) 0) Change.below Choice.low halves IdealKeygen.below
  Graupel.Release.given fits (none, []) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => ⟨fun _ => rfl, fun _ => rfl⟩) (lifted_first C)
  (fun _ _ _ m => ⟨(low_facts m).1, congrArg (setup E C).secret (low_facts m).2.1⟩) B
end Graupel.Reshare.AfterKeygen

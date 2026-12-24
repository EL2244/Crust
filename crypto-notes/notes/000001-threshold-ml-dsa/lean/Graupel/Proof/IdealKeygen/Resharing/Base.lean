import Graupel.Proof.IdealKeygen.Early
import Graupel.Proof.IdealKeygen.Plan
import Graupel.Proof.Resharing.Release.Outer
import Graupel.Statement.IdealKeygen.Resharing.Costs
open Common Common.Hop Graupel.Proof Graupel.Proof.Hops Graupel.Proof.Text Graupel.Reshare.Out
/-! # Graupel across resharing after the ideal key generation: the game as one program in three phases -/
noncomputable section
namespace Graupel.Reshare.AfterKeygen
open Classical Function Common Common.Threshold Graupel.Proof.Hops.Tool
open Common (Tab avg avg_pure lazy_map laws right Nothing Layer Game via_call via_sample via_ite via_self)
open Common.Hop (play val raise)
open Graupel.Proof.Text (via_twice serve_via serve_kept serve_then serve_map map_twice map_done map_then then_map then_assoc pure_then)
open Graupel.Out (leaves_fixed note serve_onto avg_serve)
open Graupel.Reshare.Runs (flagging)
open Graupel.Tamper (Change Short upto)
open Graupel.Tamper.Phase (phases)
open Graupel.Tamper.Release (Opens)
open Graupel.IdealKeygen (Choice early)
open scoped ENNReal
variable {E : Evaluator} {L : Line} {kem : Kem} {Z Z' τ σ α β : Type} {V : Z → Type} {V' : Z' → Type}
  (F : Prims E L kem.CT) (C : Finset (Seat L))
attribute [local irreducible] rings Short

/-! ## Programs on the moves -/
abbrev Player (F : Prims E L kem.CT) := Prog (Move (scheme F)) (Moves F) (Forgery (types L kem.EK))
abbrev Caller (F : Prims E L kem.CT) := Prog (Call F) (Reply F) (Forgery (types L kem.EK))
variable {F} in
/-- The same program, in the game for other primitives. -/
def moved (F' : Prims E L kem.CT) (q : Prog (Move (scheme F)) (Moves F) α) : Prog (Move (scheme F')) (Moves F') α := q.via fun
  | .oracle z => call (Move.oracle z) | .step i r x => call (Move.step (S := scheme F') i r x)
  | .corrupt i => call (Move.corrupt (S := scheme F') i) | .ideal _ x => x.elim
theorem serve_moved {F' : Prims E L kem.CT} (h : (x : Move (scheme F')) → σ → Prog Z V (x.Reply × σ))
    (q : Prog (Move (scheme F)) (Moves F) α) (s) : q.serve (recast F h) s = (moved F' q).serve h s := by
  induction q generalizing s with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext fun b => ih b s)
  | ask x k ih =>
    refine Eq.trans (b := recast F h x s >>= fun r => (moved F' (k r.1)).serve h r.2) (bind_congr fun _ => ih ..) ?_
    rcases x with z | ⟨i, r, x⟩ | i | ⟨_, x⟩
    exacts [rfl, rfl, rfl, x.elim]
variable {F} in
/-- The program after the change: a later choice or change gets the empty reply. -/
def rest (p : Prog (Call F) (Reply F) α) : Prog (Move (scheme F)) (Moves F) α := Tamper.erase (IdealKeygen.erase p)

/-! ## The three phases -/
section
variable (ora : (z : Oracles) → Prog Z V z.Ans)
def waits (x : Move (scheme F)) : Prog Z V x.Reply := (waiting F x).via ora
def waits' : (x : Move (scheme F) ⊕ Change) → Prog Z V (Tamper.Named (Moves F) Change x) | .inl x => waits F ora x | .inr _ => pure ()
/-- The run from the keys κ, where Φ takes over at the change. -/
def phased (κ : Keys) (Φ : Keys → Change → Player F → Prog Z V Bool) : Caller F → Prog Z V Bool :=
  early (waits' F ora) fun c f => sample (c.draw κ) >>= fun κ' =>
    phases (waits F ora) (Φ κ') false (IdealKeygen.erase (f (some (IdealKeygen.bodies κ'))))
theorem waits_via (ρ : (z : Z) → Prog Z' V' (V z)) (x) : (waits F ora x).via ρ = waits F (fun z => (ora z).via ρ) x := via_twice ..
theorem phased_via (ρ : (z : Z) → Prog Z' V' (V z)) (κ Φ p) :
    (phased F ora κ Φ p).via ρ = phased F (fun z => (ora z).via ρ) κ (fun κ d q => (Φ κ d q).via ρ) p := by
  refine (IdealKeygen.early_via ..).trans (congrFun (congrArg₂ early (funext fun x => ?_) (funext₂ fun c f => ?_)) p)
  · cases x; exacts [waits_via .., rfl]
  · refine congrArg _ (funext fun κ' => (Tamper.Phase.via_phases ..).trans ?_)
    rw [funext (waits_via F ora ρ)]; rfl
theorem phased_serve (H : (z : Z) → σ → Prog Z V (V z × σ)) {s : σ} (kept : ∀ z, (ora z).serve H s = (·, s) <$> ora z)
    (φ : Bool × σ → Bool) (lost : φ (false, s) = false) (κ Φ p) :
    φ <$> (phased F ora κ Φ p).serve H s = phased F ora κ (fun κ d q => φ <$> (Φ κ d q).serve H s) p := by
  have one (x) : (waits F ora x).serve H s = (·, s) <$> waits F ora x := by
    rw [waits, Text.serve_via]; exact serve_kept (r := ora) kept _
  have second (Ψ : Change → Player F → Prog Z V Bool) (q) : φ <$> (phases (waits F ora) Ψ false q).serve H s =
      phases (waits F ora) (fun d q => φ <$> (Ψ d q).serve H s) false q := by
    induction q with
    | ret a => exact congrArg Prog.ret lost
    | draw μ k ih => exact congrArg _ (funext ih)
    | ask y k ih =>
      rcases y with x | d
      swap; · rfl
      refine (congrArg _ ((serve_then ..).trans ((congrArg (· >>= _) (one x)).trans (map_then ..)))).trans ((then_map ..).trans ?_)
      exact bind_congr ih
  unfold phased
  induction p with
  | ret a => exact congrArg Prog.ret lost
  | draw μ k ih => exact congrArg _ (funext ih)
  | ask y k ih =>
    rcases y with (x | d) | c
    · refine (congrArg _ ((serve_then ..).trans ((congrArg (· >>= _) (one x)).trans (map_then ..)))).trans ((then_map ..).trans ?_)
      exact bind_congr ih
    · exact ih ()
    · exact congrArg _ (funext fun κ' => second ..)
/-- A host whose states before the choice and before the change are s₀ and s₁. -/
theorem serve_phased {h : (x : Call F) → σ → Prog Z V (Reply F x × σ)} {l : Forgery (types L kem.EK) → σ → Prog Z V Bool} (κ : Keys)
    (s₀ : σ) (s₁ : Keys → σ) (Φ : Keys → Change → Player F → Prog Z V Bool)
    (pre₀ : ∀ x, h (.inl x) s₀ = (·, s₀) <$> waits' F ora x) (last₀ : ∀ a, l a s₀ = pure false)
    (choose : ∀ c, h (.inr c) s₀ = (fun κ => (some (IdealKeygen.bodies κ), s₁ κ)) <$> sample (c.draw κ))
    (pre₁ : ∀ κ x, h (.inl (.inl x)) (s₁ κ) = (·, s₁ κ) <$> waits F ora x) (idle₁ : ∀ κ c, h (.inr c) (s₁ κ) = pure (none, s₁ κ))
    (last₁ : ∀ κ a, l a (s₁ κ) = pure false)
    (change : ∀ κ d (p : Caller F), (h (.inl (.inr d)) (s₁ κ) >>= fun r => p.serve h r.2 >>= fun y => l y.1 y.2) = Φ κ d (rest p))
    (p : Caller F) : (p.serve h s₀ >>= fun y => l y.1 y.2) = phased F ora κ Φ p := by
  have second (κ) (q : Caller F) : (q.serve h (s₁ κ) >>= fun y => l y.1 y.2) = phases (waits F ora) (Φ κ) false (IdealKeygen.erase q) := by
    induction q with
    | ret a => exact last₁ ..
    | draw μ f ih => exact congrArg _ (funext ih)
    | ask y f ih =>
      refine (Law.bind_assoc ..).trans ?_
      rcases y with (x | d) | c
      · exact (congrArg (· >>= _) (pre₁ ..)).trans ((map_then ..).trans (bind_congr ih))
      · exact change κ d (f ())
      · exact (congrArg (· >>= _) (idle₁ ..)).trans (ih ..)
  refine (IdealKeygen.serve_first pre₀ last₀ p).trans (congrArg (early _ · p) (funext₂ fun c f => ?_))
  exact (congrArg (· >>= _) (choose c)).trans ((map_then ..).trans (bind_congr fun κ' => second ..))
omit ora in
/-- A host after the change, whose states are s₂ t. -/
theorem serve_running {h : (x : Call F) → σ → Prog Z V (Reply F x × σ)} {h₂ : (x : Move (scheme F)) → τ → Prog Z V (x.Reply × τ)}
    (s₂ : τ → σ) (step : ∀ x t, h (.inl (.inl x)) (s₂ t) = (fun r => (r.1, s₂ r.2)) <$> h₂ x t)
    (idle : ∀ d t, h (.inl (.inr d)) (s₂ t) = pure ((), s₂ t)) (idle' : ∀ c t, h (.inr c) (s₂ t) = pure (none, s₂ t))
    (p : Prog (Call F) (Reply F) α) (t) : p.serve h (s₂ t) = (fun r => (r.1, s₂ r.2)) <$> (rest p).serve h₂ t := by
  induction p generalizing t with
  | ret a => rfl
  | draw μ f ih => exact congrArg _ (funext fun b => ih b t)
  | ask y f ih =>
    rcases y with (x | d) | c
    · refine (congrArg (· >>= _) (step x t)).trans ((map_then ..).trans (Eq.trans (bind_congr fun r => ih ..) (then_map ..).symm))
    · exact (congrArg (· >>= _) (idle d t)).trans (ih ..)
    · exact (congrArg (· >>= _) (idle' c t)).trans (ih ..)
end

/-! ## The value at a fixed table -/
/-- The replies before the change. -/
def heard (g : (z : Oracles) → z.Ans) : (x : Move (scheme F)) → x.Reply
  | .oracle z => g z | .step .. | .corrupt _ => none | .ideal _ x => x.elim
/-- The value of a program from the keys κ, where Φ gives the value of the rest at the change. -/
def ahead (g : (z : Oracles) → z.Ans) (κ : Keys) (Φ : Keys → Change → Player F → ℝ≥0∞) : Caller F → ℝ≥0∞
  | .ret _ => 0
  | .draw μ f => avg μ fun b => ahead g κ Φ (f b)
  | .ask (.inl (.inl x)) f => ahead g κ Φ (f (heard F g x))
  | .ask (.inl (.inr _)) f => ahead g κ Φ (f ())
  | .ask (.inr c) f => avg (c.draw κ) fun κ' => upto (heard F g) (Φ κ') (IdealKeygen.erase (f (some (IdealKeygen.bodies κ'))))
theorem fixed_phased (G : (z : Z) → V z) {ora : (z : Oracles) → Prog Z V z.Ans} {g} (h : ∀ z, fixed G (ora z) = .pure (g z)) (κ Φ p) :
    fixed G (phased F ora κ Φ p) true = ahead F g κ (fun κ d q => fixed G (Φ κ d q) true) p := by
  have one (x) : fixed G (waits F ora x) = .pure (heard F g x) := by
    rcases x with z | _ | _ | ⟨_, x⟩; exacts [(congrArg _ (via_call ..)).trans (h z), rfl, rfl, x.elim]
  unfold phased
  induction p with
  | ret a => exact PMF.pure_apply_of_ne _ _ nofun
  | draw μ f ih => exact (bind_true ..).trans (congrArg _ (funext ih))
  | ask y f ih =>
    rcases y with (x | d) | c
    · refine Eq.trans ?_ (ih (heard F g x))
      exact congrArg (· true) ((fixed_bind ..).trans ((congrArg (PMF.bind · _) (one x)).trans (PMF.pure_bind ..)))
    · exact ih ()
    · exact (bind_true ..).trans (congrArg _ (funext fun κ' => Tamper.Phase.fixed_phases G one ..))
theorem ahead_le {g κ} {Φ Ψ Ψ' : Keys → Change → Player F → ℝ≥0∞} {e : ℝ≥0∞}
    (h : ∀ c, ∀ κ' ∈ (Choice.draw c κ).support, ∀ d q, Φ κ' d q ≤ Ψ κ' d q + Ψ' κ' d q + e) (p) :
    ahead F g κ Φ p ≤ ahead F g κ Ψ p + ahead F g κ Ψ' p + e := by
  have second {κ'} (h : ∀ d q, Φ κ' d q ≤ Ψ κ' d q + Ψ' κ' d q + e) (q) :
      upto (heard F g) (Φ κ') q ≤ upto (heard F g) (Ψ κ') q + upto (heard F g) (Ψ' κ') q + e := by
    induction q with
    | ret a => exact zero_le
    | draw μ f ih => exact (Hyb.avg_mono _ ih).trans_eq (by rw [Hyb.avg_add, Hyb.avg_add, Hyb.avg_const]; rfl)
    | ask y f ih => rcases y with x | d; exacts [ih _, h ..]
  induction p with
  | ret a => exact zero_le
  | draw μ f ih => exact (Hyb.avg_mono _ ih).trans_eq (by rw [Hyb.avg_add, Hyb.avg_add, Hyb.avg_const]; rfl)
  | ask y f ih =>
    rcases y with (x | d) | c
    exacts [ih _, ih _, (avg_le_avg fun κ' m => second (h c κ' m) _).trans_eq (by rw [Hyb.avg_add, Hyb.avg_add, Hyb.avg_const]; rfl)]
theorem ahead_mono {g κ} {Φ Ψ : Keys → Change → Player F → ℝ≥0∞} (h : ∀ c, ∀ κ' ∈ (Choice.draw c κ).support, ∀ d q, Φ κ' d q ≤ Ψ κ' d q)
    (p) : ahead F g κ Φ p ≤ ahead F g κ Ψ p := by
  induction p with
  | ret a => exact zero_le
  | draw μ f ih => exact Hyb.avg_mono _ ih
  | ask y f ih => rcases y with (x | d) | c; exacts [ih _, ih _, avg_le_avg fun κ' m => Tamper.upto_mono _ (h c κ' m)]

/-! ## The whole game -/
/-- What the run after the change starts from. -/
structure Scene (L : Line) (kem : Kem) where (handle : Option Digest) (κ : Keys) (x : Party → RQ) (k : Rings L kem)
variable {F} in
/-- The primitives of that run. -/
abbrev Scene.prims (s : Scene L kem) (F : Prims E L kem.CT) : Prims E L kem.CT := F.naming (title s.handle s.κ.table)
def scene (k : Rings L kem) (x : Party → RQ) (κ : Keys) (d : Change) : Scene L kem := ⟨d.handle, d.moved κ, shares C d κ x, picked C d k⟩
abbrev Tail (F : Prims E L kem.CT) (V : Z → Type) := (s : Scene L kem) → Player (s.prims F) → Prog Z V Bool
/-- The run after the change, which is lost if the errors are not short. -/
def tested (t : Tail F V) (s : Scene L kem) (q : Player F) : Prog Z V Bool := if Short s.κ then t s (moved _ q) else pure false
/-- The set-up, the two phases before the change, and the tail t. -/
def whole (ora : (z : Oracles) → Prog Z V z.Ans) (t : Tail F V) (A : Adversary F) : Prog Z V Bool :=
  closed (rings L kem) >>= fun k => ((dealing L).via fun z => ora (.inl z)) >>= fun y =>
    phased F ora y.1 (fun κ d => tested F t (scene C k y.2 κ d)) (A (view F (issued C k) y.1.table y.2))
theorem whole_via (ora : (z : Oracles) → Prog Z V z.Ans) (ρ : (z : Z) → Prog Z' V' (V z)) (t : Tail F V) (A) :
    (whole F C ora t A).via ρ = whole F C (fun z => (ora z).via ρ) (fun s q => (t s q).via ρ) A := by
  simp only [whole, Hop.via_bind, closed_via, via_twice, phased_via, tested, via_ite, Hop.via_pure]
  rfl
theorem whole_serve (ora : (z : Oracles) → Prog Z V z.Ans) (H : (z : Z) → σ → Prog Z V (V z × σ)) {s : σ}
    (kept : ∀ z, (ora z).serve H s = (·, s) <$> ora z) (φ : Bool × σ → Bool) (lost : φ (false, s) = false) (t : Tail F V) (A) :
    φ <$> (whole F C ora t A).serve H s = whole F C ora (fun c q => φ <$> (t c q).serve H s) A := by
  have shut : (closed (rings L kem) : Prog Z V _).serve H s = (·, s) <$> closed (rings L kem) := by
    rw [closed, Text.serve_via]; exact serve_kept (r := fun e : Empty => e.elim) (fun e => e.elim) _
  rw [whole, serve_then, shut, map_then, then_map]
  refine bind_congr fun k => ?_
  rw [serve_then, Text.serve_via, serve_kept (r := fun z => ora (.inl z)) fun z => kept _, map_then, then_map]
  refine bind_congr fun y => (phased_serve F ora H kept φ lost ..).trans (congrArg (phased F ora _ · _) ?_)
  funext κ d q
  unfold tested
  split_ifs
  exacts [rfl, congrArg Prog.ret lost]
section
variable {Z : Type} {V : Z → Type} (G : (z : Oracles ⊕ Z) → Joint V z)
theorem fixed_whole (t : Tail F (Joint V)) (A) : fixed G (whole F C cell t A) true = avg (fixed G (closed (rings L kem))) fun k =>
    avg (fixed (fun z => G (.inl (.inl z))) (dealing L)) fun y => ahead F (fun z => G (.inl z)) y.1
      (fun κ d q => fixed G (tested F t (scene C k y.2 κ d) q) true) (A (view F (issued C k) y.1.table y.2)) := by
  have deal {γ : Type} (p : Prog Oracle Oracle.Ans γ) : fixed G (p.via fun z => cell (.inl z)) = fixed (fun z => G (.inl (.inl z))) p := by
    induction p with
    | ret a => rfl
    | draw q k ih => exact congrArg q.bind (funext ih)
    | ask z k ih => exact ih _
  rw [whole, fixed_bind, bind_true]
  refine congrArg _ (funext fun k => ?_)
  rw [fixed_bind, bind_true, deal]
  exact congrArg _ (funext fun y => fixed_phased F G (fun _ => rfl) ..)
/-- A bound on the tails, from each scene whose stores are empty, bounds the whole game. -/
theorem whole_le {t t₁ t₂ : Tail F (Joint V)} {e : ℝ≥0∞} (h : ∀ (s : Scene L kem) q, Short s.κ →
      (∀ i, (s.k.2 i).sent = (fun _ _ => none) ∧ (s.k.2 i).made = fun _ _ => 0) →
      fixed G (t s q) true ≤ fixed G (t₁ s q) true + fixed G (t₂ s q) true + e) (A) :
    fixed G (whole F C cell t A) true ≤ fixed G (whole F C cell t₁ A) true + fixed G (whole F C cell t₂ A) true + e := by
  rw [fixed_whole, fixed_whole, fixed_whole, ← Hyb.avg_add, ← Hyb.avg_const (fixed G (closed (rings L kem))) e, ← Hyb.avg_add]
  refine avg_le_avg fun k m => ?_
  have empty := leaves_fixed G (Text.leaves_via rings_empty _) k m
  rw [← Hyb.avg_add, ← Hyb.avg_const (fixed (fun z => G (.inl (.inl z))) (dealing L)) e, ← Hyb.avg_add]
  refine Hyb.avg_mono _ fun y => ahead_le F (fun _ κ _ d q => ?_) _
  unfold tested
  split_ifs with ok
  exacts [h _ _ ok empty, (PMF.pure_apply_of_ne false true nofun).trans_le zero_le]
theorem whole_mono {t t₁ : Tail F (Joint V)} {e : ℝ≥0∞} (h : ∀ (s : Scene L kem) q, Short s.κ →
      fixed G (t s q) true ≤ fixed G (t₁ s q) true + e) (A) : fixed G (whole F C cell t A) true ≤ fixed G (whole F C cell t₁ A) true + e := by
  have zero : fixed G (whole F C cell (fun _ _ => pure false) A) true = 0 := by
    refine le_antisymm ?_ zero_le
    rw [fixed_whole]
    refine (Hyb.avg_mono _ fun k => (Hyb.avg_mono _ fun y => ?_).trans (Hyb.avg_const _ 0).le).trans (Hyb.avg_const _ 0).le
    generalize A _ = p
    have second (κ q) : upto (heard F fun z => G (.inl z)) (fun d q => fixed G (tested F (fun _ _ => pure false) (scene C k y.2 κ d) q) true) q ≤ 0 := by
      simpa using Tamper.upto_le q (c := 0) (e := 0) (Ψ := fun _ _ => 0) fun d q => by
        unfold tested; split_ifs <;> exact (PMF.pure_apply_of_ne false true nofun).trans_le zero_le
    induction p with
    | ret a => exact le_rfl
    | draw μ f ih => exact (Hyb.avg_mono _ ih).trans (Hyb.avg_const _ 0).le
    | ask x f ih => rcases x with (x | d) | c; exacts [ih _, ih _, (Hyb.avg_mono _ fun κ => second κ _).trans (Hyb.avg_const _ 0).le]
  have := whole_le F C G (t := t) (t₁ := t₁) (t₂ := fun _ _ => pure false) (e := e)
    (fun s q ok _ => (h s q ok).trans (add_le_add_left le_self_add _)) A
  rwa [zero, add_zero] at this
end

/-! ## The run after the change, for any primitives -/
section
variable (ora : (z : Oracles) → Prog Z V z.Ans) (box : Flags L → Box L kem.CT V τ) (κ : Keys)
abbrev Running (F : Prims E L kem.CT) (τ : Type) := (Players F × τ × Flags L) × List (Release.Entry L)
/-- The players with flags and with the record under the opening key. -/
def noted (x : Move (scheme F)) (s : Running F τ) : Prog Z V (x.Reply × Running F τ) :=
  (fun r => (r.1, r.2, entries F Opens κ s.1.1.core x r.1 ++ s.2)) <$> flagging F C ora box x s.1
/-- The players at the start of all runs. -/
abbrev start (ek : Seat L → kem.EK) (t : Table) (x : Party → RQ) : Players F := (begun F C (ek, fun _ => none) (t, x)).2
def run (ek : Seat L → kem.EK) (x : Party → RQ) (t : τ) (q : Player F) : Prog Z V (Forgery (types L kem.EK) × Running F τ) :=
  q.serve (noted F C ora box κ) ((start F C ek κ.table x, t, ⟨[], [], []⟩), [])
theorem run_via (ρ : (z : Z) → Prog Z' V' (V z)) (ek x t q) : (run F C ora box κ ek x t q).via ρ =
    run F C (fun z => (ora z).via ρ) (fun f x t => (box f x t).via ρ) κ ek x t q := by
  have host (x w) : (flagging F C ora box x w).via ρ =
      flagging F C (fun z => (ora z).via ρ) (fun f x t => (box f x t).via ρ) x w := by
    rcases x with z | ⟨i, n, x⟩ | i | ⟨_, x⟩
    · exact Hop.via_map ..
    · simp only [flagging, via_ite, Hop.via_map, Hop.via_pure, stepping, Hop.via_serve, served_via]
    · rfl
    · exact x.elim
  simp only [run, Hop.via_serve, noted, Hop.via_map, host]
  rfl
theorem run_serve (H : (z : Z) → σ → Prog Z V (V z × σ)) (kept : ∀ z s, (ora z).serve H s = (·, s) <$> ora z) (s : σ) (ek x t q) :
    (run F C ora box κ ek x t q).serve H s = (fun r => ((r.1, (r.2.1.1, r.2.1.2.1.1, r.2.1.2.2), r.2.2), r.2.1.2.1.2)) <$>
      run F C ora (fun f => Law.nest (box f) H) κ ek x (t, s) q := by
  have code (f i) (x : Ask E L kem.CT) (u : Trace E L × τ × σ) : (fun y => (y.1, (y.2.1, y.2.2.1), y.2.2.2)) <$>
      Out.served F ora (Law.nest (box f) H) i x u = Law.nest (Out.served F ora (box f) i) H x ((u.1, u.2.1), u.2.2) := by
    cases x <;> simp only [Out.served, Law.nest, Text.serve_map, kept, map_twice]
    rfl
  have host (x : Move (scheme F)) (w : Players F × (τ × σ) × Flags L) : (fun y => (y.1, (y.2.1, y.2.2.1.1, y.2.2.2), y.2.2.1.2)) <$>
      flagging F C ora (fun f => Law.nest (box f) H) x w =
      Law.nest (flagging F C ora box) H x ((w.1, w.2.1.1, w.2.2), w.2.1.2) := by
    rcases x with z | ⟨i, n, x⟩ | i | ⟨_, x⟩
    · simp only [flagging, Law.nest, Text.serve_map, kept, map_twice]
    · simp only [flagging, Law.nest]
      split_ifs; swap; rfl
      have := serve_onto (fun u : Trace E L × τ × σ => ((u.1, u.2.1), u.2.2)) (code w.2.2 i) ((w.1.core i).step n x) (w.1.trace, w.2.1)
      rw [Law.serve_serve] at this
      have := congrArg ((fun y => ((some (y.1.1, notes w.1.log.pub.1.pk y.1.1) : (Move.step i n x).Reply),
        (after F w.1 i n x y.1 y.2.1.1, y.2.1.2, w.2.2.after C (w.1.core i) n x y.1), y.2.2)) <$> ·) this
      simp only [map_twice] at this
      simp only [stepping, Text.serve_map, map_twice]
      exact this
    · rfl
    · exact x.elim
  have host' (x : Move (scheme F)) (w : Running F (τ × σ)) :
      (fun y => (y.1, ((y.2.1.1, y.2.1.2.1.1, y.2.1.2.2), y.2.2), y.2.1.2.1.2)) <$> noted F C ora (fun f => Law.nest (box f) H) κ x w =
      Law.nest (noted F C ora box κ) H x (((w.1.1, w.1.2.1.1, w.1.2.2), w.2), w.1.2.1.2) := by
    have := congrArg ((fun y => (y.1, (y.2.1, entries F Opens κ w.1.1.core x y.1 ++ w.2), y.2.2)) <$> ·) (host x w.1)
    simp only [noted, Law.nest, Text.serve_map, map_twice] at this ⊢
    exact this
  have := serve_onto (fun w : Running F (τ × σ) => (((w.1.1, w.1.2.1.1, w.1.2.2), w.2), w.1.2.1.2)) host' q
    ((start F C ek κ.table x, (t, s), ⟨[], [], []⟩), [])
  rw [Law.serve_serve] at this
  have := congrArg ((fun y => ((y.1, y.2.1), y.2.2)) <$> ·) this
  simp only [map_twice] at this
  exact (id_map _).symm.trans this.symm
/-- The run without flags and record. -/
theorem run_plain (b : Box L kem.CT V τ) (ek x t q) : (fun r => (r.1, r.2.1.1, r.2.1.2.1)) <$> run F C ora (fun _ => b) κ ek x t q =
    q.serve (Out.hosting F ora b) (start F C ek κ.table x, t) := by
  refine serve_onto (fun w : Running F τ => (w.1.1, w.1.2.1)) (fun x w => (map_twice ..).trans ?_) _ _
  rcases x with z | ⟨i, n, x⟩ | i | ⟨_, x⟩
  · exact map_twice ..
  · simp only [flagging, Out.hosting]
    split_ifs; exacts [map_twice .., rfl]
  · rfl
  · exact x.elim
/-- The rule for rare repeats, from a start that is good. -/
theorem run_rare (b : Box L kem.CT V τ) (G : (z : Z) → V z) (Good : Players F × τ → Prop) (n : Log (scheme F) → ℕ) (K : ℕ) (μ : ℝ≥0∞)
    (ek x t) (good : Good (start F C ek κ.table x, t))
    (step : ∀ w i r x, Good w → Allowed F w.1.log i r x → Rare (fixed G (stepping F ora b w i r x))
      (fun y => Good (next F w i r x y)) (fun y => n (next F w i r x y).1.log) (n w.1.log) K μ) (q) :
    avg (fixed G (run F C ora (fun _ => b) κ ek x t q)) (fun r => fails (Good (r.2.1.1, r.2.1.2.1))) ≤ left K 0 μ := by
  refine le_of_eq_of_le (b := avg (fixed G (q.serve (Out.hosting F ora b) (start F C ek κ.table x, t))) fun r => fails (Good r.2)) ?_ ?_
  · rw [← run_plain F C ora κ, fixed_map, Hyb.avg_map]
  refine (avg_serve G _ (fun r => fails (Good r.2)) _ _).trans_le
    ((falls _ Good (n ·.1.log) K μ (fun x w good => ?_) _ _ good).trans (left_anti (Nat.zero_le _)))
  have same {β : Type} (p : Prog Z V β) : Rare (fixed G ((·, w) <$> p)) (Good ·.2) (n ·.2.1.log) (n w.1.log) K μ :=
    .inl (leaves_fixed G (leaves_map _ fun _ => ⟨good, le_rfl⟩))
  rcases x with z | ⟨i, r, x⟩ | i | ⟨_, x⟩
  · exact same _
  · unfold Out.hosting
    dsimp only
    split_ifs with ok
    swap; exact same (pure none)
    have all {P : _ → Prop} {f : _ → Option ((scheme F).Out × List (Note (types L kem.EK))) × Players F × τ} {p : PMF _}
        (h : ∀ y : Moved E L kem.CT × Trace E L × τ, y ∈ p.support → P (f y)) : ∀ a ∈ (p.map f).support, P a := fun a m => by
      obtain ⟨y, my, rfl⟩ := (PMF.mem_support_map_iff ..).1 m; exact h y my
    rw [fixed_map]
    exact (step w i r x good ok).imp all fun ⟨a, b⟩ => ⟨all a, (avg_map ..).trans_le b⟩
  · exact same (pure none)
  · exact x.elim
/-- What each step keeps holds at the end. -/
theorem run_good (G : (z : Z) → V z) (Good : Players F × τ × Flags L → Prop) (ek x t) (good : Good (start F C ek κ.table x, t, ⟨[], [], []⟩))
    (step : ∀ w i r x, Good w → Allowed F w.1.log i r x → ∀ y ∈ (fixed G (stepping F ora (box w.2.2) (w.1, w.2.1) i r x)).support,
      Good (after F w.1 i r x y.1 y.2.1, y.2.2, w.2.2.after C (w.1.core i) r x y.1)) (q) :
    ∀ r ∈ (fixed G (run F C ora box κ ek x t q)).support, Good r.2.1 := by
  have all (p : Player F) : ∀ w : Running F τ, Good w.1 → ∀ r ∈ (fixed G (p.serve (noted F C ora box κ) w)).support, Good r.2.1 := by
    induction p with
    | ret a => intro w g r m; cases (PMF.mem_support_pure_iff ..).1 m; exact g
    | draw q k ih => intro w g r m; obtain ⟨b, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m; exact ih b w g r m
    | ask x k ih =>
      intro w g r m
      obtain ⟨y, n, m⟩ := (PMF.mem_support_bind_iff ..).1 ((fixed_bind ..) ▸ m :)
      refine ih y.1 y.2 ?_ r m
      rw [noted, fixed_map] at n
      obtain ⟨y, n', rfl⟩ := (PMF.mem_support_map_iff ..).1 n
      clear n m; rename' n' => n
      rcases x with z | ⟨i, c, x⟩ | i | ⟨_, x⟩
      · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 ((fixed_map ..) ▸ n :); exact g
      · by_cases ok : Allowed F w.1.1.log i c x
        · rw [flagging, if_pos ok, fixed_map] at n
          obtain ⟨z, n', rfl⟩ := (PMF.mem_support_map_iff ..).1 n
          exact step w.1 i c x g ok z n'
        · rw [flagging, if_neg ok] at n; cases (PMF.mem_support_pure_iff ..).1 n; exact g
      · cases (PMF.mem_support_pure_iff ..).1 n; exact g
      · exact x.elim
  exact all q _ good
end
/-- The tail over the stores box at level 6, with the last step fin and the test sound. -/
def tail {Z : Type} {V : Z → Type} (box : (F : Prims E L kem.CT) → Flags L → Box L kem.CT (Joint V) (Out.Lasting L kem))
    (fin : (F : Prims E L kem.CT) → Release.Final F) : Tail F (Joint V) := fun s q =>
  run (s.prims F) C cell (box (s.prims F)) s.κ s.k.1 s.x (s.k, .start C 6 s.k.2) q >>= Release.judged _ (fin _)
end Graupel.Reshare.AfterKeygen

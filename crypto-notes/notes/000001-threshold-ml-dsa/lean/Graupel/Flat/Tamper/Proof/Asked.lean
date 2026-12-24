import Graupel.Flat.Proof.Fit.All
import Graupel.Proof.Delivery.Share
import Graupel.Flat.Proof.Floods.Asked
import Graupel.Flat.Tamper.Proof.Plan
open Common.Hop
/-! # Flat Graupel after a choice and a change: the game on sums runs over the real smudging box -/
noncomputable section
namespace Graupel.Flat.Tamper
open Classical Function Common
open scoped Finset
open Graupel.Proof
open Graupel.Proof.Up (Fix Part)
open Graupel.Proof.Hops.Tool
open Graupel.Tamper (Change Named Short any late mm mb since early_all since_le_one fix_late)
open Graupel.IdealKeygen (drawn run_drawn drawn_abs late_host late_last boxed fix_drawn worth_drawn before before_le)
open Graupel.Flat.Asks
open scoped ENNReal
namespace Asking
section
variable {I Q α I' Q' D X ρ κ : Type} {R : Q → Type} {R' : Q' → Type} {o : Q → Bool} {no₁ : (x : Q) → R x}
  {no : (x : Q ⊕ D) → Named R D x} {shown : I → I} {reply : κ → ρ}
/-- A layer that draws at the choice and may call at the change. -/
abbrev both (L : Layer I R α I' R' Bool) (o : Q → Bool) (no₁ : (x : Q) → R x) (no : (x : Q ⊕ D) → Named R D x)
    (mv : D → L.σ → Prog (Q' ⊕ L.Z) (Two R' L.V) (Bool × L.σ)) (shown : I → I) (μ : X → L.σ → PMF κ) (reply : κ → ρ)
    (put : κ → L.σ → L.σ) :=
  drawn (late L o no₁ false mv) (onBelow o) no (fun i => (fun y => (shown y.1, (), none, y.2)) <$> L.first i)
    fun (c : X) (_ : Unit) s => (fun y => (reply y, s.1, put y s.2)) <$> sample (μ c s.2)
theorem chance_boxed (L : Layer I R α I' R' Bool) (Γ : Game I' R' Bool) (quiet : ∀ a t, Γ.last a t = pure a) (mv)
    (μ : X → L.σ → PMF κ) (put) (B) : Γ.chance ((both L o no₁ no mv shown μ reply put).run B) =
      Game.chance (both (L.comp Γ) o no₁ no (fun d s => (fun r => (r.1.1, r.1.2, r.2)) <$> (mv d s.1).serve (Γ.inner L.V) s.2)
        shown (fun c s => μ c s.1) reply fun y s => (put y s.1, s.2)) B := by
  refine congrArg odds (congrFun ((run_drawn _ Γ _ _ _ _ B).trans (drawn_abs
    (fun s : Option Bool × L.σ × Γ.σ => ((s.1, s.2.1), s.2.2)) (late_host L Γ o _ false false _)
    (late_last L Γ o _ false false (fun a _ => a) quiet (fun _ => rfl) _) (fun i => ?_) (fun d t s => rfl) B)) ())
  refine Eq.trans (bind_congr fun y => ?_) ((mm ..).trans (mb ..)).symm
  refine (congrArg _ (Common.serve_map ..)).trans ((mm ..).trans (Eq.symm ?_)); exact (mm ..).trans rfl
theorem worth_both {Γ : Game I R α} {g} {M : Fix I R α} (e : Γ.fix g = M) {mv} {μ : X → Γ.σ → PMF κ} {put}
    (mv' : D → M.σ → Bool × M.σ) (μ' : X → M.σ → PMF κ) (put' : κ → M.σ → M.σ)
    (h : HEq (fun d s => fixed g (raise (mv d s))) fun d s => PMF.pure (mv' d s)) (h₁ : HEq μ μ') (h₂ : HEq put put') (A) :
    (Game.fix (both Γ o no₁ no mv shown μ reply put) g).worth A = avg M.first fun y =>
      before (M.late o no₁ fun d s => .pure (mv' d s)) (onBelow o) no
        (fun c _ s => (μ' c s.2).map fun y => (reply y, s.1, put' y s.2)) (A (shown y.1)) () (none, y.2) := by
  subst e; cases h₁; cases h₂
  have late' := (fix_late Γ o no₁ mv g).trans (congrArg _ (eq_of_heq h))
  refine (congrArg (Fix.worth · A) (fix_drawn ..)).trans ((worth_drawn ..).trans ?_)
  refine (congrArg (avg · _) ((congrArg _ (raise_map ..)).trans (fixed_map ..))).trans
    ((Hyb.avg_map ..).trans (congrArg _ (funext fun y => ?_)))
  have same {M M' : Fix I (Named R D) α} (e : M = M') {m m' s s'} (a : HEq m m') (b : HEq s s') :
      before (D := X) (ρ := ρ) M (onBelow o) no m (A (shown y.1)) () s = before M' (onBelow o) no m' (A (shown y.1)) () s' := by
    subst e; cases a; cases b; rfl
  exact same late' (heq_of_eq (funext fun c => funext fun t => funext fun s => rfl)) .rfl
end

variable (G : Drawing) (E : Evaluator)
/-- Some change passes the test on keys that are not sound. -/
def Bad (κ : Keys) (y : Values) : Prop := ∃ d : Change, Short (d.moved (put κ y)) ∧ ¬ Sound E (d.moved (put κ y))
def worst (κ : Keys) : ℝ≥0∞ := ⨆ c, Graupel.chance (G.draw c κ) (Bad E κ)
theorem worst_le (κ) : worst G E κ ≤ 1 := iSup_le fun _ => Graupel.Luck.outer_le_one ..
/-- A coin that shows true with this chance. -/
def coin (κ : Keys) : PMF Bool := PMF.ofFintype (fun b => if b then worst G E κ else 1 - worst G E κ)
  (by simp [add_tsub_cancel_of_le (worst_le G E κ)])
variable {G E} (F : Primitives E) {T : ℕ} {C : Finset Party} (g : (z : Top) → z.Ans)
/-- The change at the table g. -/
def moved (d : Change) (x : Dealt) : Bool × Dealt :=
  (decide (Short (d.moved x.κ)), moveDealt C d (g (.inr (place d F.name x.table))) x)
theorem ora_le (x : Sums.Call) (d : Dealt) (H H') (hx : x.isOra) (le : ∀ r, H (r, d, .start) ≤ H' (r, (d, .start), (0 : Masked → ℕ))) :
    avg (((Flat.sums F T C).fix g).host x (d, .start)) H ≤
      avg ((flooded T C g Flood.real F).host x ((d, .start), (0 : Masked → ℕ))) H' := by
  rcases x with z | _ | _ | _ | _ | _ <;> try cases hx
  refine (sums_host ..).trans_le (le_of_le_of_eq ?_ (flooded_host ..).symm)
  rw [Sums.val_ora (show Sums.Reads g _ (adding E C d).up from reads_right g),
    Sums.val_ora (show Sums.Reads g _ (asking E C d).up from reads_up g Flood.real)]
  exact le _
theorem after_le (few : #C < T) {d : Dealt} (tied : d.table.toTable = d.κ.table) (y : Values) (q) :
    since ((Flat.sums F T C).fix g) Sums.Call.isOra any (fun c s => ((moved F (C := C) g c s.1).1, (moved F (C := C) g c s.1).2, s.2)) q
      (putDealt y d, .start) ≤
    since (flooded T C g Flood.real F) Sums.Call.isOra any
      (fun c s => ((moved F (C := C) g c s.1.1).1, ((moved F (C := C) g c s.1.1).2, s.1.2), s.2)) q
      ((putDealt y d, .start), (0 : Masked → ℕ)) + (Set.indicator {y | Bad E d.κ y} 1 y) := by
  by_cases bad : Bad E d.κ y
  · rw [Set.indicator_of_mem (s := {y | Bad E d.κ y}) bad]
    exact (since_le_one (fun _ _ => PMF.coe_le_one _ _) _).trans le_add_self
  refine le_trans (early_all (ora_le F g · _) (fun c q pass => ⟨pass, ?_⟩) q) le_self_add
  refine sums_le F g fitted few ⟨not_not.1 fun n => bad ⟨c, of_decide_eq_true pass, n⟩, ?_⟩ q
  exact congrArg (fun t => c.table (IdealKeygen.fill y.1 t)) tied
end Asking
open Asking
theorem asked_holds : Asked := fun G E F T C e B few pos rare => by
  have := top_countable
  let P := floodedPart T C Flood.real F
  let mvA := fun (c : Change) (s : (Flat.asks F T C).σ) =>
    (fun W => (decide (Short (c.moved s.1.κ)), moveDealt C c W s.1, s.2)) <$>
      call (Q := (Top ⊕ Flood) ⊕ Empty) (R := Two (FloodReply Top.Ans) Nothing)
        (Sum.inl (Sum.inl (Sum.inr (place c F.name s.1.table) : Top)))
  let mvR := fun (c : Change) (s : (Flat.asks F T C).σ × (floods Top.dist Flood.real).σ) =>
    (fun r => (r.1.1, r.1.2, r.2)) <$> (mvA c s.1).serve ((floods Top.dist Flood.real).inner (Flat.asks F T C).V) s.2
  let Γ' := Asking.both ((Flat.asks F T C).comp (floods Top.dist Flood.real)) Sums.Call.isOra any any mvR (Prod.map Keygen.blank id)
    (fun c s => G.draw c s.1.1.κ) Prod.fst (fun y s => ((putDealt y s.1.1, s.1.2), s.2))
  have box : (floods Top.dist Flood.real).chance ((asks G F T C).run B) = Game.chance Γ' B :=
    chance_boxed (Flat.asks F T C) (floods Top.dist Flood.real) (fun _ _ => rfl) mvA (fun c s => G.draw c s.1.κ)
      (fun y s => (putDealt y s.1, s.2)) B
  refine le_of_le_of_eq ?_ (congrArg (· + e) box.symm)
  refine (Up.compare (ν := Top.dist) (Γ' := Γ') (.self (sums G F T C)) ⟨P.e, P.m, P.inj, P.law⟩ B B
    (dealing F T call >>= fun d => sample (coin G E d.κ)) fun g => ?_).trans (add_le_add_right ?_ _)
  · let mv := fun (c : Change) (s : (Flat.sums F T C).σ) => ((moved F (C := C) g c s.1).1, (moved F (C := C) g c s.1).2, s.2)
    let mv' := fun (c : Change) (s : (flooded T C g Flood.real F).σ) =>
      ((moved F (C := C) g c s.1.1).1, ((moved F (C := C) g c s.1.1).2, s.1.2), s.2)
    have left := worth_both (Γ := Flat.sums F T C) (g := g) (M := (Flat.sums F T C).fix g) (o := Sums.Call.isOra) (no₁ := any)
      (no := any) (shown := Prod.map Keygen.blank id) (reply := Prod.fst) (mv := fun (c : Change) s =>
        (fun W => (decide (Short (c.moved s.1.κ)), moveDealt C c W s.1, s.2)) <$> call (Sum.inr (Sum.inr (place c F.name s.1.table) : Top)))
      (μ := fun c s => G.draw c s.1.κ) (put := fun y s => (putDealt y s.1, s.2)) rfl mv (fun c s => G.draw c s.1.κ)
      (fun y s => (putDealt y s.1, s.2)) .rfl .rfl .rfl B
    have right := worth_both (Γ := (Flat.asks F T C).comp (floods Top.dist Flood.real)) (g := P.pull g)
      (M := flooded T C g Flood.real F) (o := Sums.Call.isOra) (no₁ := any) (no := any) (shown := Prod.map Keygen.blank id)
      (reply := Prod.fst) (mv := mvR) (flooded_eq T C g Flood.real F) mv' (fun c s => G.draw c s.1.1.κ)
      (fun y s => ((putDealt y s.1.1, s.1.2), s.2)) .rfl .rfl .rfl B
    refine left.trans_le (le_of_le_of_eq ?_ (congrArg (· + _) right.symm))
    rw [sums_first, flooded_first, fixed_bind, bind_true, ← Hyb.avg_add]
    refine avg_le_avg fun d hd => ?_
    refine le_of_le_of_eq ?_ (congrArg₂ (· + ·) (one_mul _) (show worst G E d.κ = _ from ?_))
    · refine before_le _ _ (fun _ => True) (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ => trivial) (fun _ => rfl)
        (fun x H H' hx u => ?_) (fun c q _ => ?_) _ trivial
      · rcases x with x | c
        swap; · cases hx
        refine (congrArg (avg · _) (if_pos (.inr hx))).trans_le (le_of_le_of_eq ?_
          (congrArg (fun u => 1 * avg u _ + _) (if_pos (.inr hx)).symm))
        rw [Hyb.avg_map, Hyb.avg_map, one_mul, ← Hyb.avg_const (_ : PMF _) (worst G E d.κ), ← Hyb.avg_add]
        exact ora_le F g x d _ _ hx fun r => by simpa using u r
      · rw [Hyb.avg_map, Hyb.avg_map, one_mul]
        refine (Hyb.avg_mono _ fun y => after_le F g few (dealt_tied T g F hd) y _).trans ((Hyb.avg_add ..).trans_le ?_)
        refine add_le_add_right (le_trans (le_of_eq ?_) (le_iSup _ c)) _
        rw [Graupel.chance, PMF.toOuterMeasure_apply]
        exact tsum_congr fun y => by by_cases b : Bad E d.κ y <;> simp [b, Set.indicator]
    · exact Eq.symm (congrArg (· true) (PMF.bind_pure _))
  · refine ENNReal.toReal_le_of_le_ofReal pos (le_of_eq_of_le ?_ rare)
    have key : lazy Top.dist (dealing F T call >>= fun d => sample (coin G E d.κ)) (fun _ => none) = keyGenDist.bind (coin G E) := by
      rw [lazy_bind, ← dealt_law F T, PMF.bind_map, lazy_eq_map (ν := Top.dist) (dealing F T call), PMF.bind_map]
      exact congrArg _ (funext fun r => PMF.bind_pure _)
    rw [key, PMF.bind_apply]
    exact tsum_congr fun κ => by simp [coin, worst]; rfl
end Graupel.Flat.Tamper

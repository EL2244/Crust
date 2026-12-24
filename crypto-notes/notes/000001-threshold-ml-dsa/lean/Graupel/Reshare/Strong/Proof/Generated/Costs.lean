import Graupel.Proof.IdealKeygen.Resharing.Solvers
import Graupel.Proof.IdealKeygen.Strong.RowCounts
import Graupel.Proof.Tamper.Strong.LowCounts
import Graupel.Reshare.Strong.Proof.Counts
import Graupel.Reshare.Strong.Proof.Generated.Callers
open Common.Hop Graupel.Proof
/-! # Graupel across resharing after the ideal key generation, by points: the counts of the reductions -/
noncomputable section
namespace Graupel.Reshare.Strong.Generated
open Classical Finset Function Common Common.Threshold Graupel.Proof.Hops.Tool Graupel.Proof.Two
open Common (Layer Sends onBelow Nothing)
open Graupel.Proof.Whole (Pays Tallied byMark sided costs_call costs_map costs_via costs_add costs_serve costs_ite costs_drawn costs_of_calls)
open Graupel.Proof.Solver (oracles messages own_messages)
open Graupel.Solver (Counted)
open Graupel.Tamper (ora)
open Graupel.Tamper.Release (Opens)
open Graupel.Tamper.Strong.Front (pays_raise)
open Graupel.IdealKeygen (toCore toInner core_stepped core_sends inner_stepped)
open Graupel.IdealKeygen.Strong (drawing Drift.real)
open Graupel.Reshare.AfterKeygen (isOracle price price_le)
open Graupel.Reshare.Strong.Counts
section
variable {I Q α I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type} {L : Layer I R α I' R' α'} {o : Q → Bool} {o' : Q' → Bool} {c : ℕ → ℕ}
  {g m : ℕ}
/-- The messages that a layer sends below, each at the price g. -/
theorem pays_told (pr : L.Profile o o' c) (st : L.Steps o (messages o') (fun _ => True) m) :
    Pays L (byMark o' 0 g) 0 (byMark o 0 (g * m)) (g * m) (g * m) := by
  have one {γ : Type} {p : Prog (Q' ⊕ L.Z) (Two R' L.V) γ} {j} (u : Law.Calls (messages o') p j) :
      Whole.Costs (sided (byMark o' 0 g) 0) p (g * j) := costs_of_calls u (by
    rintro (x | z); exacts [by cases u : o' x <;> simp [byMark, u], le_rfl])
  refine ⟨fun i => one (Law.calls_iff.2 (st.first i)), fun x t => ?_, fun y t => one (st.last y t trivial)⟩
  unfold byMark
  split_ifs with u
  · obtain ⟨f, eq, wf⟩ := pr x t u
    exact eq ▸ costs_map (one (Pass.weigh_silent (wf 0)))
  · exact one (Law.calls_iff.2 (st.host x t u trivial))
/-- A layer whose steps call no oracle and send one message. -/
theorem pays_plain (pr : L.Profile o o' (max · 1)) (a : L.Steps o (oracles o') (fun _ => True) 0)
    (b : L.Steps o (messages o') (fun _ => True) 1) : Pays L (byMark o' 1 1) 1 (byMark o 1 1) 1 1 := by
  have less {k : Q' ⊕ L.Z → Bool} (h : ∀ y, (k y).toNat ≤ 1 * (oracles o' y).toNat) : L.Steps o k (fun _ => True) 0 :=
    have one {γ : Type} {p : Prog (Q' ⊕ L.Z) (Two R' L.V) γ} (u : Law.Calls (oracles o') p 0) : Law.Calls k p 0 :=
      (costs_of_calls u h).calls fun _ => le_rfl
    Up.steps_of (fun i => one (Law.calls_iff.2 (a.first i))) (fun x s hx => one (Law.calls_iff.2 (a.host x s hx trivial)))
      fun y s => one (a.last y s trivial)
  exact Tallied.pays (w := 0) (m := 1) (s := 0) ⟨pr, less (by rintro (_ | _) <;> simp), b, less (by rintro (_ | _) <;> simp)⟩
    le_rfl le_rfl le_rfl
end
theorem pays_core : Pays toCore (byMark ora 1 1) 1 (byMark (onBelow ora) 1 1) 1 1 := by
  refine pays_plain core_stepped.1 ?_ core_sends
  have s := Graupel.Release.recorded_steps (start := (⟨0, by simp⟩ : IdealKeygen.Coset)) (next := fun _ _ _ c => c)
    (last := fun a s _ => (Reductions.toCore engine.toEngine).last a s) (Sign.core_shaped engine.toEngine).1.2 fun _ _ _ _ => trivial
  unfold toCore
  refine IdealKeygen.steps_drawn (Inv := fun _ => True) (Tamper.steps_late (Inv := fun _ => True) ⟨fun i => ?_, fun x t hx i => ?_, ?_⟩ ?_) ?_ ?_
  exacts [fun _ _ => trivial, Tamper.spends_widen (c' := fun _ => false) (s.host x t hx i), fun _ _ _ => trivial,
    fun _ _ _ => ⟨le_rfl, fun _ => trivial⟩, fun _ _ _ => trivial, fun _ _ _ _ => trivial]
theorem pays_inner : Pays toInner (byMark ora 1 1) 1 (byMark ora 1 1) 1 1 :=
  pays_plain inner_stepped.1.1 (Tamper.steps_passing (b := false) Sign.inner_shaped.1.2 le_rfl fun _ _ _ => trivial) inner_stepped.2
variable {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT) (C : Finset (Seat L)) (n : ℕ)
attribute [local irreducible] rings AfterKeygen.dealing Tamper.Short

/-! ## The caller of the stores -/
theorem price_mark {d b e k : ℕ} (h : max (8960 * d + 14504 * b) (512 * e + d) ≤ k) (x) : price F d b e x ≤ byMark (isOracle F) d k x := by
  unfold byMark
  split_ifs with u
  · rcases x with ((_ | _ | _ | _) | _) | _ <;> first | exact le_rfl | cases u
  · exact price_le F h x u
theorem calling : Calling (isOracle F) (toStores F C Opens) :=
  ⟨profile_toStores F C, fun _ _ => pays_raise (pays_toStores F C) (price_mark F (by omega)), fun M => ⟨_,
    (metered_toStores F C (d := 1) (b := 0) (e := 0)).budget (k := 8960) (price_le F (by norm_num))
      (by rintro (_ | _); exacts [Nat.zero_le _, le_rfl]) (by omega)⟩, caller_sends F C, caller_keeps F C⟩

/-! ## The two runs -/
/-- What the counts of the reduction to MSIS use of a run. -/
def Cheap (G : Course F (Reply F)) : Prop :=
  (∀ x s, isOracle F x → ∃ (z : Oracles) (f : z.Ans → Reply F x), G.answer x s = (fun r => (f r, s)) <$> call z) ∧
    ∀ x s, Whole.Costs (fun _ => 1) (G.answer x s) (byMark (isOracle F) 1 8960 x)
theorem costs_answer (x s) : Whole.Costs (fun _ => 1) ((model F).answer x s) (if x.isOracle then 1 else 8960) := by
  rcases x with z | ⟨i, run, x⟩ | _ | ⟨_, x⟩
  · exact costs_map (costs_call _ le_rfl)
  · refine costs_ite (fun _ => costs_drawn fun _ => costs_add (m := 0) (costs_serve (w := sided (fun _ => 1) 0) ?_
      (costs_via (w := fun _ => 1) (fun _ => costs_call _ le_rfl) (costs_map (costs_serve ?_ (rated_core (d := 1) (b := 0) (e := 0) ..) _))) _)
      fun ⟨⟨_, _⟩, _⟩ => trivial) trivial
    · rintro (z | z) u
      exacts [costs_map (costs_call _ le_rfl), z.elim]
    · rintro (z | x | x) u
      exacts [costs_map (costs_call _ le_rfl), trivial, trivial]
  · trivial
  · exact x.elim
theorem cheap_course : Cheap F (course F C Opens) := by
  constructor
  · rintro (((z | _ | _ | _) | _) | _) ⟨k, s⟩ hx <;> try cases hx
    exact ⟨z, id, by cases s <;> rfl⟩
  · rintro ((x | d) | c) ⟨k, s⟩ <;> refine costs_map ?_
    · cases s
      case running => exact costs_map (costs_answer F x _)
      all_goals rcases x with z | _ | _ | ⟨_, x⟩; exacts [costs_map (costs_call _ le_rfl), trivial, trivial, x.elim]
    · cases s <;> trivial
    · cases s; exacts [fun _ _ => trivial, trivial, trivial]
theorem cheap_linked : Cheap F (linked F C Opens) := by
  constructor
  · rintro (((z | _ | _ | _) | _) | _) ⟨⟨⟨⟨_ | _, _ | _, g, s⟩, p⟩, v⟩, U⟩ hx <;> try cases hx
    all_goals exact ⟨z, id, rfl⟩
  · let w : PrfAsk L kem.CT ⊕ (Oracles ⊕ Empty) ⊕ PrfAsk L kem.CT → ℕ | .inr (.inl _) => 1 | _ => 0
    have kept (y U) : Whole.Costs (fun _ => 1) (functions y U) (w y) := by
      rcases y with c | (z | z) | c
      · simp only [functions, keeps]; split; exacts [trivial, fun _ _ => trivial]
      · exact costs_map (costs_call _ le_rfl)
      · exact z.elim
      · simp only [functions, keeps]; split; exacts [trivial, fun _ _ => trivial]
    have inner (y t) : Whole.Costs w ((toPrf F C 6).inner (toStores F C Opens).V y t) (sided (·.2.rate 0 0) 1 y) := by
      rcases y with x | z
      · refine Whole.Costs.mono (n := 0) ?_ (Nat.zero_le _)
        show Whole.Costs w (right ((toPrf F C 6).host x t)) 0
        generalize (toPrf F C 6).host x t = p
        induction p with
        | ret _ => trivial
        | draw _ _ ih => exact fun b _ => ih b
        | ask y _ ih => cases y <;> exact ⟨le_rfl, ih⟩
      · exact ⟨le_rfl, fun _ => trivial⟩
    exact fun x s => costs_map (costs_serve kept (costs_map (costs_serve inner
      (((metered_toStores F C (d := 1)).host x _).1.mono (price_mark F (by norm_num) x)) _)) _)

/-! ## The chains down to the ideal signer -/
theorem told_central : Pays (AfterKeygen.Solver.central F C) (byMark (onBelow ora) 0 1) 0 (byMark (isOracle F) 0 14336) (1 + (1 + (1 + (128 + 14336))))
    (14336 + 128 + 1 + 1 + 1) :=
  let ⟨a, b, e, f⟩ := AfterKeygen.tallied F C
  let w := AfterKeygen.tallied_toWide F C
  ((((pays_told (g := 128) w.1 w.2.2.1).comp (pays_told (g := 1) a.1 a.2.2.1)).comp (pays_told (g := 1) b.1 b.2.2.1)).comp
    (pays_told (g := 1) e.1 e.2.2.1)).comp (pays_told (g := 1) f.1 f.2.2.1)
set_option exponentiation.threshold 600 in
attribute [local irreducible] Layer.Own Law.Calls in
theorem rest {G : Course F (Reply F)} (cheap : Cheap F G) : Rest (isOracle F) n (solvers F C G n) := by
  have h := Front.single_generated F
  have p₁ := AfterKeygen.Solver.profile_central F C
  have p₂ : (AfterKeygen.Solver.tableless F C).Profile (isOracle F) ora _ := Pass.profile_comp p₁ core_stepped.1
  have p₃ : (AfterKeygen.Solver.freshBlocks F C).Profile (isOracle F) ora _ := Pass.profile_comp p₂ inner_stepped.1.1
  refine ⟨asks_msis G, fun A => ⟨?_, ?_, ?_, fun m => ?_⟩, profile_mono (Pass.profile_comp (Pass.profile_comp (Front.profile_front n) p₃)
    (Tamper.Strong.forger_stepped _).1) fun k => by simp only [id]; omega, fun A M sends => ?_⟩
  · exact (congrArg (Asks · 1) (congrFun (composes ..) ())).mpr (IdealKeygen.Strong.opening_asks _)
  · exact (congrArg (Asks · 1) (congrFun (composes ..) ())).mpr (IdealKeygen.Strong.circular_asks _)
  · exact (congrArg (Asks · _) (congrFun (composes ..) ())).mpr (Tamper.Strong.blocks_asks _ _)
  · exact (congrArg (Asks · _) (congrFun (composes ..) ())).mpr (lock_asks _ m _)
  obtain ⟨-, -, -, -, -, ⟨-, -, arms⟩, -⟩ := Sign.profiles caps engine
  obtain ⟨lane, -⟩ := Lock.profiles Hops.tools
  have mark {Q : Type} (o : Q → Bool) (y) : (o y).toNat ≤ byMark o 1 1 y := (Bool.toNat_le _).trans (ite_self 1).ge
  have mark' {Q : Type} (o : Q → Bool) (y) : (!o y).toNat ≤ byMark o 0 1 y := by cases u : o y <;> simp [byMark, u]
  have a₁ := AfterKeygen.Solver.pays_central F C
  have a₂ := a₁.comp pays_core
  have b₁ := told_central F C
  have b₂ := b₁.comp (pays_told (g := 1) core_stepped.1 core_sends)
  have one := counted_below (n := n) (d := 2) h sends p₁ rfl a₁ (mark _)
  have two := counted_below (n := n) (d := 2) h sends p₂ rfl a₂ (mark _)
  have three := counted_below (n := n) (d := 2) h sends p₃ rfl (a₂.comp pays_inner) (mark _)
  have told₁ := told_below (n := n) h sends b₁ (mark' _)
  have told₂ := told_below (n := n) (X := AfterKeygen.Solver.tableless F C) h sends b₂ (mark' _)
  have told₃ := told_below (n := n) (X := AfterKeygen.Solver.freshBlocks F C) h sends (b₂.comp (pays_told (g := 1) inner_stepped.1.1 inner_stepped.2)) (mark' _)
  have four := Tamper.Solver.below three told₃ (Tamper.Strong.lock_stepped drawing).1 rfl
  have told₄ := own_messages (Tamper.Strong.lock_stepped drawing).1.1 (Tamper.Strong.lock_stepped drawing).2 told₃
  exact ⟨⟨_, by omega, counted_msis G h sends cheap.1 cheap.2⟩,
    ⟨_, by omega, counted_below (k := 8960) h sends (AfterKeygen.profile_picked F C _) rfl
      (pays_raise (AfterKeygen.Solver.pays_collision F C (d := 1)) (price_mark F (by norm_num))) fun _ => le_rfl⟩,
    ⟨_, by omega, Tamper.Solver.below one told₁ IdealKeygen.Strong.opening_stepped rfl⟩,
    ⟨_, by omega, Tamper.Solver.below one told₁ IdealKeygen.Strong.circular_stepped rfl⟩,
    ⟨_, by omega, Tamper.Solver.below two told₂ (Tamper.Strong.blocks_stepped drawing) rfl⟩,
    fun m => ⟨_, by omega, four.comp told₄ (fun x s hx => ⟨_, (lane _ m).1.host s x hx, fun k => (lane _ m).1.weigh _ x k hx⟩) rfl
      ((lane _ m).2.1 16 arms)⟩,
    _, by omega, Tamper.Solver.below three told₃ (Tamper.Strong.forger_stepped Drift.real) rfl⟩

/-! ## The claims -/
theorem costs : Costs := fun _ _ _ F C n =>
  Counts.costs (calling F C) C rfl (Front.single_generated F) (rest F C n (cheap_course F C))
theorem lifted : Lifted := fun _ _ _ F C n =>
  Counts.lifted (calling F C) C rfl (Front.single_generated F) (rest F C n (cheap_course F C))
theorem fromCca : FromCca := fun _ _ _ F C _ => Counts.fromCca (calling F C) C rfl
theorem idealCounts : IdealCounts := fun _ _ _ F C n =>
  have r := rest F C n (cheap_linked F C)
  ⟨r.msis, fun B q d _ M caps' sends a => let ⟨_, l, u⟩ := (r.counted _ M sends).1; have row := u.row caps' l (r.msis _) a
    ⟨row, (Standard.msisGame.1 _).trans (Standard.msisGame.2 _ _ _ _ _ B a 1 q d _ 0 row).1.symm⟩⟩
end Graupel.Reshare.Strong.Generated

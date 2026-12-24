import Rime.Estimates.Proof.KeyGeneration.ShellInvEval
import Rime.Estimates.Repair.Proof.Bound.Join
import Rime.Estimates.Repair.Proof.End.Spec
import Rime.Estimates.Repair.Proof.ExpandA.Shape
import Rime.Estimates.Repair.Proof.Guarded.Row
import Rime.Estimates.Repair.Proof.HashBytes.Row
import Rime.Estimates.Repair.Proof.KeyGeneration.ShellInvEval
import Rime.Estimates.Repair.Proof.KeyGeneration.ShellRunGo
import Rime.Estimates.Repair.Proof.KeyGeneration.ShellText
import Rime.Estimates.Repair.Witness.Live.KeyEval
import Rime.Proof.End.Faces.Adds
import Rime.Witness.Live.SignBase
open Common.Hop Rime.Estimates.Bound
noncomputable section
namespace Rime.Estimates.Repair.End
open Rime.Estimates.Bound (Reached Solver Written Clause Made Leads coded_if row_sizes)
open Common.Hop (weigh_once ends_on ends_called mine_calls lazy_of_fixed)
open Rime.Bound (steps_none quiet adds_renamer adds_fill adds_judge adds_hide)
open Classical Function Shared.Games Shared.GamesRime Common Rime.End
variable {I Q α I' Q' α' T : Type} {R : Q → Type} {R' : Q' → Type} {ok : Clause}
theorem weights : Weights := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
  ⟨⟨fun ⟨a, ans, c, e, r, u, v⟩ => ⟨a, ans, c, e, r, fun _ => u, fun i A q d h => ⟨(v i A q d h).1, fun _ => (v i A q d h).2⟩⟩,
    fun ⟨a, ans, c, e, r, u, v⟩ => ⟨a, ans, c, e, r, u trivial, fun i A q d h => ⟨(v i A q d h).1, (v i A q d h).2 trivial⟩⟩⟩,
  fun _ ⟨a, ans, c, e, r, _, v⟩ => ⟨a, ans, c, e, r, False.elim, fun i A q d h => ⟨(v i A q d h).1, False.elim⟩⟩⟩
theorem solverAt (tl : Tools) {L : Layer I R α I' R' α'} {o o' F} {data : L.σ → T} {fits c w k m₀}
    (h : Made L o o' data fits c w k True ok) (hF : ∀ A, F A = L.run A) (hc : c 1 = k) (hk : 2 ≤ k)
    (few : c (k + 1) < (m₀ + 1) * (k + 1)) : SolverAt m₀ L o o' F data fits k w ok := by
  obtain ⟨ans, Inv, r, s, f, a⟩ := h
  subst hc
  refine ⟨hF, ans, c, rfl, r, fun t x hx => weigh_once (r.weigh t x _ hx) few,
    fun i A q d n => ⟨fun N hA hN => ?_, fun code hc u v hA => ?_⟩⟩
  · rw [hF]; exact ((tl.solves _ _ _ _ _ _ _ _ _ L o o' data ans c r).2.2 fits Inv w N i f s).2 A q d n hA hN
  obtain ⟨side, i', b⟩ := a trivial _ code hc
  have inj : ∀ y, Bound.Reached o ans y → Injective (codes (fun y => code (R' y)) side y) := fun
    | .inl y, hy => v (.inl y) hy
    | .inr z, hz => i' u z (v (.inr z) hz)
  have mk : ∀ y, Bound.Reached o ans y → Sum.elim o' (fun _ => true) y = true := fun y ⟨t, x, hx, e⟩ =>
    ends_called (b t x hx) fun g => e (Law.calls_map.1 g)
  have m : (A.wrap (L.wrap fits ans data i)).Meets (fun _ => false)
      (Ends (decide <| Bound.Reached o ans ·) (codes (fun y => code (R' y)) side) · (c 1)) q d 0 :=
    Quantum.wrap_meets (L.wrap fits ans data i) hA fun g t ⟨x, hx, e⟩ => by
      have : Prod.fst <$> g.serve L.host t = code (R x) <$> ans (data t) x := by
        subst e
        show Prod.fst <$> (L.host x t).bind _ = _
        rw [r.host t x hx]; exact (Law.bind_assoc ..).trans ((Law.bind_assoc ..).trans rfl)
      exact this ▸ ends_on (b (data t) x hx) fun y e => decide_eq_true ⟨data t, x, hx, fun g => e (Law.calls_map.2 g)⟩
  obtain ⟨B, e, h1, h2, h3, h4⟩ := unrollLast _ _ _ _ _ _ _ _ q d 0 _ hk (fun y hy => inj y (of_decide_eq_true hy)) m.1 m.2
  have still {σ : Type} (host : ∀ y, σ → PMF (Two R' L.V y × σ)) (t) (p : Quantum.Still (Sum.elim o' fun _ => true) host) :=
    h4 () σ host t fun y z hy => p y z (mk y (of_decide_eq_true hy))
  refine ⟨B, e, side, fun y hy => ⟨mk y hy, inj y hy⟩, ⟨h1, h2⟩, h3 (), fun N hN => ((h3 ()).calls_iff _).2 ?_, fun _ => still,
    fun ν K => lazy_of_fixed tl.tables ν fun g => ?_⟩
  · refine (congrArg (Law.Calls _ · _) ((Quantum.skel_after _ _).trans (congrArg (Prog.bind (L.first i))
      (funext fun y => Quantum.skel_served L.host L.last (A.tree y.1) y.2)))).mpr ?_
    refine Law.calls_bind.2 ((((tl.owns _ _ _ _ _ _ _ _ L o _ _ N hN).1 Inv w s i).add _).imp fun y j ⟨l, p, e⟩ => e ▸ ?_)
    exact mine_calls (fun x t hx => ⟨_, r.host t x hx, (Pass.weigh_plain (r.weigh _ x 1 hx)).calls⟩) p (hA.2 y.1).skel
  · exact (fixed_bind ..).trans (.trans (congrArg (PMF.bind · _) ((Quantum.fixed_eq_lawWith g _).trans (.trans
      (congrArg (PMF.map _) (still _ _ fun y _ _ => ⟨g y, rfl⟩)) (Quantum.fixed_eq_lawWith g _).symm))) (fixed_bind ..).symm)
theorem raised {L : Layer I R α I' R' α'} {o o'} {data : L.σ → T} {fits c w j} (h : Shaped L o o' data fits c w j True) :
    Made L o o' data fits c w j True ok :=
  let ⟨ans, Inv, r, s, f, a⟩ := h; ⟨ans, Inv, r, s, f, fun _ G _ code _ => a trivial G code⟩
theorem flats : Flats :=
  ⟨fun _ z => z.elim, fun z => z.elim, fun z => z.elim, fun _ _ => ⟨inferInstanceAs (Fintype Out), inferInstanceAs (Nonempty Out), rfl⟩⟩
variable [Caps] {j : ℕ} (hj : 2 ≤ j)
include hj
theorem leads_mu (F : Rest.Core.Frame) : Leads (Rest.Core.toMu F) Rest.Core.Call.isOra (fun _ => true) (fun s => (s.g, s.set))
    (Written F.na) id (16 * (F.tries + 1)) 0 j True ok :=
  ⟨_, _, Rest.Core.reads_mu F, (show (Sum.elim (fun _ => true) fun _ => true) = fun _ : Bytes ⊕ Empty => true from
    funext fun | .inl _ | .inr _ => rfl) ▸ Rest.Core.steps_mu F, steps_none quiet (Rest.Core.steps_mu F),
    fun _ h => one_mul F.na ▸ written h,
    fun _ => ⟨coded_if (Bound.shapes.ends F.t j (by omega)).2, fun y _ => ⟨.f y, rfl, rfl⟩⟩⟩
theorem four_of {F : Rest.Core.Frame} {P : ℕ → OnBox F.t} (ok : Clause)
    (h : ∀ m {I' Q' α' U : Type} {R' : Q' → Type} (Z : Layer _ _ _ I' R' α') o' E (d : Z.σ → U) f c, 1 ≤ m →
      Made Z Rest.Core.Call.isOra o' d f c (32 * (F.tries + 1) + 5) j True ok → c 1 = 2 → c (j + 1) < (m + 1) * (j + 1) →
      (∀ B, E B = Z.run B) → P m Z o' E d f) : Four F P := by
  have c {A B C D E F G H J : Type} {R : B → Type} {R' : E → Type} {R'' : H → Type} := tools.composes A B C D E F G H J R R' R''
  have u {I' Q' α' U : Type} {R' : Q' → Type} {X : Layer In Hash (Bytes × Sig) I' R' α'} {o'} {d : X.σ → U} {f c w}
      (hX : Shaped X (fun _ => true) o' d f c w j True) (two : c 1 = 2) (five : w ≤ 5) :=
    (Made.comp tools lasts (by omega) (leads_mu (ok := ok) hj F) (raised hX)).mono (w' := 32 * (F.tries + 1) + 5)
      (fits' := fun e => Written F.na e.1 ∧ f e.2) (by rw [two, show max 1 2 = 2 from rfl]; omega) fun _ e => e
  refine ⟨h 2 _ _ _ _ _ _ one_le_two (u (adds_renamer hj) rfl (by omega)) rfl (by simp only [id]; omega) fun B => ?_,
    h 2 _ _ _ _ _ _ one_le_two (u (adds_fill hj) rfl le_rfl) rfl (by simp only [id]; omega) fun B => ?_,
    h 1 _ _ _ _ _ _ le_rfl (u (adds_judge hj) rfl le_rfl) rfl (by simp only [id]; omega) fun B => ?_,
    h 1 _ _ _ _ _ _ le_rfl (u (adds_hide hj) rfl le_rfl) rfl (by simp only [id]; omega) fun B => ?_⟩
  · rw [c, run_renamer]
  · rw [c, c, run_filling, run_renamer]
  · rw [c, c, run_judging, run_renamer]
  · rw [c, c, c, run_judging, run_filling, run_renamer]
variable {ρ : Row} {W : World ρ.n} (C' : PieceSet (Masked.setting ρ W)) (hK : 1 ≤ ρ.K) (tries : ℕ)
include hK
theorem made_box {U : Type} {Z : Layer _ _ _ I' R' α'} {o'} {d : Z.σ → U} {f c}
    (h : Made Z Rest.Core.Call.isOra o' d f c (32 * (tries + 1) + 5) j True ok) (two : c 1 = 2) :
    Made ((Shown.toShown C').comp ((Rest.Share.toSums C').comp ((Rest.Core.Many.toIdeal C').comp Z))) Dealt.Call.isOra o'
      (fun s => ((), s.2.1.cells, (), d s.2.2.2)) (fun e => Bound.Cells W.qC e.2.1 ∧ f e.2.2.2) (fun k => max (max (c k) 2) 1)
      (16 + (ρ.n + 2) * (2 * Rest.Share.work ρ + 3 * ((ρ.K + 1) * (32 * (tries + 1) + 5)))) j True ok :=
  (Made.comp tools lasts (by omega) (Bound.leads_shown Bound.shapes C' hj) (.comp tools lasts (by omega) (leads_sums C' hj)
    (.comp tools lasts (by omega) (Bound.leads_many Bound.shapes C' hj) h))).mono
    (by simp only [id, two, max_eq_right hK, max_self, show max 1 2 = 2 from rfl]; exact le_of_eq (by ring)) fun _ e => ⟨e.2.1, e.2.2.2⟩
theorem below {U : Type} {D : Layer I R α _ (Dealt.Call.Reply (T := Masked.signer ρ W)) _} {o} {data : D.σ → U} {fits w n}
    (hD : Leads D o Dealt.Call.isOra data fits (max · j) w 1 j True ok)
    (hn : w * 2 + 2 * (16 + (ρ.n + 2) * (2 * Rest.Share.work ρ + 3 * ((ρ.K + 1) * (32 * (tries + 1) + 5)))) ≤ n) :
    Four (Rest.Core.Many.frame ρ W tries) (Below C' D o data fits j n ok) :=
  four_of hj ok fun m _ _ _ _ _ Z o' E d f c hm h two few run =>
    solverAt tools ((Made.comp tools lasts (by omega) hD (made_box hj C' hK tries h two)).mono
      (by simpa only [two, max_self, show max 1 2 = 2 from rfl, show max 2 1 = 2 from rfl] using hn) fun _ e => e)
      (fun A => by
        simp only [tools.composes _ _ _ _ _ _ _ _ _ _ _ _]
        exact (run _).trans (tools.composes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm) (by simp only [two]; omega) hj
      (by have := Nat.mul_le_mul_right (j + 1) (show 2 ≤ m + 1 by omega); omega)
theorem belowLax {U : Type} {D : Layer I R α _ (Dealt.Call.Reply (T := Strict.Masked.signer ρ W)) _} {o} {data : D.σ → U} {fits w n}
    (hD : Leads D o Dealt.Call.isOra data fits (max · j) w 1 j True ok)
    (hn : w * 2 + 2 * (2 * (16 + (ρ.n + 2) * (2 * Rest.Share.work ρ + 3 * ((ρ.K + 1) * (32 * (tries + 1) + 5))))) ≤ n) :
    Four (Rest.Core.Many.frame ρ W tries) (BelowLax C' D o data fits j n ok) :=
  have Y : Leads (Strict.laxFlags ρ W) _ _ _ _ _ _ _ j True ok := Strict.leads_lax
  four_of hj ok fun m _ _ _ _ _ Z o' E d f c hm h two few run =>
    solverAt tools ((Made.comp tools lasts (by omega) hD (.comp tools lasts (by omega) Y (made_box hj C' hK tries h two))).mono
      (by simpa only [id, two, max_self, show max 1 2 = 2 from rfl, show max 2 1 = 2 from rfl, zero_mul, zero_add] using hn)
      fun _ e => ⟨e.1, e.2.2⟩)
      (fun A => by
        simp only [tools.composes _ _ _ _ _ _ _ _ _ _ _ _]
        exact (run _).trans (tools.composes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm) (by simp only [id, two]; omega) hj
      (by have := Nat.mul_le_mul_right (j + 1) (show 2 ≤ m + 1 by omega); simp only [id]; omega)
theorem past {U : Type} (C whole) {D : Layer _ _ _ _ (Dealt.Call.Reply (T := Masked.signer ρ W)) _} {data : D.σ → U} {fits w n}
    (hD : Leads D Call.isOra Dealt.Call.isOra data fits (max · j) w 1 j True ok)
    (hn : w * 2 + 2 * (16 + (ρ.n + 2) * (2 * Rest.Share.work ρ + 3 * ((ρ.K + 1) * (32 * (tries + 1) + 5)))) ≤ n) :
    Four (Rest.Core.Many.frame ρ W tries) fun _ => Past C' C whole D data fits j n :=
  four_of hj ok fun m _ _ _ _ _ Z o' E d f c hm h two few run => by
    obtain ⟨ans, Inv, r, s, g, -⟩ := (Made.comp tools lasts (by omega) hD (made_box hj C' hK tries h two)).mono (w' := n)
      (by simpa only [two, max_self, show max 1 2 = 2 from rfl, show max 2 1 = 2 from rfl] using hn) fun _ e => e
    have b := Whole.behind tools lasts _ _ C whole _ _ _ _ _ _ o' _ ans _
      (fun x => fits x.1 ∧ Bound.Cells W.qC x.2.2.1 ∧ f x.2.2.2.2) Inv n r s g
    rw [show max (max (max (c 1) 2) 1) j = j by omega] at b
    unfold Past
    convert b using 2 with A
    simp only [tools.composes _ _ _ _ _ _ _ _ _ _ _ _]
    exact (run _).trans (tools.composes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm
omit hj hK in
theorem rows {p : Wide.Route} (hp : p.Holds) : Rows p := fun ρ hl W C' ld x f _ r =>
  have k := hp.top.two (Masked.setting ρ W); have K := (row_sizes ρ hl).2.2
  have a := Bound.fitFlags hl f; have b := Strict.fit_strict hl f
  ⟨below k C' K _ (Bound.leads_dealt hp.top a r) le_rfl, below k C' K _ (Wide.leads_planted hp a r) le_rfl,
    belowLax k C' K _ (Bound.leads_dealt hp.top b r) le_rfl, belowLax k C' K _ (Wide.leads_planted hp b r) le_rfl,
    fun C whole => past k C' K _ C whole (Bound.leads_dealt hp.top a r) le_rfl⟩
end Rime.Estimates.Repair.End

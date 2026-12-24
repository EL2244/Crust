import NilasRoot.Statement.Families
import NilasRoot.Proof.Nilas
import Common.Threshold.Main
import Nilas.Main
import Gyre.Engine.Main
import Common.Tools.Calls
/-! # Roots on split oracles -/
noncomputable section
namespace NilasRoot
open Classical Function Common Common.Threshold
variable {O S : Oracles} {α : Type} (ι : S.Among O)

def Oracles.Among.spot : (S.sum ι.rest).Z → O.Z | .inl y => ι.point y | .inr x => x.1
def Oracles.Among.value : (z : (S.sum ι.rest).Z) → O.V (ι.spot z) → (S.sum ι.rest).V z | .inl y => cast (ι.val y) | .inr _ => id
def Oracles.Among.back (z : (S.sum ι.rest).Z) : O.Code ((S.sum ι.rest).V z) := ι.value z <$> call (ι.spot z)
theorem place_back (p : O.Code α) : (p.via ι.place).via ι.back = p := by
  refine (via_via ..).trans ((congrArg p.via (funext fun x => ?_)).trans (via_call p))
  unfold Oracles.Among.place; split_ifs with h
  · have (y) (e : ι.point y = x) : ((cast ((ι.val y).symm.trans (congrArg O.V e)) <$>
        call (R := (S.sum ι.rest).V) (Sum.inl y) : (S.sum ι.rest).Code (O.V x))).via ι.back = call x := by
      subst e; exact congrArg (Prog.ask _) (funext fun v => congrArg Prog.ret ((cast_cast ..).trans (cast_eq ..)))
    exact this _ h.choose_spec
  · rfl
theorem splits : Splits := by
  intro O S ι T B
  let e : (S.sum ι.rest).Z ⊕ T.Q → O.Z ⊕ T.Q := Sum.map ι.spot id
  let m : (x : (S.sum ι.rest).Z ⊕ T.Q) → Two O.V T.R (e x) → Two (S.sum ι.rest).V T.R x := fun | .inl z => ι.value z | .inr _ => id
  have j : T.joined ι B = fun i => id <$> (B i).via fun x => m x <$> call (e x) := funext fun i =>
    (congrArg (fun g => (B i).via g) (show _ = fun x => m x <$> call (e x) from
      funext fun | .inl (.inl _) => rfl | .inl (.inr _) => rfl | .inr _ => rfl)).trans (id_map _).symm
  have mark : ∀ x, (e x).isLeft = x.isLeft := fun | .inl _ => rfl | .inr _ => rfl
  refine ⟨?_, fun q h i => ?_, j ▸ bounds_renamed e m id mark B⟩
  · rw [Root.forge, Root.forge, Challenger.adv, Challenger.adv, pr_lazy, pr_lazy, win_lazy, win_lazy]
    refine congrArg (fun p : PMF Prop => (p True).toReal) ((lazy_relabel _ O.ν ι.spot ι.value ?_ ?_ _ fun _ => none).symm.trans ?_)
    · rintro (a | a) (b | b) h
      exacts [congrArg _ (ι.inj h), (b.2 ⟨a, h⟩).elim, (a.2 ⟨b, h.symm⟩).elim, congrArg _ (Subtype.ext h)]
    · rintro (y | x)
      exacts [ι.law y, PMF.map_id _]
    refine congrArg (lazy O.ν · _) ((via_bind ι.back ..).trans ?_)
    rw [show Prog.via ι.back (T.over ι).logged.first = T.logged.first from (via_map ..).trans (congrArg _ (place_back ι _))]
    refine congrArg _ (funext fun y => (via_bind ..).trans ?_)
    rw [via_serve, Root.joined, serve_route]
    refine congrArg₂ _ (congrArg ((B y.1).serve · y.2) (funext fun x => funext fun s => ?_))
      (funext fun r => (via_bind ..).trans (congrArg (· >>= _) (place_back ι _)))
    rcases x with (y | x) | x
    iterate 2 rfl
    exact ((via_map ..).trans (congrArg _ (place_back ι _))).trans (Ladder.bind_ret _).symm
  · rw [j]
    refine Ends.calls (all := false) (P := fun _ => True) (((ends_of_calls (h i)).via fun x => ?_).map fun _ h => h)
    exact ⟨(congrArg _ (mark x)).le, fun _ => trivial⟩
theorem inScheme_holds : InScheme := fun O τ X ι M C enc level B =>
  ⟨(splits _ _ ι _ _).1.trans_le ((thresholdRoot O τ X M C enc level).1 _).1, fun all c n h i => by
    refine within_iff.2 ((((within_iff.1 (h i)).via (c' := fun | .inl z => c (.oracle z) | .inr x => c x.1) ?_).via ?_).map
      fun _ h => h)
    · rintro ((y | x) | x) <;> exact ⟨le_rfl, fun _ => trivial⟩
    · rintro (z | x) <;> exact ⟨le_rfl, fun _ => trivial⟩⟩
theorem underGraupel : UnderGraupel := fun _ F T N C B =>
  have h := (hierarchy _ _ _ _ (Graupel.model F T N) (.random Graupel.Oracle.dist) C (inScheme B)
    ⟨fun _ _ _ _ => pure 0, Eq⟩ fun _ _ h => h).2.2 4
  (inScheme_holds _ _ _ graupelHash _ C id 4 B).1.trans (h.1.trans h.2.1)
theorem underMoulinUnaided : UnderMoulinUnaided := fun Q C B =>
  have h := (inScheme_holds _ _ _ moulinHash (MoulinUnaided.model Q) C id 4 B).1
  h.trans ((MoulinUnaided.model Q).adv_forged_le _ C (inScheme B) fun w _ hp n =>
    ⟨hp, (Model.New.mono _ w (fun _ _ e => Log.Answered.approved w e) n).tighten⟩)
theorem underGyre : UnderGyre := fun p E B =>
  have h := (inScheme_holds _ _ _ (gyreHash p) (Gyre.Engine.Scheme.model p E) p.C id 2 B).1
  h.trans (le_of_eq rfl)
theorem underStock : UnderStock := by
  intro Z₀ L W T
  refine ⟨fun B => ?_, fun _ => True, ⟨fun _ _ => trivial, leaves_true _⟩, fun m k _ => ⟨?_, leaves_true _⟩⟩
  · have e := singleRoot (sharedH.sum Z₀) (W.mldsa false Stock.key L 55) B
    rwa [show Env.random (sharedH.sum Z₀).ν = W.env from congrArg Env.random (funext fun | .inl _ => rfl | .inr _ => rfl)] at e
  · exact ((Prog.Calls.sign (hash := W.hash) (fun _ => ⟨le_rfl, fun _ => trivial⟩) 55 L k.2.1 k.2.2 m).mono (by simp)).map
theorem atRows : AtRows := fun r hr T L n _ _ _ _ _ _ _ _ _ ok A q N U m w₀ hw hA hq hU =>
  have u := (under_any _ _ _ _ _ _ _ _ _ _ _ ok).2 A
  u.1.trans (add_le_add_right (Nilas.atRows r hr T L n _ N U m _ ((u.2 N U m w₀ _ (Nilas.Rows.stock_bounded L) hw
    fun i => (hA i).2).2.1 q fun i => (hA i).1) hq hU) _)
section
open Gyre.Engine Gyre.Engine.Scheme
theorem place_calls (p : Setup) (x) : ((gyreHash p).place x).Calls Sum.isLeft (1 * (Sum.isLeft x).toNat) := by
  unfold Oracles.Among.place; split_ifs with h
  · obtain ⟨y, rfl⟩ := h; exact Prog.Calls.map (.call_one _)
  · exact .call_zero rfl _
theorem gyreWorks : GyreWorks := by
  intro p E
  have up {γ} {q : (gyreOracles p).Code γ} (h : q.Calls Sum.isLeft (8 * most p)) :
      Within true Sum.isLeft (q.via (gyreHash p).place) (8 * most p) fun _ => True :=
    ⟨(Prog.Calls.via (place_calls p) h).mono (by omega), leaves_true _⟩
  refine ⟨fun _ => True, up (Prog.Calls.map (Prog.Calls.map (.sample _ _))), fun x g _ => up ?_⟩
  obtain ⟨x | ⟨i, run, x⟩ | i | ⟨c, x⟩, hx⟩ := x
  · exact absurd rfl hx
  · refine .ite (Prog.Calls.sample_bind fun _ => Prog.Calls.bind_le (a := 4 * most p * 2) (b := 0) ?_ (fun _ => trivial) (by omega)) trivial
    refine (Prog.Calls.serve_two (o := Sum.isRight) (k := 4 * most p) (k' := 1) (m := 2) (m' := 0) ?_ ?_ ?_ _).mono (by omega)
    · rintro (y | y) z
      · exact Prog.Calls.map (.call_one _)
      · exact Main.fewReads p E _ z
    · exact ⟨(by decide : 1 ≤ 2), fun _ => ⟨(by decide : 1 ≤ 2 - 1), fun _ => trivial⟩⟩
    · exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  · trivial
  · exact @Prog.Calls.ite _ _ _ _ _ (_) _ _ _ (Prog.Calls.map ((Main.fewReads p E _ _).mono (by omega))) trivial
end
end NilasRoot

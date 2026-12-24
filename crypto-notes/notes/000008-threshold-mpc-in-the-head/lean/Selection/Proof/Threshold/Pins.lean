import Selection.Spec.Pins
import Selection.Proof.Threshold.Count
import Selection.Proof.Threshold.Key
import Selection.Proof.Threshold.Honest
import Selection.Proof.Single.ToyWins
/-! The random functions, the collision game and the budgets do what their names say. -/
namespace Selection.Protocol.Sanity
open Faest Selection.Thr
open Faest.Prog hiding pure bind

theorem oneKeyPerName : OneKeyPerName := by
  rintro G f ⟨a, x⟩ ⟨b, y⟩ ⟨c, z⟩ q
  by_cases e : b = a <;> by_cases e' : c = b <;> by_cases e'' : c = a <;> cases x <;> cases y <;> cases z <;>
    simp_all only [withPrf, three, use, simulate_query, simulate_pure, realPrf, Group.lazily, List.lookup_nil,
      bind_eq, pure_eq, bind_assoc', pure_bind', query_bind, lookup_cons, ite_true, ite_false, Sum.map_inl, Sum.map_inr,
      not_true_eq_false]

theorem oneValuePerInput : OneValuePerInput := by
  rintro G ⟨a, x⟩ ⟨b, y⟩ ⟨c, z⟩ q
  by_cases e : b = a ∧ y = x <;> by_cases e' : c = b ∧ z = y <;> by_cases e'' : c = a ∧ z = x <;>
    cases x <;> cases y <;> cases z <;>
    simp_all only [withRandom, three, use, simulate_query, simulate_pure, idealPrf, Group.lazily,
      List.lookup_nil, bind_eq, pure_eq, bind_assoc', pure_bind', query_bind, lookup_cons, ite_true, ite_false, Prod.mk.injEq,
      Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false, and_self, not_true_eq_false]

open Thr.Key in
theorem chosenKeyRuns : ChosenKeyRuns := fun G hG ht B first nd len hc sid hs F f pk w sh w' ξ r given test => by
  have e : G.input sh first (.ofFn (G.shareOf (tagged B w' ξ) r)) = tagged B w' ξ :=
    (interpolate_congr fun i hi => by rw [ite_eq_left (hc i hi), get_ofFn]).trans
      (interpolate_shareOf hG ht nd (Nat.le_of_eq len.symm) _ r)
  simp only [probWith_eq, bind_eq, pure_eq, ex_bind, ex_pure, ex_withPrf, simulate_query, X_bind]
  erw [X_check F _ _ _ _ _ _ _ _ ⟨nd, len⟩, e]
  simp only [check_tagged, GF.mul_zero, ne_eq, not_true, ite_false, keyOf_tagged, avg_const, List.nil_append]
  rw [X_presign F _ (key := w') rfl]
  have := mean_presign (F := F) (f := f) (pk := pk) (w := w') hs given (sure_Given given) (s := {}) rfl (g := .pure)
    (U := fun r => ind (r.1.any (test ·.pub) = true)) (c := fun p => ind (test p.1 = true)) (fun _ _ _ _ _ _ => rfl) []
  rw [← this, bind_pure']
  refine congrArg (ex F _) (funext fun ⟨⟨b, _⟩, _⟩ => ?_)
  cases b with
  | none => rfl
  | some b => exact avg_const (α := G.S.Hidden) (ind (test b.pub = true))

theorem collisionMeans : CollisionMeans := fun G pk m m' μ μ' Y Y' a b c d => by
  simp only [crGame, a, b, c, d, Scheme.others, bind_eq, pure_eq, pure_bind', lift_pure]
  refine congrArg _ (Bool.eq_iff_iff.2 ?_)
  simp

end Selection.Protocol.Sanity

namespace Selection
open Faest Scheme Protocol Selection.Thr
open Faest.Prog hiding pure bind

theorem randomOracles : RandomOracles := fun S n => by
  refine ⟨fun a b c => ?_, fun a b c => ?_, fun F => ⟨fun _ _ => rfl, fun p => ?_⟩⟩
  · by_cases e : b = a <;> by_cases e' : c = b <;> by_cases e'' : c = a <;>
      rcases a with ⟨_, _⟩ | ⟨_, _, _⟩ <;> rcases b with ⟨_, _⟩ | ⟨_, _, _⟩ <;> rcases c with ⟨_, _⟩ | ⟨_, _, _⟩ <;>
      simp_all only [threeValues, hashAt, mapList, simulate_query, simulate_pure, lazy, List.lookup_nil,
        bind_eq, pure_eq, bind_assoc', pure_bind', query_bind, lookup_cons, ite_true, ite_false, Sum.elim_inl, Sum.elim_inr,
        Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, not_true_eq_false, Functor.map, Function.comp_def]
  · by_cases e : b = a <;> by_cases e' : c = b <;> by_cases e'' : c = a <;>
      simp_all only [threeValues, mapList, ask, simulate_query, simulate_pure, lazyDigest, List.lookup_nil,
        bind_eq, pure_eq, bind_assoc', pure_bind', query_bind, lookup_cons, ite_true, ite_false, not_true_eq_false]
  · refine congrArg Prog.prob ?_
    induction p with
    | pure a => rfl
    | unif n k ih => exact congrArg (Prog.unif n) (funext ih)
    | query q => exact nomatch q

theorem script_count {T : Sig} {α : Type} (p : T.Q → Bool) (calls : List T.Q) (out : α) :
    (script calls out).AtMost p (calls.countP p) := by
  induction calls with
  | nil => trivial
  | cons q l ih =>
    refine atMost_query.2 ⟨fun h => ?_, fun _ => ?_⟩ <;> rw [List.countP_cons]
    · simp [h]
    · split <;> exact ih

theorem scriptsFit : ScriptsFit :=
  ⟨fun _ _ _ _ => ⟨script_count .., script_count ..⟩, fun _ =>
    ⟨fun _ _ _ _ => ⟨script_count .., script_count .., script_count .., script_count .., script_count ..⟩,
      fun _ _ _ _ _ => ⟨script_count .., script_count .., script_count .., script_count .., script_count .., script_count ..⟩⟩⟩

theorem costsCanHold : CostsCanHold := by
  intro lam h k d γ n t point corrupt bits call S
  have once {T : Sig} {α : Type} (q : T.Q) (g : T.R q → α) : AtMost (fun _ => true) (.query q fun r => .pure (g r)) 1 :=
    ⟨Nat.le_refl _, fun _ => trivial⟩
  have chain (pub a js v) : AtMost (fun _ => true) (S.chain pub a js v) js.length := by
    induction js generalizing v with
    | nil => trivial
    | cons j js ih => exact ⟨Nat.le_add_left .., fun _ => ih _⟩
  have ver (pub js v) : AtMost (fun _ => true) (Toy.verChain lam h d γ pub js v) js.length := by
    induction js generalizing v with
    | nil => trivial
    | cons j js ih => exact ⟨Nat.le_add_left .., fun _ => ih _⟩
  refine ⟨once .., fun o _ w => ?_, fun _ => once .., fun _ _ => once .., fun pub a μ => ?_, fun _ _ _ _ _ => once .., fun _ μ σ => ?_⟩
  · refine AtMost.lift (p := fun _ => true) (fun q => atMost_ask (S := S.All) (.other q)) ?_
    cases o <;> exact Count.bind0 (Single.atMost_element _) fun _ => Count.bind0 (Single.atMost_elements _) fun _ => once ..
  · exact (((chain _ _ _ _).map _).bind (m := 1) fun _ => once ..).mono (by simp [S])
  · refine AtMost.lift (p := fun _ => true) (fun q => by cases q <;> exact atMost_ask (S := S.All) _) ?_
    exact ((ver _ _ _).bind (m := 2) fun _ => by exact ⟨by decide, fun _ => once ..⟩).mono (by simp)

end Selection

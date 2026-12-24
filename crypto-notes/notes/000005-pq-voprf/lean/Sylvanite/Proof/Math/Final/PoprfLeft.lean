import Sylvanite.Proof.Math.Final.PoprfTwin
import Sylvanite.Proof.Math.Final.PoprfTable
/-! The simulator over strings is the simulator over strings and typed queries, lowered. -/
namespace Sylvanite.Final.Scheme
open Model
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {Leak : Type} {M : Model Q R} {α : Type}
  {Q₁ : Type} {R₁ : Q₁ → Type} {S : Scheme (Q ⊕ Q₁) (SumR R R₁) Leak} (L : S.Last)
  (ι : ∀ q, Comp Q R (SumR R R₁ q)) (X : S.ClientSim)

theorem muted_lower_finalize (st r) :
    ((S.lower ι).muted (X.lower ι)).finalize st r = ((S.muted X).lower ι).finalize st r := by
  obtain ⟨a, st⟩ := st
  refine Eq.trans ?_ (subst_bind ..).symm
  refine congrArg (Comp.bind _) (funext fun ⟨⟨l, d⟩, st⟩ => ?_)
  cases d
  · rfl
  · refine Eq.trans ?_ (subst_bind ..).symm
    rw [subst_mapM]; rfl

theorem muted_lower_blind (k t xs) :
    ((S.lower ι).muted (X.lower ι)).blind k t xs = ((S.muted X).lower ι).blind k t xs :=
  (subst_map ..).symm

theorem muted_lower_servers (q s) :
    ((S.lower ι).muted (X.lower ι)).servers q s = ((S.muted X).lower ι).servers q s :=
  have e : ∀ {b b' f f'}, b = b' → f = f' →
      ((S.fresh.lower ι).reclient (S.muted X).St b f).servers q s =
        ((S.fresh.lower ι).reclient (S.muted X).St b' f').servers q s := by rintro _ _ _ _ rfl rfl; rfl
  e (funext₃ (muted_lower_blind ι X)) (funext₂ (muted_lower_finalize ι X))

theorem muted_lower_onKey {β} (s i) (d : β) (c) :
    ((S.lower ι).muted (X.lower ι)).onKey s i d c = ((S.muted X).lower ι).onKey s i d c :=
  have e : ∀ {b b' f f'}, b = b' → f = f' →
      ((S.fresh.lower ι).reclient (S.muted X).St b f).onKey s i d c =
        ((S.fresh.lower ι).reclient (S.muted X).St b' f').onKey s i d c := by
    rintro _ _ _ _ rfl rfl; rfl
  e (funext₃ (muted_lower_blind ι X)) (funext₂ (muted_lower_finalize ι X))

theorem relay_lower (q s) : (S.lower ι).relay (X.lower ι) q s = (S.relay X q s).subst ι :=
  (congrArg _ ((muted_lower_servers ι X q s.srv).trans (lower_servers ι (S.muted X) q s.srv).symm)).trans
    (subst_map ..).symm

theorem nameOf_lower (o) : (S.lower ι).nameOf (L.left ι) o = (S.nameOf L o).subst ι := by
  cases o
  exacts [rfl, (subst_map ..).symm]

theorem simCall_lower (q s) :
    (S.lower ι).simCall (L.left ι) (X.lower ι) q s = (S.simCall L X q s).subst ι := by
  cases q with
  | permit i t n =>
    refine (congrArg _ ((muted_lower_onKey ι X ..).trans ?_)).trans (subst_map ..).symm
    exact ((lower_onKey ι (S.muted X) ..).trans (by simp only [subst_map]; rfl)).symm
  | verdict i t n m b =>
    refine (congrArg _ ((muted_lower_onKey ι X ..).trans ?_)).trans (subst_map ..).symm
    exact ((lower_onKey ι (S.muted X) ..).trans (by simp only [subst_map]; rfl)).symm
  | _ => simp only [simCall, relay_lower, nameOf_lower, subst_map, subst_bind]; try rfl

variable (hι : ∀ q, ι (.inl q) = ask q)
include hι

theorem simHash_lower (s q) : (S.lower ι).simHash (M := M) (L.left ι) (X.lower ι) s q =
    downA ι (S.simHash (M := M.via ι) L X s (.inl q)) := by
  have e : downA (M := M) ι (alone (hon (ask (R := SumR R R₁) (.inl q)))) =
      (alone (hon (ask q)) : M.Adv Triple (fun _ => Option Bytes) _) := by
    rw [downA_alone, down_hon, subst_ask, hι]
  refine Eq.trans ?_ (downA_bind ..).symm
  rw [e]
  refine congrArg (Comp.bind _) (funext fun r => ?_)
  simp only [Last.left]
  rcases L.parse (.inl q) with _ | ⟨nm, t, x⟩
  · rfl
  dsimp only
  rw [show (S.lower ι).find s.srv.keys s.names nm = S.find s.srv.keys s.names nm from rfl]
  rcases S.find s.srv.keys s.names nm with _ | ⟨sk, i⟩
  · rfl
  simp only [downA_bind, downA_alone, down_hon, hon_map, alone_map, bind_map_left]
  congr 1; funext o
  by_cases c : o = some (.inl q)
  · rw [if_pos c, if_pos (by rw [c]; rfl)]; rfl
  · rw [if_neg c, if_neg (by rcases o with _ | _ | _ <;> simp_all)]; rfl

theorem simulator_left : (S.lower ι).simulator (M := M) (L.left ι) (X.lower ι) =
    ((S.simulator L X).up ι fun q => ask (R := SumR R R₁) (.inl q)).down ι := by
  unfold simulator Simulator.up Simulator.down
  congr 1; funext q s
  rcases q with (e | q) | q
  · rfl
  · refine (congrArg _ (simHash_lower L ι X hι s q)).trans ((downA_map ..).symm.trans ?_)
    exact congrArg (downA ι) (sim_ask (fun q s => (S.simulator (M := M.via ι) L X).step
      (.inl (.inr q)) s) (.inl q) s).symm
  · exact (congrArg (fun z => alone (hon z)) (simCall_lower L ι X q s)).trans
      ((downA_alone ..).trans (congrArg _ (down_hon ..))).symm

theorem ideal_left (A : M.Adv Srv (Srv.Ans Leak) α) :
    (S.lower ι).ideal ((S.lower ι).simulator (L.left ι) (X.lower ι)) A =
      S.ideal (S.simulator L X) (upA ι (fun q => ask (R := SumR R R₁) (.inl q)) A) := by
  rw [simulator_left L ι X hι, ideal_down, ideal_up]

end Sylvanite.Final.Scheme

import Sylvanite.Witness.OmuFinal
import Sylvanite.Spec.Final.Refine
import Sylvanite.Proof.Math.Protocol.Bytes.KidOmu
/-! A client that hashes differently from the servers, in the one-more game. -/
open ENNReal
set_option linter.unusedSimpArgs false
namespace Sylvanite.Witness.TagKey
open Final Final.Model Final.Scheme Function Omu
open Sylvanite.Comp hiding pure
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {Leak : Type} {M : Model Q R}

theorem every_subst (ι : ∀ q, Comp Q' R' (R q)) (l : List (Comp Q R Bool)) :
    (every l).subst ι = every (l.map (·.subst ι)) := by
  induction l with
  | nil => rfl
  | cons c l ih => simp only [every, subst_bind, ih, List.map_cons]; rfl

theorem correct_lower (S : Scheme Q R Leak) (ι : ∀ q, Comp Q' R' (R q)) (t xss) :
    correct (S.lower ι) t xss = (correct S t xss).subst ι := by
  have hs : ∀ sk ck, sessions (S.lower ι) sk ck t xss = (sessions S sk ck t xss).subst ι :=
    fun sk ck => by
      induction xss with
      | nil => rfl
      | cons xs xss ih =>
        simp only [sessions, subst_bind, ih]
        congr 1; funext ⟨_, o⟩; rcases o with _ | _; · rfl
        simp only [subst_bind]
        congr 1; funext ⟨_, o⟩; rcases o with _ | _; · rfl
        simp only [subst_bind]
        congr 1; funext ⟨⟨_, o⟩, _⟩; rcases o with _ | _; · rfl
        dsimp only; split_ifs
        exacts [(subst_map ..).symm, rfl]
  simp only [correct, hs, subst_bind, subst_coin]
  congr 1; funext s; congr 1; funext ⟨_, o⟩; rcases o with _ | _; · rfl
  simp only [subst_bind]
  congr 1; funext ⟨_, o⟩; rcases o with _ | _; · rfl
  simp only [subst_bind]
  congr 1; funext o; rcases o with _ | _; · rfl
  simp only [every_subst, agree, List.map_map, comp_def, subst_map]

theorem correct_cost {S : Scheme Q R Leak} {w : Q → ℕ} (h1 : ∀ s, (S.keyGen s).Cost w 0)
    (h2 : ∀ a b, (S.validate a b).Cost w 0) (h3 : ∀ a b c, (S.blind a b c).Cost w 0)
    (h4 : ∀ a b c, (S.blindEval a b c).Cost w 0) (h5 : ∀ a b, (S.finalize a b).Cost w 0)
    (h6 : ∀ a b c d, (S.verify a b c d).Cost w 0) (t xss) : (correct S t xss).Cost w 0 := by
  have hs : ∀ sk ck, (sessions S sk ck t xss).Cost w 0 := fun sk ck => by
    induction xss with
    | nil => exact .pure _ _
    | cons xs xss ih =>
      refine (h3 ..).bind0 fun ⟨_, o⟩ => ?_
      rcases o with _ | _; · exact .pure _ _
      refine (h4 ..).bind0 fun ⟨_, o⟩ => ?_
      rcases o with _ | _; · exact .pure _ _
      refine (h5 ..).bind0 fun ⟨⟨_, o⟩, _⟩ => ?_
      rcases o with _ | _; · exact .pure _ _
      dsimp only; split_ifs
      exacts [ih.map _, .pure _ _]
  refine (Cost.coin _ _).bind0 fun s => (h1 s).bind0 fun ⟨_, o⟩ => ?_
  rcases o with _ | ⟨sk, pk⟩; · exact .pure _ _
  refine (h2 ..).bind0 fun ⟨_, o⟩ => ?_
  rcases o with _ | _; · exact .pure _ _
  refine (hs ..).bind0 fun o => ?_
  rcases o with _ | ps; · exact .pure _ _
  induction ps with
  | nil => exact .pure _ _
  | cons p ps ih => exact ((h6 ..).map _).bind0 fun _ => ih.bind0 fun _ => .pure _ _

theorem cost_bind_all {α β} {w : Q → ℕ} {P : α → Prop} {c : Comp Q R α} {k : α → Comp Q R β}
    (hc : c.Cost w 0) (ha : All P c) (hk : ∀ a, P a → (k a).Cost w 0) : (c >>= k).Cost w 0 := by
  induction c with
  | pure a => exact hk a ha
  | query q c ih =>
    obtain ⟨h1, h2⟩ := hc.of_query
    exact Cost.query' (n := 0) (fun r => ih r ((h2 r).mono (by omega)) (ha r)) (by omega)
  | sample p c ih => exact .sample _ _ _ fun b => ih b (hc.of_sample b) (ha b)

theorem sim_congr {α σ} {w : Q → ℕ} {h h' : ∀ q, σ → Comp Q' R' (R q × σ)}
    (e : ∀ q, w q = 0 → h q = h' q) {c : Comp Q R α} (hc : c.Cost w 0) (s) :
    c.sim h s = c.sim h' s := by
  induction c generalizing s with
  | pure a => rfl
  | query q c ih =>
    obtain ⟨h1, h2⟩ := hc.of_query
    simp only [sim_query, e q (by omega)]
    exact congrArg _ (funext fun o => ih _ ((h2 _).mono (by omega)) _)
  | sample p c ih => exact congrArg _ (funext fun b => ih b (hc.of_sample b) s)

theorem onKey_elim {β} (S : Scheme Q R Leak) (s i) (d : β) (c) : S.onKey s i d c =
    s.keys[i]?.join.elim (pure (d, s)) fun k => (·, s) <$> c k.1 k.2 := by
  unfold onKey; rcases s.keys[i]? with _ | _ | _ <;> rfl

/-- Weight zero: a new key, requests under `t` and tests under `t'`. -/
def other (t t' : Bytes) : Srv → ℕ
  | .key none => 0
  | .eval _ u _ => if u = t then 0 else 1
  | .check _ u _ _ => if u = t' then 0 else 1
  | _ => 1

theorem requests_other (S : Scheme Q R Leak) (ck t t' xss) :
    Calls (requests S M ck t xss) (other t t') 0 := by
  induction xss with
  | nil => exact .pure _ _
  | cons xs xss ih =>
    refine (calls_alone ..).bind0 fun ⟨_, o⟩ => ?_
    rcases o with _ | _; · exact .pure _ _
    refine ((Cost.ask _).mono (by simp [other])).bind0 fun ⟨_, o⟩ => ?_
    rcases o with _ | _; · exact .pure _ _
    refine (calls_alone ..).bind0 fun ⟨⟨_, o⟩, _⟩ => ?_
    rcases o with _ | _; · exact .pure _ _
    dsimp only; split_ifs
    exacts [ih.map _, .pure _ _]

theorem client_tag (S : Scheme Q R Leak) (t t' xss k) : All (·.2.1 = t') (client S M t t' xss k) := by
  refine All.bind _ fun ⟨_, o⟩ => ?_
  rcases o with _ | _; · rfl
  refine All.bind _ fun ⟨_, o⟩ => ?_
  rcases o with _ | _; · rfl
  exact All.bind _ fun _ => rfl

theorem omu_other (S S' : Scheme Q R Leak) (t t' xss k) :
    Calls (S.omu (client S' M t t' xss k)) (other t t') 0 := by
  have hc : Calls (client S' M t t' xss k) (other t t') 0 := by
    refine ((Cost.ask _).mono (by simp [other])).bind0 fun ⟨_, o⟩ => ?_
    rcases o with _ | _; · exact .pure _ _
    refine (calls_alone ..).bind0 fun ⟨_, o⟩ => ?_
    rcases o with _ | _; · exact .pure _ _
    exact (requests_other ..).bind0 fun _ => .pure _ _
  refine cost_bind_all (hc.sim ?_ _) ((client_tag S' t t' xss k).sim _ _) ?_
  · rintro (q | q) b
    exacts [(calls_alone ..).map _, (Cost.ask _).map _]
  rintro ⟨⟨i, u, ps⟩, b⟩ (rfl : u = t')
  dsimp only; split_ifs with h; swap; · exact .pure _ _
  clear h
  induction ps with
  | nil => exact .pure _ _
  | cons p ps ih =>
    exact (((Cost.ask _).mono (by simp [other])).map _).bind0 fun _ => ih.bind0 fun _ => .pure _ _

/-- The servers of `S₀.lower ι` make keys and answer under `t` as those of `S₀.lower ι'` do, and test under `t'` as those
do under `t`. Then the client of `S₀.lower ι'` forges under `t'` at least as often as an honest run of that scheme succeeds. -/
theorem cross_wins {S₀ : Scheme Q' R' Leak} {ι ι' : ∀ q, Comp Q R (R' q)} {t t' xs}
    (ht : t' ≠ t) (hn : xs.Nodup) (hl : 0 < xs.length)
    (hk : ∀ s, (S₀.keyGen s).subst ι = (S₀.keyGen s).subst ι')
    (he : ∀ sk r, (S₀.blindEval sk t r).subst ι = (S₀.blindEval sk t r).subst ι')
    (hv : ∀ sk x y, (S₀.verify sk t' x y).subst ι = (S₀.verify sk t x y).subst ι') :
    M.run (hon (correct (S₀.lower ι') t [xs])) true ≤
      (S₀.lower ι).omuAdv (client (S₀.lower ι') M t t' [xs] 1) := by
  classical
  refine (noTag_broken (S := S₀.lower ι') (M := M) ht hn hl).trans_eq ?_
  have e : client (noTag (S₀.lower ι') t) M t t' [xs] 1 = client (S₀.lower ι') M t t' [xs] 1 := by
    refine congrArg (Comp.bind _) (funext fun ⟨_, o⟩ => ?_)
    rcases o with _ | _; · rfl
    refine congrArg (Comp.bind _) (funext fun ⟨_, o⟩ => ?_)
    rcases o with _ | _; · rfl
    refine congrArg (Comp.bind · _) (congrArg (Comp.bind _) (funext fun ⟨_, o⟩ => ?_))
    rcases o with _ | _; · rfl
    refine congrArg (Comp.bind _) (funext fun ⟨_, o⟩ => ?_)
    rcases o with _ | _; · rfl
    refine congrArg (Comp.bind _) (funext fun ⟨⟨_, o⟩, _⟩ => ?_)
    rcases o with _ | _ <;> rfl
  rw [e, omuAdv, omuAdv, real, real]
  refine congrArg (fun c => M.run (Prod.fst <$> c) true) (sim_congr ?_ (omu_other ..) _)
  rintro (q | q) hq; · rfl
  funext s
  rcases q with (_ | _) | _ | _ | ⟨i, u, r⟩ | _ | ⟨i, u, x, y⟩ | _ | _ | _ <;>
    simp only [Sum.elim_inr, other, ite_eq_left_iff, one_ne_zero, imp_false, not_not] at hq
  · simp only [servers, noTag, hk]; rfl
  · subst hq; simp only [servers, noTag, he]
    refine congrArg hon ((onKey_elim ..).trans (Eq.trans ?_ (onKey_elim (S₀.lower ι) ..).symm))
    congr 1
  · subst hq; simp only [servers, noTag, hv]
    refine congrArg hon ((onKey_elim ..).trans (Eq.trans ?_ (onKey_elim (S₀.lower ι) ..).symm))
    congr 1

end Sylvanite.Witness.TagKey

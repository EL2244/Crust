import Rime.Mldsa87.Masked.Proof.Box.ManyLateBind
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Core.Late
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Mldsa87.MaskedForm.Core.Many
open Rime.Mldsa87.Constants (wide onCoset)
open Rime.Mldsa87.MaskedForm.Constants (flagLaw acceptCut)
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {A : Mat} {sh : Fin ρ.n → Option (Pieces ρ W)} {c : Box ρ W} {i : Fin ρ.n}
attribute [local irreducible] acceptCut shareOf value
def mark (c : Box ρ W) (i : Fin ρ.n) (f : Fin ρ.K → Bool) : Box ρ W :=
  { c with flags := update c.flags i (some f), spoilt := c.picks.isNone }
def markW (c : Content ρ W) (i : Fin ρ.n) : Content ρ W := { c with signed := insert i c.signed, spoilt := c.plan.isNone }
theorem Ok.mark (ok : Ok c) (hx : (c.x i).isSome) (f) : Ok (Late.mark c i f) := by
  refine ⟨ok.bound, fun j h => ?_, ok.done, fun h h' => by simp [Late.mark, show c.picks = none from h'] at h⟩
  by_cases e : j = i
  · exact e ▸ hx
  · exact ok.signed j (by simpa [Late.mark, update_of_ne e] using h)
theorem mem_signed {j} : j ∈ (bare A c).signed ↔ (c.flags j).isSome := mem_filter.trans (and_iff_right (mem_univ _))
theorem signed_mark (f) : (bare A (mark c i f)).signed = insert i (bare A c).signed := by
  ext j; rw [mem_insert, mem_signed, mem_signed]; by_cases e : j = i
  · subst e; simp [mark]
  · simp [mark, e]
theorem sign_open (ok : Ok c) (np : c.picks = none) (nf : c.flags i = none) {x} (hx : c.x i = some x) (N : Pair)
    (ch : Fin ρ.K → Option Challenge) (Φ : (Fin ρ.K → Bool) → Box ρ W → ℝ≥0∞) (Φ' : (Fin ρ.K → Bool) → Content ρ W → ℝ≥0∞)
    (H : ∀ f c', Ok c' → mean (left A c') (Φ f) ≤ mean (right A sh c') (Φ' f)) :
    let f (y : Fin ρ.K → Pair) (u : Coins ρ) (k) := (ch k).any fun ch => acceptCut ρ ch N (y k) (u k)
    mean (left A c) (fun b => mean (unif (Coins ρ)) fun u => Φ (f (xs b i) u) (mark b i (f (xs b i) u))) ≤
    mean (each ρ.K fun k => (ch k).elim (pure false) fun ch => flag (ρ := ρ) .real A ch N (imgs A x k)) fun f =>
      Φ' f (markW (bare A c) i) := by
  intro f
  have op : Open c i := ⟨np, nf, by simp [hx]⟩
  have xi : xs c i = x := by simp [xs, hx]
  calc _ = mean (cosets A (imgs A x)) fun y => mean (unif (Coins ρ)) fun u => mean (each ρ.n fun j => cosets A (imgs A (xs c j))) fun X =>
          Φ (f y u) (mark (again c (update X i y)) i (f y u)) := by
        rw [left, mean_map, mean_each_update _ i, xi]
        refine mean_congr _ fun y _ => (mean_comm ..).trans (mean_congr _ fun u _ => mean_congr _ fun X _ => ?_)
        rw [show xs (again c (update X i y)) i = y by simp [xs, again, op]]
    _ ≤ mean (cosets A (imgs A x)) fun y => mean (unif (Coins ρ)) fun u => Φ' (f y u) (markW (bare A c) i) := by
        refine mean_mono _ fun y hy => mean_mono _ fun u _ => ?_
        obtain ⟨im, pos⟩ := cosets_mem (ok.bound i x hx).2 hy
        have := H (f y u) (mark (put c i y) i (f y u)) ((ok.put (ok.bound i x hx).1 pos).mark (by simp [put]) _)
        rw [right_open (c := mark (put c i y) i _) np, left, mean_map] at this
        refine le_trans (le_of_eq ?_) (this.trans (le_of_eq (congrArg _ ?_)))
        · rw [show (fun j => cosets A (imgs A (xs (mark (put c i y) i (f y u)) j))) = _ from cosets_put y, im, ← xi, update_eq_self]
          refine mean_congr _ fun X _ => congrArg _ ?_
          refine congrArg (fun z => { mark c i (f y u) with x := z }) (funext fun j => ?_)
          change (if Open c j then _ else _) = _
          by_cases e : j = i
          · subst e; rw [if_pos op, update_self, if_neg fun k => by simpa [mark] using k.2.1]; simp [mark, put]
          · rw [update_of_ne e]; exact if_congr (by simp [Open, mark, put, update_of_ne e]) rfl (update_of_ne e ..).symm
        · have w : (bare A (put c i y)).w = (bare A c).w := by
            rw [bare_put, im]; exact update_eq_self_iff.2 (by simp [bare, hx])
          show (⟨c.S, c.mu, (bare A (put c i y)).w, none, c.picks.isNone, (bare A (mark (put c i y) i _)).signed⟩ : Content ρ W) = _
          rw [w, signed_mark, np]; rfl
    _ = _ := by
        rw [unif_each ρ.K, cosets, ← mean_each_two _ (fun _ _ => unif (Fin 64 → B 8))
          (fun k y u => (ch k).any fun ch => acceptCut ρ ch N y u) fun f => Φ' f (markW (bare A c) i)]
        refine congrArg (mean · _) (congrArg _ (funext fun k => ?_))
        rcases ch k with _ | a
        · exact pmf_ext fun G => by simp
        · simp only [Option.any_some, Option.elim, flag, if_true]; rfl
def shown (sh : Fin ρ.n → Option (Pieces ρ W)) (c : Box ρ W) (p : Fin ρ.K → Option Pick) (f : Fin ρ.K → Bool) (k : Fin ρ.K) :
    Option Pick × Bool × Option (Vec 7 Fq) := (p k, f k, if c.Released k then ((p k).map (·.c)).map fun ch =>
      ∑ j ∈ c.honest, value ρ ch ((c.x j).elim 0 (· k)) (shareAt sh c j) else none)
def shownW (c : Content ρ W) (p : Fin ρ.K → Plan) (i : Fin ρ.n) (k : Fin ρ.K) : Option Pick × Bool × Option (Vec 7 Fq) :=
  ((p k).1, (p k).2.1.getD (c.rank i) false, if c.Released k then (p k).2.2 else none)
theorem released_view {p} (hp : c.picks = some p) (U) (k) {y} (hy : p k = some y) : (view A sh c U).Released k ↔ c.Released k := by
  have e : (view A sh c U).Released k ↔ (∀ j ∈ c.honest, (c.flags j).isSome) ∧ ∀ j ∈ c.honest, flagAt sh c U k y.c j := by
    rw [← all_member (P := fun j => flagAt sh c U k y.c j)]
    refine and_congr ⟨fun h j hj => (mem_signed (A := A)).1 (h hj), fun h j hj => (mem_signed (A := A)).2 (h j hj)⟩ ?_
    simp [view, hp, planOf, hy]
  rw [e]
  refine ⟨fun ⟨a, b⟩ j hj => ?_, fun h => ⟨fun j hj => ?_, fun j hj => ?_⟩⟩
  · obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1 (a j hj)
    exact ⟨g, hg, by simpa [flagAt, hg] using b j hj⟩
  · obtain ⟨g, hg, -⟩ := h j hj; rw [show c.flags j = some g from hg]; rfl
  · obtain ⟨g, hg, t⟩ := h j hj; simpa [flagAt, show c.flags j = some g from hg] using t
theorem planOf_congr {h : ℕ} {p : Option Pick} {f f' : Challenge → Fin h → Bool} {x N : Fin h → Pair} (e : ∀ y, p = some y → f y.c = f' y.c) :
    planOf ρ p f x N = planOf ρ p f' x N := by
  rcases p with _ | y
  · rfl
  · simp only [planOf, Option.elim, e y rfl]
theorem sign_done (ok : Ok c) {p} (hp : c.picks = some p) (nf : c.flags i = none) {x} (hx : c.x i = some x)
    (Φ : (Fin ρ.K → Option Pick × Bool × Option (Vec 7 Fq)) → Box ρ W → ℝ≥0∞)
    (Φ' : (Fin ρ.K → Option Pick × Bool × Option (Vec 7 Fq)) → Content ρ W → ℝ≥0∞)
    (H : ∀ r c', Ok c' → mean (left A c') (Φ r) ≤ mean (right A sh c') (Φ' r)) :
    let f (u : Coins ρ) (k) := ((p k).map (·.c)).any fun ch => acceptCut ρ ch (shareAt sh c i) (x k) (u k)
    mean (unif (Coins ρ)) (fun u => Φ (shown sh (mark c i (f u)) p (f u)) (mark c i (f u))) ≤
    mean (right A sh c) fun b => Φ' (shownW (markW b i) (b.plan.getD fun _ => (none, [], none)) i) (markW b i) := by
  intro f
  rw [right, mean_map, mean_each_update _ i]
  refine mean_mono _ fun u _ => ?_
  have := H (shown sh (mark c i (f u)) p (f u)) (mark c i (f u)) (ok.mark (by simp [hx]) _)
  rw [left_done (by simp [mark, hp]), right, mean_map] at this
  refine this.trans (le_of_eq (mean_congr _ fun U _ => ?_))
  have fl (k y) (hy : p k = some y) (j) : flagAt sh c (update U i u) k y.c j = flagAt sh (mark c i (f u)) U k y.c j := by
    by_cases e : j = i
    · subst e; simp [flagAt, mark, nf, f, hy, xs, hx]
    · simp only [flagAt, mark, update_of_ne e]; rfl
  have pl : (view A sh c (update U i u)).plan = (view A sh (mark c i (f u)) U).plan := by
    refine (congrArg (Option.map _) hp).trans (Eq.trans ?_ (congrArg (Option.map _) hp).symm)
    exact congrArg some (funext fun k => planOf_congr fun y hy => funext fun r => fl k y hy (member c r))
  have e : markW (view A sh c (update U i u)) i = view A sh (mark c i (f u)) U := by
    show (⟨c.S, c.mu, (bare A c).w, (view A sh c _).plan, (view A sh c _).plan.isNone, insert i (bare A c).signed⟩ : Content ρ W) =
      ⟨c.S, c.mu, (bare A c).w, (view A sh (mark c i _) U).plan, c.picks.isNone, (bare A (mark c i _)).signed⟩
    rw [signed_mark, ← pl]; simp [view]
  rw [e, pl]
  congr 1; funext k
  have hp' : (mark c i (f u)).picks = some p := hp
  obtain ⟨lt, rk⟩ := rank_member (ok.bound i x hx).1
  rcases hy : p k with _ | y
  · simp [shown, shownW, view, hp', planOf, hy, f]
  · have rel := released_view (A := A) (sh := sh) hp' U k hy
    simp only [shown, shownW, rel]
    simp only [view, hp', Option.map_some, Option.getD_some, planOf, hy, Option.elim]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · have : (List.ofFn fun r => flagAt sh (mark c i (f u)) U k y.c (member c r))[#(c.honest.filter (· < i))]? =
          some (flagAt sh (mark c i (f u)) U k y.c i) := by
        rw [List.getElem?_ofFn, dif_pos lt]; exact congrArg (fun j => some (flagAt sh _ U k y.c j)) rk
      exact ((congrArg (Option.getD · false) this).trans (by simp [flagAt, mark])).symm
    · dsimp only; split_ifs with a b
      · refine congrArg some (Eq.symm ?_)
        rw [sum_member (c := mark c i (f u)) fun j => xs _ j k, sum_member (c := mark c i (f u)) (shareAt sh _), value_sum]
        refine sum_congr rfl fun j _ => ?_
        unfold xs; rcases (mark c i (f u)).x j with _ | z <;> rfl
      · refine (b ((all_member (c := mark c i (f u)) (P := fun j => flagAt sh (mark c i (f u)) U k y.c j)).2 fun j hj => ?_)).elim
        obtain ⟨g, hg, t⟩ := a j hj; simpa [flagAt, show (mark c i (f u)).flags j = some g from hg] using t
      · rfl
end Rime.Mldsa87.MaskedForm.Core.Late

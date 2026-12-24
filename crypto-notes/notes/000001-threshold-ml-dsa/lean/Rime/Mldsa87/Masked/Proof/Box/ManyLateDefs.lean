import Rime.Mldsa87.Masked.Proof.Box.LoopBase
import Rime.Mldsa87.Masked.Proof.Box.ManyLateBase
import Rime.Mldsa87.Masked.Proof.Box.ManySpec
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Core.Late
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Mldsa87.MaskedForm.Core.Many
open Rime.Mldsa87.Constants (wide onCoset)
open Rime.Mldsa87.MaskedForm.Constants (flagLaw acceptCut)
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} (A : Mat) (sh : Fin ρ.n → Option (Pieces ρ W))
abbrev Box (ρ : Row) (W : World ρ.n) := Sums.Content ρ W
abbrev Coins (ρ : Row) := Fin ρ.K → Fin 64 → B 8
abbrev Plan := Option Pick × List Bool × Option (Vec 7 Fq)
abbrev law (ρ : Row) : PMF Pair := wide 1 ρ.V 0
def xs (c : Box ρ W) (j : Fin ρ.n) : Fin ρ.K → Pair := (c.x j).getD 0
def imgs (x : Fin ρ.K → Pair) : Fin ρ.K → Vec 8 Fq := fun k => image A (x k)
def cosets (w : Fin ρ.K → Vec 8 Fq) : PMF (Fin ρ.K → Pair) := each ρ.K fun k => onCoset A (law ρ) (w k)
def Open (c : Box ρ W) (j : Fin ρ.n) : Prop := c.picks = none ∧ c.flags j = none ∧ (c.x j).isSome
def again (c : Box ρ W) (X : Fin ρ.n → Fin ρ.K → Pair) : Box ρ W := { c with x := fun j => if Open c j then some (X j) else c.x j }
def left (c : Box ρ W) : PMF (Box ρ W) := (each ρ.n fun j => cosets A (imgs A (xs c j))).map (again c)
def shareAt (c : Box ρ W) (j : Fin ρ.n) : Pair := shareOf ((sh j).getD 0) j c.S
def member (c : Box ρ W) : Fin #c.honest ↪o Fin ρ.n := c.honest.orderEmbOfFin rfl
def value (ρ : Row) (ch : Challenge) (x N : Pair) : Vec 7 Fq := modq x.1 + scale ch ((ρ.L : Fq)⁻¹ • modq N.1)
def planOf (ρ : Row) {h : ℕ} (p : Option Pick) (f : Challenge → Fin h → Bool) (x N : Fin h → Pair) : Plan := p.elim (none, [], none) fun y =>
  (some y, List.ofFn (f y.c), if ∀ r, f y.c r then some (value ρ y.c (∑ r, x r) (∑ r, N r)) else none)
def flagAt (c : Box ρ W) (U : Fin ρ.n → Coins ρ) (k : Fin ρ.K) (ch : Challenge) (j : Fin ρ.n) : Bool :=
  (c.flags j).elim (acceptCut ρ ch (shareAt sh c j) (xs c j k) (U j k)) (· k)
def bare (c : Box ρ W) : Content ρ W :=
  ⟨c.S, c.mu, fun j => (c.x j).map (imgs A), none, c.spoilt, univ.filter fun j => (c.flags j).isSome⟩
def view (c : Box ρ W) (U : Fin ρ.n → Coins ρ) : Content ρ W := { bare A c with
  plan := c.picks.map fun p k => planOf ρ (p k) (fun ch r => flagAt sh c U k ch (member c r)) (fun r => xs c (member c r) k)
    fun r => shareAt sh c (member c r) }
def right (c : Box ρ W) : PMF (Content ρ W) := (each ρ.n fun _ => unif (Coins ρ)).map (view A sh c)
structure Ok (c : Box ρ W) : Prop where
  bound : ∀ j x, c.x j = some x → j ∈ c.honest ∧ ∀ k, law ρ (x k) ≠ 0
  signed : ∀ j, (c.flags j).isSome → (c.x j).isSome
  done : c.picks.isSome → ∀ j ∈ c.honest, (c.x j).isSome
  clean : c.spoilt = false → c.picks = none → ∀ j, c.flags j = none
variable {A sh} {c : Box ρ W}
theorem cosets_mem {x y : Fin ρ.K → Pair} (hx : ∀ k, law ρ (x k) ≠ 0) (hy : y ∈ (cosets A (imgs A x)).support) :
    imgs A y = imgs A x ∧ ∀ k, law ρ (y k) ≠ 0 := by
  have m (k) := mem_support_each hy k
  have e (k) : ∃ z, image A z = imgs A x k ∧ law ρ z ≠ 0 := ⟨x k, rfl, hx k⟩
  exact ⟨funext fun k => given_mem (e k) (m k), fun k z => m k (by
    rw [onCoset, Constants.given_apply (e k), z, ite_self, mul_zero])⟩
theorem again_some (X) (j) : ((again c X).x j).isSome = (c.x j).isSome := by
  unfold again; dsimp only; split_ifs with h
  · exact h.2.2.symm
  · rfl
theorem again_none (X) (j) : (again c X).x j = none ↔ c.x j = none := by
  rw [← Option.not_isSome_iff_eq_none, again_some, Option.not_isSome_iff_eq_none]
theorem again_done (h : c.picks.isSome) (X) : again c X = c := by
  have no (j : Fin ρ.n) : ¬ Open c j := fun k => by simp [k.1] at h
  simp [again, no]
theorem left_done (h : c.picks.isSome) (Φ : Box ρ W → ℝ≥0∞) : mean (left A c) Φ = Φ c := by
  simp only [left, mean_map, again_done h, mean_const]
theorem view_open (h : c.picks = none) (U) : view A sh c U = bare A c := by simp [view, bare, h]
theorem right_open (h : c.picks = none) (Φ : Content ρ W → ℝ≥0∞) : mean (right A sh c) Φ = Φ (bare A c) := by
  simp only [right, mean_map, view_open h, mean_const]
theorem again_facts (ok : Ok c) {X} (hX : X ∈ (each ρ.n fun j => cosets A (imgs A (xs c j))).support) :
    Ok (again c X) ∧ bare A (again c X) = bare A c := by
  have at' (j x) (h : c.x j = some x) : imgs A (X j) = imgs A x ∧ ∀ k, law ρ (X j k) ≠ 0 :=
    cosets_mem (ok.bound j x h).2 (by simpa only [xs, h, Option.getD_some] using mem_support_each hX j)
  refine ⟨⟨fun j x h => ?_, fun j h => (again_some X j).trans (ok.signed j h), fun h j hj => (again_some X j).trans (ok.done h j hj),
    ok.clean⟩, ?_⟩
  · simp only [again] at h; split_ifs at h with o
    · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 o.2.2
      cases h; exact ⟨(ok.bound j y hy).1, (at' j y hy).2⟩
    · exact ok.bound j x h
  · simp only [bare, again]; congr 1; funext j; split_ifs with o
    · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 o.2.2
      rw [hy, Option.map_some, Option.map_some, (at' j y hy).1]
    · rfl
theorem pmf_ext {β : Type} {p q : PMF β} (h : ∀ G, mean p G = mean q G) : p = q := PMF.ext fun b => by
  have := h fun x => if x = b then 1 else 0
  simpa [mean] using this
theorem plan_law {h : ℕ} (p : Option Pick) (N : Fin h → Pair) (w : Fin h → Vec 8 Fq) :
    ((each h fun r => onCoset A (law ρ) (w r)).bind fun x => (each h fun _ => unif (Fin 64 → B 8)).map fun u =>
      planOf ρ p (fun ch r => acceptCut ρ ch (N r) (x r) (u r)) x N) =
    p.elim (pure (none, [], none)) fun y => (some y, ·) <$> planLaw (ρ := ρ) .real A y.c N w := by
  refine pmf_ext fun G => ?_
  rcases p with _ | y
  · simp [planOf]
  have := mean_flags (fun r => onCoset A (law ρ) (w r)) (fun r => flagLaw ρ y.c (N r))
    fun f o => G (some y, List.ofFn f, o.map fun x => value ρ y.c (∑ r, x r) (∑ r, N r))
  simp only [flagLaw, each_pmf_map, mean_map] at this
  simp only [mean_bind, mean_map, planOf, Option.elim, planLaw, mean_bind', mean_map', flag, if_true, sumLaw]
  refine Eq.trans (mean_congr _ fun x _ => mean_congr _ fun u _ => ?_) (this.trans (mean_congr _ fun f _ => ?_))
  · split_ifs <;> rfl
  · split_ifs
    · simp only [mean_map', mean_map]; rfl
    · simp
theorem rank_member {H : Finset (Fin ρ.n)} {i : Fin ρ.n} (hi : i ∈ H) :
    ∃ k : #(H.filter (· < i)) < #H, H.orderEmbOfFin rfl ⟨_, k⟩ = i := by
  obtain ⟨r, rfl⟩ : i ∈ Set.range (H.orderEmbOfFin rfl) := by rw [range_orderEmbOfFin]; exact hi
  have : H.filter (· < H.orderEmbOfFin rfl r) = (Iio r).map (H.orderEmbOfFin rfl).toEmbedding := by
    ext j; simp only [mem_filter, mem_map, mem_Iio]
    refine ⟨fun ⟨h, l⟩ => ?_, fun ⟨a, l, e⟩ => e ▸ ⟨orderEmbOfFin_mem _ _ _, (H.orderEmbOfFin rfl).strictMono l⟩⟩
    obtain ⟨a, rfl⟩ : j ∈ Set.range (H.orderEmbOfFin rfl) := by rw [range_orderEmbOfFin]; exact h
    exact ⟨a, (H.orderEmbOfFin rfl).lt_iff_lt.1 l, rfl⟩
  have e : #(H.filter (· < H.orderEmbOfFin rfl r)) = r := by rw [this, card_map, Fin.card_Iio]
  exact ⟨e ▸ r.2, congrArg _ (Fin.ext e)⟩
theorem all_member {P : Fin ρ.n → Prop} : (∀ r, P (member c r)) ↔ ∀ j ∈ c.honest, P j :=
  ⟨fun h j hj => by obtain ⟨k, e⟩ := rank_member hj; exact e ▸ h ⟨_, k⟩, fun h r => h _ (orderEmbOfFin_mem _ _ _)⟩
theorem sum_member {β : Type} [AddCommMonoid β] (f : Fin ρ.n → β) : ∑ r, f (member c r) = ∑ j ∈ c.honest, f j :=
  sum_bij (fun r _ => member c r) (fun _ _ => orderEmbOfFin_mem _ _ _) (fun _ _ _ _ h => (member c).injective h)
    (fun j hj => by obtain ⟨k, e⟩ := rank_member hj; exact ⟨⟨_, k⟩, mem_univ _, e⟩) fun _ _ => rfl
theorem value_sum {ι : Type} (s : Finset ι) (ch : Challenge) (x N : ι → Pair) :
    value ρ ch (∑ j ∈ s, x j) (∑ j ∈ s, N j) = ∑ j ∈ s, value ρ ch (x j) (N j) := by
  induction s using Finset.induction_on with
  | empty => funext i; simp [value, modq, scale, ringMul]
  | insert a s h ih =>
    rw [sum_insert h, sum_insert h, sum_insert h, ← ih]
    have m (u v : Vec 7 ℤ) : modq (u + v) = modq u + modq v := by funext i; simp [modq]
    simp only [value, Prod.fst_add, m, smul_add, scale_add]; abel
end Rime.Mldsa87.MaskedForm.Core.Late

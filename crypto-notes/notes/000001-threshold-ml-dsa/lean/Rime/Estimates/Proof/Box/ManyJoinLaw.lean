import Rime.Estimates.Proof.Box.Many
import Rime.Estimates.Proof.Box.ManyJoinShift
open Common
noncomputable section
namespace Rime.Estimates.Rest.Core.Join
open Classical Function Shared.Games Shared.GamesRime Common Finset
open Rime.Constants (Table onCoset coin wide centre)
open scoped ENNReal
variable {α β : Type}
theorem each_unif {n : ℕ} [Fintype α] [Nonempty α] : (each n fun _ => unif α) = unif (Fin n → α) := by
  ext v; rw [each_apply]
  simp [PMF.uniformOfFintype_apply, ENNReal.inv_pow]
theorem mean_each_map {n : ℕ} (p : Fin n → PMF α) (f : Fin n → α → β) (h : (Fin n → β) → ℝ≥0∞) :
    mean (each n fun m => (p m).map (f m)) h = mean (each n p) fun a => h fun m => f m (a m) := by
  induction n with
  | zero =>
    show mean (PMF.pure _) h = mean (PMF.pure _) _
    simp only [mean_pure]; exact congrArg h (Subsingleton.elim _ _)
  | succ n ih =>
    simp only [mean_each_succ, mean_map, ih]
    refine congrArg _ (funext fun a => congrArg _ (funext fun v => congrArg h ?_))
    funext m; refine Fin.cases rfl (fun j => rfl) m
abbrev Plan := Option Pick × List Bool × Option (Vec 5 Fq)
variable {F : Frame} {A : Mat} {g : Table} {star key : Vec 6 Fq}
def Drawn.plan (d : Drawn) (D : ℕ) (e : Pair) : Plan :=
  (d.pick, if d.pick.isSome then d.coins else [], d.pick.bind fun y => d.Z.map (release D y.c e))
def planOf (F : Frame) (A : Mat) (star : Vec 6 Fq) (a : Try F.t) (w : Vec 6 Fq) (p : Option Pick) : PMF Plan :=
  p.elim (pure (none, [], none)) fun p => (each a.h fun _ => coin (1 / a.M)).bind fun c =>
    (sumOf F A star a w (some p) ((List.ofFn c).all id)).map fun Z => (some p, List.ofFn c, Z.map (release a.D p.c a.e))
theorem drawLaw_plan (a : Try F.t) : (drawLaw F A g star key a).map (fun d => (d.w, d.o, d.plan a.D a.e)) =
    (unif (Vec 6 Fq)).bind fun w => ((unif (Fin 8 → Out)).bind fun o =>
      (planOf F A star a w (pickOn g F.hidden key a.mu (a.cells F A w) o)).map (o, ·)).map (w, ·) := by
  refine ext_mean fun h => ?_
  simp only [drawLaw, mean_bind, mean_map]
  refine (mean_comm ..).trans (congrArg _ (funext fun w => (mean_comm ..).trans (congrArg _ (funext fun o => ?_))))
  generalize pickOn _ _ _ _ _ _ = p
  rcases p with _ | p
  · simp [planOf, sumOf, Drawn.plan]
  · simp [planOf, Drawn.plan]
theorem mean_completion {K : ℕ} (a : Fin K → Try F.t) (h : (Fin K → Vec 6 Fq) → (Fin K → Fin 8 → Out) → (Fin K → Plan) → ℝ≥0∞) :
    mean (each K fun _ => unif (Vec 6 Fq)) (fun w => mean (unif (Fin K → Fin 8 → Out)) fun o =>
      mean (each K fun k => planOf F A star (a k) (w k) (pickOn g F.hidden key (a k).mu ((a k).cells F A (w k)) (o k))) (h w o)) =
    mean (each K fun k => drawLaw F A g star key (a k)) fun d =>
      h (fun k => (d k).w) (fun k => (d k).o) fun k => (d k).plan (a k).D (a k).e := by
  have e := mean_each_map (fun k => drawLaw F A g star key (a k)) (fun k d => (d.w, d.o, d.plan (a k).D (a k).e))
    fun r => h (fun k => (r k).1) (fun k => (r k).2.1) fun k => (r k).2.2
  simp only [drawLaw_plan] at e
  rw [← e, mean_each_pair]
  refine congrArg _ (funext fun w => ?_)
  rw [mean_each_pair, each_unif]
theorem planLaw_peeled {ρ : Row} (hV : ρ.V ≠ 0) (hD : (ρ.L : Fq) ≠ 0) (s : Pair) (p : Pick) {h : ℕ} (hh : 1 ≤ h) (N : Fin h → Pair)
    (v : Fin h → Vec 6 Fq) (mu : Dig) (off : Wrap F.t) (e : Pair) (w w₀ : Vec 6 Fq) (hN : ∑ i, N i = ρ.L • scaled s + e)
    (hv : ∑ i, v i = w + w₀) : (fun x => (some p, x)) <$> Many.planLaw (ρ := ρ) .peeled A p.c N v =
    planOf F A (Common.image A s) ⟨mu, off, h, ρ.V, ρ.L, rowM ρ, e, 0, w₀⟩ w (some p) := by
  have hD' : ρ.L ≠ 0 := fun z => hD (by rw [z, Nat.cast_zero])
  refine ext_mean fun φ => ?_
  simp only [Many.planLaw, Many.flag, planOf, reduceCtorEq, if_false, mean_map', mean_bind', Option.elim_some, mean_bind, mean_map]
  refine congrArg _ (funext fun f => ?_)
  by_cases c : ∀ i, f i
  · have c' : (List.ofFn f).all id = true := by simpa using c
    rw [if_pos c, c']
    simp only [sumOf, Many.sumLaw, Try.law, Try.target, mean_map', mean_map, centre_sum, hN, hv, add_zero, Option.map_some]
    rw [← centre_split hD' p.c s e, ← image_scale, ← add_assoc, ← onCoset_shift hh hV, mean_map]
    refine congrArg _ (funext fun x => ?_)
    rw [← release_split hD]; rfl
  · have c' : (List.ofFn f).all id = false := by simpa using c
    rw [if_neg c, c']; simp [sumOf]

open Rime.Estimates.Rest.Core.Many
variable {ρ : Row} {W : World ρ.n} {C' : PieceSet (Masked.setting ρ W)}
theorem rank_member (c : Content ρ W) (j : Fin #c.honest) : c.rank (c.member j) = j := by
  have : c.honest.filter (· < c.member j) = (Iio j).map c.member.toEmbedding := by
    ext x
    simp only [mem_filter, mem_map, mem_Iio, RelEmbedding.coe_toEmbedding]
    refine ⟨fun ⟨a, b⟩ => ?_, fun ⟨i, a, b⟩ => b ▸ ⟨orderEmbOfFin_mem _ _ _, c.member.lt_iff_lt.2 a⟩⟩
    obtain ⟨i, rfl⟩ : x ∈ Set.range c.member := by rw [Content.member, range_orderEmbOfFin]; exact a
    exact ⟨i, c.member.lt_iff_lt.1 b, rfl⟩
  rw [Content.rank, this, card_map, Fin.card_Iio]
theorem member_of (c : Content ρ W) {i} (hi : i ∈ c.honest) : ∃ j, c.member j = i := by
  have : i ∈ Set.range c.member := by rw [Content.member, range_orderEmbOfFin]; exact hi
  exact this
theorem sum_member {M : Type} [AddCommMonoid M] (c : Content ρ W) (f : Fin ρ.n → M) : ∑ j, f (c.member j) = ∑ i ∈ c.honest, f i :=
  sum_bij (fun j _ => c.member j) (fun _ _ => orderEmbOfFin_mem _ _ _) (fun _ _ _ _ h => c.member.injective h)
    (fun _ hi => let ⟨j, e⟩ := member_of c hi; ⟨j, mem_univ _, e⟩) fun _ _ => rfl
theorem seen_all {c : Content ρ W} (h : c.signed ⊆ c.honest) :
    (∀ r < #c.honest, r ∈ c.signed.image c.rank) ↔ c.honest ⊆ c.signed := by
  refine ⟨fun a i hi => ?_, fun a r hr => mem_image.2 ⟨_, a (orderEmbOfFin_mem _ rfl ⟨r, hr⟩), rank_member c ⟨r, hr⟩⟩⟩
  obtain ⟨j, rfl⟩ := member_of c hi
  obtain ⟨i', hi', e⟩ := mem_image.1 (a j j.2)
  obtain ⟨j', rfl⟩ := member_of c (h hi')
  rwa [← show j' = j from Fin.ext ((rank_member c j').symm.trans e)]
def fill (C' : PieceSet (Masked.setting ρ W)) (s : Pair) (i : Fin ρ.n) (E : Pieces ρ W) : Pieces ρ W := if i ∈ C'.1 then E else update E C' s
theorem share_fill (s : Pair) (i : Fin ρ.n) (E : Pieces ρ W) (S : SignerSet (Masked.setting ρ W)) :
    shareOf (fill C' s i E) i S = (if i ∉ C'.1 then ρ.L / #(S.1 \ C'.1) else 0) • scaled s + shareOf (update E C' 0) i S := by
  have z : scaled 0 = 0 := by ext i <;> simp [scaled]
  have c (v) : update E (.part C') v (.centre S) = E (.centre S) := update_of_ne (by simp) ..
  simp only [shareOf, Rime.shareOf, ← add_sum_erase _ _ (mem_univ C'), update_self, z, smul_zero, zero_add, c, ← add_sub_assoc]
  congr 1
  · congr 1
    · unfold fill; split_ifs <;> simp
    · refine sum_congr rfl fun C hC => ?_
      have n : Slot.part C ≠ .part C' := fun e => ne_of_mem_erase hC (Slot.part.inj e)
      unfold fill; split_ifs <;> simp [update_of_ne n]
  · unfold fill; split_ifs <;> simp only [c]
theorem sum_shares (ht : 1 ≤ ρ.t) (hC : W.C ⊆ C'.1) (hw : ∀ k, 1 ≤ k → k ≤ min ρ.t (ρ.n - ρ.t + 1) → k ∣ ρ.L) (s : Pair)
    (c : Content ρ W) {E : Fin ρ.n → Option (Pieces ρ W)} (hE : ∀ i ∈ c.honest, (E i).isSome) :
    ∑ j, shareOf (((E (c.member j)).map (fill C' s (c.member j))).getD 0) (c.member j) c.S = ρ.L • scaled s + rest C' c E := by
  have e : ∀ i ∈ c.honest, shareOf (((E i).map (fill C' s i)).getD 0) i c.S =
      (if i ∉ C'.1 then ρ.L / #(c.S.1 \ C'.1) else 0) • scaled s + shareOf (update ((E i).getD 0) C' 0) i c.S := fun i hi => by
    obtain ⟨x, e⟩ := Option.isSome_iff_exists.1 (hE i hi)
    rw [e, Option.map_some, Option.getD_some, share_fill, Option.getD_some]
  rw [sum_member c fun i => shareOf (((E i).map (fill C' s i)).getD 0) i c.S, rest, sum_congr rfl e, sum_add_distrib, ← sum_smul]
  congr 2
  have a : c.honest.filter (· ∉ C'.1) = c.S.1 \ C'.1 := by
    ext i; simp only [Content.honest, mem_filter, mem_sdiff]; exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun x => h.2 (hC x)⟩, h.2⟩⟩
  rw [← sum_filter, a, sum_const, smul_eq_mul]
  have hS : #c.S.1 = ρ.t := c.S.2
  have hC' : #C'.1 = ρ.t - 1 := C'.2
  have l₁ := le_card_sdiff C'.1 c.S.1
  have l₂ := card_le_card (sdiff_subset (s := c.S.1) (t := C'.1))
  have l₃ := card_le_card (sdiff_subset_sdiff (subset_univ c.S.1) (subset_refl C'.1))
  have l₄ := card_le_univ c.S.1
  rw [card_univ_sdiff, Fintype.card_fin] at l₃
  rw [Fintype.card_fin] at l₄
  exact Nat.mul_div_cancel' (hw _ (by omega) (le_min (by omega) (by change _ ≤ ρ.n - ρ.t + 1; change _ ≤ ρ.n - _ at l₃; change _ ≤ ρ.n at l₄; omega)))
end Rime.Estimates.Rest.Core.Join

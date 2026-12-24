import Refine.Pingo.Proof.Rests.Poly
import Refine.Pingo.Proof.Rests.Held
/-! # A pass gives the model's rests -/
noncomputable section
namespace Refine.Pingo.Rs
open Aeneas Aeneas.Std Aeneas.Std.WP Rust Classical pingo Result
open Common (Bytes Dig Fq Pair)
open _root_.Pingo
open Finset

open Coin (Row)
open Rime.Lemmas.Sampler (bound)
theorem sum_list {α M : Type} [Inhabited α] [AddCommMonoid M] (l : List α) (F : α → M) : ∑ a ∈ range l.length, F l[a]! = (l.map F).sum := by
  rw [sum_range, ← Fin.sum_univ_fun_getElem]; exact sum_congr rfl fun a _ => by rw [getElem!_pos l a.val a.2]
variable {ρ : Row} (k : Keyed ρ) (h : ρ ∈ Coin.rows.take 10)
/-- 2^20 times the rest, before its rounding. -/
def yAt (A : Finset (Fin ρ.N)) (j t : ℕ) : ℤ := 2 ^ 20 * co j t (k.draw.share k.i A) - Ramp.scale ρ * co j t (k.draw.acc k.i A)
theorem rest_y (A) (j : Fin 11) (t : Fin 256) : restOf (yAt k A j t) = k.draw.rest k.i A j t := by
  rw [restOf, yAt, co_fin, co_fin, Ramp.Draw.rest]; omega
theorem count_le (i : Fin ρ.N) (e : ℕ) : #{V : Sets ρ.N e | i ∉ V.1} ≤ (ρ.N - 1).choose e := by
  have : #(univ.erase i) = ρ.N - 1 := by simp
  rw [← this, ← card_powersetCard]
  exact card_le_card_of_injOn (·.1) (fun V hV => by
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq, mem_coe, mem_powersetCard] at hV ⊢
    exact ⟨fun x hx => mem_erase.2 ⟨fun e => hV (e ▸ hx), mem_univ _⟩, V.2⟩) fun _ _ _ _ e => Subtype.ext e
include h
theorem held_count : 0 < k.held.length ∧ k.held.length < 2 ^ 21 := by
  have t : ∀ ρ ∈ Coin.rows.take 10, (ρ.N - 1).choose (ρ.active - 1) < 2 ^ 21 := by decide +kernel
  have z := Rp.sizes_of ρ h
  have e := sum_held k h fun _ => 1
  simp only [List.map_const', List.sum_replicate, smul_eq_mul, mul_one, sum_const] at e
  obtain ⟨U, u1, u2⟩ := exists_subset_card_eq (s := univ.erase k.i) (n := ρ.active - 1) (by simp; omega)
  exact ⟨List.length_pos_of_mem ((mem_held k h).2 ⟨⟨U, u2⟩, fun c => notMem_erase _ _ (u1 c), rfl⟩), e ▸ (count_le k.i _).trans_lt (t ρ h)⟩
theorem draw_le (j t : ℕ) : (∀ V, |co j t (k.draw.piece V)| ≤ max (bound (rampOf ρ).piece.1 1) (bound (rampOf ρ).piece.2 1)) ∧
    ∀ G, |co j t (k.draw.noise G)| ≤ max (bound (rampOf ρ).noise.1 1) (bound (rampOf ρ).noise.2 1) := by
  obtain ⟨f1, f2, -⟩ := Rp.draws_of ρ h
  have t0 : ∀ ρ ∈ Coin.rows.take 10, 0 ≤ bound (rampOf ρ).piece.1 1 ∧ 0 ≤ bound (rampOf ρ).noise.1 1 := by decide +kernel
  have key {v : ℕ × ℕ} (a : Gauss.Allowed (v.1, 1)) (b : Gauss.Allowed (v.2, 1)) (z : 0 ≤ bound v.1 1) (l s r) :
      |co j t ((k.sample v l s r).getD 0)| ≤ max (bound v.1 1) (bound v.2 1) := by
    rcases e : k.sample v l s r with _ | x
    · simpa using .inl z
    · show |dite _ _ _| ≤ _
      split
      exacts [Sto.sample_le a b e _ _, by simpa using .inl z]
  refine ⟨fun V => ?_, fun G => ?_⟩
  · simp only [Keyed.draw, Keyed.piece]; exact key f1.1 f1.2.1 (t0 ρ h).1 _ _ _
  · rw [noise_eq, Keyed.noise]; exact key f2.1 f2.2.1 (t0 ρ h).2 _ _ _
variable (A : Finset (Fin ρ.N)) (hA : #A = ρ.active) (hi : k.i ∈ A)
include hA hi
theorem y_sum (j t : ℕ) : yAt k A j t = ∑ V with k.i ∉ V.1, onPiece ρ #(Aᶜ ∩ V.1ᶜ.erase k.i) * co j t (k.draw.piece V) +
    ∑ G with k.i ∈ G.1, onNoise ρ #(Aᶜ ∩ G.1.erase k.i) * co j t (k.draw.noise G) := by
  have cut (U : Finset (Fin ρ.N)) : #(Aᶜ ∩ U.erase k.i) + #(U ∩ A) = #U := by
    rw [inter_erase, erase_eq_of_notMem (by simp [hi]), inter_comm, ← sdiff_eq_inter_compl, card_sdiff_add_card_inter]
  simp only [yAt, Ramp.Draw.share, Ramp.Draw.acc, map_add, map_sum, map_nsmul]
  simp only [nsmul_eq_mul, mul_add, mul_sum, ← sub_sub, ← sum_sub_distrib]
  rw [sub_eq_add_neg, ← sum_neg_distrib]
  refine congrArg₂ _ (sum_congr rfl fun V hV => ?_) (sum_congr rfl fun G hG => ?_)
  · have c := cut V.1ᶜ
    rw [(holders_iff h _).2 ⟨V, rfl⟩, inter_comm V.1ᶜ, ← sdiff_eq_inter_compl] at c
    have := card_le_card (sdiff_subset (s := A) (t := V.1))
    rw [onPiece, show Ramp.holders ρ - #(Aᶜ ∩ V.1ᶜ.erase k.i) = #(A \ V.1) by omega, if_pos (by omega)]; ring
  · have c := cut G.1
    have := card_pos.2 ⟨_, mem_inter.2 ⟨(mem_filter.1 hG).2, hi⟩⟩
    rw [G.2] at c
    rw [onNoise, show (rampOf ρ).s - 1 - #(Aᶜ ∩ G.1.erase k.i) = #(G.1 ∩ A) - 1 by omega]; ring
theorem y_le (j t : ℕ) : |yAt k A j t| < 2 ^ 63 - 2 ^ 20 := by
  have tb : ∀ ρ ∈ Coin.rows.take 10, let K := rampOf ρ; let W : ℤ := Ramp.scale ρ * 2 ^ 20
      (∀ j < 10, |onPiece ρ j| ≤ W ∨ Ramp.holders ρ ≤ j) ∧ (∀ j < 4, |onNoise ρ j| ≤ W) ∧
      ((ρ.N - 1).choose (ρ.active - 1) : ℤ) * (W * max (bound K.piece.1 1) (bound K.piece.2 1)) +
        ρ.N.choose K.s * (W * max (bound K.noise.1 1) (bound K.noise.2 1)) < 2 ^ 63 - 2 ^ 20 := by decide +kernel
  obtain ⟨t1, t2, t3⟩ := tb ρ h
  obtain ⟨d1, d2⟩ := draw_le k h j t
  have z := Rp.sizes_of ρ h
  rw [y_sum k h A hA hi]
  refine lt_of_le_of_lt ((abs_add_le _ _).trans (add_le_add ?_ ?_)) t3
  · refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (Ramp.scale ρ * 2 ^ 20 *
      max (bound (rampOf ρ).piece.1 1) (bound (rampOf ρ).piece.2 1)) fun V hV => ?_).trans ?_)
    rotate_left
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Int.ofNat_le.2 (count_le k.i _)) (mul_nonneg (by positivity) ((abs_nonneg _).trans (d1 ⟨A.erase k.i, by simp [hi, hA]⟩)))
    · have c := card_le_card (inter_subset_right (s₁ := Aᶜ) (s₂ := V.1ᶜ.erase k.i))
      rw [card_erase_of_mem (mem_compl.2 (mem_filter.1 hV).2), (holders_iff h _).2 ⟨V, rfl⟩] at c
      rw [abs_mul]
      exact mul_le_mul ((t1 _ (by omega)).resolve_right (by omega)) (d1 V) (abs_nonneg _) (by positivity)
  · refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (Ramp.scale ρ * 2 ^ 20 *
      max (bound (rampOf ρ).noise.1 1) (bound (rampOf ρ).noise.2 1)) fun G hG => ?_).trans ?_)
    rotate_left
    · rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right (Int.ofNat_le.2 ((card_le_univ _).trans_eq (by simp [Fintype.card_finset_len]))) (mul_nonneg (by positivity)
        ((abs_nonneg _).trans (d2 ⟨_, (exists_subset_card_eq (s := univ) (n := (rampOf ρ).s) (by simp; unfold Ramp.holders at z; omega)).choose_spec.2⟩)))
    · have c := card_le_card (inter_subset_right (s₁ := Aᶜ) (s₂ := G.1.erase k.i))
      rw [card_erase_of_mem (mem_filter.1 hG).2, G.2] at c
      rw [abs_mul]
      exact mul_le_mul (t2 _ (by omega)) (d2 G) (abs_nonneg _) (by positivity)

omit hA hi A
def idle (a : ℕ) : Finset (Fin ρ.N) := (bits ρ.N k.held[a]!).erase k.i
theorem idle_of {a : ℕ} (ha : a < k.held.length) : ∃ V : Sets ρ.N (ρ.active - 1), k.i ∉ V.1 ∧ word V.1ᶜ = k.held[a]! ∧ idle k a = V.1ᶜ.erase k.i ∧
    #(idle k a) = Ramp.holders ρ - 1 := by
  obtain ⟨V, v1, v2⟩ := (mem_held k h).1 (Sto.bang_mem ha)
  have : idle k a = V.1ᶜ.erase k.i := by rw [idle, ← v2, bits_word]
  exact ⟨V, v1, v2, this, by rw [this, card_erase_of_mem (mem_compl.2 v1), (holders_iff h _).2 ⟨V, rfl⟩]⟩
theorem active_of {a : ℕ} (ha : a < k.held.length) : #(idle k a)ᶜ = ρ.active ∧ k.i ∈ (idle k a)ᶜ := by
  obtain ⟨V, -, -, -, c⟩ := idle_of k h ha
  have z := Rp.sizes_of ρ h
  exact ⟨by rw [card_compl, c, Fintype.card_fin, Ramp.holders]; omega, mem_compl.2 (notMem_erase _ _)⟩
theorem all_active (A : Finset (Fin ρ.N)) (hA : #A = ρ.active) (hi : k.i ∈ A) : ∃ a < k.held.length, (idle k a)ᶜ = A := by
  obtain ⟨a, ha, e⟩ := List.getElem_of_mem ((mem_held k h).2 ⟨⟨A.erase k.i, by simp [hi, hA]⟩, notMem_erase _ _, rfl⟩)
  refine ⟨a, ha, ?_⟩
  rw [idle, getElem!_pos k.held a ha, e, bits_word]
  ext p; by_cases c : p = k.i <;> simp [c, hi]
theorem placed (v : alloc.vec.Vec Usize) (hv : nats v.val = k.held.map fun x => pos (others k.i) (Ramp.holders ρ - 1) (bits ρ.N x)) :
    Placed k.i (Ramp.holders ρ - 1) k.held.length v (idle k) := by
  have lv : v.val.length = k.held.length := by simpa [nats] using congrArg List.length hv
  refine ⟨lv, fun a ha => ?_, fun a ha b hb e => ?_⟩
  · obtain ⟨V, -, -, -, c⟩ := idle_of k h ha
    have e : bits ρ.N k.held[a]! ∩ (others k.i).toFinset = idle k a := by rw [others_set, inter_erase, inter_univ, idle]
    have := congrArg (fun l : List ℕ => l[a]?) hv
    simp only [nats, List.getElem?_map, List.getElem?_eq_getElem ha, List.getElem?_eq_getElem (lv ▸ ha), Option.map_some, Option.some.injEq] at this
    rw [getElem!_pos v.val a (lv ▸ ha), this, ← getElem!_pos k.held a ha, ← e]
    exact tab_pos (l := others k.i) (rem_nodup _ 0) _ _ (by rw [e, c])
  · obtain ⟨V, v1, v2, v3, -⟩ := idle_of k h ha
    obtain ⟨U, u1, u2, u3, -⟩ := idle_of k h hb
    have : V.1ᶜ = U.1ᶜ := by rw [← insert_erase (mem_compl.2 v1), ← v3, e, u3, insert_erase (mem_compl.2 u1)]
    rw [this, u2, getElem!_pos k.held a ha, getElem!_pos k.held b hb] at v2
    exact ((List.Nodup.getElem_inj_iff ((lex_nodup _ _).filter _)).1 v2).symm
variable (l : Noises) (hl : NoisesAre k l.val)
include hl
theorem group_of {y} (hy : y ∈ l.val) : ∃ G : Sets ρ.N (rampOf ρ).s, k.i ∈ G.1 ∧ y.1.val = word G.1 := by
  have := List.mem_map_of_mem (f := (·.1.val)) hy
  rw [hl.1, List.mem_filter, mem_lex] at this
  obtain ⟨⟨U, u1, u2⟩, b⟩ := this
  exact ⟨⟨U, u1⟩, (Sd.testBit_word U _).1 (u2 ▸ b), u2.symm⟩
theorem fine : Fine l k.i ((rampOf ρ).s - 1) := fun y hy => by
  obtain ⟨G, g1, g2⟩ := group_of k h l hl hy
  have z := Rp.sizes_of ρ h
  exact ⟨g2 ▸ Sd.word_lt _, by rwa [g2, bits_word], by rw [g2, bits_word, G.2]; omega, (hl.2 G y hy g2).1⟩
theorem passed_eq (good : k.Good) (j : ℕ) (hj : j < 11) (o : ℕ) (ho : o + 16 ≤ 256) (a : ℕ) (ha : a < k.held.length) (u : Fin 16) :
    passed (diff (onPiece ρ ·) · 0) (diff (onNoise ρ ·) · 0) k.i (Ramp.holders ρ - 1) k.held.length (idle k) l (fun a t => pc k k.held[a]! j t) j o a u =
      yAt k (idle k a)ᶜ j (o + u.val) := by
  have lift (w : ℕ → Z) (n : ℕ) : Terms (fun a (_ : Fin 16) => diff w a 0) (fun j _ => w j) n := fun j hj => funext fun u => by
    simpa using diff_terms w n j hj
  obtain ⟨-, -, -, -, c⟩ := idle_of k h ha
  rw [passed, spread_sum _ _ (idle k) (groupAt l k.i) _ _ (lift _ (Ramp.holders ρ - 1 + 1)) (lift _ ((rampOf ρ).s - 1 + 1)) _ _ c.le
    (fun b hb => ⟨erase_subset_erase _ (subset_univ _), (idle_of k h (mem_range.1 hb)).choose_spec.2.2.2.le⟩) fun b hb => ?_]
  · rw [y_sum k h _ (active_of k h ha).1 (active_of k h ha).2, compl_compl]
    simp only [Pi.add_apply, Finset.sum_apply, Pi.mul_apply, Int.cast_add, Int.cast_sum, Int.cast_mul]
    congr 1
    · refine (sum_list k.held fun H => (onPiece ρ #(idle k a ∩ (bits ρ.N H).erase k.i) : Z) * (pc k H j (o + u.val) : ℤ)).trans ?_
      simp only [sum_held k h, bits_word, pc_word]
    · let F (w : ℕ) : Z := ∑ G : Sets ρ.N (rampOf ρ).s with word G.1 = w, (onNoise ρ #(idle k a ∩ G.1.erase k.i) : Z) * (co j (o + u.val) (k.draw.noise G) : ℤ)
      have one (G : Sets ρ.N (rampOf ρ).s) : F (word G.1) = (onNoise ρ #(idle k a ∩ G.1.erase k.i) : Z) * (co j (o + u.val) (k.draw.noise G) : ℤ) :=
        sum_eq_single_of_mem G (by simp) fun G' g ne => absurd (Subtype.ext (Sd.word_inj (mem_filter.1 g).2)) ne
      refine (sum_congr rfl fun b hb => ?_).trans ((sum_list l.val fun y => F y.1.val).trans ?_)
      · have m := Sto.bang_mem (l := l.val) (mem_range.1 hb)
        obtain ⟨G, g1, g2⟩ := group_of k h l hl m
        obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (good.2 G g1)
        rw [g2, one, groupAt, g2, bits_word, noiseAt, noise_eq, hx, Option.getD_some,
          ← held_pair ((hl.2 G _ m g2).2.2 x hx) hj (by omega)]; rfl
      · rw [show (l.val.map fun y => F y.1.val) = (l.val.map (·.1.val)).map F by simp, hl.1,
          sum_lex k.i (fun G : Sets ρ.N (rampOf ρ).s => G.1) Subtype.val_injective (fun U => ⟨fun c => ⟨⟨U, c⟩, rfl⟩, fun ⟨V, e⟩ => e ▸ V.2⟩) F]
        simp only [one]
  · obtain ⟨-, f2, f3, -⟩ := fine k h l hl _ (Sto.bang_mem (l := l.val) (mem_range.1 hb))
    rw [groupAt, card_erase_of_mem f2]; omega

end Refine.Pingo.Rs

import Aggregate.Circuit.Proof.Chi.RingInst
import Aggregate.Circuit.Proof.Chi.Row
import Aggregate.Circuit.Statement.Bits
import Aggregate.Flat.Statement.Bottom
import Aggregate.Inner.Proof.Verifier.Bot
import Aggregate.Inner.Statement.Opening
import Aggregate.Outer.Proof.WordReading.Pins
open Aggregate.Iop.Inner.Open

/-! # Product trees over any field of characteristic 2: the last two levels, and shared lemmas -/

set_option linter.unusedSectionVars false

noncomputable section
namespace Aggregate.Bottom
open Classical Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Iop Aggregate.Iop.WordReading Aggregate.Iop.StreamProof Aggregate.Iop.Inner Aggregate.Iop.Inner.Trees Aggregate.Iop.Inner.Sum Aggregate.Iop.Front Aggregate.Iop.Complete
open Aggregate.Flat (cat)
open Aggregate.Iop.Inner.Open (ext)
variable {E : Type} [Field E] [Fintype E] [CharP E 2] {κ : ℚ} {ε : ENNReal}

theorem bind_iff {A B : Type} {R : B → Prop} {q q' : A → Prot B} (h : ∀ a, Doomed ε R (q a) ↔ Doomed ε R (q' a)) :
    ∀ p : Prot A, Doomed ε R (p.bind q) ↔ Doomed ε R (p.bind q')
  | .done none => Iff.rfl
  | .done (some a) => h a
  | .send _ k => forall_congr' fun m => bind_iff h (k m)
  | .chal _ μ k => by
    show Pr μ _ ≤ ε ↔ Pr μ _ ≤ ε
    rw [show {c | ¬ Doomed ε R ((k c).bind q)} = {c | ¬ Doomed ε R ((k c).bind q')} from
      Set.ext fun c => not_congr (bind_iff h (k c))]

theorem bottom_iff (nr w : ℕ) (st : E × (ℕ → E)) {R : BotOut E → Prop} :
    Doomed ε R (bottom nr w st) ↔ Doomed ε R (bot nr w st) := by
  refine bind_iff (fun o => ?_) _
  have split : List.range (nr + w + 4) = 0 :: List.range' 1 (nr + w + 3) := by
    rw [List.range_eq_range', List.range'_succ]
  dsimp only
  nth_rw 2 [split]
  exact ⟨fun h d => doomed_check.2 fun hc m => doomed_check.1 (h (d, m)) hc,
    fun h d => doomed_check.2 fun hc => doomed_check.1 (h d.1) hc d.2⟩
theorem sound : Sound := fun E _ _ _ nr w κ data H st h3 h2 hκ h => (bottom_iff nr w st).2 (bot_sound E nr w κ data H st h3 h2 hκ h)
theorem live : Live := fun E _ _ _ nr w δ data H st h3 h2 h0 h1 h hd =>
  bot_live E nr w δ data H st h3 h2 h0 h1 h ((bottom_iff nr w st).1 hd)

theorem any_draw {A C : Type} [Fintype C] [Nonempty C] {R : A → Prop} {k : C → Prot A}
    (h : ∀ c, Doomed ε R (k c)) : Doomed ε R (draw C k) := doomed_chal_of_bad ∅ (by simp [Pr]) fun c _ => h c

theorem ext_cat (w : ℕ) (H y s : ℕ → E) : Open.ext (w + 6) H (cat 2 y s) =
    ∑ b : Fin 4, eqv 2 y b * ∑ x ∈ range (2 ^ (w + 4)), eqv (w + 4) s x * H (4 * x + b) := by
  rw [Open.ext, show w + 6 = 2 + (w + 4) by omega, sum_eqv_add, sum_comm,
    Fin.sum_univ_eq_sum_range (fun b => eqv 2 y b * ∑ x ∈ range (2 ^ (w + 4)), eqv (w + 4) s x * H (4 * x + b)) 4]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [eqv_congr (n := 2) (p' := y) fun k hk => by simp [cat, hk], eqv_congr (n := w + 4) (p' := s) fun k _ => by
    simp only [cat, if_neg (Nat.le_add_right 2 k).not_gt, Nat.add_sub_cancel_left], mul_assoc]
  rfl

theorem prod_mdeg (a : ℕ) (H₁ H₂ : ℕ → E) : MDeg 2 fun q => Open.ext a H₁ q * Open.ext a H₂ q :=
  (mdeg_of_aff (aff_ext1 a H₁)).mul (mdeg_of_aff (aff_ext1 a H₂))

theorem wSum_prod (a : ℕ) (H₁ H₂ p : ℕ → E) :
    wSum wtEq (fun q => Open.ext a H₁ q * Open.ext a H₂ q) (List.range a) p = Open.ext a (fun l => H₁ l * H₂ l) p := by
  rw [wSum_eq (Q := fun q => Open.ext a H₁ q * Open.ext a H₂ q) (List.Perm.refl _) fun q q' e => congrArg₂ (· * ·)
    (reads_of_aff (aff_ext1 a H₁) q q' e) (reads_of_aff (aff_ext1 a H₂) q q' e)]
  exact sum_congr rfl fun x hx => by rw [Open.ext, Open.ext, sum_eqv_bits (mem_range.1 hx), sum_eqv_bits (mem_range.1 hx)]

theorem split_sum (a b : ℕ) (p p' : ℕ → E) (F : ℕ → E) : ∑ x ∈ range (2 ^ (a + b)), eqv (a + b) (cat a p p') x * F x =
    ∑ h ∈ range (2 ^ b), ∑ l ∈ range (2 ^ a), eqv a p l * eqv b p' h * F (2 ^ a * h + l) := by
  rw [sum_eqv_add]
  refine sum_congr rfl fun h _ => sum_congr rfl fun l _ => ?_
  rw [eqv_congr (n := a) (p := cat a p p') (p' := p) fun k hk => if_pos hk, eqv_congr (n := b) (p' := p') fun k _ => by
    simp only [cat, if_neg (Nat.le_add_right a k).not_gt, Nat.add_sub_cancel_left]]

theorem regroup (jr hb : ℕ) (row word : ℕ → E) (G : ℕ → ℕ → E) :
    ∑ j ∈ range (2 ^ (jr + hb)), eqv (jr + hb) (cat jr (drop 4 row) word) j *
      ∑ i ∈ range (2 ^ (4 + 6)), eqv (4 + 6) (cat 4 row (drop hb word)) i * G j i =
    ∑ y ∈ range (2 ^ (4 + jr)), eqv (4 + jr) row y * ∑ j ∈ range (2 ^ (hb + 6)), eqv (hb + 6) word j *
      G (y / 16 + 2 ^ jr * (j % 2 ^ hb)) (16 * (j / 2 ^ hb) + y % 16) := by
  rw [split_sum jr hb, sum_eqv_add 4 jr row, sum_comm]
  simp only [split_sum 4 6, sum_eqv_add hb 6 word, mul_sum]
  refine sum_congr rfl fun jl _ => ?_
  rw [sum_comm, sum_congr rfl fun b _ => sum_comm, sum_comm]
  refine sum_congr rfl fun uh hu => sum_congr rfl fun b _ => sum_congr rfl fun jh hj => ?_
  have h1 : uh < 16 := mem_range.1 hu
  have h2 := mem_range.1 hj
  rw [show (2 ^ 4 * jl + uh) / 16 = jl by omega, show (2 ^ 4 * jl + uh) % 16 = uh by omega, Nat.mul_add_mod,
    Nat.mod_eq_of_lt h2, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt h2, add_zero, add_comm jl]
  show _ = eqv 4 row uh * eqv jr (drop 4 row) jl * (eqv hb word jh * eqv 6 (drop hb word) b * _)
  norm_num
  ring

/-- The summand of the rounds on the table of bases. -/
def leafQ (w : ℕ) (H rb p : ℕ → E) : E :=
  ∏ b ∈ range 4, (1 + rb b * ∑ x ∈ range (2 ^ (w + 4)), eqv (w + 4) p x * H (4 * x + b))

theorem leafQ_mdeg (w : ℕ) (H rb : ℕ → E) : MDeg 4 (leafQ w H rb) :=
  MDeg.prod (range 4) (Q := fun b p => 1 + rb b * ∑ x ∈ range (2 ^ (w + 4)), eqv (w + 4) p x * H (4 * x + b))
    fun b _ => mdeg_of_aff ((AffOn.const _ 1).add ((aff_ext1 (w + 4) fun x => H (4 * x + b)).const_mul (rb b)))

theorem eqv_merge {n : ℕ} {a b : ℕ → E} (h : ∀ k < n, 1 + a k + b k ≠ 0) (x : ℕ) :
    eqv n a x * eqv n b x = (∏ k ∈ range n, (1 + a k + b k)) * eqv n (fun k => a k * b k / (1 + a k + b k)) x := by
  unfold eqv
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun k hk => ?_
  have := h k (mem_range.1 hk)
  split_ifs <;> field_simp
  ring

theorem wSum_leaf {w : ℕ} (H rb : ℕ → E) {tp rt : ℕ → E} (h : ∀ k < w + 4, 1 + tp k + rt k ≠ 0) :
    wSum wtEq (leafQ w H rb) (List.range (w + 4)) (fun k => tp k * rt k / (1 + tp k + rt k)) =
      tablePart w H tp rb rt / ∏ k ∈ range (w + 4), (1 + tp k + rt k) := by
  rw [wSum_eq (Q := leafQ w H rb) (List.Perm.refl _) fun p p' e => prod_congr rfl fun b _ =>
      congrArg (1 + rb b * ·) (reads_of_aff (aff_ext1 (w + 4) fun x => H (4 * x + b)) p p' e),
    eq_div_iff (prod_ne_zero_iff.2 fun k hk => h k (mem_range.1 hk)), tablePart, sum_mul]
  refine sum_congr rfl fun x hx => ?_
  rw [eqv_merge h, leafQ, prod_congr rfl fun b _ => by rw [sum_eqv_bits (mem_range.1 hx) fun x => H (4 * x + b)]]
  ring

theorem root_eq {ι : Type} (s : Finset ι) (w : ℕ) (data : ℕ → ℕ → ℕ → Bool) (e : ℕ → ι → ℕ) (η : ι → E) (y : ℕ) :
    top (w + 4) (nibbles data fun l => ∏ t ∈ s, η t ^ e l t) y 0 =
      ∏ t ∈ s, η t ^ ∑ j ∈ range (2 ^ w), ∑ l ∈ range 64, if data j y l then e (64 * j + l) t else 0 := by
  simp only [top_eq, mul_zero, zero_add, ← prod_pow_eq_pow_sum]
  rw [prod_comm (s := s), add_comm w 4, prod_pow_add]
  refine prod_congr rfl fun j _ => ?_
  rw [prod_comm (s := s), show (64 : ℕ) = 2 ^ (2 + 4) from rfl, prod_pow_add]
  refine prod_congr rfl fun u hu => ?_
  have hu' : u < 16 := mem_range.1 hu
  rw [nibbles, nibble, show (2 ^ 4 * j + u) / 16 = j by omega, show (2 ^ 4 * j + u) % 16 = u by omega]
  refine prod_congr rfl fun b _ => ?_
  rw [show 64 * j + 4 * u + b = 2 ^ (2 + 4) * j + (2 ^ 2 * u + b) by omega, show 4 * u + b = 2 ^ 2 * u + b from rfl]
  split_ifs <;> simp

theorem chance_table {k x : ℕ} (T : ℕ → E) (hx : x < 2 ^ k) (h : T x ≠ 0) :
    Compressed.chance {d : Fin k → E | ∑ y ∈ range (2 ^ k), eqv k (point d) y * T y = 0} ≤ (k : ℚ) / Fintype.card E := by
  have := chance_zero (aff_ext1 k T) ⟨bitsOf x, by rwa [sum_eqv_bits hx]⟩
  exact this

variable {el : Decode E} (hu : el.Uniform)
include hu
omit [CharP E 2]
theorem follows_over {M : Type} {d : Decode M} (hd : Function.Surjective d.run) (g : E → E → M → E → E) :
    ∀ (ks : List ℕ) (st : E × (ℕ → E)) {n : ℕ}, ks.length = n →
      Follows (overCoords (fun τ c => send M fun m => draw E fun y => ret (g τ c m y, y)) ks st) (many el n d)
  | [], _, _, rfl => rfl
  | _ :: ks, _, _, rfl => by
    rw [List.length_cons, many, flatMap_const_succ]
    exact follows_send hd fun _ => follows_draw hu fun _ => follows_over hd g ks _ rfl
theorem els_onto (n : ℕ) : Function.Surjective (Decode.pi n el).run := Keeps.surjective (pi_uniform n hu)
theorem two_onto : Function.Surjective (el.pair el).run := pair_onto (Keeps.surjective hu) (Keeps.surjective hu)
theorem follows_end (c : E) : Follows (layerEnd4 c) (fourSteps el) :=
  follows_send (els_onto hu 4) fun _ => follows_draw (pi_uniform 2 hu) fun _ => follows_check (follows_ret _)
theorem follows_layers {nr : ℕ} (h3 : 3 ≤ nr) : ∀ (as : List ℕ) (np : ℕ) (st : E × (ℕ → E)),
    Follows (layersFrom nr as np st) (denseSteps el nr as np)
  | [], _, _ => rfl
  | a :: as, np, st => by
    rw [layersFrom, denseSteps]
    refine follows_bind (fun _ => follows_layers h3 as _ _) (follows_bind (fun o => ?_)
      (follows_over hu (els_onto hu _) _ _ _ ((layerCoords_perm h3 np).length_eq.trans List.length_range)))
    split_ifs
    · exact follows_map (follows_send (two_onto hu) fun _ => follows_draw hu fun _ => follows_check (follows_ret _)) _
    · exact follows_map (follows_end hu _) _
theorem follows_bottom (nr w : ℕ) (st : E × (ℕ → E)) : Follows (bottom nr w st) (bottomSteps el nr w) :=
  follows_bind (fun _ => follows_send (pair_onto (two_onto hu) (two_onto hu)) fun _ => follows_check (follows_draw hu fun _ =>
    follows_bind (fun _ => follows_bind (fun _ => follows_bind (fun _ => follows_send (els_onto hu 4) fun _ => follows_check
      (follows_draw (pi_uniform 2 hu) fun _ => follows_ret _)) (follows_over hu (two_onto hu) _ _ _ List.length_range))
      (follows_send (two_onto hu) fun _ => follows_draw hu fun _ => follows_check (follows_ret _)))
      (follows_over hu (two_onto hu) _ (List.range' 1 (nr + w + 3)) _ List.length_range')))
    (follows_over hu (two_onto hu) _ _ _ List.length_range)

end Aggregate.Bottom

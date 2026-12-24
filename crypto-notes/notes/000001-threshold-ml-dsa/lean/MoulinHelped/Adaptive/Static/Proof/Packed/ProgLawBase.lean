-- Counterpart under static corruption: `MoulinHelped.Proof.Packed.ProgLawBase`.
import MoulinHelped.Adaptive.Static.Proof.Programs.Law
import MoulinHelped.Adaptive.Static.Proof.Programs.LawBTop
open Common Moulin Moulin.Base MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Packed.Prog
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)

theorem law_equiv {D : Type} (e : Fresh ≃ Fresh) {p p' : Fresh → Prop} {f f' : Fresh → D} (hp : ∀ x, p x ↔ p' (e x))
    (hf : ∀ x, p x → f x = f' (e x)) (hne : ∃ x, p x) :
    (Common.given (unif Fresh) p).map f = (Common.given (unif Fresh) p').map f' := by
  obtain ⟨x₀, hx₀⟩ := hne
  have : Nonempty {a : Fresh // p a} := ⟨⟨x₀, hx₀⟩⟩
  have : Nonempty {a : Fresh // p' a} := ⟨⟨e x₀, (hp x₀).1 hx₀⟩⟩
  have e1 : ∀ q : Fresh → Prop, Common.given (unif Fresh) q = Common.given (unif Fresh) q :=
    fun q => rfl
  rw [e1, e1, Names.given_flat, Names.given_flat]
  refine Names.law_of_joint (fun a b => p a ∧ b = e a) (m := 1) (n := 1)
    (fun a b h => ⟨h.1, h.2 ▸ (hp a).1 h.1, h.2 ▸ hf a h.1⟩) one_ne_zero (fun a ha => ?_) fun b hb => ?_
  · exact Finset.card_eq_one.2 ⟨e a, Finset.ext fun b => by simp [ha]⟩
  · refine Finset.card_eq_one.2 ⟨e.symm b, Finset.ext fun a => ?_⟩
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨-, rfl⟩; exact (e.symm_apply_apply a).symm
    · rintro rfl; exact ⟨(hp _).2 (by rwa [e.apply_symm_apply]), (e.apply_symm_apply b).symm⟩

def allFree (x : Fresh) : Dealt := mergeWith (fun _ _ => True) 0 x
theorem allFree_eq (x : Fresh) (b : Bool) (n : ℕ) : allFree x b n = nth (x b) n := if_pos trivial
def GoodOn (K : ℕ) (ys : List (List Fp)) (E : ℕ → Fp) : Prop := ∀ j < 2 * K, goodOf ys j = if gateVal K E j < Moulin.P then 1 else 0
def withCx (K : ℕ) (ys : List (List Fp)) (y : Vals) (v : Dealt) : Dealt := fun b n => if b = true ∧ n < 2816 * K then
  (Block.nonce (blockOf (progSignAt y v) (n / 11264)) (.ofNat 11264 (n % 11264)) : Fp) - tellOf ys (n / 11264) (n % 11264) else v b n
theorem sign_congr {y : Vals} {v v' : Dealt} (h : v false = v' false) : progSignAt y v = progSignAt y v' := by
  funext n
  show (sqrtLow (y n).1)⁻¹ * v false n = (sqrtLow (y n).1)⁻¹ * v' false n
  rw [h]
variable {K : ℕ} {ys : List (List Fp)} {y : Vals}
theorem withCx_false (v : Dealt) : withCx K ys y v false = v false := by funext n; simp [withCx]
theorem withCx_sign (v : Dealt) : progSignAt y (withCx K ys y v) = progSignAt y v := sign_congr (withCx_false v)
theorem withCx_m (v : Dealt) : mOf K (withCx K ys y v) = mOf K v := by
  funext k
  unfold mOf
  split_ifs
  · exact if_neg fun h => by have := h.2; omega
  · rfl
theorem cond_iff (h4 : 4 ∣ K) (v : Dealt) : CondB K id ys (progSignAt y v) v ↔
    (∀ n < 2816 * K, v true n = withCx K ys y v true n) ∧ GoodOn K ys (progSignAt y v) := by
  obtain ⟨q, rfl⟩ := h4
  refine and_congr ⟨fun h n hn => ?_, fun h b hb g hg => ?_⟩ Iff.rfl
  · have e := h (n / 11264) (by omega) (n % 11264) (by omega)
    rw [id, show 2816 * (4 * (n / 11264) + n % 11264 / 2816) + n % 11264 % 2816 = n by omega] at e
    rw [withCx, if_pos ⟨rfl, hn⟩, e]; ring
  · have e := h (11264 * b + g) (by omega)
    rw [withCx, if_pos ⟨rfl, by omega⟩, show (11264 * b + g) / 11264 = b by omega, show (11264 * b + g) % 11264 = g by omega] at e
    rw [id, show 2816 * (4 * b + g / 2816) + g % 2816 = 11264 * b + g by omega, e]; ring
theorem withCx_idem (v : Dealt) : withCx K ys y (withCx K ys y v) = withCx K ys y v := by
  funext b n
  rw [withCx, withCx_sign]
  split_ifs with h
  · rw [withCx, if_pos h]
  · rfl
theorem filled_iff (h4 : 4 ∣ K) (v : Dealt) :
    (SqB K y (withCx K ys y v) ∧ CondB K id ys (progSignAt y (withCx K ys y v)) (withCx K ys y v)) ↔
      SqB K y v ∧ GoodOn K ys (progSignAt y v) := by
  rw [cond_iff h4, withCx_idem, withCx_sign, SqB, withCx_false]
  exact and_congr Iff.rfl (and_iff_right fun _ _ => rfl)

theorem lawPlain (r : Row) (h4 : 4 ≤ K) (h32 : K ≤ 32) (hd : 4 ∣ K) (hg : ∀ j < 2 * K, goodOf ys j = 0 ∨ goodOf ys j = 1)
    (hy : ∀ n < 62716 * K, (y n).1 ≠ 0) (hne : ∃ x, SqB K y (allFree x) ∧ GoodOn K ys (progSignAt y (allFree x))) :
    (Common.given (unif Fresh) fun x => SqB K y (allFree x) ∧ GoodOn K ys (progSignAt y (allFree x))).map
      (fun x => batchFirst r (toldOf K ys) (mOf K (allFree x)) (zOf K ys (progSignAt y (allFree x)))) =
    (do let m ← nth <$> unif (Fin 2816 → Fp); let z ← each 8 fun _ => unif (Block × (Fin 4 → Coin × Fp))
        pure (batchFirst r (toldOf K ys) m z)) := by
  let M : Finset (Bool × ℕ) := (range (2816 * K)).image (true, ·)
  have hM : ∀ b n, (b, n) ∈ M ↔ b = true ∧ n < 2816 * K := fun b n => by
    simp only [M, mem_image, mem_range, Prod.mk.injEq]
    exact ⟨fun ⟨a, h, e, e'⟩ => ⟨e.symm, e' ▸ h⟩, fun ⟨e, h⟩ => ⟨n, h, e.symm, rfl⟩⟩
  let Φ (v : Dealt) := SqB K y v ∧ CondB K id ys (progSignAt y v) v
  have hne' : ∃ x, Φ (allFree x) := by
    obtain ⟨x, hx⟩ := hne
    let x' : Fresh := fun b i => withCx K ys y (allFree x) b i
    have e : allFree x' = withCx K ys y (allFree x) := by
      funext b n
      rw [allFree_eq, nth]
      split_ifs with h
      · rfl
      · rw [withCx, if_neg fun h' => h (by have := h'.2; omega), allFree_eq, nth, dif_neg h]
    exact ⟨x', by simp only [Φ]; rw [e]; exact (filled_iff hd _).2 hx⟩
  have law := lawSolved (fun _ _ => True) 0 M (withCx K ys y) Φ
    (fun v => batchFirst r (toldOf K ys) (mOf K v) (zOf K ys (progSignAt y v)))
    (fun z hz => ⟨trivial, by have := ((hM z.1 z.2).1 hz).2; omega⟩) (fun v v' h => ?_) (fun v b n h => if_neg ((hM b n).not.1 h))
    (fun v => ?_) hne'
  · have lb := Prog.lawBatch' r y K id ys (fun _ _ => True) 0 h4 h32 hd (fun i hi => by simp only [id]; omega) (fun _ _ _ _ e => e)
      (fun _ _ => trivial) (fun _ _ _ _ => trivial) (fun _ _ => trivial) hg hy hne'
    rw [← lb]
    refine Eq.trans ?_ law.symm
    simp only [Φ, filled_iff hd, withCx_sign, withCx_m]
    rfl
  · have hf : v false = v' false := funext fun n => h false n fun e => by simpa using ((hM _ _).1 e).1
    funext b n
    rw [withCx, withCx, sign_congr hf]
    split_ifs with e
    · rfl
    · exact h b n ((hM b n).not.2 e)
  · simp only [Φ]
    rw [filled_iff hd, cond_iff hd]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨fun z hz => by obtain ⟨e, hn⟩ := (hM z.1 z.2).1 hz; rw [e]; exact h2 _ hn, h1, h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h2, fun n hn => h1 (true, n) ((hM _ _).2 ⟨rfl, hn⟩), h3⟩
end MoulinHelped.Adaptive.Packed.Prog

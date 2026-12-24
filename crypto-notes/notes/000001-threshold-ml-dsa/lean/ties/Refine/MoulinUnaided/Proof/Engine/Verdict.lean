import Refine.MoulinUnaided.Proof.Engine.Shared
import Moulin.Proof.Engine.FactsMaps
import Moulin.Proof.Engine.FactsCong
/-! # The final check's test E5, in the terms that the code computes -/
noncomputable section
namespace Refine.MoulinUnaided.Engine
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust moulin_unaided moulin_mpc Finset Common
open _root_.Moulin.Engine Refine.MoulinUnaided.Ring
open Refine.MoulinUnaided.Wire (Calls Stream purpose ascii Landed LandedIs Fits fieldOf formOf EngineStep Holding Ends check)
open _root_.Moulin (Fp)
open moulin_mpc.ring.prime (Modulus)
variable {G : Setup}
variable (E : Scene G) (γ : O)

/-- The returned answers for rk and ck, and the errors of the relations on them alone. -/
def openAnswer : Part G → O := openPart fun x => E.V (.z x)
def openErr (l : Relation G) : O := E.err γ E.V (openAnswer E) l
/-- The error of Ko on the answers but lk. -/
def keyErr : O := cen QK (E.V (.tau (.ko 0)) + (γ * E.V (.line (.ko 0)) -
  (E.V (.kb 0) * E.answer γ .sk + E.V (.ka 0) * E.answer γ .uk)))
/-- The rounded part and the rest of x stay within a and b. -/
def Splits (gap : ℤ) (x : O) (a b : ℕ) : Prop := size (rounded gap x) ≤ a ∧ size (x - gap • rounded gap x) ≤ b
/-- The part of Ub that rounding gives. -/
def packAt (g : ℕ) : O := nth (fun g => rounded Θ (openErr E γ (.ub g))) g
theorem answer_eq : E.answer γ .sk = ∑ g ∈ range 16, Z ^ g * packAt E γ g ∧
    E.answer γ .uk = ∑ g ∈ range 16, Z ^ g * packAt E γ (16 + g) ∧
    (∀ g, E.answer γ (.cn g) = rounded Θ (openErr E γ (.cb g))) ∧ E.answer γ (.lk 0) = rounded Γ (keyErr E γ) ∧
    (∀ j i, E.answer γ (.rk j i) = E.V (.z (.rk j i))) ∧ E.answer γ .ck = E.V (.z .ck) := by
  have e : openAnswer E = fun | .rk j i => E.V (.z (.rk j i)) | .ck => E.V (.z .ck) | _ => 0 := by
    funext x; cases x <;> rfl
  refine ⟨?_, ?_, fun g => ?_, ?_, fun _ _ => rfl, rfl⟩
  · simp only [packAt, openErr, e]; rfl
  · simp only [packAt, openErr, e]; rfl
  · simp only [openErr, e]; rfl
  · refine congrArg (fun x => rounded Γ (cen QK x)) ?_
    show _ + _ * _ - (_ * E.answer γ .sk + _ * E.answer γ .uk + Γ • (0 : O)) = _
    rw [smul_zero, add_zero, add_sub_assoc]; rfl
theorem open_answer : openPart (E.answer γ) = openAnswer E := by funext x; cases x <;> rfl
variable {E γ}
theorem rest_small {gap : ℤ} (hg : 0 < gap) (x : O) : 2 * (size (x - gap • rounded gap x) : ℤ) ≤ gap :=
  two_mul_size_le fun i hi => by
    rw [co_sub, co_smul, rounded, co_onCo, if_pos hi]
    exact ⟨(rnd_spec _ hg).1, (rnd_spec _ hg).2.le⟩
/-- Taking the gap times the rounded part away inside the centring. -/
theorem cen_less {N : ℕ} {gap : ℤ} (hg : 0 < gap) (hN : gap < N) (y : O) {x y' : O} (hx : x = cen N y)
    (e : y' = y - gap • rounded gap x) : cen N y' = x - gap • rounded gap x := by
  have c : Cong N y x := by rw [hx]; exact (cong_cen N y).symm
  rw [e, cen_congr (c.sub (Cong.refl N _))]
  have := rest_small hg x
  exact cen_self (by omega)
theorem splits_zero {x : O} {b : ℕ} (hb : 2 * (b : ℤ) < Θ) : Splits Θ x 0 b ↔ size x ≤ b := by
  refine ⟨fun ⟨h, h'⟩ => by rwa [Moulin.Engine.size_eq_zero.1 (Nat.le_zero.1 h), smul_zero, sub_zero] at h', fun h => ?_⟩
  have : rounded Θ x = 0 := by simpa using rounded_add (b := Θ) 0 x (by omega)
  rw [Splits, this, smul_zero, sub_zero]
  exact ⟨(Moulin.Engine.size_eq_zero.2 rfl).le, h⟩
theorem size_joined {k : ℕ → O} (hk : ∀ g < 16, In 16 (k g)) {b : ℕ} :
    size (∑ g ∈ range 16, Z ^ g * k g) ≤ b ↔ ∀ g < 16, size (k g) ≤ b := by
  have d : 16 ∣ 16384 := by norm_num
  refine ⟨fun h g hg => strand_sum d k hk hg ▸ (size_strand_le d g _).trans h, fun h => Moulin.Engine.size_le_iff.2 fun n => ?_⟩
  by_cases hn : n < 16384
  · rw [co_sum, sum_eq_single (n % 16), co_Z_pow_mul_of d ((In_iff d).1 (hk _ (by omega))) (by omega) hn, if_pos rfl]
    · exact (Moulin.Engine.natAbs_le_size _ _).trans (h _ (by omega))
    · intro g hg ne
      rw [co_Z_pow_mul_of d ((In_iff d).1 (hk _ (mem_range.1 hg))) (mem_range.1 hg) hn, if_neg ne]
    · intro z; exact absurd (mem_range.2 (by omega)) z
  · rw [co_eq_zero _ (by omega)]; exact Nat.zero_le _
theorem in_rounded {d : ℕ} (hd : d ∣ 16384) {gap : ℤ} (hg : 0 < gap) {x : O} (h : In d x) : In d (rounded gap x) :=
  h.onCo hd (by rw [rnd, mul_zero, zero_add]; exact Int.ediv_eq_zero_of_lt hg.le (by omega))
theorem binds_iff (inside : ∀ g, In 16 (openErr E γ (.ub g))) (few : E.T ≤ 128) :
    E.Binds E.t.old E.T γ E.V (E.answer γ) ↔
      ((size (E.V (.z .ck)) ≤ 4600 * E.T ∧ ∀ j ∈ E.t.old, ∀ i, size (E.V (.z (.rk j i))) ≤ 4600) ∧
        ∀ j ∈ E.t.old, ∀ i, Splits Θ (openErr E γ (.ua j i)) 0 4600) ∧
      (∀ g, Splits Θ (openErr E γ (.ub g)) (4600 * E.T) (4600 * E.T)) ∧ Splits Θ (openErr E γ .ca) 0 (4600 * E.T) ∧
      ∀ g, Splits Θ (openErr E γ (.cb g)) (4600 * E.T) (4600 * E.T) := by
  obtain ⟨sk, uk, cn, -, rk, ck⟩ := answer_eq E γ
  have d : 16 ∣ 16384 := by norm_num
  have pack (g) : In 16 (packAt E γ g) := by
    unfold packAt nth; split_ifs
    · exact in_rounded d (by norm_num) (inside _)
    · exact In_zero d
  have ua (j i) : E.err γ E.V (E.answer γ) (.ua j i) = openErr E γ (.ua j i) := rfl
  have ca : E.err γ E.V (E.answer γ) .ca = openErr E γ .ca := rfl
  have ub (g : Fin 32) : E.err γ E.V (E.answer γ) (.ub g) = openErr E γ (.ub g) - Θ • rounded Θ (openErr E γ (.ub g)) := by
    have e : strand 16 (g % 16) (if g.val < 16 then E.answer γ .sk else E.answer γ .uk) = rounded Θ (openErr E γ (.ub g)) := by
      split_ifs with z
      · rw [sk, strand_sum d _ (fun i _ => pack i) (by omega), Nat.mod_eq_of_lt z, packAt, nth, dif_pos g.2]
      · rw [uk, strand_sum d (fun g => packAt E γ (16 + g)) (fun i _ => pack _) (by omega),
          show 16 + g.val % 16 = g.val by omega, packAt, nth, dif_pos g.2]
    have z : strand 16 (g % 16) (if g.val < 16 then openAnswer E .sk else openAnswer E .uk) = 0 := by
      rw [show (if g.val < 16 then openAnswer E .sk else openAnswer E .uk) = (0 : ℤ) • (0 : O) by split_ifs <;> simp [openAnswer, openPart],
        strand_smul, zero_smul]
    refine cen_less (N := Q0) (gap := Θ) (by norm_num) (by norm_num)
      (E.V (.tau (.ub g)) + γ * E.b E.V (.ub g) - E.map (openAnswer E) (.ub g)) rfl ?_
    show _ - (_ + Θ • strand _ _ _) = _ - (_ + Θ • strand _ _ _) - Θ • rounded Θ (openErr E γ (.ub g))
    rw [e, z, smul_zero, add_zero, sub_sub]; rfl
  have cb (g : Fin 42) : E.err γ E.V (E.answer γ) (.cb g) = openErr E γ (.cb g) - Θ • rounded Θ (openErr E γ (.cb g)) := by
    refine cen_less (N := Q0) (gap := Θ) (by norm_num) (by norm_num)
      (E.V (.tau (.cb g)) + γ * E.b E.V (.cb g) - E.map (openAnswer E) (.cb g)) rfl ?_
    show _ - (_ + Θ • E.answer γ (.cn g)) = _ - (_ + Θ • (0 : O)) - Θ • rounded Θ (openErr E γ (.cb g))
    rw [cn, smul_zero, add_zero, sub_sub]; rfl
  have both : size (E.answer γ .sk) ≤ 4600 * E.T ∧ size (E.answer γ .uk) ≤ 4600 * E.T ↔
      ∀ g : Fin 32, size (rounded Θ (openErr E γ (.ub g))) ≤ 4600 * E.T := by
    rw [sk, uk, size_joined fun g _ => pack g, size_joined fun g _ => pack (16 + g)]
    refine ⟨fun ⟨a, b⟩ g => ?_, fun h => ⟨fun g hg => ?_, fun g hg => ?_⟩⟩
    · by_cases z : g.val < 16
      · simpa only [packAt, nth, dif_pos g.2] using a g z
      · simpa only [packAt, nth, show 16 + (g.val - 16) = g.val by omega, dif_pos g.2] using b (g - 16) (by omega)
    · rw [packAt, nth, dif_pos (by omega)]; exact h _
    · rw [packAt, nth, dif_pos (by omega)]; exact h _
  rw [splits_zero (by push_cast; norm_num; omega)]
  simp only [Scene.Binds, ua, ca, ub, cb, rk, ck, cn, splits_zero (b := 4600) (by norm_num)]
  exact ⟨fun ⟨a, b, c, d, e, f, g⟩ => ⟨⟨⟨d, fun j hj i => (a j hj i).1⟩, fun j hj i => (a j hj i).2⟩,
      fun x => ⟨both.1 ⟨b, c⟩ x, f x⟩, e, g⟩,
    fun ⟨⟨⟨d, a⟩, a'⟩, u, e, g⟩ => ⟨fun j hj i => ⟨a j hj i, a' j hj i⟩, (both.2 fun x => (u x).1).1, (both.2 fun x => (u x).1).2,
      d, e, fun x => (u x).2, g⟩⟩
theorem key_iff : (∀ r, size (E.answer γ (.lk r)) ≤ 27 * 2 ^ 45 * E.T ∧ size (E.err γ E.V (E.answer γ) (.ko r)) ≤ 27 * 2 ^ 45 * E.T) ↔
    Splits Γ (keyErr E γ) (27 * 2 ^ 45 * E.T) (27 * 2 ^ 45 * E.T) := by
  have lk := (answer_eq E γ).2.2.2.1
  have ko : E.err γ E.V (E.answer γ) (.ko 0) = keyErr E γ - Γ • rounded Γ (keyErr E γ) := by
    refine cen_less (N := QK) (gap := Γ) (by norm_num) (by norm_num) _ rfl ?_
    show _ + _ * E.V (.line (.ko 0)) - (_ + _ + Γ • E.answer γ (.lk 0)) = _ - Γ • rounded Γ (keyErr E γ)
    rw [lk]; ring
  rw [Fin.forall_fin_one, lk, ko, Splits]
/-- What lies beyond the maps: the challenge times each field, less its map on the answers. -/
def beyond (E : Scene G) (γ : O) (f : Field G) : O := γ * E.V f - mapOf E (E.answer γ) f
/-- The challenge times the public side of a projected entry, plus its secret side on the answers. -/
def sides (E : Scene G) (γ : O) : Slot G → O := γ • shownSide E.V + E.secret (E.answer γ)
/-- The map of claim c as the code forms it. -/
def claimMap (E : Scene G) (γ : O) (c : Fin 36) : O := beyond E γ (.cm (c.natAdd 6)) +
  if c.val < 12 then E.Ξ c (fun g => beyond E γ (.cm (g.castAdd 36))) (sides E γ) 0 0
  else E.weigh ((c - 12) / 8) ((c - 12) % 8) (E.J (E.answer γ .sk) fun _ => E.answer γ (.lk 0)) fun k => -(E.s.a k * E.answer γ .sk)
theorem claim_iff (hγ : In 128 γ) (c : Fin 36) : E.err γ E.V (E.answer γ) (.cl c) = 0 ↔
    Cong (value (modOf c)) (γ * E.V (.line (.cl c)) + E.V (.tau (.cl c))) (claimMap E γ c) := by
  rw [Scene.err, cen_eq_zero_iff, mod_eq, Cong, Cong, sub_zero]
  refine iff_of_eq (congrArg _ ?_)
  simp only [Scene.b, Scene.map, claimMap, beyond, mapOf]
  split_ifs with z
  · have e := Ξ_add E c (γ • fun g => E.V (.cm (g.castAdd 36))) (fun g => -E.hide (E.answer γ) (g.castAdd 36)) (γ • shownSide E.V)
      (E.secret (E.answer γ)) (γ * 0) 0 (γ • 0) 0
    rw [Ξ_mul E hγ] at e
    have e1 (ym v sk lk sk' lk') : E.Ξ c ym v sk lk = E.Ξ c ym v sk' lk' := by simp only [Scene.Ξ, if_pos z]
    rw [e1 _ _ _ _ 0 0] at e
    rw [e1 _ (E.secret _) _ _ 0 0, show (fun g : Fin 6 => γ * E.V (.cm (g.castAdd 36)) - E.hide (E.answer γ) (g.castAdd 36)) =
      (γ • fun g => E.V (.cm (g.castAdd 36))) + fun g => -E.hide (E.answer γ) (g.castAdd 36) from funext fun g => sub_eq_add_neg _ _,
      sides, e]
    ring
  · rw [Scene.Ξ, if_neg z, show (fun r => E.answer γ (.lk r)) = fun _ => E.answer γ (.lk 0) from
      funext fun r => by rw [Subsingleton.elim r 0]]
    ring
end Refine.MoulinUnaided.Engine

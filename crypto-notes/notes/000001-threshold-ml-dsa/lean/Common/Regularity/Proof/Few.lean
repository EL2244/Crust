import Common.Regularity.Proof.FewNorm
import Common.Regularity.Proof.MeanIdeal
import Common.Regularity.Proof.Plan

/-! # An element that lives in few slots has many large coefficients

Let d n = 256. Block i of x holds the coefficients at the places i + n j. If no slot of J has the residue k modulo d,
each block vanishes at root k of U^d + 1. So each nonzero block has a large coefficient. No s consecutive coefficients
vanish, so at least n/s blocks are nonzero. -/

noncomputable section
namespace Common.Regularity
open Classical Finset _root_.Common.Regularity.Ring
attribute [local irreducible] ideal
namespace Few

variable {d n : ℕ}

/-- The place of coefficient j of block i. -/
def place (h : d * n = 256) : Fin d × Fin n ≃ Fin 256 := finProdFinEquiv.trans (finCongr h)
theorem place_val (h : d * n = 256) (j : Fin d) (i : Fin n) : (place h (j, i) : ℕ) = i + n * j := rfl
def block (h : d * n = 256) (x : Fin 256 → Fq) (i : Fin n) : Fin d → ℤ := fun j => (x (place h (j, i))).valMinAbs

theorem ev_blocks (h : d * n = 256) (p : Fq) (x : Fin 256 → Fq) :
    ev p x = ∑ i : Fin n, value (block h x i) (p ^ n) * p ^ (i : ℕ) := by
  rw [ev, ← (place h).sum_comp, Fintype.sum_prod_type_right]
  refine sum_congr rfl fun i _ => ?_
  rw [value, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [place_val, block, ZMod.coe_valMinAbs, pow_add, pow_mul]
  ring

theorem primitive (h : d * n = 256) : IsPrimitiveRoot ((1753 : Fq) ^ n) (2 * d) :=
  (zeta_order ▸ IsPrimitiveRoot.orderOf (1753 : Fq) : IsPrimitiveRoot (1753 : Fq) 512).pow (by norm_num)
    (by rw [mul_left_comm, mul_comm n d, h]; rfl)

theorem block_vanishes (h : d * n = 256) {J : Finset (Fin 256)} {x : Fin 256 → Fq} (hx : x ∈ ideal J) (k : Fin d)
    (hk : ∀ i ∈ J, i.val % d ≠ k) (i : Fin n) : value (block h x i) (((1753 : Fq) ^ n) ^ (2 * (k : ℕ) + 1)) = 0 := by
  have h' : n * d = 256 := by rw [mul_comm, h]
  have inj : Function.Injective fun t : Fin n => rt (place h' (t, k)) := fun t t' e =>
    congrArg Prod.fst ((place h').injective (rt_injective e))
  refine congrFun (Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero inj (v := fun i =>
    value (block h x i) (((1753 : Fq) ^ n) ^ (2 * (k : ℕ) + 1))) fun t => ?_) i
  have e : rt (place h' (t, k)) ^ n = ((1753 : Fq) ^ n) ^ (2 * (k : ℕ) + 1) := by
    rw [rt, place_val, ← pow_mul, mul_comm _ n, pow_mul,
      show 2 * (k + d * t) + 1 = 2 * d * (t : ℕ) + (2 * (k : ℕ) + 1) by ring, pow_add, pow_mul,
      (primitive h).pow_eq_one, one_pow, one_mul]
  rw [← e, ← ev_blocks]
  refine Slots.mem_ideal.1 hx _ fun hm => hk _ hm ?_
  rw [place_val, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt k.isLt]

/-- A nonzero coefficient shares its block with a large coefficient. -/
theorem large_near [NeZero d] (h : d * n = 256) (ht : (2 * d).totient = d) (hc : ∀ k < d, (2 * k + 1).Coprime (2 * d))
    {J : Finset (Fin 256)} {x : Fin 256 → Fq} (hx : x ∈ ideal J) {B : ℕ} (hB : d.factorial * B ^ d < q ^ (d - #J))
    {e : Fin 256} (he : x e ≠ 0) : ∃ e' : Fin 256, B + 1 ≤ (x e').valMinAbs.natAbs ∧ e'.val % n = e.val % n := by
  obtain ⟨⟨j, i⟩, rfl⟩ := (place h).surjective e
  let hit : Finset (Fin d) := J.image fun i => ⟨i.val % d, Nat.mod_lt _ (NeZero.pos d)⟩
  obtain ⟨j', hj⟩ := large_entry ht hc (fun k : Fin d => root_pow (primitive h) k) (root_inj (primitive h))
    (a := block h x i) (fun z => he (ZMod.valMinAbs_eq_zero _ |>.1 (congrFun z j))) (S := hitᶜ)
    (fun k hk => block_vanishes h hx k (fun i hi e => mem_compl.1 hk (mem_image.2 ⟨i, hi, Fin.ext e⟩)) i)
    (n := d - #J) (by rw [card_compl, Fintype.card_fin]; exact Nat.sub_le_sub_left card_image_le d) hB
  exact ⟨place h (j', i), hj, by rw [place_val, place_val, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left]⟩

theorem large [NeZero d] (h : d * n = 256) (ht : (2 * d).totient = d) (hc : ∀ k < d, (2 * k + 1).Coprime (2 * d))
    {s B b : ℕ} (hs : n + s ≤ 256) (hB : d.factorial * B ^ d < q ^ (d - s)) (hb : ∀ c, n ≤ c * s → b ≤ c) :
    Large s (B + 1) b := by
  rintro J rfl x hx h0
  have pick : ∀ a : Fin n, ∃ e : Fin 256, ∃ t < #J, B + 1 ≤ (x e).valMinAbs.natAbs ∧ e.val % n = (a + t) % n := by
    intro a
    have ha := a.isLt
    by_contra hn
    refine h0 (determined J a (by omega) x hx fun e h1 h2 => by_contra fun he => hn ?_)
    obtain ⟨e', l, m⟩ := large_near h ht hc hx hB he
    exact ⟨e', e - a, by omega, l, by rw [m, Nat.add_sub_cancel' h1]⟩
  choose e t ht he hm using pick
  refine hb _ ?_
  have := card_le_card_of_injOn (s := univ) (t := ({e | B + 1 ≤ (x e).valMinAbs.natAbs} : Finset (Fin 256)) ×ˢ range #J)
    (fun a => (e a, t a)) (fun a _ => mem_coe.2 (mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, he a⟩, mem_range.2 (ht a)⟩))
    fun a _ a' _ ee => by
      obtain ⟨e1, e2⟩ := Prod.mk.inj ee
      have : (a + t a) % n = (a' + t a) % n := by rw [← hm a, e1, hm a', e2]
      exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_right_cancel' _ this) a.isLt a'.isLt)
  rwa [card_univ, Fintype.card_fin, card_product, card_range] at this

end Few

theorem fewSlots : FewSlots :=
  ⟨Few.large (d := 4) (n := 64) (B := 1307) rfl (by decide) (by decide) (by norm_num) (by norm_num [q, Nat.factorial])
      fun _ _ => by omega,
    Few.large (d := 8) (n := 32) (B := 5640) rfl (by decide) (by decide) (by norm_num)
      (by norm_num [q, Nat.factorial]) fun _ _ => by omega,
    Few.large (d := 8) (n := 32) (B := 769) rfl (by decide) (by decide) (by norm_num)
      (by norm_num [q, Nat.factorial]) fun _ _ => by omega⟩

end Common.Regularity

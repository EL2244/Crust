import MoulinCores.Witness.Wire.Opens
import MoulinCores.Witness.Wire.Rings

/-! # Controls: rules on messages that must not be dropped

Each claim changes one rule of the messages, and shows what the sum of the honest messages then gives to an adversary that adds the terms
of the corrupt signers and calls `Hash`. The oracles are fixed functions, and each claim is an identity on one label. None is played in a
changed game. The last claims show that premises can be met. -/
noncomputable section
namespace MoulinCores.Wire.Witness
open Common Common.KeyOnly SeedEngine SeedEngine.Witness Finset Function Classical
variable {p : Profile} {R : Rings p} (g : (z : Table R) → z.Val) (C C' : Finset p.Party) (J : Job R)

/-- The message of a Release with a lock and no wrap. -/
def unwrapped (a : Name) (v : View) (j : p.Party) : Last R :=
  let m := inner g C C' J j (.release a v); (m.1, m.2 + (added g C' J a v j).2)
/-- The oracles under labels with no number of the wire: the fourth key and blind are read from the bytes of the first, by the map `e`. -/
def oneStream (e : R.Λ .top → R.Λ .pass) : (z : Table R) → z.Val
  | .secrets a v => update (g (.secrets a v)) .pass fun n => (e (g (.secrets a v) .top n).1, e (g (.secrets a v) .top n).2)
  | z => g z
/-- The message of a Release if only the first `f` keepers wrap and lock. -/
def fewKeepers (a : Name) (v : View) (j : p.Party) : Last R :=
  if ∃ n : Fin (p.f + 1), n.val < p.f ∧ R.keeper J.setting.crew n = j then sent g C C' J j (.release a v) else inner g C C' J j (.release a v)

variable {C C' J} {ε : ℝ}
/-- **With no wrap, each view shows its verdict,** also a view with a false number `D`. A corrupt keeper knows its fourth key, and the sum is this
key exactly on a pass. -/
theorem no_wrap (h : Fits C C' J ε) (a : Name) (v : View) {n : Fin (p.f + 1)} (hn : R.keeper J.setting.crew n ∈ C)
    (hb : (g (.secrets a v) .pass n).2 ≠ 0) :
    (∑ j ∈ p.signers J.setting.crew \ C, unwrapped g C C' J a v j + known C C' J (g (.hash (.weights a v))) (.release a v) : Last R).1 .pass n =
      (J.setting.marks .pass n).1 ↔ Passes J v.mask := by
  have := congrArg (fun m : Last R => m.1 .pass n) (sum_inner (g := g) h a v)
  simp only [Prod.fst_add, Prod.fst_sum, Pi.add_apply, Finset.sum_apply, Job.total, wires_pass, mul_ite, mul_zero, mul_one, Rings.keys,
    if_pos (h.within hn)] at this ⊢
  simp only [unwrapped]
  rw [this]
  split_ifs with b
  · simp [b]
  · simpa [b, drawn] using hb

/-- **With one key for the first and the fourth wire, the locks open on a refusal.** The response shows on each true view. -/
theorem one_key (h : Fits C C' J ε) (e : R.Λ .top → R.Λ .pass) (named : ∀ n, (J.setting.marks .pass n).1 = e (J.setting.marks .top n).1)
    (a : Name) {v : View} (hv : J.True v) :
    let m : Last R := ∑ j ∈ p.signers J.setting.crew \ C, sent (oneStream g e) C C' J j (.release a v) +
      known C C' J (g (.hash (.weights a v))) (.release a v)
    m.2 - ∑ n with R.keeper J.setting.crew n ∉ C,
      (g (.hash (.lock a v (R.keeper J.setting.crew n) (update (fun t => m.1 t n) .pass (e (m.1 .top n))))) : Vec 5 Fq) = response C J v.chal := by
  intro m
  obtain ⟨h1, -, h3⟩ := sum_sent (g := oneStream g e) h a v
  have k (t n) (ht : t ≠ .pass) : m.1 t n = keysOf (oneStream g e) C' J a v n t :=
    (h1 t n ht).trans (by rw [wires_true _ hv ht, mul_zero, add_zero])
  simp only [sum_added h, Prod.snd_sum] at h3
  refine sub_eq_of_eq_add (h3.trans (congrArg _ (sum_congr rfl fun n _ => ?_)))
  refine congrArg (fun x => (g (.hash (.lock a v (R.keeper J.setting.crew n) x)) : Vec 5 Fq)) (funext fun t => ?_)
  by_cases ht : t = .pass
  · subst ht
    rw [update_self, k .top n (by simp)]
    simp only [keysOf, Rings.keys, oneStream, update_self, update_of_ne (show Tested.top ≠ .pass by simp)]
    split_ifs
    · exact named n
    · rfl
  · rw [update_of_ne ht, k t n ht]

/-- **With `f` keepers, all of them corrupt, the response shows on each view,** true or false, and whatever the verdict is. -/
theorem few_keepers (h : Fits C C' J ε) (hK : ∀ n : Fin (p.f + 1), n.val < p.f → R.keeper J.setting.crew n ∈ C) (a : Name) (v : View) :
    (∑ j ∈ p.signers J.setting.crew \ C, fewKeepers g C C' J a v j + known C C' J (g (.hash (.weights a v))) (.release a v) : Last R).2 =
      response C J v.chal := by
  have e : ∑ j ∈ p.signers J.setting.crew \ C, fewKeepers g C C' J a v j = ∑ j ∈ p.signers J.setting.crew \ C, inner g C C' J j (.release a v) :=
    sum_congr rfl fun j hj => if_neg fun ⟨n, hn, e⟩ => (mem_sdiff.1 hj).2 (e ▸ hK n hn)
  rw [e]
  exact congrArg (·.2) (sum_inner (g := g) h a v)

/-- With pads that do not read the message, the whole top opens on split messages. This is a check of the sums and no control: it is not shown
to be a harm. -/
theorem split_messages (h : Fits C C' J ε) (a : Name) (same : ∀ m m', g (.pads (.top a m)) = g (.pads (.top a m'))) (msg : p.Party → Bytes) :
    ∑ j ∈ p.signers J.setting.crew \ C, (sent g C C' J j (.top a (msg j)) : Place × Fin R.digits → R.Digit) +
      known C C' J (Classical.arbitrary _) (.top a []) = R.digitsOf J.fixed.lead J.fixed.arc := by
  refine Eq.trans (congrArg (· + _) (sum_congr rfl fun j _ => ?_)) (opens_top (g := g) h a []).1
  simp only [sent, inner, same (msg j) []]
  rfl

/-- Two holders at the points 1 and 2 modulo `q`. -/
def two : SeedEngine.Points (Fin 2) Fq := (primeSpots q 2 1 (by norm_num)).points
/-- **With two signers and `f = 1` a false value passes.** This is an identity on Lagrange weights modulo `q`, apart from `Rings.blinded` and the game. Two sign and the first is corrupt, with the point `y` of the value `x` and the point 0 of the blind. The
report `2y - x` makes the sum of the products zero under each blind. It is false unless `y = x`. -/
theorem two_of_two (x b : Fq) (y : Fin 2 → Fq) :
    ∑ j, two.weight 0 univ j * two.fill 0 {0} b 0 j * (two.fill 0 {0} x y j - (2 * y 0 - x)) = 0 ∧ (y 0 ≠ x → 2 * y 0 - x ≠ x) := by
  have x0 : two.x 0 = 1 := by change ((0 : ℕ) : Fq) + 1 = 1; simp
  have x1 : two.x 1 = 2 := by change ((1 : ℕ) : Fq) + 1 = 2; norm_num
  have e0 : (univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have e1 : (univ : Finset (Fin 2)).erase 1 = {0} := by decide
  have i1 : Ring.inverse (-1 : Fq) = -1 := by rw [Ring.inverse_eq_inv', inv_neg, inv_one]
  refine ⟨?_, fun ne e => ne (mul_left_cancel₀ (show (2 : Fq) ≠ 0 by decide) (by linear_combination e))⟩
  simp only [Fin.sum_univ_two, SeedEngine.Points.weight, SeedEngine.Points.fill, SeedEngine.Points.phi, e0, e1, prod_singleton, sum_singleton, erase_singleton, prod_empty, x0, x1,
    Pi.zero_apply, zero_sub, sub_zero, i1, Ring.inverse_one]
  ring

/-! ## The premises can be met -/
/-- For each crew, the first `f` keepers form a corrupt set with a job that fits. -/
theorem fits_met (hp : p.Ok) (hR : R.Ok ε) (c : p.Crew) : ∃ (C : Finset p.Party) (J : Job R), J.setting.crew = c ∧ Fits C C J ε ∧
    (∀ n : Fin (p.f + 1), R.keeper c n ∈ C ↔ n.val < p.f) ∧ ∀ e : R.Λ .top → R.Λ .pass, e 0 = 0 → ∀ n, (J.setting.marks .pass n).1 = e (J.setting.marks .top n).1 := by
  refine ⟨univ.map ((Fin.castSuccEmb (n := p.f)).trans (R.keeper c)), ⟨⟨c, default, fun _ _ => (0, default, 0), 0⟩, ⟨0, 0, 0, 0⟩, 0, 0, 0, 0⟩, rfl,
    ⟨hp, hR, Subset.rfl, by simp, rfl⟩, fun n => ?_, fun e he _ => he.symm⟩
  simp only [mem_map, mem_univ, true_and, Embedding.trans_apply, EmbeddingLike.apply_eq_iff_eq, Fin.coe_castSuccEmb]
  exact ⟨fun ⟨i, e⟩ => e ▸ i.2, fun lt => ⟨⟨n, lt⟩, rfl⟩⟩
/-- Each job has true views under each challenge, and its cell can be moved to a pass and to a refusal. -/
theorem verdicts_met (J : Job R) (c : Chal) : ∃ v : View, v.chal = c ∧ ∃ yes no : Fin 64, Job.True { J with cell := yes } v ∧ Job.True { J with cell := no } v ∧
    Passes { J with cell := yes } v.mask ∧ ¬ Passes { J with cell := no } v.mask := by
  have lt (x : ℤ) : (x % 64).toNat < 64 := by omega
  refine ⟨{ msg := [], top := J.fixed.arc, chal := c, low := J.low c, mask := J.masked c }, rfl, ⟨_, lt (firstCell p.k (J.masked c))⟩,
    ⟨_, lt (firstCell p.k (J.masked c) + 40)⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ?_, ?_⟩ <;> simp only [Passes] <;> omega
/-- **On the row 17 of 25 beside 8, with bits for the top, the premises on rings, keepers and named keys hold together.** The nonzero
blind of `no_wrap` is not among them. The first and the last ring are one field,
eight of the nine keepers are corrupt, and one true view has a refusal. -/
theorem controls_met : ∃ (R : Rings MoulinCores.Witness.inRuns) (C : Finset (Fin 25)) (J : Job R) (e : R.Λ .top ≃+* R.Λ .pass) (v : View),
    Fits C C J (bits 252) ∧ (∀ n : Fin 9, R.keeper J.setting.crew n ∈ C ↔ n.val < 8) ∧
    (∀ n, (J.setting.marks .pass n).1 = e (J.setting.marks .top n).1) ∧ J.True v ∧ ¬ Passes J v.mask := by
  obtain ⟨-, ⟨R, hR, hT, -, -, ⟨e⟩⟩, -⟩ := inRuns_rings.1
  obtain ⟨e'⟩ := hT.fields.2.2
  obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset (Fin 25))) (n := 17) (by simp)
  obtain ⟨C, J, hc, h, hK, hm⟩ := fits_met MoulinCores.Witness.inRuns_ok hR ⟨S, hS⟩
  obtain ⟨v, -, -, no, -, hv, -, hb⟩ := verdicts_met J 0
  exact ⟨R, C, { J with cell := no }, e.trans e'.symm, v, ⟨h.profile, h.rings, h.within, h.size, h.lead⟩, hc ▸ hK, hm _ (map_zero _), hv, hb⟩

end MoulinCores.Wire.Witness

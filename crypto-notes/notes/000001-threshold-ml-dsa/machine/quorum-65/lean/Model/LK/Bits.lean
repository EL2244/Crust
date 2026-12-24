import Model.LK.Vals
import Model.LK.Masks
import Model.LK.BitsA
/-! Planting a key in the bits. -/
namespace LK
open Lean.Grind MM MM.Pg Fields E2E Classical
open Sig (iv)
open Sig.Circ (numN bit)
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] keygen keygenShape Sig.sumTo testVal List.range
variable {zp : Nat → FP}

theorem trOf_congr {b b' : Nat → Bool} (hb : ∀ n, n < 18728 → b n = b' n) : trOf zp b = trOf zp b' := funext fun n => by
  have := jLt zp n
  unfold trOf; rw [hb _ (by omega), hb (2 * jOf zp n + 1) (by omega)]
theorem cand_congr {b b' : Nat → Bool} (hb : ∀ n, n < 18728 → b n = b' n) {c : Nat} (hc : c < 92) :
    numN (candB b c) 34 = numN (candB b' c) 34 := Sig.Circ.numN_congr fun j hj => hb _ (by omega)
theorem FitsK.congr {b b' : Nat → Bool} (h : FitsK zp b) (hb : ∀ n, n < 18728 → b n = b' n) : FitsK zp b' :=
  ⟨fun j hj => by rw [h.z j hj, hb _ (by omega), hb (2 * j) (by omega)], fun c hc => by rw [← cand_congr hb hc]; exact h.good c hc,
    fun m hm => by rw [← cand_congr hb (cLt _ _), ← trOf_congr hb]; exact h.o m hm⟩
theorem srcOf_inj (kt : KT zp) {b b' : Nat → Bool} {n : Nat} (hn : n < 18728) (e : srcOf zp b (.src n) = srcOf zp b' (.src n)) :
    b n = b' n := by
  have := (rootF (kt.sq n hn)).2.2
  simp only [srcOf] at e
  generalize lowRoot (zp n) = r at e this
  cases c : b n <;> cases c' : b' n <;> simp only [c, c', if_true, Bool.false_eq_true, if_false] at e <;> first | rfl | grind

theorem exists_true (kt : KT zp) {b : Nat → Bool} (h : FitsK zp b) :
    ∃ s, (∀ n, s (.src n) = srcOf zp b (.src n) ∧ s (.inp n) = srcOf zp b (.inp n)) ∧ AllTrue s ((keygen realC).log zp) zp 0 := by
  obtain ⟨s, zp', h1, h2, h3⟩ := E2E.PE.exists_adaptive (good_keygen realC) (srcOf zp b) zp
  refine ⟨s, h1, ?_⟩
  obtain ⟨w1, w2⟩ := opensB h2
  have V := vals h2
  generalize (keygen realC).out zp' = o at V
  have e1 : ∀ n, n < 18728 → zp' n = zp n := fun n hn => by
    have c := (rootF (kt.sq n hn)).1
    rw [← w1 n hn, ← c, (h1 n).1]; simp only [srcOf]; split <;> grind
  have hb : ∀ n, n < 18728 → bitOf zp' s n = b n := fun n hn => by
    have := (rootF (kt.sq n hn)).2.2
    unfold bitOf; rw [e1 n hn, (h1 n).1]; simp only [srcOf]
    by_cases c : b n = true
    · simp [c]
    · simp [c, this]
  obtain ⟨w3, w4⟩ := w2 b fun n hn => by rw [e1 n hn, (h1 n).1]; exact beta_bit (kt.sq n hn) _
  have e2 : ∀ j, j < 7800 → zp' (18728 + j) = zp (18728 + j) := fun j hj => by
    rw [w3 j hj, h.z j hj]
  have e3 : ∀ c, c < 92 → zp' (34475 + c) = zp (34475 + c) := fun c hc => by
    rw [w4 c hc, h.good c hc]
  have kt' : KT zp' := ⟨fun n hn => e1 n hn ▸ kt.sq n hn, fun j hj => e2 j hj ▸ kt.zb j hj,
    Nat.le_trans kt.many (Nat.le_of_eq (congrArg _ (List.filter_congr fun c hc' => by rw [e2 c (List.mem_range.1 hc')]))),
    fun c hc' => e3 c hc' ▸ kt.bits c hc',
    Nat.le_trans kt.enough (Nat.le_of_eq (congrArg _ (List.filter_congr fun c hc' => by rw [e3 c (List.mem_range.1 hc')])))⟩
  have f := (V kt').fits.congr hb
  have e4 : ∀ m, m < 73 → zp' (34567 + m) = zp (34567 + m) := fun m hm => by
    have t : trOf zp' b = trOf zp b := by unfold trOf; rw [jOf_congr e2]
    rw [f.o m hm, h.o m hm, cOf_congr e3, t]
  have : zp' = zp := funext fun t => by
    by_cases c : t < 18728 + 7800 ∨ (34475 ≤ t ∧ t < 34475 + 92 + 73)
    · by_cases d0 : t < 18728
      · exact e1 t d0
      by_cases d1 : t < 18728 + 7800
      · have := e2 (t - 18728) (by omega); rwa [show 18728 + (t - 18728) = t by omega] at this
      by_cases d : t < 34567
      · have := e3 (t - 34475) (by omega); rwa [show 34475 + (t - 34475) = t by omega] at this
      · have := e4 (t - 34567) (by omega); rwa [show 34567 + (t - 34567) = t by omega] at this
    · exact h3 t (keygen_masked c)
  exact this ▸ h2

theorem new_pair (kt : KT zp) (b : Nat → Bool) (tr : Nat → Fin 3) {i : Nat} (hi : i < 5632) :
    newBits zp b tr (2 * jOf zp i) = decide (tr i = 2) ∧ newBits zp b tr (2 * jOf zp i + 1) = decide (tr i = 0) := by
  have l := jLt zp i
  have key : ∀ n, n / 2 = jOf zp i → newBits zp b tr n = if n % 2 = 0 then decide (tr i = 2) else decide (tr i = 0) := fun n hn => by
    have ex : ∃ i', i' < 5632 ∧ jOf zp i' = n / 2 := ⟨i, hi, hn.symm⟩
    have c := choose_spec ex
    have e : choose ex = i := jOf_inj kt c.1 hi (c.2.trans hn)
    unfold newBits
    rw [if_pos (by omega), dif_pos ex, e]
  exact ⟨by rw [key _ (by omega), if_pos (by omega)], by rw [key _ (by omega), if_neg (by omega)]⟩
theorem new_cand (kt : KT zp) (b : Nat → Bool) (tr : Nat → Fin 3) {m : Nat} (hm : m < 73) {j : Nat} (hj : j < 34) :
    candB (newBits zp b tr) (cOf zp m) j = (zp (34567 + m) - ((testVal (keyI tr) m : Int) : FP)).val.testBit j := by
  have ex : ∃ m', m' < 73 ∧ cOf zp m' = (15600 + 34 * cOf zp m + j - 15600) / 34 := ⟨m, hm, by omega⟩
  have c := choose_spec ex
  have e : choose ex = m := cOf_inj kt c.1 hm (c.2.trans (by omega))
  show newBits zp b tr (15600 + 34 * cOf zp m + j) = _
  unfold newBits
  rw [if_neg (by omega), dif_pos ex, e, show (15600 + 34 * cOf zp m + j - 15600) % 34 = j by omega]
theorem newBits_spare (b : Nat → Bool) (tr : Nat → Fin 3) {n : Nat} (h : Spare zp n) : newBits zp b tr n = b n := by
  unfold Spare at h
  unfold newBits
  split
  · next c => rw [if_pos c] at h; rw [dif_neg fun ⟨i, hi, e⟩ => h i hi e]
  · next c => rw [if_neg c] at h; rw [dif_neg fun ⟨i, hi, e⟩ => h i hi e]
theorem trOf_new (kt : KT zp) (b : Nat → Bool) (tr : Nat → Fin 3) {i : Nat} (hi : i < 5632) : trOf zp (newBits zp b tr) i = tr i := by
  obtain ⟨a, c⟩ := new_pair kt b tr hi
  unfold trOf
  rw [a, c]
  have : tr i = 0 ∨ tr i = 1 ∨ tr i = 2 := by omega
  rcases this with e | e | e <;> rw [e] <;> rfl
theorem fits_new (kt : KT zp) {b : Nat → Bool} (h : FitsK zp b) (tr : Nat → Fin 3) : FitsK zp (newBits zp b tr) := by
  have nv := fun m (hm : m < 73) => numN_val _ fun j hj => new_cand kt b tr hm hj
  refine ⟨fun j hj => ?_, fun c hc => ?_, fun m hm => ?_⟩
  · by_cases e : ∃ i, i < 5632 ∧ jOf zp i = j
    · obtain ⟨i, hi, rfl⟩ := e
      obtain ⟨a, c⟩ := new_pair kt b tr hi
      rw [jOf_zero kt hi, a, c]
      have : tr i = 0 ∨ tr i = 1 ∨ tr i = 2 := by omega
      rcases this with e | e | e <;> rw [e] <;> exact (Sig.Circ.iv_neg (by decide)).symm
    · have sp : ∀ n, n / 2 = j → Spare zp n := fun n hn => by
        unfold Spare; rw [if_pos (by omega)]; exact fun i hi x => e ⟨i, hi, x.trans hn⟩
      rw [newBits_spare b tr (sp _ (by omega)), newBits_spare b tr (sp _ (by omega))]; exact h.z j hj
  · by_cases e : ∃ m, m < 73 ∧ cOf zp m = c
    · obtain ⟨m, hm, rfl⟩ := e
      rw [cOf_one kt hm, nv m hm, Sig.Circ.iv_pos (Zp.val_lt _)]
    · rw [h.good c hc, Sig.Circ.numN_congr (b := candB (newBits zp b tr) c) (b' := candB b c) fun j hj =>
        newBits_spare b tr (n := 15600 + 34 * c + j) (by
          unfold Spare; rw [if_neg (by omega)]; exact fun m hm x => e ⟨m, hm, x.trans (by omega)⟩)]
  · rw [nv m hm, natCast_val, keyI_congr (tr' := tr) fun j hj => trOf_new kt b tr hj]; grind

theorem FitsK.lt {b : Nat → Bool} (h : FitsK zp b) {c : Nat} (hc : c < 92) (e : zp (34475 + c) = 1) :
    numN (candB b c) 34 < 16291530649 := by
  have := h.good c hc
  rw [e] at this
  refine Classical.byContradiction fun n => ?_
  rw [Sig.Circ.iv_neg n] at this
  exact one_ne_zero_P this
theorem fits_unique (kt : KT zp) {b b' : Nat → Bool} (h : FitsK zp b) (h' : FitsK zp b')
    (ht : ∀ i, i < 5632 → trOf zp b i = trOf zp b' i) (e : ∀ n, n < 18728 → Spare zp n → b n = b' n) : ∀ n, n < 18728 → b n = b' n :=
  fun n hn => by
  by_cases sp : Spare zp n
  · exact e n hn sp
  unfold Spare at sp
  by_cases c : n < 15600
  · rw [if_pos c] at sp
    obtain ⟨i, hi, x⟩ : ∃ i, i < 5632 ∧ jOf zp i = n / 2 :=
      Classical.byContradiction fun y => sp fun i hi x => y ⟨i, hi, x⟩
    have z := jOf_zero kt hi
    have a := bit_zero ((h.z _ (jLt zp i)).symm.trans z)
    have a' := bit_zero ((h'.z _ (jLt zp i)).symm.trans z)
    have t := ht i hi
    unfold trOf at t
    have both : b (2 * jOf zp i) = b' (2 * jOf zp i) ∧ b (2 * jOf zp i + 1) = b' (2 * jOf zp i + 1) := by
      revert a a' t
      cases b (2 * jOf zp i) <;> cases b' (2 * jOf zp i) <;> cases b (2 * jOf zp i + 1) <;> cases b' (2 * jOf zp i + 1) <;> decide
    have : n = 2 * jOf zp i ∨ n = 2 * jOf zp i + 1 := by omega
    rcases this with y | y <;> rw [y]
    · exact both.1
    · exact both.2
  · rw [if_neg c] at sp
    obtain ⟨m, hm, x⟩ : ∃ m, m < 73 ∧ cOf zp m = (n - 15600) / 34 :=
      Classical.byContradiction fun y => sp fun i hi x => y ⟨i, hi, x⟩
    have a := h.o m hm; have a' := h'.o m hm
    rw [keyI_congr ht] at a
    have g := cOf_one kt hm
    have := Sig.Circ.numN_inj (natCast_inj (h.lt (cLt _ _) g) (h'.lt (cLt _ _) g) (by grind)) ((n - 15600) % 34) (by omega)
    have y : 15600 + 34 * cOf zp m + (n - 15600) % 34 = n := by omega
    simp only [candB, Sig.Circ.drop, y] at this
    exact this
end LK

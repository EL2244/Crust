import Aggregate.Circuit.Statement.Gates
import Aggregate.Unregistered.Proof.Key.SigFullTri

open Aggregate.Circuit.Compact

namespace Aggregate.Circuit.Unregistered.SigFull

open Aggregate.Circuit.Rounds.Circ

def word : Term → ℕ
  | .rot j _ _ => j
  | .spread j _ _ => j

def dbl (mu : ℕ) : ℕ := Nat.lor mu (Nat.shiftLeft mu 64)

def rd (mu : ℕ) : Term → ℕ
  | .rot _ m r => Nat.land m.toNat (Nat.shiftRight (dbl mu) (Nat.mod r 64))
  | .spread _ b m => bif Nat.beq (Nat.land m.toNat mu) 0 then 0 else Nat.shiftLeft 1 b

def known (k : ℕ → ℕ) (mu : ℕ) (t : Term) : Bool :=
  bif Nat.beq (rd mu t) 0 then true else Nat.beq (Nat.land (rd mu t) (k (word t))) (rd mu t)

def allKnown (k : ℕ → ℕ) (mu : ℕ) : List Term → Bool
  | [] => true
  | t :: l => bif known k mu t then allKnown k mu l else false

def noReads (mu : ℕ) : List Term → Bool
  | [] => true
  | t :: l => bif Nat.beq (rd mu t) 0 then noReads mu l else false

def vanish (mu : ℕ) (e : WordExpr) : Bool := bif Nat.beq (Nat.land e.konst.toNat mu) 0 then noReads mu e.terms else false

def KB (k : ℕ → ℕ) : Bits := fun j s => s < 64 ∧ (k j).testBit s = true

theorem dbl_bit (mu r p : ℕ) (hp : p < 64) (h : mu.testBit p = true) :
    (Nat.shiftRight (dbl mu) (Nat.mod r 64)).testBit ((p + (64 - r % 64)) % 64) = true := by
  show ((mu ||| mu <<< 64) >>> (r % 64)).testBit _ = true
  rw [Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases g : r % 64 ≤ p
  · rw [show r % 64 + (p + (64 - r % 64)) % 64 = p by omega, h]; rfl
  · rw [show r % 64 + (p + (64 - r % 64)) % 64 = p + 64 by omega, Nat.add_sub_cancel, h]; simp

theorem land_bit (a b s : ℕ) : (Nat.land a b).testBit s = (a.testBit s && b.testBit s) := Nat.testBit_and a b s

theorem rd_spec (mu p : ℕ) (hp : p < 64) (h : mu.testBit p = true) (t : Term) :
    (∀ z, (t.eval z).getLsbD p = false) ∨
      ∃ s, (rd mu t).testBit s = true ∧ ∀ z, (t.eval z).getLsbD p = (z (word t)).getLsbD s := by
  cases t with
  | rot j m r =>
    simp only [Term.eval, getLsbD_rotl _ _ _ hp, BitVec.getLsbD_and, rd, word]
    cases hm : m.getLsbD ((p + (64 - r % 64)) % 64)
    · exact Or.inl fun z => by simp
    · refine Or.inr ⟨(p + (64 - r % 64)) % 64, ?_, fun z => by simp⟩
      rw [land_bit, dbl_bit mu r p hp h, Bool.and_true]; exact hm
  | spread j b m =>
    simp only [Term.eval, rd, word]
    cases hm : m.getLsbD p
    · exact Or.inl fun z => by split_ifs <;> simp [hm]
    · refine Or.inr ⟨b, ?_, fun z => by split_ifs with g <;> simp [hm, g]⟩
      have : Nat.beq (Nat.land m.toNat mu) 0 = false := by
        rw [Bool.eq_false_iff]; intro e
        have := congrArg (Nat.testBit · p) (Nat.eq_of_beq_eq_true e)
        simp only [land_bit, h, Nat.zero_testBit, Bool.and_true] at this
        exact absurd (hm.symm.trans this) (by simp)
      rw [this, cond_false]
      show (1 <<< b).testBit b = true
      simp [Nat.testBit_shiftLeft]

theorem known_sound {k : ℕ → ℕ} {mu : ℕ} {t : Term} (h : known k mu t = true) {z z' : ℕ → W} (a : Agree (KB k) z z')
    (p : ℕ) (hp : p < 64) (hm : mu.testBit p = true) : (t.eval z).getLsbD p = (t.eval z').getLsbD p := by
  rcases rd_spec mu p hp hm t with g | ⟨s, hs, g⟩
  · rw [g, g]
  · rw [g, g]
    by_cases h64 : s < 64
    · refine a _ s ⟨h64, ?_⟩
      unfold known at h
      cases e : Nat.beq (rd mu t) 0
      · rw [e, cond_false] at h
        have := congrArg (Nat.testBit · s) (Nat.eq_of_beq_eq_true h)
        simpa only [land_bit, hs, Bool.true_and] using this
      · rw [Nat.eq_of_beq_eq_true e] at hs; simp at hs
    · rw [BitVec.getLsbD_of_ge _ _ (by omega), BitVec.getLsbD_of_ge _ _ (by omega)]

theorem allKnown_mem {k : ℕ → ℕ} {mu : ℕ} : ∀ {l : List Term}, allKnown k mu l = true → ∀ t ∈ l, known k mu t = true
  | [], _ => by simp
  | t :: l, h => by
    unfold allKnown at h
    cases e : known k mu t
    · rw [e] at h; simp at h
    · rw [e, cond_true] at h
      intro u hu
      rcases List.mem_cons.1 hu with rfl | hu
      · exact e
      · exact allKnown_mem h u hu

theorem terms_bit {z z' : ℕ → W} (p : ℕ) : ∀ {l : List Term},
    (∀ t ∈ l, (t.eval z).getLsbD p = (t.eval z').getLsbD p) → (evalTerms z l).getLsbD p = (evalTerms z' l).getLsbD p
  | [], _ => rfl
  | t :: l, h => by
    simp only [evalTerms, BitVec.getLsbD_xor]
    rw [h t (by simp), terms_bit p fun u hu => h u (by simp [hu])]

theorem allKnown_sound {k : ℕ → ℕ} {mu : ℕ} {e : WordExpr} (h : allKnown k mu e.terms = true) {z z' : ℕ → W}
    (a : Agree (KB k) z z') (p : ℕ) (hp : p < 64) (hm : mu.testBit p = true) :
    (e.eval z).getLsbD p = (e.eval z').getLsbD p := by
  simp only [WordExpr.eval, BitVec.getLsbD_xor]
  rw [terms_bit p fun t ht => known_sound (allKnown_mem h t ht) a p hp hm]

theorem noReads_sound {mu : ℕ} (z : ℕ → W) (p : ℕ) (hp : p < 64) (hm : mu.testBit p = true) :
    ∀ {l : List Term}, noReads mu l = true → (evalTerms z l).getLsbD p = false
  | [], _ => by simp [evalTerms]
  | t :: l, h => by
    unfold noReads at h
    cases e : Nat.beq (rd mu t) 0
    · rw [e] at h; simp at h
    · rw [e, cond_true] at h
      simp only [evalTerms, BitVec.getLsbD_xor, noReads_sound z p hp hm h, Bool.xor_false]
      rcases rd_spec mu p hp hm t with g | ⟨s, hs, -⟩
      · exact g z
      · rw [Nat.eq_of_beq_eq_true e] at hs; simp at hs

theorem vanish_sound {mu : ℕ} {e : WordExpr} (h : vanish mu e = true) (z : ℕ → W) (p : ℕ) (hp : p < 64)
    (hm : mu.testBit p = true) : (e.eval z).getLsbD p = false := by
  unfold vanish at h
  cases g : Nat.beq (Nat.land e.konst.toNat mu) 0
  · rw [g] at h; simp at h
  · rw [g, cond_true] at h
    have := congrArg (Nat.testBit · p) (Nat.eq_of_beq_eq_true g)
    simp only [land_bit, hm, Nat.zero_testBit, Bool.and_true] at this
    simp only [WordExpr.eval, BitVec.getLsbD_xor, noReads_sound z p hp hm h, Bool.xor_false]
    exact this

def goC (k : ℕ → ℕ) (mu : ℕ) (f : Term → Option ℕ) : List Term → Option ℕ
  | [] => none
  | t :: l => bif known k mu t then goC k mu f l else bif allKnown k mu l then f t else none

theorem goC_sound {k : ℕ → ℕ} {mu : ℕ} {f : Term → Option ℕ} {y : ℕ} : ∀ {l : List Term}, goC k mu f l = some y →
    ∃ u rest, f u = some y ∧ (∀ t ∈ rest, known k mu t = true) ∧ ∀ z, evalTerms z l = u.eval z ^^^ evalTerms z rest
  | [], h => by simp [goC] at h
  | t :: l, h => by
    unfold goC at h
    cases e : known k mu t
    · rw [e, cond_false] at h
      cases e' : allKnown k mu l
      · rw [e'] at h; simp at h
      · rw [e', cond_true] at h
        exact ⟨t, l, h, allKnown_mem e', fun z => rfl⟩
    · rw [e, cond_true] at h
      obtain ⟨u, rest, h1, h2, h3⟩ := goC_sound h
      refine ⟨u, t :: rest, h1, fun v hv => ?_, fun z => ?_⟩
      · rcases List.mem_cons.1 hv with rfl | hv
        · exact e
        · exact h2 v hv
      · simp only [evalTerms, h3]; ac_rfl

section Order
variable (ix dm : ℕ → ℕ) (lo : ℕ)

def kn (loc j : ℕ) : ℕ :=
  bif Nat.ble lo (ix j) then Nat.shiftRight loc (Nat.mul 64 (Nat.sub (ix j) lo)) else dm (ix j)

def src (mu r : ℕ) : ℕ := Nat.mod (Nat.shiftRight (dbl mu) (Nat.mod r 64)) 18446744073709551616

def target (loc mu : ℕ) : Term → Option ℕ
  | .rot j m r =>
    bif Nat.ble lo (ix j) && Nat.beq (Nat.land m.toNat (src mu r)) (src mu r) &&
        Nat.beq (Nat.land (src mu r) (kn ix dm lo loc j)) 0
      then some (Nat.lor loc (Nat.shiftLeft (src mu r) (Nat.mul 64 (Nat.sub (ix j) lo)))) else none
  | .spread .. => none

def step (loc : ℕ) (x : AndW) (mu : ℕ) : Option ℕ :=
  bif Nat.ble mu 18446744073709551615 && allKnown (kn ix dm lo loc) mu x.1.terms &&
      (allKnown (kn ix dm lo loc) mu x.2.1.terms || vanish mu x.1)
    then goC (kn ix dm lo loc) mu (target ix dm lo loc mu) x.2.2.1.terms else none

def OkOn (x : AndW) (mu : ℕ) (z : ℕ → W) : Prop :=
  ∀ p < 64, mu.testBit p = true → ((x.1.eval z).getLsbD p && (x.2.1.eval z).getLsbD p) = (x.2.2.1.eval z).getLsbD p

theorem src_bit (mu r s : ℕ) (hmu : mu < 2 ^ 64) :
    (src mu r).testBit s = true ↔ s < 64 ∧ mu.testBit ((s + r % 64) % 64) = true := by
  show (((mu ||| mu <<< 64) >>> (r % 64)) % 2 ^ 64).testBit s = true ↔ _
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hs : s < 64
  · by_cases g : r % 64 + s < 64
    · rw [show (s + r % 64) % 64 = r % 64 + s by omega]; simp [hs, show ¬ r % 64 + s ≥ 64 by omega]
    · rw [show (s + r % 64) % 64 = r % 64 + s - 64 by omega,
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hmu (Nat.pow_le_pow_right (by norm_num) (by omega)))]
      simp [hs, show r % 64 + s ≥ 64 by omega]
  · simp [hs]

theorem kn_hi {loc j : ℕ} (h : lo ≤ ix j) (s : ℕ) :
    (kn ix dm lo loc j).testBit s = loc.testBit (64 * (ix j - lo) + s) := by
  unfold kn
  rw [Nat.ble_eq_true_of_le h, cond_true]
  exact Nat.testBit_shiftRight ..

theorem kn_lo {loc j : ℕ} (h : ix j < lo) : kn ix dm lo loc j = dm (ix j) := by
  unfold kn
  rw [show Nat.ble lo (ix j) = false from Bool.eq_false_iff.2 fun e => absurd (Nat.le_of_ble_eq_true e) (by omega),
    cond_false]

theorem target_spec {loc loc' mu : ℕ} {u : Term} (h : target ix dm lo loc mu u = some loc') :
    ∃ j m r, u = .rot j m r ∧ lo ≤ ix j ∧ loc' = loc ||| src mu r <<< (64 * (ix j - lo)) ∧
      ∀ s, (src mu r).testBit s = true → m.getLsbD s = true ∧ (kn ix dm lo loc j).testBit s = false := by
  rcases u with ⟨j, m, r⟩ | _
  swap
  · simp [target] at h
  simp only [target] at h
  rw [Bool.cond_eq_ite] at h
  split_ifs at h with h0
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h0
  obtain ⟨⟨hlo, hm⟩, hnew⟩ := h0
  refine ⟨j, m, r, rfl, hlo, (Option.some.inj h).symm, fun s hs => ⟨?_, ?_⟩⟩
  · have := congrArg (Nat.testBit · s) hm
    simp only [land_bit, hs, Bool.and_true] at this
    exact this
  · have := congrArg (Nat.testBit · s) hnew
    simpa only [land_bit, hs, Nat.zero_testBit, Bool.true_and] using this

theorem kn_upd (hix : Function.Injective ix) {loc T j : ℕ} (hlo : lo ≤ ix j) (hT : ∀ s, T.testBit s = true → s < 64)
    (j' s : ℕ) : KB (kn ix dm lo loc) j' s ∨ (j' = j ∧ T.testBit s = true) ↔
      KB (kn ix dm lo (loc ||| T <<< (64 * (ix j - lo)))) j' s := by
  unfold KB
  by_cases g : lo ≤ ix j'
  · rw [kn_hi ix dm lo g, kn_hi ix dm lo g, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq]
    constructor
    · rintro (⟨a, b⟩ | ⟨rfl, b⟩)
      · exact ⟨a, Or.inl b⟩
      · exact ⟨hT s b, Or.inr ⟨by omega, by rw [Nat.add_sub_cancel_left]; exact b⟩⟩
    · rintro ⟨a, b | ⟨b, c⟩⟩
      · exact Or.inl ⟨a, b⟩
      · have := hT _ c
        have e : ix j' = ix j := by omega
        rw [e, Nat.add_sub_cancel_left] at c
        exact Or.inr ⟨hix e, c⟩
  · rw [kn_lo ix dm lo (by omega), kn_lo ix dm lo (by omega)]
    exact ⟨fun a => a.elim id fun b => absurd hlo (b.1 ▸ g), Or.inl⟩

theorem def_tri {K : Bits} {x : AndW} {mu j : ℕ} {T : ℕ → Prop} (R : (ℕ → W) → W) (r : ℕ) (hr : r < 64)
    (hT : ∀ s, T s ↔ s < 64 ∧ mu.testBit ((s + r) % 64) = true) (hnew : ∀ s, T s → ¬ K j s)
    (hc : ∀ z s, T s → (x.2.2.1.eval z).getLsbD ((s + r) % 64) = ((z j).getLsbD s ^^ (R z).getLsbD ((s + r) % 64)))
    (hk : ∀ z z', Agree K z z' → ∀ p < 64, mu.testBit p = true → (R z).getLsbD p = (R z').getLsbD p ∧
      ((x.1.eval z).getLsbD p && (x.2.1.eval z).getLsbD p) = ((x.1.eval z').getLsbD p && (x.2.1.eval z').getLsbD p)) :
    Tri K (fun j' s => K j' s ∨ (j' = j ∧ T s)) (OkOn x mu) := by
  have hG : ∀ (v : W) s, s < 64 → (v.rotateLeft (64 - r)).getLsbD s = v.getLsbD ((s + r) % 64) := by
    intro v s hs
    rw [getLsbD_rotl _ _ _ hs, show (s + (64 - (64 - r) % 64)) % 64 = (s + r) % 64 by omega]
  refine (tri_def K (fun j' s => j' = j ∧ T s)
    (fun z _ => ((x.1.eval z &&& x.2.1.eval z) ^^^ R z).rotateLeft (64 - r)) ?_ ?_).congr fun z => ?_
  · rintro _ s ⟨rfl, hs⟩; exact hnew s hs
  · rintro z z' a _ s ⟨rfl, hs⟩
    obtain ⟨hs64, hp⟩ := (hT s).1 hs
    obtain ⟨e1, e2⟩ := hk z z' a _ (Nat.mod_lt _ (by norm_num)) hp
    rw [hG _ s hs64, hG _ s hs64, BitVec.getLsbD_xor, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_and,
      e1, e2]
  · constructor
    · intro a p hp hm'
      have e : ((p + (64 - r)) % 64 + r) % 64 = p := by omega
      have hs : T ((p + (64 - r)) % 64) := (hT _).2 ⟨Nat.mod_lt _ (by norm_num), by rw [e]; exact hm'⟩
      have e1 := a j _ ⟨rfl, hs⟩
      have e2 := hc z _ hs
      rw [hG _ _ (Nat.mod_lt _ (by norm_num)), BitVec.getLsbD_xor, BitVec.getLsbD_and] at e1
      rw [e] at e1 e2
      rw [e2, e1, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    · rintro o _ s ⟨rfl, hs⟩
      obtain ⟨hs64, hp⟩ := (hT s).1 hs
      have e1 := o _ (Nat.mod_lt _ (by norm_num)) hp
      rw [hc z s hs] at e1
      rw [hG _ s hs64, BitVec.getLsbD_xor, BitVec.getLsbD_and, e1, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

theorem step_sound (hix : Function.Injective ix) {loc loc' mu : ℕ} {x : AndW} (h : step ix dm lo loc x mu = some loc') :
    mu < 2 ^ 64 ∧ Tri (KB (kn ix dm lo loc)) (KB (kn ix dm lo loc')) (OkOn x mu) := by
  unfold step at h
  rw [Bool.cond_eq_ite] at h
  split_ifs at h with h0
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at h0
  obtain ⟨⟨hmu, ha⟩, hb⟩ := h0
  replace hmu : mu < 2 ^ 64 := by omega
  refine ⟨hmu, ?_⟩
  obtain ⟨u, rest, h1, h2, h3⟩ := goC_sound h
  obtain ⟨j, m, r, rfl, hlo, rfl, hs⟩ := target_spec ix dm lo h1
  refine (def_tri (j := j) (fun z => x.2.2.1.konst ^^^ evalTerms z rest) (r % 64) (Nat.mod_lt _ (by norm_num))
    (fun s => src_bit mu r s hmu) (fun s t k => ?_) (fun z s t => ?_) fun z z' a p hp hm => ⟨?_, ?_⟩).cast
    (fun _ _ => Iff.rfl) (kn_upd ix dm lo hix hlo fun s t => ((src_bit mu r s hmu).1 t).1)
  · exact absurd (k.2.symm.trans (hs s t).2) (by simp)
  · have hs64 := ((src_bit mu r s hmu).1 t).1
    rw [WordExpr.eval, h3, BitVec.getLsbD_xor, BitVec.getLsbD_xor, BitVec.getLsbD_xor, Term.eval,
      getLsbD_rotl _ _ _ (Nat.mod_lt _ (by norm_num)), show ((s + r % 64) % 64 + (64 - r % 64)) % 64 = s by omega,
      BitVec.getLsbD_and, (hs s t).1, Bool.and_true, Bool.xor_left_comm]
  · rw [BitVec.getLsbD_xor, BitVec.getLsbD_xor, terms_bit _ fun t ht => known_sound (h2 t ht) a p hp hm]
  · rcases hb with hb | hb
    · rw [allKnown_sound ha a p hp hm, allKnown_sound hb a p hp hm]
    · rw [vanish_sound hb z p hp hm, vanish_sound hb z' p hp hm, Bool.false_and, Bool.false_and]

end Order

end Aggregate.Circuit.Unregistered.SigFull

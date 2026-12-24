/- What each oracle reads, and the binding of Theorem 5(a) and (b) under the event Inj. -/
import Joint
namespace DiversifiedKem
open Finset

/-- the point P = (mu, ad, d, g, H(b)) -/
@[ext] structure Point where
  mu : Seed
  ad : W
  d : Ix
  g : W
  h : W
/-- a seed of 247 bits -/
def Short (mu : Seed) : Prop := ∀ j, 247 ≤ j → mu j = false

variable {R : Type} [CommRing R] (co : R ≃+ (Fin 256 → Zq)) (O : Ora R)

def point (a : Address) (mu : Seed) (ad : W) : Point := ⟨mu, ad, a.d, a.g, O.H a.b⟩
/-- the map P ↦ u of Lemma 1 -/
def uOf (p : Point) : Fin 4 → P := fun k =>
  RdR co 11 (∑ j, (O.Gc p.mu p.ad p.d p.g p.h).1 j * (O.X p.d p.g).1 j k + (O.Gc p.mu p.ad p.d p.g p.h).2.1 k) (O.Tu k)
/-- the event of Lemma 1 -/
def Inj : Prop := ∀ p p' : Point, Short p.mu → Short p'.mu → uOf co O p = uOf co O p' → p = p'

/-- u is a function of the point, x is the index masked by M(mu, ad), and K = G(P, w) -/
theorem enc_point (a : Address) (mu : Seed) (ad : W) (w : Option W) :
    let p := point O a mu ad
    (Enc co O a mu ad w).1.u = uOf co O p ∧ (Enc co O a mu ad w).1.x = p.d ^^^ O.M p.mu p.ad ∧
      (Enc co O a mu ad w).2 = O.K p.mu p.ad p.d p.g p.h w := ⟨rfl, rfl, rfl⟩

/-- two encryptions with one u, to any addresses, are at one point -/
theorem enc_binding (inj : Inj co O) {a a' : Address} {mu mu' : Seed} {ad ad' : W} {w w' : Option W}
    (s : Short mu) (s' : Short mu') (e : (Enc co O a mu ad w).1.u = (Enc co O a' mu' ad' w').1.u) :
    point O a mu ad = point O a' mu' ad' := inj _ _ s s' e

/-- two acceptances of one u, by any keys and under any labels, agree on seed, label, index, address word and H(b),
and on the shared key if the context words agree -/
theorem dec_binding (inj : Inj co O) {dk dk' ad ad' K K' : W} {c c' : Ct} {cx cx' : Ix → Option W} {d d' : Ix} {mu mu' : Seed}
    (h : Dec co O dk c ad cx = some (d, mu, K)) (h' : Dec co O dk' c' ad' cx' = some (d', mu', K')) (e : c.u = c'.u) :
    mu = mu' ∧ ad = ad' ∧ d = d' ∧ O.F dk d = O.F dk' d ∧ O.H (Addr co O dk d).b = O.H (Addr co O dk' d).b ∧
      (cx d = cx' d → K = K') := by
  obtain ⟨s, -, a⟩ := dec_sound co O dk c ad cx d mu K h
  obtain ⟨s', -, a'⟩ := dec_sound co O dk' c' ad' cx' d' mu' K' h'
  have p := enc_binding co O inj s s' (w := cx d) (w' := cx' d')
    ((congrArg (·.1.u) a).symm.trans (e.trans (congrArg (·.1.u) a')))
  obtain rfl : mu = mu' := congrArg Point.mu p
  obtain rfl : ad = ad' := congrArg Point.ad p
  obtain rfl : d = d' := congrArg Point.d p
  have g : O.F dk d = O.F dk' d := congrArg Point.g p
  have b : O.H (Addr co O dk d).b = O.H (Addr co O dk' d).b := congrArg Point.h p
  refine ⟨rfl, rfl, rfl, g, b, fun w => ?_⟩
  have k : K = O.K mu ad d (O.F dk d) (O.H (Addr co O dk d).b) (cx d) := congrArg (·.2) a
  have k' : K' = O.K mu ad d (O.F dk' d) (O.H (Addr co O dk' d).b) (cx' d) := congrArg (·.2) a'
  rw [k, k', g, b, w]

/-! Oracles that meet Inj and under which every encryption is accepted: the secret and r are zero, and e1 spells out the point. -/
def spell (p : Point) : Fin 4 → P :=
  ![fun i => bit (p.mu i) + 2 * bit (p.d.getLsbD i), fun i => bit (p.ad.getLsbD i), fun i => bit (p.g.getLsbD i),
    fun i => bit (p.h.getLsbD i)]
def spellO : Ora R :=
  ⟨0, 0, fun _ => 0, fun dk _ => dk, fun _ _ => 0, fun _ _ _ => 0, fun _ => 0,
    fun mu ad d g h => (0, fun k => ofZ co fun i => 2 ^ 21 * spell ⟨mu, ad, d, g, h⟩ k i, 0), fun _ _ => 0, fun _ _ _ _ _ _ => 0⟩

theorem bit_range (b : Bool) : 0 ≤ bit b ∧ bit b ≤ 1 := by cases b <;> simp [bit]
theorem bit_inj {a b : Bool} (h : bit a = bit b) : a = b := by revert h; cases a <;> cases b <;> simp [bit]
theorem toZ_ofZ (p : P) (i) : toZ co (ofZ co p) i = p i % 2 ^ 32 := by
  rw [toZ, co_ofZ, ZMod.val_intCast]; norm_num
theorem uOf_spell (p : Point) : uOf co (spellO co) p = spell p := by
  funext k i
  have r : 0 ≤ spell p k i ∧ spell p k i < 4 := by
    have one : ∀ b, 0 ≤ bit b ∧ bit b < 4 := fun b => by have := bit_range b; omega
    fin_cases k
    · have := bit_range (p.mu i); have := bit_range (p.d.getLsbD i)
      show 0 ≤ bit (p.mu i) + 2 * bit (p.d.getLsbD i) ∧ bit (p.mu i) + 2 * bit (p.d.getLsbD i) < 4
      omega
    all_goals exact one _
  simp only [uOf, spellO, Pi.zero_apply, zero_mul, sum_const_zero, zero_add, RdR, toZ_ofZ, Rd]
  generalize spell p k i = v at r ⊢
  norm_num only; omega
theorem word_eq {n : ℕ} (hn : n ≤ 256) {a b : BitVec n} (h : ∀ i : Fin 256, bit (a.getLsbD i) = bit (b.getLsbD i)) : a = b :=
  BitVec.eq_of_getLsbD_eq fun i hi => bit_inj (h ⟨i, by omega⟩)

theorem inj_holds : Inj co (spellO co) ∧ ∀ dk d mu ad cx, Short mu →
    Dec co (spellO co) dk (Enc co (spellO co) (Addr co (spellO co) dk d) mu ad (cx d)).1 ad cx
      = some (d, mu, (Enc co (spellO co) (Addr co (spellO co) dk d) mu ad (cx d)).2) := by
  refine ⟨fun p p' s s' e => ?_, fun dk d mu ad cx s => good_accepts co _ dk d mu ad cx s (fun _ => 2 ^ 26) (fun i => ?_) ?_⟩
  · rw [uOf_spell, uOf_spell] at e
    have e0 : ∀ i : Fin 256, bit (p.mu i) = bit (p'.mu i) ∧ bit (p.d.getLsbD i) = bit (p'.d.getLsbD i) := fun i => by
      have : bit (p.mu i) + 2 * bit (p.d.getLsbD i) = bit (p'.mu i) + 2 * bit (p'.d.getLsbD i) := congrFun (congrFun e 0) i
      have := bit_range (p.mu i); have := bit_range (p'.mu i); omega
    refine Point.ext (funext fun j => ?_) (word_eq le_rfl (congrFun (congrFun e 1))) (word_eq (by norm_num) fun i => (e0 i).2)
      (word_eq le_rfl (congrFun (congrFun e 2))) (word_eq le_rfl (congrFun (congrFun e 3)))
    by_cases h : j < 247
    · exact bit_inj (e0 ⟨j, by omega⟩).1
    · rw [s j (by omega), s' j (by omega)]
  · simp [xi, coins, spellO, eps, co_ofZ, toZ]
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _; norm_num

#print axioms enc_point
#print axioms enc_binding
#print axioms dec_binding
#print axioms inj_holds
end DiversifiedKem

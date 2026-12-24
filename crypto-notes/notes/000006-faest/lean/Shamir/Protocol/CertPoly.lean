import Shamir.Protocol.Layout
import Shamir.Protocol.Defs
import Rep3.Protocol.CheckPoly
import Rep3.Protocol.Strings
/-! A random combination of sharings, one of which is not consistent, is rarely consistent. -/
namespace Faest.Shamir.Cert
open Rep3 Rep3.Three Rep3.Three.Chk
open List (finRange range)
variable {n ν : Nat} {ι : Type}

def Adds (Ψ : (Item → K) → K) : Prop := ∀ x y, Ψ (fun it => x it + y it) = Ψ x + Ψ y

theorem Adds.zero {Ψ} (h : Adds Ψ) : Ψ (fun _ => 0) = 0 := by
  have := h (fun _ => 0) fun _ => 0
  simp only [K.add_zero] at this; grind

theorem Adds.total {Ψ} (h : Adds Ψ) (l : List ι) (g : ι → Item → K) :
    Rep3.total l (fun a => Ψ (g a)) = Ψ fun it => Rep3.total l (g · it) := by
  induction l with
  | nil => exact h.zero.symm
  | cons a l ih => simp only [total_cons, ih]; exact (h ..).symm

theorem Adds.eval {Ψ} (h : Adds Ψ) (c : Table n ν) (x : Item → Sharing n ν) :
    c.eval (fun i p => Ψ (x · i p)) = Ψ fun it => c.eval (x it) := by
  have t (b : Bool) (y : Item → K) : times b (Ψ y) = Ψ fun it => times b (y it) := by
    cases b
    · exact h.zero.symm
    · rfl
  simp only [Table.eval, sum, t, h.total]

/-- A form with coefficients in F₂ that reads only the shares of honest members. -/
structure Form (honest : Fin n → Prop) (φ : Sharing n ν → K) : Prop where
  comm : ∀ Ψ, Adds Ψ → ∀ x : Item → Sharing n ν, φ (fun i p => Ψ (x · i p)) = Ψ fun it => φ (x it)
  reads : ∀ x y, (∀ i, honest i → x i = y i) → φ x = φ y

theorem eval_reads {c : Table n ν} {H : Members n} (hc : ∀ j q, H j = false → c j q = false) {x y : Sharing n ν}
    (h : ∀ i, H i = true → x i = y i) : c.eval x = c.eval y := by
  refine total_congr fun i _ => total_congr fun p _ => ?_
  cases e : H i
  · simp [hc i p e, times]
  · rw [h i e]

theorem exists_form (S : Scheme n) {H} (L : S.LawsFor H) {honest : Fin n → Prop} (hH : ∀ i, H i = true → honest i) {x : Sharing n S.ν}
    (hx : ¬ ∃ z, S.valid z = true ∧ ∀ i, honest i → x i = z i) :
    ∃ φ, Form honest φ ∧ φ x ≠ 0 ∧ ∀ z, S.valid z = true → φ z = 0 := by
  have rr (x y : Sharing n S.ν) (h : ∀ i, honest i → x i = y i) : S.recovered H x = S.recovered H y :=
    funext fun i => funext fun p => eval_reads (L.recoverReads i p) fun j hj => h j (hH j hj)
  have rc (Ψ) (h : Adds Ψ) (x : Item → Sharing n S.ν) :
      S.recovered H (fun i p => Ψ (x · i p)) = fun i p => Ψ fun it => S.recovered H (x it) i p :=
    funext fun i => funext fun p => h.eval _ x
  by_cases v : S.valid (S.recovered H x) = true
  · obtain ⟨i, hi, p, ne⟩ : ∃ i, honest i ∧ ∃ p, x i p ≠ S.recovered H x i p :=
      Classical.byContradiction fun no => hx ⟨_, v, fun i hi => funext fun p => Classical.byContradiction fun ne => no ⟨i, hi, p, ne⟩⟩
    refine ⟨fun y => y i p + S.recovered H y i p, ⟨fun Ψ h x => ?_, fun x y h => ?_⟩, by grind, fun z hz => ?_⟩
    · rw [rc Ψ h]; exact (h ..).symm
    · rw [rr x y h, h i hi]
    · simp [L.recover z hz]
  · obtain ⟨c, hc, ne⟩ : ∃ c ∈ S.checks, c.eval (S.recovered H x) ≠ 0 := by simpa [Scheme.valid] using v
    refine ⟨fun y => c.eval (S.recovered H y), ⟨fun Ψ h x => ?_, fun x y h => ?_⟩, ne, fun z hz => ?_⟩
    · rw [rc Ψ h]; exact h.eval c fun it => S.recovered H (x it)
    · simp only [rr x y h]
    · simp only [L.recover z hz]
      simpa [Scheme.valid] using List.all_eq_true.1 hz c hc

def bitsOf (fresh : Items) (y : Item → K) : Bits := fresh.flatMap fun e => e.2.encode (y e.1)

theorem length_bitsOf (fresh : Items) (y) : (bitsOf fresh y).length = (fresh.map (·.2.size)).sum := by
  simp [bitsOf, List.length_flatMap]

theorem bitsOf_add (fresh : Items) (x y) : bitsOf fresh (fun it => x it + y it) = bitsOf fresh x ⊻ bitsOf fresh y := by
  induction fresh with
  | nil => rfl
  | cons e l ih =>
    simp only [bitsOf, List.flatMap_cons] at ih ⊢
    rw [append_xor (by simp), encode_xorBits, ih]

theorem combination_add (s mo γ fresh) : Adds (combination s mo γ fresh) := fun x y => by
  have e (j) : mo.element (bitsOf fresh fun it => x it + y it) j = mo.element (bitsOf fresh x) j + mo.element (bitsOf fresh y) j := by
    rw [bitsOf_add, Layout.element_xor _ (by simp [length_bitsOf])]
  simp only [combination]
  rw [← total_add]
  refine total_congr fun j _ => ?_
  have := e j
  unfold bitsOf at this
  rw [this]
  generalize monomial s γ (mo.mono j) = a
  grind

theorem exists_element {fresh : Items} {y : Item → K} {e} {L : Layout} (keeps : L.Keeps (bitCount fresh)) (he : e ∈ fresh)
    (hy : e.2.proj (y e.1) ≠ 0) : ∃ j, j < L.count ∧ L.element (bitsOf fresh y) j ≠ 0 := by
  refine Classical.byContradiction fun no => hy (decode_zeros _ fun i => ?_)
  have all (k) : bitAt (bitsOf fresh y) k = false := by
    have z (k) : bitAt ((range (bitCount fresh)).map fun _ => false) k = false := by simp only [bitAt_range, Bool.and_false]
    rw [keeps _ ((range (bitCount fresh)).map fun _ => false) (length_bitsOf ..) (by simp) (List.map_congr_left fun j hj => ?_), z]
    rw [L.element_zeros z]
    exact Classical.byContradiction fun ne => no ⟨j, List.mem_range.1 hj, ne⟩
  by_cases l : i < (e.2.encode (y e.1)).length
  · obtain ⟨k, hk, ek⟩ := List.getElem_of_mem (List.mem_flatMap.2 ⟨e, he, List.getElem_mem l⟩ : _ ∈ bitsOf fresh y)
    rw [bitAt_of_lt l, ← ek, ← bitAt_of_lt hk]
    exact all k
  · exact bitAt_of_le (by omega)

def Distinct (s : Nat) (mo : Weights) (fresh : Items) : Prop := mo.Keeps (bitCount fresh) ∧ ∀ j, j < mo.count →
  0 < mo.mono j ∧ mo.mono j < 2 ^ s ∧ ∀ j', j' < mo.count → mo.mono j = mo.mono j' → j = j'

theorem poly_rare {s : Nat} (hs : s ≤ 32) {fresh : Items} {mo} (hc : Distinct s mo fresh) {y : Item → K} {e} (he : e ∈ fresh)
    (hy : e.2.proj (y e.1) ≠ 0) (c : K) (w : Nat → K) :
    avg (fun v : Fin 32 → K => ind (c + combination s mo (fun k => coinAt v k + w k) fresh y = 0)) ≤ 32 / 2 ^ 128 := by
  obtain ⟨j, hj, ne⟩ := exists_element hc.1 he hy
  let co : Nat → K := fun | 0 => c | j + 1 => mo.element (bitsOf fresh y) j
  let nu : Nat → Nat := fun | 0 => 0 | j + 1 => mo.mono j
  let ex (j b : Nat) : Nat := if (nu j).testBit b then 1 else 0
  have sz := schwartzZippel_le co ex (N := 32) s hs (range (mo.count + 1)) 32 (fun a _ => ?_) ?_
    ⟨j + 1, List.mem_range.2 (by omega), ne⟩
  · unfold Rare at sz
    rw [avg_toss fun t => ind (total _ (fun a => mono s t (ex a) * co a) = 0),
      ← (Reg.funMap fun i : Fin 32 => Reg.gf_add_right (w i))] at sz
    refine Rat.le_trans (avg_mono fun v => ind_mono (Iff.mp ?_)) sz
    have m (a) : mono s (coinAt fun i : Fin 32 => v i + w i) (ex a) = monomial s (fun k => coinAt v k + w k) (nu a) :=
      prod_congr fun b hb => by
        have : b < 32 := by have := List.mem_range.1 hb; omega
        simp only [ex, coinAt, this, dite_true]
        split <;> grind
    have one : monomial s (fun k => coinAt v k + w k) (nu 0) = 1 := by
      simp only [monomial, nu, Nat.zero_testBit]; exact Thr.Shamir.prodL_one fun _ => rfl
    simp only [m, List.range_succ_eq_map, total_cons, one, K.one_mul, total_map]
    rfl
  · have (l : List Nat) : (l.map (ex a)).sum ≤ l.length := by
      induction l with
      | nil => simp
      | cons b l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ex] at ih ⊢; split <;> omega
    have := this (range s)
    simp only [List.length_range] at this; omega
  · refine List.Pairwise.imp_of_mem (fun {a b} ha hb (lt : a < b) => ?_) List.pairwise_lt_range
    have ha := List.mem_range.1 ha
    have hb := List.mem_range.1 hb
    have small (a) (h : a < mo.count + 1) : nu a < 2 ^ s := by
      cases a with
      | zero => exact Nat.two_pow_pos s
      | succ a => exact (hc.2 a (by omega)).2.1
    have ne : nu a ≠ nu b := by
      obtain _ | b := b
      · omega
      obtain _ | a := a
      · exact Nat.ne_of_lt (hc.2 b (by omega)).1
      · exact fun e => by have := (hc.2 a (by omega)).2.2 b (by omega) e; omega
    refine Classical.byContradiction fun no => ne (Nat.eq_of_testBit_eq fun i => ?_)
    have ha := small a ha
    have hb := small b hb
    by_cases l : i < s
    · have : ex a i = ex b i := Classical.byContradiction fun ne => no ⟨i, l, ne⟩
      simp only [ex] at this
      cases x : (nu a).testBit i <;> cases y : (nu b).testBit i <;> simp_all
    · have p := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_of_not_lt l)
      rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]

theorem cert_rare (S : Scheme n) {H} (L : S.LawsFor H) {honest : Fin n → Prop} (hH : ∀ i, H i = true → honest i)
    {s : Nat} (hs : s ≤ 32) {fresh : Items} {mo} (hc : Distinct s mo fresh) (x : Item → Sharing n S.ν) (pad : Item) {e} (he : e ∈ fresh)
    (field : ∀ i, honest i → ∀ p, e.2.proj (x e.1 i p) = x e.1 i p)
    (hx : ¬ ∃ z, S.valid z = true ∧ ∀ i, honest i → x e.1 i = z i) (w : Nat → K) :
    avg (fun v : Fin 32 → K => ind (∃ z, S.valid z = true ∧ ∀ i, honest i →
      (fun p => x pad i p + combination s mo (fun k => coinAt v k + w k) fresh (x · i p)) = z i)) ≤ 32 / 2 ^ 128 := by
  obtain ⟨φ, f, ne, van⟩ := exists_form S L hH hx
  have hy : e.2.proj (φ (x e.1)) ≠ 0 := by
    rw [← f.comm (fun y => e.2.proj (y e.1)) (fun _ _ => e.2.proj_add ..) x, f.reads _ (x e.1) fun i hi => funext (field i hi)]
    exact ne
  refine Rat.le_trans (avg_mono fun v => ind_mono fun ⟨z, hz, ez⟩ => ?_) (poly_rare hs hc he (y := fun it => φ (x it)) hy (φ (x pad)) w)
  rw [← f.comm (fun y => y pad + combination s mo (fun k => coinAt v k + w k) fresh y)
    (fun a b => by simp only []; rw [combination_add]; grind) x, f.reads _ z ez]
  exact van z hz

end Faest.Shamir.Cert

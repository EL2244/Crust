import Refine.Frazil.Statement.Honest
import Refine.Frazil.Proof.Garble.Facts
import Refine.SeedEngine.Proof.Galois
import Refine.SeedEngine.Proof.Large.Field
import SeedEngine.Proof.SharingTools
/-! # Sharings, forms and pads -/
noncomputable section
namespace Refine.Frazil.Honest
open Aeneas Aeneas.Std Rust frazil Refine.SeedEngine Refine.SeedEngine.Proof Refine.Frazil.Proof Classical Polynomial
open frazil.profile (Profile)
open seed_engine.keys (Keys)
open Common (Bytes)
open Refine.SeedEngine.Large (P Fp Six inSix pointP)

namespace Shares
variable {R : Type} [CommRing R] {x : ℕ → R} {a : R} {S S' d d' : ℕ} {y y' : ℕ → R} {v v' : R}
theorem congr (h : Shares x a d S y v) (hy : ∀ j ∈ members S, y j = y' j) (hv : v = v') : Shares x a d S y' v' := by
  obtain ⟨g, h1, h2, h3⟩ := h
  exact ⟨g, h1, h2.trans hv, fun j hj => (h3 j hj).trans (hy j hj)⟩
theorem mono (h : Shares x a d S y v) (hd : d ≤ d') : Shares x a d' S y v := by
  obtain ⟨g, h1, h2, h3⟩ := h
  exact ⟨g, h1.trans hd, h2, h3⟩
theorem subset (h : Shares x a d S y v) (hS : members S' ⊆ members S) : Shares x a d S' y v := by
  obtain ⟨g, h1, h2, h3⟩ := h
  exact ⟨g, h1, h2, fun j hj => h3 j (hS hj)⟩
theorem const (x : ℕ → R) (a : R) (d S : ℕ) (c : R) : Shares x a d S (fun _ => c) c :=
  ⟨C c, by simp, by simp, fun _ _ => by simp⟩
theorem add (h : Shares x a d S y v) (h' : Shares x a d S y' v') : Shares x a d S (fun j => y j + y' j) (v + v') := by
  obtain ⟨g, h1, h2, h3⟩ := h
  obtain ⟨g', h1', h2', h3'⟩ := h'
  exact ⟨g + g', natDegree_add_le_of_degree_le h1 h1', by rw [eval_add, h2, h2'], fun j hj => by rw [eval_add, h3 j hj, h3' j hj]⟩
theorem neg (h : Shares x a d S y v) : Shares x a d S (fun j => -y j) (-v) := by
  obtain ⟨g, h1, h2, h3⟩ := h
  exact ⟨-g, by simpa using h1, by rw [eval_neg, h2], fun j hj => by rw [eval_neg, h3 j hj]⟩
theorem sub (h : Shares x a d S y v) (h' : Shares x a d S y' v') : Shares x a d S (fun j => y j - y' j) (v - v') := by
  simpa only [sub_eq_add_neg] using h.add h'.neg
theorem mul (h : Shares x a d S y v) (h' : Shares x a d' S y' v') : Shares x a (d + d') S (fun j => y j * y' j) (v * v') := by
  obtain ⟨g, h1, h2, h3⟩ := h
  obtain ⟨g', h1', h2', h3'⟩ := h'
  exact ⟨g * g', natDegree_mul_le.trans (Nat.add_le_add h1 h1'), by rw [eval_mul, h2, h2'], fun j hj => by rw [eval_mul, h3 j hj, h3' j hj]⟩
theorem mul_left (h : Shares x a d S y v) (c : R) : Shares x a d S (fun j => c * y j) (c * v) := by
  simpa using (const x a 0 S c).mul h
theorem mul_right (h : Shares x a d S y v) (c : R) : Shares x a d S (fun j => y j * c) (v * c) := by
  simpa using h.mul (const x a 0 S c)
theorem sum {ι : Type} (s : Finset ι) {f : ι → ℕ → R} {e : ι → R} (h : ∀ i ∈ s, Shares x a d S (f i) (e i)) :
    Shares x a d S (fun j => ∑ i ∈ s, f i j) (∑ i ∈ s, e i) := by
  induction s using Finset.induction_on with
  | empty => simpa using const x a d S 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun k hk => h k (by simp [hk]))
theorem list_sum {ι : Type} (l : List ι) {f : ι → ℕ → R} {e : ι → R} (h : ∀ i ∈ l, Shares x a d S (f i) (e i)) :
    Shares x a d S (fun j => (l.map (f · j)).sum) (l.map e).sum := by
  induction l with
  | nil => simpa using const x a d S 0
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h i (by simp)).add (ih fun k hk => h k (by simp [hk]))
theorem map {R' : Type} [CommRing R'] (φ : R →+* R') (h : Shares x a d S y v) :
    Shares (fun j => φ (x j)) (φ a) d S (fun j => φ (y j)) (φ v) := by
  obtain ⟨g, h1, h2, h3⟩ := h
  exact ⟨g.map φ, natDegree_map_le.trans h1, by rw [eval_map_apply, h2], fun j hj => by rw [eval_map_apply, h3 j hj]⟩
end Shares

theorem member_lt {S n j : ℕ} (hS : S < 2 ^ n) (h : j ∈ members S) : j < n :=
  rising_lt hS (by rwa [← List.mem_toFinset, rising_toFinset])
theorem mem_iff {S j : ℕ} : j ∈ rising S ↔ j ∈ members S := by rw [← List.mem_toFinset, rising_toFinset]
theorem sum_rising {M : Type} [AddCommMonoid M] (S : ℕ) (f : ℕ → M) : ((rising S).map f).sum = ∑ j ∈ members S, f j := by
  rw [← List.sum_toFinset f (rising_nodup S), rising_toFinset]
/-- Interpolation over S gives the value. -/
theorem Shares.interp {R : Type} [CommRing R] {x : ℕ → R} {a b : R} {S d n : ℕ} {y : ℕ → R} {v : R} (h : Shares x a d S y v)
    (hx : Apart x b n) (hS : S < 2 ^ n) (hd : d < (members S).card) : ∑ j ∈ members S, weight x a S j * y j = v := by
  obtain ⟨g, h1, h2, h3⟩ := h
  rw [← h2, SeedEngine.Interp.eval_eq x (members S) (fun i hi j hj ne => (hx i (member_lt hS hi)).2 j (member_lt hS hj) ne.symm)
    g (h1.trans_lt hd) a]
  exact Finset.sum_congr rfl fun j hj => by rw [h3 j hj, weight]

/-! ## Forms -/
theorem sets_nodup (n f w : ℕ) : (sets n f w).Nodup := List.nodup_range.filter _
theorem mem_sets {n f w U : ℕ} : U ∈ sets n f w ↔ U < 2 ^ n ∧ (members U).card = f ∧ U &&& w = 0 := by simp [sets]
theorem avoid {U j : ℕ} : U &&& 2 ^ j = 0 ↔ U.testBit j = false := by
  rw [Nat.and_two_pow]; cases U.testBit j <;> simp
/-- The key of the stream of set U. -/
def keyOfSet (all : Keys) (title : Bytes) (U : ℕ) : Bytes := pieceKey all title ((nats all.sets.val).idxOf U)
/-- A sum over the places of a list with no repeats is a sum over its items. -/
theorem sum_places {R : Type} [AddCommMonoid R] {l : List ℕ} (h : l.Nodup) (c : ℕ → Prop) [DecidablePred c] (f : ℕ → R) :
    ∑ a ∈ (Finset.range l.length).filter (fun a => c l[a]!), f l[a]! = ∑ U ∈ l.toFinset.filter c, f U := by
  refine Finset.sum_bij (fun a _ => l[a]!) ?_ ?_ ?_ fun _ _ => rfl
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset] at ha ⊢
    exact ⟨by rw [getElem!_pos l a ha.1]; exact List.getElem_mem _, ha.2⟩
  · intro a ha b hb e
    simp only [Finset.mem_filter, Finset.mem_range] at ha hb
    rw [getElem!_pos l a ha.1, getElem!_pos l b hb.1] at e
    exact (h.getElem_inj_iff).1 e
  · intro U hU
    simp only [Finset.mem_filter, List.mem_toFinset] at hU
    obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hU.1
    exact ⟨a, by simpa [ha] using hU.2, by simp [ha]⟩
variable {all : Keys} {k : ℕ → Keys}
theorem key_all (h : Dealt all k) (title : Bytes) {a : ℕ} (ha : a < all.sets.val.length) :
    pieceKey all title a = keyOfSet all title (nats all.sets.val)[a]! := by
  have ha' : a < (nats all.sets.val).length := by simpa [nats] using ha
  rw [keyOfSet, getElem!_pos _ a ha', List.Nodup.idxOf_getElem (h.sets ▸ sets_nodup ..)]
theorem key_held (h : Dealt all k) (title : Bytes) {j a : ℕ} (hj : j < all.terms.n.val) (ha : a < (k j).sets.val.length) :
    pieceKey (k j) title a = keyOfSet all title (nats (k j).sets.val)[a]! := by
  obtain ⟨fit, -, nm, -, sub⟩ := h.held j hj
  have h1 : a < (nats (k j).sets.val).length := by simpa [nats] using ha
  have h2 : a < (keyList (k j).seeds).length := by simpa [keyList, fit.seeds] using ha
  have m : ((nats (k j).sets.val)[a], (keyList (k j).seeds)[a]) ∈ (nats all.sets.val).zip (keyList all.seeds) :=
    sub (by rw [← List.getElem_zip (h := by simp only [List.length_zip]; omega)]; exact List.getElem_mem _)
  obtain ⟨b, hb, e⟩ := List.getElem_of_mem m
  rw [List.getElem_zip, Prod.mk.injEq] at e
  simp only [List.length_zip, lt_min_iff] at hb
  rw [keyOfSet, getElem!_pos _ a h1, ← e.1, List.Nodup.idxOf_getElem (h.sets ▸ sets_nodup ..), pieceKey, pieceKey, nm,
    getElem!_pos (nats (k j).sets.val) a h1, getElem!_pos (keyList (k j).seeds) a h2, getElem!_pos (nats all.sets.val) b hb.1,
    getElem!_pos (keyList all.seeds) b hb.2, e.1, e.2]

variable {R : Type} [CommRing R] (aes : Cipher) (title : Bytes) (φ : Bytes → R) (owner : ℕ)
theorem total_all (h : Dealt all k) : Source.total ⟨aes, all, title⟩ owner (φ <| pieceKey all title ·) =
    ∑ U ∈ (sets all.terms.n.val all.terms.f.val 0).toFinset.filter (· &&& owner = 0), φ (keyOfSet all title U) := by
  rw [← h.sets, ← sum_places (h.sets ▸ sets_nodup ..), Source.total, Source.giving, nats_length]
  exact Finset.sum_congr rfl fun a ha => by rw [key_all h title (Finset.mem_range.1 (Finset.mem_filter.1 ha).1)]
theorem sum_held (h : Dealt all k) {j : ℕ} (hj : j < all.terms.n.val) (w : ℕ → R) :
    ∑ a ∈ Source.giving ⟨aes, k j, title⟩ owner, φ (pieceKey (k j) title a) * w (Source.set ⟨aes, k j, title⟩ a) =
    ∑ U ∈ (sets all.terms.n.val all.terms.f.val 0).toFinset.filter (fun U => U &&& owner = 0 ∧ U.testBit j = false), φ (keyOfSet all title U) * w U := by
  obtain ⟨fit, t, -, me, -⟩ := h.held j hj
  have e : (nats (k j).sets.val).toFinset.filter (· &&& owner = 0) =
      (sets all.terms.n.val all.terms.f.val 0).toFinset.filter (fun U => U &&& owner = 0 ∧ U.testBit j = false) := by
    ext U; simp only [fit.sets, t, me, Finset.mem_filter, List.mem_toFinset, mem_sets, avoid, Nat.and_zero]; tauto
  rw [← e, ← sum_places (fit.sets ▸ sets_nodup ..) _ fun U => φ (keyOfSet all title U) * w U, Source.giving, nats_length]
  exact Finset.sum_congr rfl fun a ha => by rw [key_held h title hj (Finset.mem_range.1 (Finset.mem_filter.1 ha).1)]; rfl
/-- On all sets both forms agree. -/
theorem unsigned {σ : Source} (h : Fit σ.keys) (π : ℕ → R) (z : R) (owner : ℕ) (x : ℕ → R) :
    σ.signersForm π z owner x = σ.form π z owner x := by
  simp only [Source.signersForm, Source.form, Source.signed, if_pos h.tag.2.2.2]
theorem members_all {n j : ℕ} (h : j ∈ members (2 ^ n - 1)) : j < n := member_lt (Nat.sub_lt (Nat.two_pow_pos _) one_pos) h
theorem form_shares (h : Dealt all k) {π : ℕ → R} {z : R} (hx : Apart π z all.terms.n.val) :
    Shares π z all.terms.f.val (2 ^ all.terms.n.val - 1) (fun j => Source.form ⟨aes, k j, title⟩ π z owner (φ <| pieceKey (k j) title ·))
      (Source.total ⟨aes, all, title⟩ owner (φ <| pieceKey all title ·)) := by
  rw [total_all aes title φ owner h]
  refine (Shares.sum _ (f := fun U j => φ (keyOfSet all title U) * phi π z U j) fun U hU => ?_).congr (fun j hj => ?_) rfl
  · have hU := mem_sets.1 (List.mem_toFinset.1 (Finset.mem_filter.1 hU).1)
    have : Shares π z all.terms.f.val (2 ^ all.terms.n.val - 1) (fun j => phi π z U j) 1 :=
      ⟨SeedEngine.Interp.zeros π z (members U), (SeedEngine.Interp.natDegree_zeros ..).trans hU.2.1.le,
        by rw [SeedEngine.Interp.eval_zeros, SeedEngine.Interp.prod_self _ _ _ fun u hu => (hx u (member_lt hU.1 hu)).1],
        fun j _ => SeedEngine.Interp.eval_zeros ..⟩
    simpa using this.mul_left (φ (keyOfSet all title U))
  · have hn := members_all hj
    have me : Source.me ⟨aes, k j, title⟩ = j := (h.held j hn).2.2.2.1
    rw [Source.form, me, sum_held aes title φ owner h hn (fun U => phi π z U j), ← Finset.filter_filter, Finset.sum_filter (s := Finset.filter _ _)]
    refine Finset.sum_congr rfl fun U _ => ?_
    cases c : U.testBit j
    · simp
    · have : phi π z U j = 0 := Finset.prod_eq_zero (mem_members.2 ⟨(mem_members.1 hj).1, c⟩) (by rw [sub_self, zero_mul])
      simp [this]
theorem total_own (h : Dealt all k) {l : ℕ} (hl : l < all.terms.n.val) :
    Source.total ⟨aes, k l, title⟩ (2 ^ l) (φ <| pieceKey (k l) title ·) = Source.total ⟨aes, all, title⟩ (2 ^ l) (φ <| pieceKey all title ·) := by
  have := sum_held aes title φ (2 ^ l) h hl fun _ => 1
  simp only [mul_one] at this
  rw [total_all aes title φ _ h, Source.total, this]
  exact Finset.sum_congr (Finset.filter_congr fun U _ => by rw [avoid, and_self]) fun _ _ => rfl

end Refine.Frazil.Honest

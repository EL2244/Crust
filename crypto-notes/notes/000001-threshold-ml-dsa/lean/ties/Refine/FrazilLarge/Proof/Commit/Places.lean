import Refine.FrazilLarge.Statement.Commit
import Refine.FrazilLarge.Proof.Profile
import Refine.Frazil.Proof.Commit.Spread
import Refine.LargeEngine.Proof.Calls
/-! # The sizes of a profile, and the places that a rank sends -/
noncomputable section
namespace Refine.FrazilLarge.Commit
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.key (Group Share)
open frazil_large.items (Order Nonces)
open seed_engine (Abort)
open Common (Bytes Vec)
open Refine.SeedEngine.Proof Refine.LargeEngine.Proof
open Refine.Frazil.Proof.Commit (val_of add_val q_pos Low low_of lookup_none valueAt_append)

theorem table_facts {n f x} (h : x ∈ table n f) : n ≤ 100 ∧ 2 ≤ f ∧ (n + 1 - 2 * f) / 2 ≤ 17 ∧
    ∃ a b c, x.2 = [a, b, c] ∧ f < a ∧ a ≤ n ∧ f < b ∧ b ≤ n ∧ 12 ≤ c ∧ c ≤ 13 := by
  unfold table at h
  split at h <;> cases h <;> simp
theorem word_small {n : ℕ} (h : n ≤ 256) : (LargeEngine.word n).val = n := by
  show (BitVec.ofNat _ n).toNat = n
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  rcases System.Platform.numBits_eq with e | e <;> simp [UScalarTy.numBits, e] <;> omega
theorem rising_le {n : ℕ} {m : List ℕ} (h : Rising n m) : m.length ≤ n := by
  have := (List.subperm_of_subset (h.1.imp Nat.ne_of_lt) fun j hj => List.mem_range.2 (h.2 j hj)).length_le
  simpa using this
/-- What a profile of a batch meets. -/
structure Sizes (p : Profile) : Prop where
  n : p.terms.n.val ≤ 100
  slots : 1 ≤ p.terms.slots.val ∧ p.terms.slots.val ≤ 17
  most : 2 * (p.terms.f.val + p.terms.slots.val - 1) < p.terms.n.val
  panels : ∀ a < 2, p.terms.f.val < panelSize p a ∧ panelSize p a ≤ p.terms.n.val
  digits : 12 ≤ p.digits.val ∧ p.digits.val ≤ 13
theorem part_facts {k p : Profile} (hk : Listed k) (hp : Part k p) : Sizes p ∧ ∀ i < p.terms.n.val, numberAt p.terms i < k.terms.n.val := by
  obtain ⟨m, s, e⟩ := hp
  unfold among at e
  split at e <;> cases e
  rename_i ad
  obtain ⟨r, -, s1, s2, s3⟩ := ad
  obtain ⟨x, hx, e, -⟩ := hk.row
  obtain ⟨h1, h2, h3, a, b, c, ex, h4⟩ := table_facts hx
  obtain ⟨-, -, t1, t2⟩ := hk.terms
  have l := rising_le r
  obtain ⟨y, z, ep⟩ := List.length_eq_two.1 k.panels.property
  rw [ex, ep] at e
  obtain ⟨rfl, rfl, rfl⟩ : y.val = a ∧ z.val = b ∧ k.digits.val = c := by simpa [nats] using e
  have p0 : panelSize k 0 = y.val := by simp [panelSize, ep, nats]
  have p1 : panelSize k 1 = z.val := by simp [panelSize, ep, nats]
  have t : (partOf k m s).terms.n.val = m.length ∧ (partOf k m s).terms.slots.val = s ∧ (partOf k m s).terms.f = k.terms.f ∧
      ∀ i < m.length, numberAt (partOf k m s).terms i < k.terms.n.val := by
    simp only [partOf, termsAmong]
    split
    · rename_i c
      exact ⟨c.1.symm, c.2.symm, rfl, fun i hi => by rw [t2.2 i (by omega)]; omega⟩
    · refine ⟨word_small (by omega), word_small (by omega), rfl, fun i hi => ?_⟩
      have lt := r.2 _ (List.getElem_mem hi)
      have : (arr 256#usize fun j => Fin.ofNat 256 (m.getD j 0)).val[i % 256]!.val = m[i] % 256 := by
        rw [Nat.mod_eq_of_lt (show i < 256 by omega), getElem!_pos _ i (by simp; omega)]
        simp only [arr, unbytes, Array.from_val, List.getElem_map, List.getElem_ofFn, List.getD_eq_getElem _ _ hi]
        rfl
      exact this.trans_lt ((Nat.mod_le ..).trans_lt lt)
  refine ⟨⟨by omega, by omega, by rw [t.1, t.2.1, t.2.2.1]; exact s3, fun a ha => ?_, h4.2.2.2.2⟩, t.1 ▸ t.2.2.2⟩
  rw [t.1, t.2.2.1]
  obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
  all_goals
    simp only [panelSize, partOf, nats, List.map_cons, List.getD_cons_zero, List.getD_cons_succ, Array.from_val] at p0 p1 ⊢
    rw [word_small (by omega)]; omega
theorem sizes {p : Profile} (hp : Seated p) : Sizes p := let ⟨_, hk, h⟩ := hp; (part_facts hk h).1

variable {p : Profile} {a x j k : ℕ}
/-- The pieces under k whose panel holds j, and their places. -/
def piecesTo (p : Profile) (a x j k : ℕ) : List ℕ := (List.range k).filter fun k => j ∈ panel p a (x + k)
def placesTo (p : Profile) (a x j k : ℕ) : List ℕ := (piecesTo p a x j k).flatMap (placesOf p a)
theorem piecesTo_succ : piecesTo p a x j (k + 1) = piecesTo p a x j k ++ if j ∈ panel p a (x + k) then [k] else [] := by
  simp only [piecesTo, List.range_succ, List.filter_append, List.filter_singleton]
  by_cases c : j ∈ panel p a (x + k) <;> simp [c]
theorem placesTo_succ : placesTo p a x j (k + 1) = placesTo p a x j k ++ if j ∈ panel p a (x + k) then placesOf p a k else [] := by
  rw [placesTo, piecesTo_succ, List.flatMap_append]
  split <;> simp [placesTo]
theorem placesOf_length : (placesOf p a k).length = cut p a (k + 1) - cut p a k := by simp [placesOf]
theorem cut_succ (p : Profile) (a k : ℕ) : cut p a k ≤ cut p a (k + 1) := Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.le_succ k))
theorem cut_top (a : ℕ) (h : k ≤ p.terms.n.val) : cut p a k ≤ places a := Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ h)
theorem places_le (a : ℕ) : places a ≤ 1536 := by unfold places; split <;> omega
theorem placesTo_below : (placesTo p a x j k).length ≤ cut p a k ∧ ∀ i ∈ placesTo p a x j k, i < cut p a k := by
  induction k with
  | zero => simp [placesTo, piecesTo]
  | succ k ih =>
    have := cut_succ p a k
    rw [placesTo_succ]
    split
    · refine ⟨by rw [List.length_append, placesOf_length]; omega, fun i hi => (List.mem_append.1 hi).elim (fun h => (ih.2 i h).trans_le this) fun h => ?_⟩
      have := List.mem_range'_1.1 h
      omega
    · rw [List.append_nil]
      exact ⟨ih.1.trans this, fun i hi => (ih.2 i hi).trans_le this⟩
theorem placesTo_mono {k' : ℕ} (h : k ≤ k') : (placesTo p a x j k).length ≤ (placesTo p a x j k').length :=
  monotone_nat_of_le_succ (f := fun k => (placesTo p a x j k).length) (fun k => by rw [placesTo_succ, List.length_append]; omega) h
theorem sent_eq : sentPlaces p a x j = placesTo p a x j p.terms.n.val := rfl
theorem sent_le : (sentPlaces p a x j).length ≤ places a := placesTo_below.1.trans (cut_top _ le_rfl)
theorem commitBytes_lt (hp : Sizes p) (a j : ℕ) : commitBytes p a j < 2 ^ 13 := by
  have h0 : _ ≤ 1280 := sent_le (p := p) (a := 0) (x := a) (j := j)
  have h1 : _ ≤ 1536 := sent_le (p := p) (a := 1) (x := a) (j := j)
  have := Nat.mul_le_mul h1 hp.digits.2
  unfold commitBytes wideBytes
  omega

variable [W : Fact Words64]
theorem sends_spec (p : Profile) (a first j : Usize) (hp : Seated p) (ha : a.val < 2) (hj : j.val < p.terms.n.val) :
    Profile.sends p a first j ⦃ r => r = decide (j.val ∈ panel p a.val first.val) ⦄ :=
  spec_mono ((((parts_holds W.out).2.2 p hp).2.2.2.2.2.2 a ha).2 first j hj) fun r h => by simp [← h]
theorem piece_at (p : Profile) (a k : Usize) (hp : Seated p) (ha : a.val < 2) (hk : k.val < p.terms.n.val) :
    Profile.piece p a k ⦃ x y => x.val = cut p a.val k.val ∧ y.val = cut p a.val (k.val + 1) ⦄ :=
  (((parts_holds W.out).2.2 p hp).2.2.2.2.2.2 a ha).1 k hk
theorem places_spec (p : Profile) (a x j : Usize) (hp : Seated p) (ha : a.val < 2) (hx : x.val < 2 ^ 32) (hj : j.val < p.terms.n.val) :
    commit.places p a x j ⦃ r => r.val = (sentPlaces p a.val x.val j.val).length ⦄ := by
  have big := Calls.wide
  have := (sizes hp).n
  unfold commit.places commit.places_loop
  refine index_loop _ (fun k (s : Usize) => s.val = (placesTo p a.val x.val j.val k).length) _ _ _ _ (by simp) rfl ?_ ?_
  · intro k it it' s hk e hs
    simp only [commit.places_loop.body, e, bind_tc_ok]
    step as ⟨y, hy⟩
    refine spec_bind (sends_spec p a y j hp ha hj) fun b hb => ?_
    simp only [hb, hy, decide_eq_true_eq]
    have l := (placesTo_below (p := p) (a := a.val) (x := x.val) (j := j.val) (k := k.val)).1
    have c := cut_succ p a.val k.val
    have t := cut_top a.val (show k.val + 1 ≤ p.terms.n.val by omega)
    have := places_le a.val
    split
    · refine spec_bind (piece_at p a k hp ha hk) fun ⟨_, v⟩ ⟨_, hv⟩ => ?_
      refine spec_bind (piece_at p a k hp ha hk) fun ⟨u, _⟩ ⟨hu, _⟩ => ?_
      step as ⟨d, hd⟩
      step as ⟨s', hs'⟩
      refine ⟨s', rfl, ?_⟩
      rw [placesTo_succ, if_pos ‹_›, List.length_append, placesOf_length]; omega
    · refine (spec_ok _).2 ⟨s, rfl, ?_⟩
      rw [placesTo_succ, if_neg ‹_›, List.append_nil, hs]
  · intro it it' s e hs
    simp only [commit.places_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨s, rfl, hs⟩
theorem sent_bytes_spec (p : Profile) (a j : Usize) (hp : Seated p) (ha : a.val < 2 ^ 32) (hj : j.val < p.terms.n.val) :
    commit.sent_bytes p a j ⦃ r => r.val = commitBytes p a.val j.val ⦄ := by
  have h0 : _ ≤ 1280 := sent_le (p := p) (a := 0) (x := a.val) (j := j.val)
  have h1 : _ ≤ 1536 := sent_le (p := p) (a := 1) (x := a.val) (j := j.val)
  have := commitBytes_lt (sizes hp) a.val j.val
  have d := (sizes hp).digits
  have big := Calls.wide
  unfold commit.sent_bytes
  refine spec_bind (places_spec p 0#usize a j hp (by simp) ha hj) fun c hc => ?_
  replace hc : c.val = (sentPlaces p 0 a.val j.val).length := hc
  refine spec_bind (bytes_spec W.out c 23#usize (by omega) (by simp)) fun b hb => ?_
  refine spec_bind (places_spec p 1#usize a j hp (by simp) ha hj) fun c' hc' => ?_
  have hc' : c'.val = (sentPlaces p 1 a.val j.val).length := hc'
  refine spec_bind (bytes_spec W.out c' p.digits (by omega) (by omega)) fun b' hb' => ?_
  have e : b.val + b'.val = commitBytes p a.val j.val := by rw [hb, hb', hc, hc', commitBytes, wideBytes]; rfl
  step as ⟨r, hr⟩
  rw [hr, e]

theorem spread_spec (p : Profile) (a x j : Usize) (v s : Slice U32) (hp : Seated p) (ha : a.val < 2) (hx : x.val < 2 ^ 32)
    (hj : j.val < p.terms.n.val) (lv : v.val.length = (sentPlaces p a.val x.val j.val).length) (ls : s.val.length = places a.val)
    (hs : Low s.val) (hv : Low v.val) : commit.spread p (a, x, j) v s ⦃ r => r.val.length = places a.val ∧
      ∀ i : ℕ, (r.val[i]!).val = ((s.val[i]!).val + sentAt p a.val x.val j.val (nats v.val) i) % q ⦄ := by
  have big := Calls.wide
  have := (sizes hp).n
  unfold commit.spread commit.spread_loop
  refine index_loop _ (fun k (y : Slice U32 × Usize) => y.2.val = (placesTo p a.val x.val j.val k).length ∧ y.1.val.length = places a.val ∧
    ∀ i : ℕ, (y.1.val[i]!).val = ((s.val[i]!).val + Frazil.Proof.Commit.valueAt (placesTo p a.val x.val j.val k) (nats v.val) i) % q) _ _ _ _ (by simp)
    ⟨rfl, ls, fun i => (Nat.mod_eq_of_lt (hs i)).symm⟩ ?_ ?_
  · rintro k it it' ⟨y, at'⟩ hk e ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    simp only [commit.spread_loop.body, e, bind_tc_ok]
    step as ⟨z, hz⟩
    refine spec_bind (sends_spec p a z j hp ha hj) fun b hb => ?_
    simp only [hb, hz, decide_eq_true_eq]
    have l := placesTo_below (p := p) (a := a.val) (x := x.val) (j := j.val) (k := k.val)
    have c := cut_succ p a.val k.val
    have t := cut_top a.val (show k.val + 1 ≤ p.terms.n.val by omega)
    have m := placesTo_mono (p := p) (a := a.val) (x := x.val) (j := j.val) (show k.val + 1 ≤ p.terms.n.val by omega)
    have := places_le a.val
    split
    · rename_i bit
      rw [placesTo_succ, if_pos bit, List.length_append, placesOf_length, ← sent_eq, ← lv] at m
      refine spec_bind (piece_at p a k hp ha hk) fun ⟨u, w⟩ ⟨hu, hw⟩ => ?_
      step as ⟨run, back, r1, r2, r3⟩
      have lr : run.val.length = w.val - u.val := r2
      have er (i : ℕ) (hi : i < w.val - u.val) : run.val[i]! = y.val[u.val + i]! := by rw [r1]; simp_lists
      refine spec_bind (Frazil.Proof.Commit.add_run_spec run v at' (by omega) (fun i => ?_) hv) fun run' ⟨l', e'⟩ => ?_
      · by_cases hi : i < w.val - u.val
        · rw [er i hi, h3]; exact Nat.mod_lt _ q_pos
        · rw [getElem!_neg run.val i (by omega)]; exact q_pos
      step as ⟨d, hd⟩
      step as ⟨at1, hat⟩
      refine ⟨_, rfl, by rw [placesTo_succ, if_pos bit, List.length_append, placesOf_length]; dsimp only; omega, by simp [r3, h2], fun i => ?_⟩
      rw [placesTo_succ, if_pos bit, placesOf, valueAt_append l.2 (by simp; omega)]
      dsimp only
      rw [r3, Slice.setSlice!_val]
      split
      · rename_i inside
        have none' : Frazil.Proof.Commit.valueAt (placesTo p a.val x.val j.val k.val) (nats v.val) i = 0 := by
          rw [Frazil.Proof.Commit.valueAt, lookup_none fun h => by have := l.2 i h; omega]; rfl
        rw [List.getElem!_setSlice!_middle _ _ _ _ (by omega), e' _ (by omega), er _ (by omega), h3, show u.val + (i - u.val) = i by omega,
          none', Nat.add_zero, Nat.mod_add_mod, Gr.nats_at, h1, hu]
      · rw [← h3]
        by_cases b : i < u.val
        · rw [List.getElem!_setSlice!_prefix _ _ _ _ b]
        · rw [List.getElem!_setSlice!_suffix _ _ _ _ (by omega)]
    · refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [placesTo_succ, if_neg ‹_›, List.append_nil]
      exact ⟨h1, h2, h3⟩
  · rintro it it' ⟨y, at'⟩ e ⟨-, h2, h3⟩
    simp only [commit.spread_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨y, rfl, h2, h3⟩

end Refine.FrazilLarge.Commit

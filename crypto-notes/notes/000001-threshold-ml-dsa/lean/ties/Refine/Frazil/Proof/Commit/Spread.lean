import Refine.Frazil.Proof.Commit.Places
import Refine.Mldsa.Proof.Scalar
/-! # Values at their places -/
noncomputable section
namespace Refine.Frazil.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Classical
open frazil.profile (Profile)
open frazil.key (Group Share)
open seed_engine (Abort)
open Common (Bytes Vec)
open Refine.SeedEngine.Proof
attribute [-step] Proof.late_spec Proof.signs_spec Proof.all_spec Proof.folds_spec Proof.small_spec Proof.slot_spec
attribute [-step] Proof.held_spec Proof.primes_spec Proof.modulus_spec Proof.lanes_spec Proof.stored_lanes_spec Proof.bundles_spec
attribute [-step] Proof.first_cell_spec Proof.arc_spec Proof.piece_spec Proof.panel_spec Proof.garblers_spec Proof.row_panel_spec
attribute [-step] Proof.in_slot_spec Proof.order_fits_spec
attribute [local step] Proof.all_served Proof.folds_served Proof.small_served Proof.slot_served Proof.held_served Proof.primes_served Proof.modulus_served
attribute [local step] Proof.lanes_served Proof.bundles_served Proof.first_cell_served Proof.arc_served Proof.piece_served Proof.in_slot_served Proof.order_fits_served

namespace Commit
theorem val_of {r : U32} {n : ℕ} (h : r.val < q) (e : (r.val : Fq) = (n : Fq)) : r.val = n % q := by
  rw [← Nat.mod_eq_of_lt h]; exact (ZMod.natCast_eq_natCast_iff' _ _ _).1 e
theorem add_val (a b : U32) (ha : a.val < q) (hb : b.val < q) : mldsa.ring.add a b ⦃ r => r.val = (a.val + b.val) % q ⦄ :=
  spec_mono (Refine.Mldsa.add_spec a b ha hb) fun _ h => val_of h.1 (by rw [Nat.cast_add]; exact h.2)
theorem q_pos : 0 < q := by decide

/-- All words lie under q. -/
def Low (l : List U32) : Prop := ∀ i : ℕ, (l[i]!).val < q
theorem low_of {l : List U32} (h : ∀ x ∈ nats l, x < q) : Low l := fun i => by
  by_cases c : i < l.length
  · rw [getElem!_pos l i c]; exact h _ (List.mem_map_of_mem (List.getElem_mem c))
  · rw [getElem!_neg l i c]; exact q_pos

theorem add_run_spec (s v : Slice U32) (at' : Usize) (h : at'.val + s.val.length ≤ v.val.length) (hs : Low s.val)
    (hv : Low v.val) : commit.add_run s v at' ⦃ r => r.val.length = s.val.length ∧
      ∀ i < s.val.length, (r.val[i]!).val = ((s.val[i]!).val + (v.val[at'.val + i]!).val) % q ⦄ := by
  unfold commit.add_run commit.add_run_loop
  refine spec_mono (Gr.each_loop _ (fun i (y : U32) => y.val = ((s.val[i]!).val + (v.val[at'.val + i]!).val) % q) _ _ (by simp) ?_ ?_)
    fun r ⟨l, e, _⟩ => ⟨l, fun i hi => e i (by simpa using hi)⟩
  · intro i it it' y hi nx l e
    have hi : i.val < s.val.length := by simpa using hi
    have := v.property
    simp only [commit.add_run_loop.body, nx, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨k, hk⟩
    step as ⟨b, hb⟩
    have ea : a = s.val[i.val]! := by rw [ha, ← e, getElem!_pos]
    have eb : b = v.val[at'.val + i.val]! := by rw [hb, ← hk, getElem!_pos]
    refine spec_bind (add_val a b (ea ▸ hs _) (eb ▸ hv _)) fun c hc => ?_
    step as ⟨z, hz⟩
    exact ⟨c, by rw [hc, ea, eb], by rw [hz]⟩
  · intro it it' y nx
    simp [commit.add_run_loop.body, nx]

/-- The value for place i among the places l. -/
def valueAt (l v : List ℕ) (i : ℕ) : ℕ := ((l.zip v).lookup i).getD 0
theorem lookup_none {l v : List ℕ} {i : ℕ} (h : i ∉ l) : (l.zip v).lookup i = none :=
  List.lookup_eq_none_iff.2 fun x hx => by
    have := (List.of_mem_zip (a := x.1) (b := x.2) hx).1
    simpa using fun e : i = x.1 => h (e ▸ this)
theorem lookup_run (n : ℕ) : ∀ (a : ℕ) (v : List ℕ) (i : ℕ), n ≤ v.length → a ≤ i → i < a + n →
    ((List.range' a n).zip v).lookup i = some v[i - a]! := by
  induction n with
  | zero => intro a v i _ _ _; omega
  | succ n ih =>
    rintro a (_ | ⟨y, v⟩) i hv h1 h2
    · simp at hv
    rw [List.range'_succ, List.zip_cons_cons, List.lookup_cons]
    by_cases e : i = a
    · simp [e]
    · rw [show (i == a) = false by simpa using e, ih (a + 1) v i (by simpa using hv) (by omega) (by omega),
        show i - a = i - (a + 1) + 1 by omega, List.getElem!_cons_succ]
theorem valueAt_append {l v : List ℕ} {a n i : ℕ} (hl : ∀ x ∈ l, x < a) (hv : l.length + n ≤ v.length) :
    valueAt (l ++ List.range' a n) v i = if a ≤ i ∧ i < a + n then v[l.length + (i - a)]! else valueAt l v i := by
  have e : (l ++ List.range' a n).zip v = l.zip v ++ (List.range' a n).zip (v.drop l.length) := by
    conv_lhs => rw [← List.take_append_drop l.length v]
    rw [List.zip_append (by simp; omega)]
    congr 1
    conv_rhs => rw [← List.take_append_drop l.length v, ← List.append_nil l]
    rw [List.zip_append (by simp; omega)]; simp
  rw [valueAt, e, List.lookup_append]
  split
  · rename_i c
    rw [lookup_none fun h => by have := hl i h; omega, lookup_run n a _ i (by simp; omega) c.1 c.2]
    simp [List.getElem!_eq_getElem?_getD]
  · rename_i c
    rw [lookup_none (l := List.range' a n) fun h => c (List.mem_range'_1.1 h), Option.or_none, valueAt]
theorem valueAt_lt {l v : List ℕ} {m i : ℕ} (hm : 0 < m) (hv : ∀ y ∈ v, y < m) : valueAt l v i < m := by
  unfold valueAt
  cases h : (l.zip v).lookup i with
  | none => exact hm
  | some y =>
    obtain ⟨a, b, e, -⟩ := List.lookup_eq_some_iff.1 h
    exact hv y (List.of_mem_zip (l₁ := l) (a := i) (by rw [e]; simp)).2

theorem spread_spec (p : Profile) (a x j : Usize) (v s : Slice U32) (W : Words64) (hp : Served p) (ha : a.val < 2) (hx : x.val < 2 ^ 32)
    (hj : j.val < 32) (lv : v.val.length = (sentPlaces p a.val x.val j.val).length) (ls : s.val.length = places a.val)
    (hs : Low s.val) (hv : Low v.val) : commit.spread p (a, x, j) v s ⦃ r => r.val.length = places a.val ∧
      ∀ i : ℕ, (r.val[i]!).val = ((s.val[i]!).val + sentAt p a.val x.val j.val (nats v.val) i) % q ⦄ := by
  have big := View.most W
  have := hp.sizes
  unfold commit.spread commit.spread_loop
  refine index_loop _ (fun k (y : Slice U32 × Usize) => y.2.val = (placesTo p a.val x.val j.val k).length ∧ y.1.val.length = places a.val ∧
    ∀ i : ℕ, (y.1.val[i]!).val = ((s.val[i]!).val + valueAt (placesTo p a.val x.val j.val k) (nats v.val) i) % q) _ _ _ _ (by simp)
    ⟨rfl, ls, fun i => (Nat.mod_eq_of_lt (hs i)).symm⟩ ?_ ?_
  · rintro k it it' ⟨y, at'⟩ hk e ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    simp only [commit.spread_loop.body, e, bind_tc_ok]
    step with panel_all W a x k hp ha (by omega) (by omega) as ⟨U, hU⟩
    step as ⟨z, hz⟩
    simp only [lift, bind_tc_ok, bit_test hz, hU]
    have l := placesTo_below (a := a.val) (x := x.val) (j := j.val) (k := k.val) hp
    have c := cut_succ hp (places a.val) k.val
    have t := cut_top hp (places a.val) (show k.val + 1 ≤ p.n.val by omega)
    have m := placesTo_mono (p := p) (a := a.val) (x := x.val) (j := j.val) (show k.val + 1 ≤ p.n.val by omega)
    have := Commit.places_le a.val
    split
    · rename_i bit
      rw [placesTo_succ, if_pos bit, List.length_append, placesOf_length, ← sent_eq, ← lv] at m
      step with piece_on a k hp.toTabled ha (by omega) as ⟨u, w, hu, hw⟩
      step as ⟨run, back, r1, r2, r3⟩
      have lr : run.val.length = w.val - u.val := r2
      have er (i : ℕ) (hi : i < w.val - u.val) : run.val[i]! = y.val[u.val + i]! := by rw [r1]; simp_lists
      refine spec_bind (add_run_spec run v at' (by omega) (fun i => ?_) hv) fun run' ⟨l', e'⟩ => ?_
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
        have none' : valueAt (placesTo p a.val x.val j.val k.val) (nats v.val) i = 0 := by
          rw [valueAt, lookup_none fun h => by have := l.2 i h; omega]; rfl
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
end Commit

end Refine.Frazil.Proof

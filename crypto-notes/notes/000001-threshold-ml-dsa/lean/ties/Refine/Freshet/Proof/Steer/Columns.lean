import Refine.Freshet.Proof.Base
import Refine.Nilas.Proof.Vector.Turns
import Refine.Nilas.Proof.Vector.Cells
import Refine.Mldsa.Proof.Ntt
/-! # steer.rs: places, columns and shifts -/
noncomputable section
namespace Refine.Freshet
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical
open Refine.Nilas (label first field Within modQ IsMat Words WordsK)
open Refine.RangeKeys (fq Red rowsOf arrays Wide Gives A32 A64)
open Refine.RangeKeys.Spec (Vals cut zeros pack unpack lagrange points numbers)
open Refine.QuorumLock (Elem elem elemBytes Reduced AllReduced)
variable {O : Oracles} {s : Setting} {x : setting.Setting}
open ControlFlow
open Refine.RangeKeys (vidx vpush q_val list_ext! nats_get)
open Refine.Nilas (read_spec set_get K_val nat)
open Refine.Flurry (within_iff within_one polyOf_ext polyOf_add polyOf_rot polyOf_modQ modQ_rq div_pair mod_pair)
open Refine.Mldsa (rq)

theorem write_spec {T : Type} [Inhabited T] {N : Usize} (w : Std.Array T N) (i : Usize) (h : i.val < N.val) :
    w.index_mut_usize i ⦃ y back => y = w.val[i.val]! ∧ back = w.set i ⦄ := by
  have := w.property
  step as ⟨y, back, h1, h2⟩
  exact ⟨by rw [h1, getElem!_pos], h2⟩
theorem update_spec {T : Type} {N : Usize} (w : Std.Array T N) (i : Usize) (v : T) (h : i.val < N.val) :
    w.update i v ⦃ r => r = w.set i v ⦄ := by
  have := w.property
  step as ⟨y, h1⟩
  exact h1

theorem phase_lt (y : Fq) : phase y < 2 ^ 16 := Nat.mod_lt _ (by norm_num)
theorem phase_spec (y : U32) (h : y.val < q) : steer.phase y ⦃ r => r.val = phase (y.val : Fq) ⦄ := by
  have hQ := Refine.Mldsa.Q_val
  rw [phase, Refine.RangeKeys.val_cast h]
  rw [q_val] at h ⊢
  unfold steer.phase
  simp only [lift, bind_tc_ok]
  step as ⟨i1, h1⟩
  step as ⟨i3, h3⟩
  have e3 : i3.val = 8380416 := by rw [h3, Refine.RangeKeys.cast64, hQ]
  have e1 : i1.val = y.val * 2 ^ 20 := by
    rw [h1, Refine.RangeKeys.cast64, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by scalar_tac)
  step as ⟨i4, h4⟩
  rw [UScalar.cast_val_eq, h4, e1, e3]
  rfl
/-- The places of the values of one polynomial. -/
def places (p : Fips204.Rq) : List ℕ := List.ofFn fun j : Fin 256 => phase p[j]
theorem places_length (p : Fips204.Rq) : (places p).length = 256 := List.length_ofFn
theorem places_get (p : Words) {j : ℕ} (h : j < 256) : (places (rq p))[j]! = phase (p.val[j]!.val : Fq) := by
  rw [getElem!_pos _ _ (by rw [places_length]; exact h)]
  simp only [places, List.getElem_ofFn, rq, Fin.getElem_fin, Vector.getElem_ofFn]
theorem phases_modQ (v : List Words) (i : Fin 6) : phases (modQ 6 v) i = places (rq v[i.val]!) := by
  refine congrArg List.ofFn (funext fun j => congrArg phase ?_)
  have := congrFun (polyOf_modQ v i) (finProdFinEquiv (0, j))
  simp only [Flurry.polyOf, mod_pair, modQ_rq] at this
  simpa [finProdFinEquiv] using this
theorem unrolled_get (l : List ℕ) (hl : l.length = 256) {j : ℕ} (h : j < 256) : (unrolled l)[j]! = l[j]! ∧
    (unrolled l)[256 + j]! = (2 ^ 16 - l[j]!) % 2 ^ 16 ∧ (unrolled l)[512 + j]! = l[j]! := by
  simp only [unrolled, List.getElem!_eq_getElem?_getD]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.append_assoc, List.getElem?_append_left (by omega)]
  · rw [List.getElem?_append_left (by rw [List.length_append, List.length_map]; omega), List.getElem?_append_right (by omega), List.getElem?_map, hl,
      Nat.add_sub_cancel_left, List.getElem?_eq_getElem (by omega)]
    rfl
  · rw [List.getElem?_append_right (by rw [List.length_append, List.length_map]; omega), List.length_append, List.length_map, hl, Nat.add_sub_cancel_left]
theorem unrolled_spec (p : Words) (hp : Mldsa.Red p) : steer.unrolled p ⦃ r => nats r.val = unrolled (places (rq p)) ⦄ := by
  unfold steer.unrolled steer.unrolled_loop
  refine index_loop _ (fun k (y : Std.Array U16 768#usize) => ∀ j < k, y.val[j]!.val = phase (p.val[j]!.val : Fq) ∧
    y.val[256 + j]!.val = (2 ^ 16 - phase (p.val[j]!.val : Fq)) % 2 ^ 16 ∧ y.val[512 + j]!.val = phase (p.val[j]!.val : Fq))
    _ _ _ _ (by simp) (fun _ h => nomatch h) ?_ ?_
  · intro j it it' y h1 hn hy
    have hj : j.val < 256 := h1
    simp only [steer.unrolled_loop.body, hn, lift, bind_tc_ok]
    apply spec_bind (read_spec _ _ h1); rintro _ rfl
    apply spec_bind (phase_spec _ (hp _ hj)); intro a ha
    apply spec_bind (update_spec _ _ _ (by scalar_tac)); rintro _ rfl
    apply spec_bind (read_spec _ _ h1); rintro _ rfl
    apply spec_bind (phase_spec _ (hp _ hj)); intro b hb
    step as ⟨i5, h5⟩
    apply spec_bind (update_spec _ _ _ (by scalar_tac)); rintro _ rfl
    apply spec_bind (read_spec _ _ h1); rintro _ rfl
    apply spec_bind (phase_spec _ (hp _ hj)); intro c hc
    step as ⟨i8, h8⟩
    apply spec_bind (update_spec _ _ _ (by scalar_tac)); rintro _ rfl
    refine (spec_ok _).2 ⟨_, rfl, fun k hk => ?_⟩
    have e : (core.num.U16.wrapping_sub 0#u16 b).val = (2 ^ 16 - phase (p.val[j.val]!.val : Fq)) % 2 ^ 16 := by
      have := phase_lt (p.val[j.val]!.val : Fq)
      rw [core.num.U16.wrapping_sub_val_eq, hb, show UScalar.size .U16 = 2 ^ 16 by simp [U16.size, U16.numBits]]
      exact congrArg (· % 2 ^ 16) (Nat.zero_add _)
    have g := fun (i : Usize) (hi : i.val < 768) (z : Std.Array U16 768#usize) v n => set_get z i v n hi
    simp only [g i8 (by omega), g i5 (by omega), g j (by omega), h5, h8]
    by_cases c : k = j.val
    · subst c
      simp only [if_neg (show ¬ j.val = 512 + j.val by omega), if_neg (show ¬ j.val = 256 + j.val by omega),
        if_neg (show ¬ 256 + j.val = 512 + j.val by omega), if_true]
      exact ⟨ha, e, hc⟩
    · rw [if_neg (by omega), if_neg (by omega), if_neg c, if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      exact hy k (by omega)
  · intro it it' y hn hy
    simp only [steer.unrolled_loop.body, hn, bind_tc_ok]
    refine (spec_ok _).2 ⟨y, rfl, list_ext! (by simp [unrolled, places_length]) fun i hi => ?_⟩
    have hi' : i < 768 := by simpa using hi
    have g := fun j (hj : j < 256) => unrolled_get _ (places_length (rq p)) hj
    rw [nats_get]
    rcases show i < 256 ∨ (∃ j < 256, i = 256 + j) ∨ ∃ j < 256, i = 512 + j by
      by_cases i < 256; · omega
      by_cases i < 512
      · exact .inr (.inl ⟨i - 256, by omega, by omega⟩)
      · exact .inr (.inr ⟨i - 512, by omega, by omega⟩) with h | ⟨j, h, rfl⟩ | ⟨j, h, rfl⟩
    · rw [(g i h).1, places_get _ h, (hy i h).1]
    · rw [(g j h).2.1, places_get _ h, (hy j h).2.1]
    · rw [(g j h).2.2, places_get _ h, (hy j h).2.2]

/-- A write to one polynomial of one of two vectors. -/
theorem cell_write {y : Std.Array WordsK 2#usize} {u i : Usize} {c : Fin 2} {a a' : WordsK} {w : Words}
    {back : WordsK → Std.Array WordsK 2#usize} (hi : i.val < 6) (e : a = y.val[u.val]!) (eb : back = y.set u) (e' : a' = a.set i w)
    (hu : u.val = c.val) (d k : ℕ) :
    ((back a').val[d]!).val[k]! = if d = c.val ∧ k = i.val then w else (y.val[d]!).val[k]! := by
  rw [eb, e', e, set_get _ _ _ _ (by have := c.isLt; scalar_tac), hu]
  by_cases h : d = c.val
  · rw [if_pos h, set_get _ _ _ _ hi, h]; simp only [true_and]
  · rw [if_neg h, if_neg fun h' => h h'.1]
@[step] theorem steer_new_spec (m : mldsa.ring.Matrix) (A : Mat) (h : IsMat m A) : steer.Steer.new m ⦃ r => SteerIs r A ⦄ := by
  obtain ⟨B, ⟨-, -, -, -, hB⟩, hA⟩ := h
  have hr : ∀ i < 6, ∀ c < 2, Mldsa.Red (m.rows.val[i]!).val[c]! := fun i hi c hc => (hB ⟨i, hi⟩).1.2 c (by omega)
  unfold steer.Steer.new steer.Steer.new_loop
  rw [K_val]
  apply spec_bind (index_loop _ (fun k (y : Std.Array WordsK 2#usize × alloc.vec.Vec (Std.Array U16 768#usize)) =>
      y.2.val.length = k ∧ ∀ i < k, (∀ c < 2, Mldsa.Red (y.1.val[c]!).val[i]! ∧
        rq (y.1.val[c]!).val[i]! = Fips204.intt (rq (m.rows.val[i]!).val[c]!)) ∧
        nats y.2.val[i]!.val = unrolled (places (Fips204.intt (rq (m.rows.val[i]!).val[0]!))))
    (fun y => y.2.val.length = 6 ∧ ∀ i < 6, (∀ c < 2, Mldsa.Red (y.1.val[c]!).val[i]! ∧
        rq (y.1.val[c]!).val[i]! = Fips204.intt (rq (m.rows.val[i]!).val[c]!)) ∧
        nats y.2.val[i]!.val = unrolled (places (Fips204.intt (rq (m.rows.val[i]!).val[0]!))))
    _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_)
  · rintro ⟨cols, t⟩ ⟨h1, h2⟩
    dsimp only at h1 h2
    have hc : ∀ (i : Fin 6) (c : Fin 5) (k : Fin 256), A i c k = (Fips204.intt (rq (m.rows.val[i.val]!).val[c.val]!))[k] := by
      intro i c k
      rw [hA, ← (hB i).2]
      simp only [Refine.Mldsa.vq, Fin.getElem_fin, Vector.getElem_ofFn]
    refine (spec_ok _).2 ⟨fun c => ⟨within_iff.2 fun i hi => within_one.2 ((h2 i hi).1 c c.isLt).1, polyOf_ext fun i => ?_⟩, ?_⟩
    · funext k
      rw [polyOf_modQ, modQ_rq, ((h2 i i.isLt).1 c c.isLt).2]
      have := k.isLt
      simp only [Flurry.polyOf, column, div_pair, mod_pair, hc]
      simp only [Fin.getElem_fin, Fin.modNat, Nat.mod_eq_of_lt (show k.val < 256 by omega), Fin.val_castLE]
    · refine List.ext_getElem (by simp [h1]) fun i hi hi' => ?_
      have hi6 : i < 6 := by simpa using hi'
      have e := (h2 i hi6).2
      rw [getElem!_pos t.val i (by omega)] at e
      rw [List.getElem_map, List.getElem_ofFn, e]
      refine congrArg unrolled (congrArg List.ofFn (funext fun j => congrArg phase ?_))
      rw [column, div_pair, mod_pair, hc]
      rfl
  · rintro i it it' ⟨cols, t⟩ h1 hn ⟨hl, hy⟩
    have hi : i.val < 6 := h1
    dsimp only at hl hy
    simp only [steer.Steer.new_loop.body, hn, bind_tc_ok]
    apply spec_bind (read_spec _ _ (by scalar_tac)); rintro _ rfl
    apply spec_bind (read_spec _ _ (by decide)); rintro _ rfl
    apply spec_bind (write_spec _ _ (by decide)); rintro ⟨a3, back⟩ ⟨e3, eb⟩
    apply spec_bind (update_spec _ _ _ h1); intro a4 e4
    apply spec_bind (read_spec _ _ (by scalar_tac)); rintro _ rfl
    apply spec_bind (read_spec _ _ (by decide)); rintro _ rfl
    have g1 := cell_write (c := 0) h1 e3 eb e4 rfl
    generalize back a4 = y1 at g1 ⊢
    apply spec_bind (write_spec _ _ (by decide)); rintro ⟨a7, back1⟩ ⟨e7, eb1⟩
    apply spec_bind (update_spec _ _ _ h1); intro a8 e8
    have g2 := cell_write (c := 1) h1 e7 eb1 e8 rfl
    generalize back1 a8 = y2 at g2 ⊢
    apply spec_bind (write_spec _ _ (by decide)); rintro ⟨a9, back2⟩ ⟨e9, eb2⟩
    apply spec_bind (write_spec _ _ h1); rintro ⟨a10, back3⟩ ⟨e10, eb3⟩
    have e10' : a10 = (m.rows.val[i.val]!).val[0]! := by
      rw [e10, e9]; exact (g2 0 i.val).trans (by rw [if_neg (by omega), g1, if_pos ⟨rfl, rfl⟩]; rfl)
    apply spec_bind (Refine.Mldsa.intt_spec _ (e10' ▸ hr _ hi 0 (by decide))); rintro a ⟨a1, a2⟩
    have g3 := cell_write (c := 0) h1 e9 eb2 (congrFun eb3 a) rfl
    generalize back2 (back3 a) = y3 at g3 ⊢
    apply spec_bind (write_spec _ _ (by decide)); rintro ⟨a13, back4⟩ ⟨e13, eb4⟩
    apply spec_bind (write_spec _ _ h1); rintro ⟨a14, back5⟩ ⟨e14, eb5⟩
    have e14' : a14 = (m.rows.val[i.val]!).val[1]! := by
      rw [e14, e13]; exact (g3 1 i.val).trans (by rw [if_neg (by omega), g2, if_pos ⟨rfl, rfl⟩]; rfl)
    apply spec_bind (Refine.Mldsa.intt_spec _ (e14' ▸ hr _ hi 1 (by decide))); rintro b ⟨b1, b2⟩
    have g4 := cell_write (c := 1) h1 e13 eb4 (congrFun eb5 b) rfl
    generalize back4 (back5 b) = y4 at g4 ⊢
    have v0 : (y4.val[0]!).val[i.val]! = a := by rw [g4, if_neg (by omega), g3, if_pos ⟨rfl, rfl⟩]
    have v1 : (y4.val[1]!).val[i.val]! = b := by rw [g4, if_pos ⟨rfl, rfl⟩]
    apply spec_bind (read_spec _ _ (by decide)); intro a17 e17
    apply spec_bind (read_spec _ _ h1); intro a18 e18
    obtain rfl : a18 = a := by rw [e18, e17]; exact v0
    apply spec_bind (unrolled_spec _ a1); intro u hu
    apply spec_bind (vpush _ _ (by scalar_tac)); rintro t1 ⟨e1, e2⟩
    refine (spec_ok _).2 ⟨_, rfl, by rw [e2, hl], fun k hk => ?_⟩
    dsimp only
    rw [e1]
    by_cases e : k = i.val
    · subst e
      refine ⟨fun c hc => ?_, by rw [Refine.RangeKeys.get_last _ _ hl.symm, hu, a2, e10']⟩
      obtain rfl | rfl : c = 0 ∨ c = 1 := by omega
      · rw [v0, a2, e10']; exact ⟨a1, rfl⟩
      · rw [v1, b2, e14']; exact ⟨b1, rfl⟩
    · obtain ⟨p1, p2⟩ := hy k (by omega)
      refine ⟨fun c hc => ?_, by rw [← p2, List.getElem!_eq_getElem?_getD, List.getElem?_append_left (by omega),
        List.getElem!_eq_getElem?_getD]⟩
      rw [g4, if_neg (by omega), g3, if_neg (by omega), g2, if_neg (by omega), g1, if_neg (by omega)]
      exact p1 c hc
  · rintro it it' ⟨cols, t⟩ hn hy
    simp only [steer.Steer.new_loop.body, hn, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hy⟩

theorem phases_spec (w : WordsK) (hw : Within q 6 w.val) :
    steer.phases w ⦃ r => ∀ i : Fin 6, nats (r.val[i.val]!).val = phases (modQ 6 w.val) i ⦄ := by
  unfold steer.phases steer.phases_loop0
  rw [K_val]
  refine index_loop _ (fun k (y : Std.Array (Std.Array U16 256#usize) 6#usize) => ∀ i < k, ∀ j < 256,
    (y.val[i]!).val[j]!.val = phase ((w.val[i]!).val[j]!.val : Fq)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' y h1 hn hy
    simp only [steer.phases_loop0.body, steer.phases_loop0_loop0, hn, bind_tc_ok]
    apply spec_bind (index_loop _ (fun k (z : Std.Array (Std.Array U16 256#usize) 6#usize) => (∀ j < k,
      (z.val[i.val]!).val[j]!.val = phase ((w.val[i.val]!).val[j]!.val : Fq)) ∧ ∀ r ≠ i.val, z.val[r]! = y.val[r]!)
      (fun z => (∀ j < 256, (z.val[i.val]!).val[j]!.val = phase ((w.val[i.val]!).val[j]!.val : Fq)) ∧
        ∀ r ≠ i.val, z.val[r]! = y.val[r]!) _ _ _ (by simp) ⟨by simp, fun _ _ => rfl⟩ ?_ ?_)
    · rintro z ⟨a1, a2⟩
      refine (spec_ok _).2 ⟨z, rfl, fun r hr => ?_⟩
      by_cases e : r = i.val
      · exact e ▸ a1
      · rw [a2 r e]; exact hy r (by omega)
    · rintro j it it' z h2 hn ⟨a1, a2⟩
      simp only [steer.phases_loop0_loop0.body, hn, bind_tc_ok]
      apply spec_bind (read_spec _ _ h1); rintro _ rfl
      apply spec_bind (read_spec _ _ h2); rintro _ rfl
      apply spec_bind (phase_spec _ (Refine.Nilas.within_at hw h1 h2)); intro p hp
      apply spec_bind (write_spec _ _ h1); rintro ⟨_, _⟩ ⟨rfl, rfl⟩
      apply spec_bind (update_spec _ _ _ h2); rintro _ rfl
      refine (spec_ok _).2 ⟨_, rfl, fun k hk => ?_, fun r hr => ?_⟩
      · rw [set_get _ _ _ _ h1, if_pos rfl, set_get _ _ _ _ h2]
        split_ifs with c
        · exact c ▸ hp
        · exact a1 k (by omega)
      · rw [set_get _ _ _ _ h1, if_neg hr]; exact a2 r hr
    · intro it it' z hn hz
      simp only [steer.phases_loop0_loop0.body, hn, bind_tc_ok]
      exact (spec_ok _).2 ⟨z, rfl, hz⟩
  · intro it it' y hn hy
    simp only [steer.phases_loop0.body, hn, bind_tc_ok]
    refine (spec_ok _).2 ⟨y, rfl, fun i => ?_⟩
    have hl : (nats (y.val[i.val]!).val).length = 256 := by rw [nats_length]; exact (y.val[i.val]!).property
    rw [phases_modQ]
    refine list_ext! (by rw [hl, places_length]) fun j hj => ?_
    rw [nats_get, places_get _ (by omega), hy i i.isLt j (by omega)]
theorem shifted_spec (w c : WordsK) (g : U16) (hw : Within q 6 w.val) (hc : Within q 6 c.val) (hg : g.val < 512) :
    steer.shifted w c g ⦃ r => Within q 6 r.val ∧ modQ 6 r.val = modQ 6 w.val + rot (g.val : ZMod 512) (modQ 6 c.val) ⦄ := by
  rw [within_iff] at hw hc
  unfold steer.shifted steer.shifted_loop
  rw [K_val]
  refine spec_mono (fill_loop _ (fun i y => Within q 1 [y] ∧
    modQ 1 [y] = modQ 1 [w.val[i]!] + rot (g.val : ZMod 512) (modQ 1 [c.val[i]!])) _ _ _ (by simp) (by simp) ?_ ?_) fun r h => ?_
  · intro i it it' y _ hi e _ h2
    simp only [steer.shifted_loop.body, e, bind_tc_ok]
    apply spec_bind (write_spec _ _ hi); rintro ⟨_, _⟩ ⟨rfl, rfl⟩
    apply spec_bind (read_spec _ _ hi); rintro _ rfl
    apply spec_bind (Refine.Nilas.rotate_spec _ g (hc _ hi) hg); rintro t ⟨t1, t2⟩
    rw [h2 _ (.inr le_rfl)]
    apply spec_bind (Flurry.add_assign_spec _ t (hw _ hi) t1); rintro z ⟨z1, z2⟩
    exact (spec_ok _).2 ⟨z, ⟨z1, by rw [z2, t2]⟩, rfl⟩
  · intro it it' y e
    simp [steer.shifted_loop.body, e]
  · refine ⟨within_iff.2 fun j hj => (h.1 j (by simp) (by simpa using hj)).1, polyOf_ext fun k => ?_⟩
    simp only [polyOf_add, polyOf_rot, polyOf_modQ]
    exact (h.1 k (by simp) k.isLt).2

end Refine.Freshet

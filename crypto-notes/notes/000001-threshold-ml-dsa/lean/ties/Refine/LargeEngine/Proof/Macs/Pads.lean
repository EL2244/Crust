import Refine.LargeEngine.Proof.Macs.Mac
import Refine.LargeEngine.Proof.Calls.Planes
import Refine.LargeEngine.Proof.Calls.Texts
/-! # Pads on planes, and texts of vectors -/
noncomputable section
namespace Refine.LargeEngine.Proof.Pairs
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust large_engine Classical Refine.SeedEngine Refine.SeedEngine.Proof
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.keys (Keys Salt Request)
open large_engine.list (Part)
open seed_engine (Abort)
open Common (Bytes)
open Calls
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

/-! ## Planes -/
section
variable {ρ : Ring} {ty : UScalarTy} {Self : Type}
theorem lane_past {l : List (UScalar ty)} {i : ℕ} (h : per ρ * l.length ≤ i) : lane ρ l i = 0 := by
  cases ρ <;> simp only [lane, per, one_mul] at h ⊢ <;> rw [List.getD_eq_default _ _ (by rw [nats_length]; omega)]
  simp
theorem words_room (ρ : Ring) (n : ℕ) : n ≤ per ρ * wordsFor ρ n := by cases ρ <;> simp only [wordsFor, per] <;> omega
theorem words_le (ρ : Ring) (n : ℕ) : wordsFor ρ n ≤ n := by cases ρ <;> simp only [wordsFor, per] <;> omega
theorem plane_after {n : ℕ} {l r : List (UScalar ty)} {f f' : ℕ → ℤ} {F} (h : Plane ρ n l f) (b : Became ρ l r F)
    (inside : ∀ i < n, F i = f' i) (outside : ∀ i, n ≤ i → F i = see ρ l i) : Plane ρ n r f' := by
  have room : n ≤ per ρ * l.length := h.length ▸ words_room ρ n
  refine ⟨b.1.trans h.length, b.2.1, fun i hi => (b.2.2 i (by omega)).trans (inside i hi), fun i hi => ?_⟩
  by_cases c : i < per ρ * l.length
  · have e := b.2.2 i c
    rw [outside i hi, see, see, h.outside i hi, Nat.cast_zero, ZMod.natCast_eq_zero_iff] at e
    exact Nat.eq_zero_of_dvd_of_lt e (b.2.1 i)
  · exact lane_past (by rw [b.1]; omega)
theorem holds_congr {x : Planes Self (UScalar ty)} {g h : Grid} (H : Holds ρ x g) (p : h.planes = g.planes) (c : h.count = g.count)
    (e : ∀ k < g.planes, ∀ i < g.count, h.val k i = g.val k i) : Holds ρ x h := by
  refine ⟨p ▸ H.planes, c ▸ H.count, p ▸ c ▸ H.caps, p ▸ c ▸ H.length, fun k hk => ?_⟩
  have := H.plane k (p ▸ hk)
  rw [c]
  exact ⟨this.length, this.reduced, fun i hi => by rw [this.inside i hi, e k (p ▸ hk) i hi], this.outside⟩
theorem holds_plane {x : Planes Self (UScalar ty)} {g : Grid} (H : Holds ρ x g) (p : g.planes = 1) : Plane ρ g.count x.data.val (g.val 0) := by
  have := H.plane 0 (by omega)
  rwa [Nat.zero_mul, List.drop_zero, List.take_of_length_le (by rw [H.length, p, one_mul])] at this
theorem plane_holds {x : Planes Self (UScalar ty)} {n : ℕ} {f : ℕ → ℤ} (p : x.planes.val = 1) (c : x.count.val = n) (hn : n < 2 ^ 44)
    (h : Plane ρ n x.data.val f) : Holds ρ x ⟨1, n, fun _ => f⟩ := by
  refine ⟨p, c, ⟨by norm_num, hn⟩, by simpa using h.length, fun k hk => ?_⟩
  obtain rfl : k = 0 := by simpa using hk
  rwa [Nat.zero_mul, List.drop_zero, List.take_of_length_le h.length.le]
end
theorem isData_cases {d : base.Data} {v : Vector} (h : IsData d v) : (d = .None ∧ v = none) ∨
    (∃ x g, d = .Bit x ∧ v = some (.Bit, g) ∧ Holds .Bit x g) ∨ (∃ x g, d = .Small x ∧ v = some (.Small, g) ∧ Holds .Small x g) ∨
    (∃ x g, d = .Wide x ∧ v = some (.Wide, g) ∧ Holds .Wide x g) ∨ (∃ x g, d = .Q x ∧ v = some (.Q, g) ∧ Holds .Q x g) ∨
    ∃ x g, d = .Huge x ∧ v = some (.Huge, g) ∧ Holds .Huge x g := by
  rcases v with _ | ⟨ρ, g⟩ <;> cases d <;> first | cases ρ | skip
  all_goals simp_all [IsData]
theorem mapM_some {α β : Type} {f : α → Option β} : ∀ {l : List α} {d : List β}, l.mapM f = some d → List.Forall₂ (fun a b => f a = some b) l d
  | [], d, h => by obtain rfl : d = [] := by simpa using h.symm
                   exact .nil
  | a :: l, d, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨b, hb, m, hm, rfl⟩ := h
    exact .cons hb (mapM_some hm)
theorem zip_sum {α : Type} [Inhabited α] (d : List α) (f : α × ℕ → ℤ) : (d.zipIdx.map f).sum = ∑ j ∈ Finset.range d.length, f (d[j]!, j) := by
  rw [Finset.sum_range, ← List.sum_ofFn]
  congr 1
  exact List.ext_getElem (by simp) fun i a b => by simp [getElem!_pos d i (by simpa using b)]

/-! ## Pads -/
section
variable {Self : Type} {ty : UScalarTy} (B : base.Base Self (UScalar ty)) {ρ : Ring} [L : Laws B ρ]
include L
theorem width_bits : Width ρ (bitsOf ρ) := by cases ρ <;> simp [Width, bitsOf]
theorem add_whole {n : ℕ} (out x : Slice (UScalar ty)) (len : Usize) {f g : ℕ → ℤ} (ho : Plane ρ n out.val f) (hx : Plane ρ n x.val g)
    (hl : len.val = n) (hn : n < 2 ^ 44) : B.add_lanes out 0#usize x 0#usize len ⦃ r => Plane ρ n r.val fun i => f i + g i ⦄ := by
  have := words_room ρ n
  refine spec_mono (Calls.Base.add_lanes_spec B out x _ _ len (by simp [ho.length]; omega) (by simp [hx.length]; omega) (by simp; omega)
    (by simp; omega) ho.reduced hx.reduced) fun r hr => plane_after ho hr (fun i hi => ?_) fun i hi => ?_
  · simp [hl, hi, ho.inside i hi, hx.inside i hi]
  · simp [hl, hi]
theorem draw_pads (me planes count : Usize) (st : Slice mldsa.keccak.Stream) (s : List Source) (d : List (List ℕ × Source))
    (one : Planes Self (UScalar ty)) (hn : planes.val * count.val < 2 ^ 44) (ho : Holds ρ one (.zero 1 (planes.val * count.val)))
    (hs : AreFrom st.val s) (ld : d.length = s.length) (hd : ∀ j < s.length,
      (if j = me.val then some ([], s[j]!) else drawPlane ρ (bitsOf ρ) (planes.val * count.val) s[j]!) = some d[j]!) :
    macs.add_pads_loop0 B ⟨0#usize, st.len⟩ me st planes count one one one ⦃ st' up down => AreFrom st'.val (d.map (·.2)) ∧
      Holds ρ up ⟨1, planes.val * count.val, fun _ i => ∑ j ∈ Finset.range d.length, if me.val < j then (d[j]!.1.getD i 0 : ℤ) else 0⟩ ∧
      Holds ρ down ⟨1, planes.val * count.val, fun _ i => ∑ j ∈ Finset.range d.length, if me.val < j then 0 else (d[j]!.1.getD i 0 : ℤ)⟩ ⦄ := by
  have := umax
  obtain ⟨n, en⟩ : ∃ n, n = planes.val * count.val := ⟨_, rfl⟩
  rw [← en] at ho hd hn ⊢
  have ls := hs.length_eq
  unfold macs.add_pads_loop0
  refine index_loop _ (fun l (x : Slice mldsa.keccak.Stream × Planes Self (UScalar ty) × Planes Self (UScalar ty) × Planes Self (UScalar ty)) =>
    x.1.val.length = s.length ∧ (∀ j (h : j < x.1.val.length), From x.1.val[j] (if j < l then d[j]!.2 else s[j]!)) ∧
    x.2.1.count.val = n ∧ x.2.1.data.val.length = wordsFor ρ n ∧
    Holds ρ x.2.2.1 ⟨1, n, fun _ i => ∑ j ∈ Finset.range l, if me.val < j then (d[j]!.1.getD i 0 : ℤ) else 0⟩ ∧
    Holds ρ x.2.2.2 ⟨1, n, fun _ i => ∑ j ∈ Finset.range l, if me.val < j then 0 else (d[j]!.1.getD i 0 : ℤ)⟩) _ _ _ _ (by simp)
    ⟨ls, fun j h => ?_, ho.count, by simpa [Grid.zero] using ho.length, ho, ho⟩ ?_ ?_
  · have := (List.forall₂_iff_get.1 hs).2 j h (ls ▸ h)
    simpa [getElem!_pos s j (ls ▸ h)] using this
  · rintro l it it' ⟨p, o, up, down⟩ hl e ⟨h1, h2, h3, h3', h4, h5⟩
    have hl : l.val < s.length := by rw [← ls]; simpa using hl
    have e' := hd l.val hl
    dsimp only at h1 h2 h3 h3' h4 h5
    simp only [macs.add_pads_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift, alloc.vec.Vec.deref_mut]
    split <;> rename_i c
    · have c : l.val ≠ me.val := by scalar_tac
      rw [if_neg c] at e'
      step as ⟨a, back, ha, hback⟩
      step as ⟨i2, hi2⟩
      step as ⟨r, hr⟩
      subst hr
      step as ⟨b, hb⟩
      have fa : From a s[l.val]! := by have := h2 l.val (by omega); rwa [if_neg (by omega), ← ha] at this
      step with Calls.Base.draw_spec B a _ o.data.slice i2 b d[l.val]!.1 d[l.val]!.2 fa (by rw [hb, hi2, ← en]; exact e') (hb ▸ width_bits B)
        (by omega) (by rw [hi2, ← en]; exact h3') as ⟨a', z, fa', hz⟩
      rw [hi2, ← en] at hz
      have pads (j : ℕ) (h : j < (back a').val.length) : From (back a').val[j] (if j < l.val + 1 then d[j]!.2 else s[j]!) := by
        simp only [hback, Slice.set_val_eq] at h ⊢
        by_cases c' : l.val = j
        · subst c'; rw [List.getElem_set_self, if_pos (by omega)]; exact fa'
        · rw [List.getElem_set_ne c', if_congr (show j < l.val + 1 ↔ j < l.val by omega) rfl rfl]; exact h2 j _
      split <;> rename_i c'
      · have c' : me.val < l.val := by scalar_tac
        step with add_whole B up.data.slice (alloc.vec.Vec.deref ⟨z⟩) o.count (holds_plane h4 rfl) (by rw [deref_val]; exact hz) h3 hn as ⟨u, hu⟩
        refine ⟨_, rfl, by simp [hback, h1], pads, h3, hz.length, ?_, holds_congr h5 rfl rfl fun _ _ i _ => ?_⟩
        · exact holds_congr (plane_holds (x := { up with data := ⟨u⟩ }) h4.planes h4.count hn hu) rfl rfl fun _ _ i _ => by
            simp only [Finset.sum_range_succ, if_pos c']
        · simp only [Finset.sum_range_succ, if_pos c', add_zero]
      · have c' : ¬ me.val < l.val := by scalar_tac
        step with add_whole B down.data.slice (alloc.vec.Vec.deref ⟨z⟩) o.count (holds_plane h5 rfl) (by rw [deref_val]; exact hz) h3 hn as ⟨u, hu⟩
        refine ⟨_, rfl, by simp [hback, h1], pads, h3, hz.length, holds_congr h4 rfl rfl fun _ _ i _ => ?_, ?_⟩
        · simp only [Finset.sum_range_succ, if_neg c', add_zero]
        · exact holds_congr (plane_holds (x := { down with data := ⟨u⟩ }) h5.planes h5.count hn hu) rfl rfl fun _ _ i _ => by
            simp only [Finset.sum_range_succ, if_neg c']
    · have c : l.val = me.val := by scalar_tac
      rw [if_pos c, Option.some.injEq] at e'
      refine (spec_ok _).2 ⟨_, rfl, h1, fun j h => ?_, h3, h3', holds_congr h4 rfl rfl fun _ _ i _ => ?_,
        holds_congr h5 rfl rfl fun _ _ i _ => ?_⟩
      · have := h2 j h
        by_cases c' : l.val = j
        · subst c'; rw [if_pos (by omega), ← e']; rwa [if_neg (by omega)] at this
        · rwa [if_congr (show j < l.val + 1 ↔ j < l.val by omega) rfl rfl]
      · simp only [Finset.sum_range_succ, ← e']; simp
      · simp only [Finset.sum_range_succ, ← e']; simp
  · rintro it it' ⟨p, o, up, down⟩ e ⟨h1, h2, -, -, h4, h5⟩
    simp only [macs.add_pads_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    have : st.len.val = d.length := by rw [ld, ← ls]; simp
    rw [this] at h2 h4 h5
    refine (spec_ok _).2 ⟨_, rfl, List.forall₂_iff_get.2 ⟨by simpa [ld] using h1, fun j a b => ?_⟩, h4, h5⟩
    have hj : j < d.length := by simpa using b
    simpa [hj] using h2 j a
theorem spread_pads (x up : Planes Self (UScalar ty)) (g : Grid) (f : ℕ → ℤ) (hx : Holds ρ x g) (hn : g.planes * g.count < 2 ^ 44)
    (hu : Plane ρ (g.planes * g.count) up.data.val f) : macs.add_pads_loop1 B ⟨0#usize, x.planes⟩ x up ⦃ r =>
      Holds ρ r { g with val := fun c i => g.val c i + f (c * g.count + i) } ⦄ := by
  have := umax
  unfold macs.add_pads_loop1
  refine index_loop _ (fun k (y : Planes Self (UScalar ty)) =>
    Holds ρ y { g with val := fun c i => g.val c i + if c < k then f (c * g.count + i) else 0 }) _ _ _ _ (by simp)
    (holds_congr hx rfl rfl fun _ _ _ _ => by simp) ?_ ?_
  · intro c it it' y hc e h
    have hc : c.val < g.planes := hx.planes ▸ hc
    have room : c.val * g.count + g.count ≤ g.planes * g.count := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hc
    have ec : y.count.val = g.count := h.count
    simp only [macs.add_pads_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
    step with Calls.Planes.plane_mut_spec B y _ h c hc as ⟨s, back, hs, hback⟩
    step as ⟨i, hi⟩
    rw [ec] at hi
    have := words_room ρ g.count
    have := words_room ρ (g.planes * g.count)
    step with Calls.Base.add_lanes_spec B s up.data.deref 0#usize i y.count (by simp [hs.length]; omega) (by simp [hu.length]; omega) (by simp; omega)
      (by omega) hs.reduced (by simpa using hu.reduced) as ⟨z, hz⟩
    refine ⟨_, rfl, holds_congr (hback z (fun i => g.val c.val i + f (c.val * g.count + i)) (plane_after hs hz (fun j hj => ?_) fun j hj => ?_))
      rfl rfl fun k _ j _ => ?_⟩
    · have hj : j < g.count := hj
      simp [ec, hj, hs.inside j hj, hi, hu.inside (c.val * g.count + j) (by omega)]
    · have hj : g.count ≤ j := hj
      simp [ec, hj]
    · by_cases c' : k = c.val
      · simp [Grid.setPlane, c']
      · simp only [Grid.setPlane, Function.update_of_ne c', show k < c.val + 1 ↔ k < c.val by omega]
  · intro it it' y e h
    simp only [macs.add_pads_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, holds_congr h rfl rfl fun k hk _ _ => by simp [hx.planes, show k < g.planes from hk]⟩
theorem add_pads_spec (me : Usize) (st : Slice mldsa.keccak.Stream) (s : List Source) (x : Planes Self (UScalar ty)) (g : Grid)
    (y : Grid × List Source) (hs : AreFrom st.val s) (hx : Holds ρ x g) (h : g.planes * g.count < 2 ^ 44) (e : underPads ρ me.val s g = some y) :
    macs.add_pads B me st x ⦃ st' x' => AreFrom st'.val y.2 ∧ Holds ρ x' y.1 ⦄ := by
  have := umax
  obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨ld, hd⟩ := List.forall₂_iff_get.1 (mapM_some hd)
  rw [List.length_zipIdx] at ld
  have p := hx.planes; have c := hx.count
  unfold macs.add_pads
  step as ⟨n, hn⟩
  step as ⟨one, ho⟩
  step as ⟨up, hu⟩
  step as ⟨down, hd'⟩
  rw [hu, hd']
  step with draw_pads B me x.planes x.count st s d one (by rw [p, c]; exact h) (by simpa [hn] using ho) hs ld.symm (fun j hj => by
    have := hd j (by simpa using hj) (by omega)
    simpa [p, c, hj, ld ▸ hj] using this) as ⟨st', u, w, h1, h2, h3⟩
  step with Calls.Base.minus_spec B as ⟨m, hm⟩
  step with Calls.Planes.add_scaled_spec B u _ h2 w _ h3 m _ hm rfl le_rfl as ⟨u', h4⟩
  step with spread_pads B x u' g _ hx h (by simpa [p, c, Grid.addScaled] using holds_plane h4 rfl) as ⟨r, hr⟩
  refine ⟨h1, holds_congr hr rfl rfl fun k _ i _ => ?_⟩
  simp only [zip_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  split <;> simp
end

/-! ## Texts -/
theorem text_length (ρ : Ring) (bits : ℕ) (g : Grid) : (g.text ρ bits).length = bits * g.count * g.planes := by
  rw [Grid.text, flat_length (n := bits * g.count) fun c _ => by rw [flat_length (n := bits) fun _ _ => by simp [toBits]]; simp [Grid.shown]]
  simp
theorem light_text {v : List Vector} (h : Light v) {x : Vector} (hx : x ∈ v) : x.text.length ≤ 2 ^ 53 := by
  rcases x with _ | ⟨ρ, g⟩
  · simp [Vector.text]
  · have := (h.2 _ hx).2
    have : bitsOf ρ ≤ 104 := by cases ρ <;> simp [bitsOf]
    simp only [Vector.grid, Option.map_some, Option.getD_some] at *
    rw [Vector.text, text_length, Nat.mul_assoc, Nat.mul_comm g.count]
    exact (Nat.mul_le_mul_right _ this).trans (by omega)
theorem put_spec [W : Fact Words64] (t : text.Text) (l : Bits) (x : Slice base.Data) (v : List Vector) (ht : Wrote t l) (h : l.length < 2 ^ 59)
    (hx : AreData x.val v) (hv : Light v) : macs.put t x ⦃ r => Wrote r (l ++ v.flatMap Vector.text) ⦄ := by
  obtain ⟨lx, hx⟩ := List.forall₂_iff_get.1 hx
  have := hv.1
  unfold macs.put macs.put_loop
  refine index_loop _ (fun i (y : text.Text) => ((v.take i).flatMap Vector.text).length ≤ 2 ^ 53 * i ∧
    Wrote y (l ++ (v.take i).flatMap Vector.text)) _ _ _ _ (by simp) (by simpa using ht) ?_ ?_
  · rintro i it it' y hi e ⟨h1, h2⟩
    have hi : i.val < x.val.length := by simpa using hi
    have hi' : i.val < v.length := by omega
    have lt := light_text hv (List.getElem_mem hi')
    have small := (hv.2 _ (List.getElem_mem hi')).2
    have et : (v.take (i.val + 1)).flatMap Vector.text = (v.take i.val).flatMap Vector.text ++ v[i.val].text := by
      rw [List.take_add_one, List.flatMap_append, List.getElem?_eq_getElem hi']; simp
    have ll : (l ++ (v.take i.val).flatMap Vector.text).length < 2 ^ 60 := by rw [List.length_append]; omega
    simp only [macs.put_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨d, hd⟩
    have := hx i.val hi hi'
    simp only [List.get_eq_getElem, ← hd] at this
    rw [et, ← List.append_assoc, List.length_append]
    rcases isData_cases this with ⟨rfl, ev⟩ | ⟨z, g, rfl, ev, hz⟩ | ⟨z, g, rfl, ev, hz⟩ | ⟨z, g, rfl, ev, hz⟩ | ⟨z, g, rfl, ev, hz⟩ | ⟨z, g, rfl, ev, hz⟩
    · exact (spec_ok _).2 ⟨_, rfl, by omega, by simpa [ev, Vector.text] using h2⟩
    all_goals
      rw [ev] at small
      refine spec_bind (Calls.Text.put_all_spec _ y _ h2 z g hz _ ll (by simp [Width, bitsOf]) (lt_trans small (by norm_num))) fun r hr => ?_
      exact (spec_ok _).2 ⟨_, rfl, by omega, by rw [ev]; exact hr⟩
  · rintro it it' y e ⟨-, h2⟩
    simp only [macs.put_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [lx])] at h2⟩

end Refine.LargeEngine.Proof.Pairs

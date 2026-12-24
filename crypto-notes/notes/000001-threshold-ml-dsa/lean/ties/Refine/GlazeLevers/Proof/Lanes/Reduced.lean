import Refine.GlazeLevers.Proof.Lanes.Small
/-! # The forms of the sources -/
noncomputable section
namespace Refine.GlazeLevers.Lanes
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_lasting_levers Classical
open Glaze (F Four Runs Flow Words64 cshake stream draws)
open Glaze.Argument (sample)
open Mldsa (Gives)
open MoulinUnaided (Word)
open MoulinUnaided.Wire (Holding)
open GlazeLasting (TermsAre Terms nonzero Check.ClaimsAre Check.ClaimIs)
open GlazeLasting.Coin (Has word_zero word_one)
open GlazeLasting.Lanes (placeOf vec_at slice_at vec_get terms_push minus_one while_draws firstKept_lt draw_p_runs nonzero_eq unit claims_push mapM_eq)
open _root_.Glaze.Lasting (root)
open Finset

variable (L : Layout) (g w ω : ℕ → F)
/-- The factors after the first k crosses. -/
def upTo (k : ℕ) : ℕ × ℕ → F := (L.crosses.zipIdx.take k).foldl (init := 0) fun c ((s, t, _), x) =>
  Function.update c (s, t) ((g x - 2 * ∑ r ∈ range s, w r * c (r, s) * c (r, t)) / (2 * (w s * ω s)))
theorem upTo_all : upTo L g w ω L.crosses.length = L.factors g w ω := by rw [upTo, List.take_of_length_le (by simp)]; rfl
theorem upTo_succ {k} (hk : k < L.crosses.length) : upTo L g w ω (k + 1) = Function.update (upTo L g w ω k) (L.crosses[k].1, L.crosses[k].2.1)
    ((g k - 2 * ∑ r ∈ range L.crosses[k].1, w r * upTo L g w ω k (r, L.crosses[k].1) * upTo L g w ω k (r, L.crosses[k].2.1)) / (2 * (w L.crosses[k].1 * ω L.crosses[k].1))) := by
  rw [upTo, GlazeLasting.Coin.foldl_snoc _ _ _ (by simpa using hk), List.getElem_zipIdx, Nat.zero_add]; rfl
theorem upTo_zero {k} (hk : k ≤ L.crosses.length) {y} (hy : ∀ j, (hj : j < k) → (L.crosses[j].1, L.crosses[j].2.1) ≠ y) : upTo L g w ω k y = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [upTo_succ L g w ω hk, Function.update_of_ne (hy k (by omega)).symm, ih (by omega) fun j hj => hy j (by omega)]
variable {L}
theorem pair_ne (h : L.Good) {j k} (hj : j < k) (hk : k < L.crosses.length) : (L.crosses[j].1, L.crosses[j].2.1) ≠ (L.crosses[k].1, L.crosses[k].2.1) := fun e => by
  have := (List.Nodup.getElem_inj_iff h.crosses.2.1 (i := j) (j := k) (hi := by simp; omega) (hj := by simpa using hk)).1 (by simpa using e)
  omega
def formTo (L : Layout) (g w ω : ℕ → F) (k s : ℕ) : Terms := (s, ω s) :: ((L.crosses.take k).filter (·.1 = s)).map fun x => (x.2.1, upTo L g w ω k (s, x.2.1))
theorem formTo_succ (h : L.Good) {k} (hk : k < L.crosses.length) (s) : formTo L g w ω (k + 1) s = formTo L g w ω k s ++
    if L.crosses[k].1 = s then [(L.crosses[k].2.1, upTo L g w ω (k + 1) (s, L.crosses[k].2.1))] else [] := by
  unfold formTo
  rw [List.take_add_one, List.getElem?_eq_getElem hk, List.filter_append, List.map_append, List.cons_append]
  congr 2
  · refine List.map_congr_left fun x m => ?_
    obtain ⟨m, e⟩ := List.mem_filter.1 m
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem m
    rw [List.length_take] at hj
    rw [upTo_succ L g w ω hk, Function.update_of_ne]
    rw [← of_decide_eq_true e, List.getElem_take]; exact pair_ne h (by omega) hk
  · split <;> simp [*]
theorem formTo_length (k s) : (formTo L g w ω k s).length ≤ L.crosses.length + 1 := by
  have := List.length_filter_le (fun x : ℕ × ℕ × ℕ => decide (x.1 = s)) (L.crosses.take k)
  simp only [formTo, List.length_cons, List.length_map, List.length_take] at *; omega

variable {g w ω} {l : layout.Layout} {G W O : Slice U64} {ng : ℕ}
theorem known_spec (h : L.Good) (hw : Has W.val L.sources w) {n s t : Usize} (hn : n.val = L.sources) (hs : s.val < t.val) (ht : t.val < L.sources) {c : alloc.vec.Vec U64}
    {f : ℕ × ℕ → F} (hc : Has c.val (L.sources * L.sources) fun i => f (i / L.sources, i % L.sources)) :
    claims.reduced_loop1_loop0 ⟨0#usize, s⟩ W n c s t moulin_core.field.Fp.ZERO ⦃ r => Word r (∑ r ∈ range s.val, w r * f (r, s.val) * f (r, t.val)) ⦄ := by
  have := h.sources_le
  unfold claims.reduced_loop1_loop0
  refine index_loop _ (fun k (x : U64) => Word x (∑ r ∈ range k, w r * f (r, s.val) * f (r, t.val))) _ _ _ _ (by simp) (by simpa using word_zero) ?_ ?_
  · intro r it it' x hr e hx
    have b1 := GlazeLasting.Coin.cell_lt (show r.val < L.sources by omega) (show s.val < L.sources by omega)
    have b2 := GlazeLasting.Coin.cell_lt (show r.val < L.sources by omega) ht
    have b3 := Nat.mul_le_mul this.2 this.2
    have s1 := GlazeLasting.Coin.split_at (k := r.val) (show s.val < L.sources by omega); have s2 := GlazeLasting.Coin.split_at (k := r.val) ht
    have m : n.val * r.val = r.val * L.sources := by rw [hn, Nat.mul_comm]
    simp only [claims.reduced_loop1_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step with slice_at hw r (by omega) as ⟨a, ha⟩; step as ⟨i, hi⟩; step as ⟨i1, h1⟩
    step with vec_at hc i1 (by omega) as ⟨a1, ha1⟩; step with MoulinUnaided.fp_mul ha ha1 as ⟨a2, ha2⟩
    step as ⟨i2, h2⟩; step as ⟨i3, h3⟩
    step with vec_at hc i3 (by omega) as ⟨a3, ha3⟩; step with MoulinUnaided.fp_mul ha2 ha3 as ⟨a4, ha4⟩; step with MoulinUnaided.fp_add hx ha4 as ⟨a5, ha5⟩
    exact ⟨_, rfl, GlazeLasting.Coin.Word.congr ha5 (by rw [sum_range_succ, h1, h3, hi, h2, m, s1.1, s1.2, s2.1, s2.2])⟩
  · intro it it' x e hx
    simp only [claims.reduced_loop1_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hx⟩
/-- The list holds n lists of terms. -/
def Forms (v : List (alloc.vec.Vec (Usize × U64))) (n : ℕ) (f : ℕ → Terms) : Prop := v.length = n ∧ ∀ s < n, TermsAre v[s]!.val (f s)
theorem Forms.push {v n f x} (h : Forms v n f) (hx : TermsAre x.val (f n)) : Forms (v ++ [x]) (n + 1) f := by
  have := h.1
  refine ⟨by simp [h.1], fun s hs => ?_⟩
  by_cases c : s = n
  · subst c; rw [← h.1]; simpa [h.1] using hx
  · rw [List.getElem!_append_left _ _ _ (by omega)]; exact h.2 s (by omega)
theorem Forms.all {v n f} (h : Forms v n f) : List.Forall₂ (TermsAre ·.val ·) v ((List.range n).map f) := by
  have := h.1
  refine List.forall₂_iff_get.2 ⟨by simp [h.1], fun i h1 h2 => ?_⟩
  have := h.2 i (by omega)
  rw [getElem!_pos v i h1] at this
  simpa using this
theorem reduced_spec (v : Words64) (h : LayoutIs l L) (hc : program.crosses l ⦃ r => threes r.val = L.crosses ⦄) (hg : Has G.val ng g) (hn : L.crosses.length ≤ ng)
    (hw : Has W.val L.sources w) (ho : Has O.val L.sources ω) :
    claims.reduced l G W O ⦃ r => Forms r.1.val L.sources (L.form g w ω) ∧ Has r.2.val L.sources (L.reduced g w ω) ⦄ := by
  have good := h.good
  have := good.sources_le; have b3 := Nat.mul_le_mul this.2 this.2; have := good.crosses.1
  unfold claims.reduced
  step with Lay.sources_spec v h as ⟨n, en⟩
  refine spec_bind hc fun pairs hp => ?_
  have lp : pairs.val.length = L.crosses.length := by rw [← hp]; simp [threes]
  have m : n.val * n.val = L.sources * L.sources := by rw [en]
  step as ⟨i, hi⟩; step with GlazeLasting.Coin.zeros_spec as ⟨c, hz⟩
  refine spec_bind (Pₘ := fun r => Forms r.1.val L.sources (fun s => [(s, ω s)]) ∧ Has r.2.val L.sources fun s => w s * ω s * ω s) ?_ ?_
  · unfold claims.reduced_loop0
    refine index_loop _ (fun k (x : alloc.vec.Vec _ × alloc.vec.Vec U64) => Forms x.1.val k (fun s => [(s, ω s)]) ∧ Has x.2.val k fun s => w s * ω s * ω s) _ _ _ _
      (by simp) ⟨⟨rfl, nofun⟩, Has.nil⟩ ?_ ?_
    · rintro s it it' ⟨a, b⟩ hs e ⟨h1, h2⟩
      have := h1.1; have := h2.1
      dsimp only at *
      simp only [claims.reduced_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, Std.lift]
      step with slice_at ho s (by omega) as ⟨f, hf⟩; step as ⟨a1, ha1⟩
      step with slice_at hw s (by omega) as ⟨f1, hf1⟩; step with slice_at ho s (by omega) as ⟨f2, hf2⟩; step with MoulinUnaided.fp_mul hf1 hf2 as ⟨f3, hf3⟩
      step with slice_at ho s (by omega) as ⟨f4, hf4⟩; step with MoulinUnaided.fp_mul hf3 hf4 as ⟨f5, hf5⟩; step as ⟨b1, hb1⟩
      exact ⟨_, rfl, ha1 ▸ h1.push (.cons ⟨rfl, hf⟩ .nil), hb1 ▸ h2.push hf5⟩
    · rintro it it' ⟨a, b⟩ e hx
      simp only [claims.reduced_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, en ▸ hx⟩
  rintro ⟨f0, p0⟩ ⟨hf0, hp0⟩
  simp only [Std.uncurry_apply_pair]
  unfold claims.reduced_loop1
  refine index_loop _ (fun k (x : alloc.vec.Vec U64 × alloc.vec.Vec _ × alloc.vec.Vec U64) =>
    Has x.1.val (L.sources * L.sources) (fun i => upTo L g w ω k (i / L.sources, i % L.sources)) ∧ Forms x.2.1.val L.sources (formTo L g w ω k) ∧
      Has x.2.2.val L.sources fun s => w s * ω s ^ 2 + ∑ r ∈ range s, w r * upTo L g w ω k (r, s) ^ 2) _ _ _ _ (by simp)
    ⟨by rw [hi, m] at hz; exact hz, hf0, hp0.congr fun s _ => by simp [upTo, sq, mul_assoc]⟩ ?_ ?_
  · rintro x it it' ⟨c, fs, ps⟩ hx e ⟨h1, h2, h3⟩
    have hx : x.val < L.crosses.length := by simpa [lp] using hx
    obtain ⟨b1, b2, -⟩ := good.crosses.2.2 _ (List.getElem_mem hx)
    have up := upTo_succ L g w ω hx; have fo := formTo_succ g w ω good hx
    have z := upTo_zero L g w ω hx.le fun j hj => pair_ne good hj hx
    have := h1.1; have := h2.1; have := h3.1
    dsimp only at *
    simp only [claims.reduced_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨a, ha⟩; step as ⟨s, hs⟩; step as ⟨t, ht⟩
    have es : L.crosses[x.val].1 = s.val := by simp [← hp, threes, hs, ha]
    have et : L.crosses[x.val].2.1 = t.val := by simp [← hp, threes, ht, ha]
    rw [es, et] at up fo z b1; rw [et] at b2
    have lt := GlazeLasting.Coin.cell_lt (show s.val < L.sources by omega) b2
    have sp := GlazeLasting.Coin.split_at (k := s.val) b2
    have m : n.val * s.val = s.val * L.sources := by rw [en, Nat.mul_comm]
    step with known_spec good hw en b1 b2 h1 as ⟨k, hk⟩
    step with slice_at hw s (by omega) as ⟨f, hf⟩; step with slice_at ho s (by omega) as ⟨f1, hf1⟩; step with MoulinUnaided.fp_mul hf hf1 as ⟨hf', hh⟩
    step with slice_at hg x (by omega) as ⟨f2, hf2⟩; step with MoulinUnaided.fp_sub hf2 hk as ⟨f3, hf3⟩; step with MoulinUnaided.fp_sub hf3 hk as ⟨va, hva⟩
    step with MoulinUnaided.fp_add hh hh as ⟨f4, hf4⟩
    step with Refine.Moulin.fp_inv_spec f4 hf4.okp.1 as ⟨f5, u1, u2⟩
    have hf5 : Word f5 (w s.val * ω s.val + w s.val * ω s.val)⁻¹ := .ofp ⟨u1, by rw [u2, hf4.okp.2]⟩
    step with MoulinUnaided.fp_mul hva hf5 as ⟨f6, hf6⟩
    have hf6 : Word f6 (upTo L g w ω (x.val + 1) (s.val, t.val)) := GlazeLasting.Coin.Word.congr hf6 (by rw [up, Function.update_self, div_eq_mul_inv, two_mul, two_mul, sub_sub])
    step as ⟨i, hi⟩; step as ⟨i1, hi1⟩; step as ⟨_, back, _, hb⟩; step as ⟨u, back1, hu, hb1⟩
    have c1 : Has (back f6).val (L.sources * L.sources) fun i => upTo L g w ω (x.val + 1) (i / L.sources, i % L.sources) := by
      rw [hb, alloc.vec.Vec.set_val_eq]
      refine (h1.set i1.val hf6).congr fun j _ => ?_
      by_cases q : j = i1.val
      · rw [q, Function.update_self, hi1, hi, m, sp.1, sp.2]
      · rw [Function.update_of_ne q, up, Function.update_of_ne fun y => q ?_]
        have := Nat.div_add_mod' j L.sources
        rw [(Prod.mk.inj y).1, (Prod.mk.inj y).2] at this; omega
    have at1 (j : Usize) (hj : j.val = s.val * L.sources + t.val) : (back f6).index_usize j ⦃ r => Word r (upTo L g w ω (x.val + 1) (s.val, t.val)) ⦄ :=
      spec_mono (vec_at c1 j (by omega)) fun r hr => by rwa [hj, sp.1, sp.2] at hr
    have us : TermsAre u.val (formTo L g w ω x.val s.val) := by have := h2.2 s.val (by omega); rwa [getElem!_pos _ _ (by omega), ← hu] at this
    have := us.length_eq; have := formTo_length (L := L) g w ω x.val s.val
    step as ⟨i2, hi2⟩; step as ⟨i3, hi3⟩; step with at1 i3 (by omega) as ⟨f7, hf7⟩; step as ⟨u1', hu1⟩
    step with vec_at h3 t b2 as ⟨f8, hf8⟩; step with slice_at hw s (by omega) as ⟨f9, hf9⟩
    step as ⟨i4, hi4⟩; step as ⟨i5, hi5⟩; step with at1 i5 (by omega) as ⟨f10, hf10⟩; step with MoulinUnaided.fp_mul hf9 hf10 as ⟨f11, hf11⟩
    step as ⟨i6, hi6⟩; step as ⟨i7, hi7⟩; step with at1 i7 (by omega) as ⟨f12, hf12⟩; step with MoulinUnaided.fp_mul hf11 hf12 as ⟨f13, hf13⟩
    step with MoulinUnaided.fp_add hf8 hf13 as ⟨f14, hf14⟩; step as ⟨_, back2, _, hb2⟩
    refine ⟨_, rfl, c1, ⟨by simp [hb1]; omega, fun y hy => ?_⟩, ?_⟩
    · rw [hb1, fo y, alloc.vec.Vec.set_val_eq]
      by_cases q : s.val = y
      · subst q; rw [if_pos rfl, getElem!_pos _ _ (by simp; omega), List.getElem_set_self, hu1]; exact terms_push us rfl hf7
      · rw [if_neg q, List.append_nil, getElem!_pos _ _ (by simp; omega), List.getElem_set_ne q, ← getElem!_pos fs.val y (by omega)]; exact h2.2 y hy
    · rw [hb2, alloc.vec.Vec.set_val_eq]
      refine (h3.set t.val hf14).congr fun y _ => ?_
      by_cases q : y = t.val
      · subst q
        have r : ∑ r ∈ (range t.val).erase s.val, w r * upTo L g w ω (x.val + 1) (r, t.val) ^ 2 = ∑ r ∈ (range t.val).erase s.val, w r * upTo L g w ω x.val (r, t.val) ^ 2 :=
          sum_congr rfl fun r mr => by rw [up, Function.update_of_ne fun y => ne_of_mem_erase mr (Prod.mk.inj y).1]
        rw [Function.update_self, ← add_sum_erase _ (fun r => w r * upTo L g w ω x.val (r, t.val) ^ 2) (mem_range.2 b1),
          ← add_sum_erase _ (fun r => w r * upTo L g w ω (x.val + 1) (r, t.val) ^ 2) (mem_range.2 b1), r, z]
        ring
      · rw [Function.update_of_ne q]
        exact congrArg _ (sum_congr rfl fun r _ => by rw [up, Function.update_of_ne fun y => q (Prod.mk.inj y).2])
  · rintro it it' ⟨c, fs, ps⟩ e ⟨-, h2, h3⟩
    simp only [claims.reduced_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    have : pairs.len.val = L.crosses.length := by simpa using lp
    rw [this] at h2 h3
    rw [upTo_all] at h3
    exact (spec_ok _).2 ⟨_, rfl, ⟨h2.1, fun s hs => by have := h2.2 s hs; rwa [formTo, upTo_all, List.take_length] at this⟩, h3⟩
end Refine.GlazeLevers.Lanes

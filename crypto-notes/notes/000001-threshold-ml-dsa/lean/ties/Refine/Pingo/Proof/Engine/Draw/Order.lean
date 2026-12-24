import Refine.Pingo.Proof.Engine.Draw.Flush
import Refine.Pingo.Proof.Bodies
import Refine.Pingo.Proof.Stream
import Refine.Pingo.Proof.Seeds.Make
import Refine.Pingo.Proof.Rows
/-! # The order of the sets -/
noncomputable section
namespace Refine.Pingo.Eng
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Engine (Bit Triple up)
open Finset (range)
open pingo.engine
namespace Dr
variable (τ : Tower)
def ent {ty} (v : List (Std.Array (UScalar ty) 4#usize)) (s l : ℕ) : ℕ := ((v[s]!).val[l]!).val
theorem ent_set {ty} (v : List (Std.Array (UScalar ty) 4#usize)) (w : ℕ) (hw : w < v.length) (k : Usize) (hk : k.val < 4) (x) (w' l : ℕ) :
    ent (v.set w ((v[w]!).set k x)) w' l = if w' = w ∧ l = k.val then x.val else ent v w' l := by
  unfold ent
  rw [set_bang _ _ _ _ hw]
  by_cases e : w' = w
  · subst e; rw [if_pos rfl, Sq.set_get _ _ _ _ (by simpa using hk)]; split_ifs <;> simp_all
  · simp [e]
theorem clone_arr {T : Type} {N : Usize} (inst : core.clone.Clone T) (h : ∀ x, inst.clone x = ok x) (a : Std.Array T N) :
    (core.clone.CloneArray N inst).clone a = ok a := by
  obtain ⟨b, e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec inst a fun x _ => h x); exact e
theorem clone_new : (core.clone.CloneallocvecVec core.clone.CloneUsize).clone (alloc.vec.Vec.new Usize) = ok (alloc.vec.Vec.new Usize) := by
  obtain ⟨b, e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneUsize.clone) (s := (alloc.vec.Vec.new Usize).slice) fun _ _ => rfl)
  show (Slice.clone _ _ >>= _) = _
  rw [e, ← h]; simp
theorem sum_update (F G : ℕ → ℕ → τ.E) {S s l : ℕ} (hs : s < S) (hl : l < 4) (h : ∀ a b, ¬ (a = s ∧ b = l) → G a b = F a b) (h0 : F s l = 0) :
    ∑ a ∈ range S, ∑ b ∈ range 4, G a b = ∑ a ∈ range S, ∑ b ∈ range 4, F a b + G s l := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_range.2 hs), ← Finset.sum_erase_add (range S) _ (Finset.mem_range.2 hs),
    ← Finset.sum_erase_add (range 4) (G s) (Finset.mem_range.2 hl), ← Finset.sum_erase_add (range 4) (F s) (Finset.mem_range.2 hl), h0,
    Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b _ => h a b fun e => Finset.ne_of_mem_erase ha e.1,
    Finset.sum_congr rfl fun b hb => h s b fun e => Finset.ne_of_mem_erase hb e.2]
  ring
def ratioOf (me k : ℕ) : τ.E := τ.byte ((me + 1) ^^^ (k + 1)) * (τ.byte (k + 1))⁻¹
def phiOf (T me u : ℕ) : τ.E := ∏ k ∈ range T, if u.testBit k then ratioOf τ me k else 1

theorem ratio_loop (t : Usize) (ht : t.val ≤ 17) (me : U8) (j : ℕ) (hm : me.val = j + 1) (v : alloc.vec.Vec U8) (hv : v.val.length = t.val) :
    draw.Order.new_loop0 ⟨0#usize, t⟩ me v ⦃ r => r.val.length = t.val ∧ ∀ k < t.val, τ.byte (r.val[k]!).val = ratioOf τ j k ⦄ := by
  unfold draw.Order.new_loop0
  refine index_loop _ (fun n (r : alloc.vec.Vec U8) => r.val.length = t.val ∧ ∀ k < n, τ.byte (r.val[k]!).val = ratioOf τ j k) _ _ _ _ (by simp)
    ⟨hv, by simp⟩ ?_ ?_
  · rintro u it it' r hu e ⟨h1, h2⟩
    have c : (UScalar.cast .U8 u).val = u.val := by simp; omega
    simp only [draw.Order.new_loop0.body, e, bind_tc_ok, lift]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step with inverse_spec τ b as ⟨x, hx⟩
    step with mul_spec τ (me ^^^ a) x as ⟨y, hy⟩
    step with vmut r u (by omega) as ⟨_, back, _, hk⟩
    refine ⟨_, rfl, by simp [hk, h1], fun k hk' => ?_⟩
    rw [hk, set_bang _ _ _ _ (by omega)]
    split_ifs with q
    · rw [hy, hx, UScalar.val_xor, hm, ha, hb, c, q, ratioOf]
    · exact h2 k (by omega)
  · rintro it it' r e h
    simp only [draw.Order.new_loop0.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, h⟩
theorem phi_loop (t : Usize) (ht : t.val ≤ 17) (j : ℕ) (v : alloc.vec.Vec U32) (r : alloc.vec.Vec U8) (hr : r.val.length = t.val)
    (h : ∀ k < t.val, τ.byte (r.val[k]!).val = ratioOf τ j k) (i : Usize) (hi : i.val < v.val.length) :
    draw.Order.new_loop1_loop0 ⟨0#usize, t⟩ v r i 1#u8 ⦃ x => τ.byte x.val = phiOf τ t.val j (v.val[i.val]!).val ⦄ := by
  unfold draw.Order.new_loop1_loop0
  refine index_loop _ (fun n (x : U8) => τ.byte x.val = phiOf τ n j (v.val[i.val]!).val) _ _ _ _ (by simp) (by simpa [phiOf] using byte_one τ) ?_ ?_
  · rintro u it it' x hu e hx
    simp only [draw.Order.new_loop1_loop0.body, e, bind_tc_ok, lift]
    step with vget v i hi as ⟨a, ha⟩
    step as ⟨b, hb⟩
    have q := low_bit a b (b &&& 1#u32) u.val hb 1#u32 rfl rfl
    split
    · rename_i c
      have c : a.val.testBit u.val = true := by rw [c] at q; cases h : a.val.testBit u.val <;> simp_all
      step with vget r u (by omega) as ⟨y, hy⟩
      step with mul_spec τ x y as ⟨z, hz⟩
      exact ⟨_, rfl, by rw [hz, hx, hy, h _ hu, phiOf, phiOf, Finset.prod_range_succ, ← ha, c, if_pos rfl]⟩
    · rename_i c
      have c : a.val.testBit u.val = false := by
        have : (b &&& 1#u32).val ≠ 1 := fun h => c (UScalar.eq_of_val_eq h)
        cases h : a.val.testBit u.val <;> simp_all
      exact (spec_ok _).2 ⟨_, rfl, by rw [hx, phiOf, phiOf, Finset.prod_range_succ, ← ha, c]; simp⟩
  · rintro it it' x e h
    simp only [draw.Order.new_loop1_loop0.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, h⟩
/-- Lists of the first n sets by their weights. -/
def Sorted (φ : ℕ → τ.E) (b : List (alloc.vec.Vec Usize)) (n : ℕ) : Prop := b.length = 256 ∧ (∀ c < 256, ∀ i ∈ (b[c]!).val, i.val < n) ∧
  ∑ c ∈ range 256, (b[c]!).val.length = n ∧ ∀ g : ℕ → τ.E, ∑ c ∈ range 256, τ.byte c * ((b[c]!).val.map fun i => g i.val).sum = ∑ i ∈ range n, φ i * g i
theorem sort_loop (t : Usize) (ht : t.val ≤ 17) (j : ℕ) (v : alloc.vec.Vec U32) (r : alloc.vec.Vec U8) (hr : r.val.length = t.val)
    (h : ∀ k < t.val, τ.byte (r.val[k]!).val = ratioOf τ j k) (b : alloc.vec.Vec (alloc.vec.Vec Usize)) (hb : b.val = .replicate 256 (.new _)) :
    draw.Order.new_loop1 ⟨0#usize, v.len⟩ t v r b ⦃ y => Sorted τ (fun i => phiOf τ t.val j (v.val[i]!).val) y.val v.val.length ⦄ := by
  unfold draw.Order.new_loop1
  have big := v.property
  have e0 (c : ℕ) (hc : c < 256) : (b.val[c]!).val = [] := by rw [hb, rep_bang _ _ _ hc]; rfl
  refine index_loop _ (fun n (y : alloc.vec.Vec (alloc.vec.Vec Usize)) => Sorted τ (fun i => phiOf τ t.val j (v.val[i]!).val) y.val n) _ _ _ _ (by simp)
    ⟨by rw [hb, List.length_replicate], fun c hc => by rw [e0 c hc]; nofun, Finset.sum_eq_zero fun c hc => by rw [e0 c (by simpa using hc)]; rfl,
      fun g => Finset.sum_eq_zero fun c hc => by rw [e0 c (by simpa using hc), List.map_nil, List.sum_nil, mul_zero]⟩ ?_ ?_
  · rintro i it it' y hi e ⟨h1, h2, h3, h4⟩
    have hi : i.val < v.val.length := by simpa using hi
    simp only [draw.Order.new_loop1.body, e, bind_tc_ok, lift]
    step with phi_loop τ t ht j v r hr h i hi as ⟨x, hx⟩
    have lt : x.val < 256 := by scalar_tac
    have c : (UScalar.cast .Usize x).val = x.val := by simp
    have mem := Finset.mem_range.2 lt
    step with vmut y (UScalar.cast .Usize x) (by omega) as ⟨w, back, hw, hk⟩
    rw [c] at hw hk
    have : w.val.length ≤ i.val := h3 ▸ hw ▸ Finset.single_le_sum (f := fun c => (y.val[c]!).val.length) (fun _ _ => Nat.zero_le _) mem
    step as ⟨w', hw'⟩
    have at' (d) : ((back w').val[d]!).val = if d = x.val then (y.val[d]!).val ++ [i] else (y.val[d]!).val := by
      rw [hk, set_bang _ _ _ _ (by omega)]; split_ifs with q
      · rw [hw', hw, q]
      · rfl
    refine ⟨_, rfl, by simp [hk, h1], fun d hd k hk' => ?_, ?_, fun g => ?_⟩
    · rw [at'] at hk'
      split_ifs at hk' with q
      · rcases List.mem_append.1 hk' with a | a
        · have := h2 d hd k a; omega
        · rw [List.mem_singleton.1 a]; omega
      · have := h2 d hd k hk'; omega
    · rw [← h3, ← Finset.sum_erase_add _ _ mem, ← Finset.sum_erase_add (range 256) _ mem, at', if_pos rfl,
        Finset.sum_congr rfl fun d hd => by rw [at', if_neg (Finset.ne_of_mem_erase hd)]]
      simp [add_assoc]
    · rw [Finset.sum_range_succ _ i.val, ← h4, ← Finset.sum_erase_add _ _ mem, ← Finset.sum_erase_add (range 256) _ mem, at', if_pos rfl,
        Finset.sum_congr rfl fun d hd => by rw [at', if_neg (Finset.ne_of_mem_erase hd)]]
      simp only [← hx, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      ring
  · rintro it it' y e h
    simp only [draw.Order.new_loop1.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, by simpa using h⟩
abbrev Grid := alloc.vec.Vec (Std.Array Usize 4#usize) × alloc.vec.Vec (Std.Array U8 4#usize) × Usize
/-- The first places of the grid are filled, and they sum to v. -/
def Laid (S N : ℕ) (x : Grid) (v : (ℕ → τ.E) → τ.E) : Prop := x.1.val.length = S ∧ x.2.1.val.length = S ∧
  (∀ s < S, ∀ l < 4, ent x.1.val s l < N ∧ (x.2.2.val ≤ l * S + s → ent x.2.1.val s l = 0)) ∧
  ∀ g, ∑ s ∈ range S, ∑ l ∈ range 4, τ.byte (ent x.2.1.val s l) * g (ent x.1.val s l) = v g
theorem lay_loop (b : alloc.vec.Vec (alloc.vec.Vec Usize)) (S c : Usize) (N : ℕ) (hN : N ≤ 4 * S.val) (hN' : N ≤ Usize.max) (hc : c.val < 256)
    (hb : b.val.length = 256) (hi : ∀ i ∈ (b.val[c.val]!).val, i.val < N) (x : Grid) (v) (h : Laid τ S.val N x v)
    (ha : x.2.2.val + (b.val[c.val]!).val.length ≤ N) (n : Usize) (hn : n.val = (b.val[c.val]!).val.length) :
    draw.Order.new_loop2_loop0 ⟨0#usize, n⟩ b S x.1 x.2.1 x.2.2 c ⦃ y => y.2.2.val = x.2.2.val + n.val ∧
      Laid τ S.val N y fun g => v g + τ.byte c.val * ((b.val[c.val]!).val.map fun i => g i.val).sum ⦄ := by
  unfold draw.Order.new_loop2_loop0
  refine index_loop _ (fun k (y : Grid) => y.2.2.val = x.2.2.val + k ∧
    Laid τ S.val N y fun g => v g + τ.byte c.val * (((b.val[c.val]!).val.take k).map fun i => g i.val).sum) _ _ _ _ (by simp) ⟨rfl, by simpa using h⟩ ?_ ?_
  · rintro k it it' ⟨u, w, a⟩ hk e ⟨h0, h1, h2, h3, h4⟩
    dsimp only at h0 h1 h2 h3 h4
    have pos : 0 < S.val := by omega
    have m1 := Nat.mod_lt a.val pos
    have m2 : a.val / S.val < 4 := Nat.div_lt_of_lt_mul (by omega)
    have m3 := Nat.div_add_mod' a.val S.val
    simp only [draw.Order.new_loop2_loop0.body, e, bind_tc_ok, lift]
    step with vget b c (by omega) as ⟨q, hq⟩
    step with vget q k (by rw [hq]; omega) as ⟨i, hi'⟩
    step as ⟨s, hs⟩
    step with vmut u s (by omega) as ⟨y, back, hy, hk1⟩
    step as ⟨l, hl⟩
    step with Sq.upd_spec y l i (by simp; omega) as ⟨y1, hy1⟩
    step as ⟨s', hs'⟩
    step with vmut w s' (by omega) as ⟨z, back', hz, hk2⟩
    step as ⟨l', hl'⟩
    step with Sq.upd_spec z l' (UScalar.cast .U8 c) (by simp; omega) as ⟨z1, hz1⟩
    step as ⟨a', ha'⟩
    have cc : (UScalar.cast .U8 c).val = c.val := by simp; omega
    have e1 (p r) : ent (back y1).val p r = if p = s.val ∧ r = l.val then i.val else ent u.val p r := by
      rw [hk1, hy1, hy, ent_set _ _ (by omega) _ (by omega)]
    have e2 (p r) : ent (back' z1).val p r = if p = s.val ∧ r = l.val then c.val else ent w.val p r := by
      rw [hk2, hz1, hz, ent_set _ _ (by omega) _ (by omega), cc, hs', hl', hs, hl]
    have kl : k.val < (b.val[c.val]!).val.length := by omega
    have ik : i = (b.val[c.val]!).val[k.val] := by rw [hi', hq, getElem!_pos]
    refine ⟨_, rfl, by simp; omega, by simp [hk1, h1], by simp [hk2, h2], fun p hp r hr => ?_, fun g => ?_⟩
    · dsimp only
      rw [e1, e2]
      split_ifs with q
      · exact ⟨hi _ (ik ▸ List.getElem_mem _), fun h => by rw [q.1, q.2, hs, hl] at h; omega⟩
      · exact ⟨(h3 p hp r hr).1, fun h => (h3 p hp r hr).2 (by omega)⟩
    · dsimp only
      rw [sum_update τ (fun p r => τ.byte (ent w.val p r) * g (ent u.val p r)) _ (s := s.val) (l := l.val) (by omega) (by omega)
        (fun p r q => by rw [e1, e2, if_neg q, if_neg q]) (by rw [(h3 _ (by omega) _ (by omega)).2 (by rw [hs, hl]; omega), byte_zero, zero_mul]),
        h4, e1, e2, if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, rfl⟩, List.take_succ_eq_append_getElem kl, ← ik]
      simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      ring
  · rintro it it' ⟨u, w, a⟩ e h
    simp only [draw.Order.new_loop2_loop0.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, h.1, by simpa [hn] using h.2⟩
theorem lay_all (φ) (b : alloc.vec.Vec (alloc.vec.Vec Usize)) (S : Usize) (N : ℕ) (hN : N ≤ 4 * S.val) (hN' : N ≤ Usize.max) (hb : Sorted τ φ b.val N)
    (u w) (h : Laid τ S.val N (u, w, 0#usize) 0) : draw.Order.new_loop2 ⟨0#usize, 256#usize⟩ b S u w 0#usize ⦃ u' w' =>
      ∃ a, Laid τ S.val N (u', w', a) fun g => ∑ i ∈ range N, φ i * g i ⦄ := by
  unfold draw.Order.new_loop2
  obtain ⟨b1, b2, b3, b4⟩ := hb
  refine index_loop _ (fun c (y : Grid) => y.2.2.val = ∑ d ∈ range c, (b.val[d]!).val.length ∧
    Laid τ S.val N y fun g => ∑ d ∈ range c, τ.byte d * ((b.val[d]!).val.map fun i => g i.val).sum) _ _ _ _ (by simp) ⟨rfl, h⟩ ?_ ?_
  · rintro c it it' ⟨u, w, a⟩ hc e ⟨h0, h1⟩
    have hc : c.val < 256 := by simpa using hc
    have le : ∑ d ∈ range (c.val + 1), (b.val[d]!).val.length ≤ N := b3 ▸ Finset.sum_le_sum_of_subset (Finset.range_mono hc)
    rw [Finset.sum_range_succ] at le
    simp only [draw.Order.new_loop2.body, e, bind_tc_ok]
    step with vget b c (by omega) as ⟨q, hq⟩
    step with lay_loop τ b S c N hN hN' hc b1 (b2 _ hc) (u, w, a) _ h1 (by rw [h0]; exact le) q.len (by simp [hq]) as ⟨u', w', a', g1, g2⟩
    refine ⟨_, rfl, by rw [Finset.sum_range_succ, ← h0]; simpa [hq] using g1, by simpa only [Finset.sum_range_succ] using g2⟩
  · rintro it it' ⟨u, w, a⟩ e h
    simp only [draw.Order.new_loop2.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, a, by simp only [← b4]; exact h.2⟩

end Dr
open Dr
variable {Γ : Family} {R : Rig Γ} {p : Parts}
/-- Each set stands at one place of the grid with its weight, and the other places have the weight zero. -/
def IsOrder (R : Rig Γ) (p : Parts) (o : draw.Order) : Prop := o.weights.val.length = o.sets.val.length ∧
  (∀ s < o.sets.val.length, ∀ l < 4, ent o.sets.val s l < p.seeds.sets.val.length) ∧
  ∀ g : ℕ → R.τ.E, ∑ s ∈ range o.sets.val.length, ∑ l ∈ range 4, R.τ.byte (wt o s l) * g (ent o.sets.val s l) =
    ∑ i ∈ range p.seeds.sets.val.length, phiOf R.τ Γ.row.T R.K.j (p.seeds.sets.val[i]!).val * g i
theorem order_new_spec (hw : Words64) (hp : IsParts p R) : draw.Order.new p ⦃ IsOrder R p ⦄ := by
  obtain ⟨ht, -, -, -, hT, -⟩ := hp.seeds
  have hj := R.K.j.2
  have pl := hp.place
  have c : (UScalar.cast .U8 p.place).val = p.place.val := by simp; omega
  have big := p.seeds.sets.property
  unfold draw.Order.new
  simp only [lift, bind_tc_ok]
  step as ⟨me, hme⟩
  step as ⟨v, hv⟩
  step with ratio_loop R.τ p.seeds.t (by omega) me R.K.j (by omega) v (by simp [hv]) as ⟨r, r1, r2⟩
  step with alloc.vec.from_elem_spec _ _ 256#usize clone_new as ⟨b, hb, _⟩
  step with sort_loop R.τ p.seeds.t (by omega) R.K.j p.seeds.sets r r1 r2 b hb as ⟨y, hy⟩
  step with core.num.Usize.div_ceil_spec p.seeds.sets.len stream.LANES (by rw [lanes4]; omega) as ⟨S, hS⟩
  rw [lanes4] at hS
  have hS : S.val = (p.seeds.sets.val.length + 3) / 4 := by simpa using hS
  step with alloc.vec.from_elem_spec _ _ S (clone_arr core.clone.CloneUsize (fun _ => rfl) _) as ⟨u, hu, _⟩
  step with alloc.vec.from_elem_spec _ _ S (clone_arr core.clone.CloneU8 (fun _ => rfl) _) as ⟨w, hw', _⟩
  have z1 (s) (hs : s < S.val) (l) (hl : l < 4) : ent u.val s l = 0 := by rw [ent, hu, rep_bang _ _ _ hs, Sq.rep_get _ _ (by simpa using hl)]; rfl
  have z2 (s) (hs : s < S.val) (l) (hl : l < 4) : ent w.val s l = 0 := by rw [ent, hw', rep_bang _ _ _ hs, Sq.rep_get _ _ (by simpa using hl)]; rfl
  step with lay_all R.τ _ y S _ (by omega) big hy u w ⟨by simp [hu], by simp [hw'], fun s hs l hl => ⟨by rw [z1 s hs l hl]; omega, fun _ => z2 s hs l hl⟩,
    fun g => Finset.sum_eq_zero fun s hs => Finset.sum_eq_zero fun l hl => by
      rw [z2 s (by simpa using hs) l (by simpa using hl), byte_zero, zero_mul]⟩ as ⟨u', w', a, g⟩
  obtain ⟨g1, g2, g3, g4⟩ := g
  dsimp only at g1 g2 g3 g4
  refine ⟨g2.trans g1.symm, fun s hs l hl => (g3 s (g1 ▸ hs) l hl).1, fun g => ?_⟩
  rw [ht] at g4
  rw [← g4, g1]
  exact Finset.sum_congr rfl fun s hs => Finset.sum_congr rfl fun l _ => by rw [wt, if_pos (by simpa [g1] using hs)]; rfl
namespace Dr
/-- The grid sums values of the streams to the point of the signer. -/
theorem order_point (hp : IsParts p R) {o} (ho : IsOrder R p o) (l : String) (x : Bytes) (G : ℕ → Flow → R.τ.E) :
    ∑ s ∈ range o.sets.val.length, ∑ m ∈ range 4, R.τ.byte (wt o s m) * G (p.seeds.sets.val[ent o.sets.val s m]!).val (Sd.flowOf p.seeds l x (ent o.sets.val s m)) =
      R.π.point (fun U => G (word U.1) (R.K.ofSet l x U)) R.K.j := by
  obtain ⟨-, -, -, -, hT, ls, nd, mem, h1, h2, h3, -⟩ := hp.seeds
  have len : p.seeds.sets.val.length = ls.length := by simpa using congrArg List.length h1
  have l2 : p.seeds.groups.val.length = ls.length := by simpa using congrArg List.length h2
  have l3 : p.seeds.seeds.val.length = ls.length := by simpa using congrArg List.length h3
  have phi (U : Finset (Fin Γ.row.T)) : phiOf R.τ Γ.row.T R.K.j (word U) = R.π.phi U (R.π.x R.K.j) := by
    rw [phiOf, Finset.prod_range, Places.phi, ← Finset.prod_filter]
    refine Finset.prod_congr (Finset.ext fun k => by simp [Sd.testBit_word]) fun k _ => ?_
    rw [ratioOf, byte_xor, R.counts, R.counts, div_eq_mul_inv, CharTwo.sub_eq_add, add_comm]
  rw [ho.2.2 fun i => G (p.seeds.sets.val[i]!).val (Sd.flowOf p.seeds l x i), Places.point, len, Finset.sum_range,
    show Finset.univ.filter (fun U : Sets Γ.row.T Γ.row.f => R.K.j ∉ U.1) = ls.toFinset from Finset.ext fun U => by simp [mem],
    List.sum_toFinset _ nd, ← List.sum_ofFn]
  congr 1
  refine List.ext_getElem (by simp) fun i a b => ?_
  have hi : i < ls.length := by simpa using a
  have e1 : (p.seeds.sets.val[i]!).val = word ls[i].1 := by
    rw [getElem!_pos _ _ (by omega), ← Sd.nats_bang _ _ (by omega), h1, getElem!_pos _ _ (by simpa using hi), List.getElem_map]
  have e2 : (p.seeds.groups.val[i]!).val = word (Seeds.group R.K.S ls[i]) := by
    rw [getElem!_pos _ _ (by omega), ← Sd.nats_bang _ _ (by omega), h2, getElem!_pos _ _ (by simpa using hi), List.getElem_map]
  have e3 : bytes (p.seeds.seeds.val[i]!).val = R.K.seed ls[i] := by
    have := List.getElem_of_eq h3 (i := i) (by simpa [l3] using hi)
    rw [getElem!_pos _ _ (by omega)]; simpa using this
  simp only [List.getElem_ofFn, List.getElem_map, e1, phi, Sd.flowOf, e2, e3, Signer.ofSet]
theorem start_spec (hp : IsParts p R) {o} (ho : IsOrder R p o) (s : Usize) (hs : s.val < o.sets.val.length) {on l x} (h : Starts on l x) (four) :
    draw.Order.start o p s on four ⦃ y => Ahead y (fun m => Sd.flowOf p.seeds l x (ent o.sets.val s.val m)) 0 ⦄ := by
  obtain ⟨-, -, -, -, -, ls, -, -, h1, h2, h3, -⟩ := hp.seeds
  have l2 : p.seeds.groups.val.length = p.seeds.sets.val.length := by simpa using (congrArg List.length h2).trans (by simpa using (congrArg List.length h1).symm)
  have l3 : p.seeds.seeds.val.length = p.seeds.sets.val.length := by simpa using (congrArg List.length h3).trans (by simpa using (congrArg List.length h1).symm)
  have q := ho.2.1 _ hs
  unfold draw.Order.start
  step with vget o.sets s hs as ⟨a, ha⟩
  have g (k : Usize) (hk : k.val < 4) : Array.index_usize a k ⦃ i => i.val = ent o.sets.val s.val k.val ∧ i.val < p.seeds.sets.val.length ⦄ :=
    spec_mono (Sq.get_spec a k (by simpa using hk)) fun i hi => by rw [hi, ha]; exact ⟨rfl, q _ hk⟩
  step with g 0#usize (by simp) as ⟨i0, a0, b0⟩
  step with vget p.seeds.seeds i0 (by omega) as ⟨s0, c0⟩
  step with g 1#usize (by simp) as ⟨i1, a1, b1⟩
  step with vget p.seeds.seeds i1 (by omega) as ⟨s1, c1⟩
  step with g 2#usize (by simp) as ⟨i2, a2, b2⟩
  step with vget p.seeds.seeds i2 (by omega) as ⟨s2, c2⟩
  step with g 3#usize (by simp) as ⟨i3, a3, b3⟩
  step with vget p.seeds.seeds i3 (by omega) as ⟨s3, c3⟩
  step with g 0#usize (by simp) as ⟨j0, d0, e0⟩
  step with vget p.seeds.groups j0 (by omega) as ⟨g0, f0⟩
  step with g 1#usize (by simp) as ⟨j1, d1, e1⟩
  step with vget p.seeds.groups j1 (by omega) as ⟨g1, f1⟩
  step with g 2#usize (by simp) as ⟨j2, d2, e2⟩
  step with vget p.seeds.groups j2 (by omega) as ⟨g2, f2⟩
  step with g 3#usize (by simp) as ⟨j3, d3, e3⟩
  step with vget p.seeds.groups j3 (by omega) as ⟨g3, f3⟩
  refine spec_mono (Bd.start_spec four on _ _) fun y hy => h.ahead (seed := fun m => bytes (p.seeds.seeds.val[ent o.sets.val s.val m]!).val)
    (group := fun m => (p.seeds.groups.val[ent o.sets.val s.val m]!).val) (fun _ _ => by simp) fun m hm => ?_
  rw [hy m hm]
  rw [a0] at c0; rw [a1] at c1; rw [a2] at c2; rw [a3] at c3; rw [d0] at f0; rw [d1] at f1; rw [d2] at f2; rw [d3] at f3
  subst c0 c1 c2 c3 f0 f1 f2 f3
  interval_cases m <;> rfl

end Dr
end Refine.Pingo.Eng

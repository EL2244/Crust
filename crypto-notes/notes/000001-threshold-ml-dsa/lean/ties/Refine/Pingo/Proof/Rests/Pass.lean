import Refine.Pingo.Proof.Rests.Spread
/-! # line and pass -/
noncomputable section
namespace Refine.Pingo.Rs
open Aeneas Aeneas.Std Aeneas.Std.WP Rust Classical pingo Result
open Common (Bytes Dig Fq Pair)
open _root_.Pingo
open Finset

variable {s : ramp.rests.Sums} {N M E : ℕ} {t c : ℕ → Z}
def rem (i : Fin N) (p : ℕ) : List (Fin N) := ((List.finRange N).drop p).filter (· ≠ i)
def others (i : Fin N) : List (Fin N) := rem i 0
def bits (N w : ℕ) : Finset (Fin N) := {p | w.testBit p}
theorem rem_step (i : Fin N) (p : Fin N) : rem i p = if p ≠ i then p :: rem i (p + 1) else rem i (p + 1) := by
  rw [rem, List.drop_eq_getElem_cons (by simp), List.filter_cons]; simp [rem]
theorem rem_nodup (i : Fin N) (p : ℕ) : (rem i p).Nodup := ((List.nodup_finRange N).sublist (List.drop_sublist _ _)).filter _
theorem others_set (i : Fin N) : (others i).toFinset = univ.erase i := by ext p; simp [others, rem]
theorem others_length (i : Fin N) : (others i).length = N - 1 := by
  rw [← List.toFinset_card_of_nodup (l := others i) (rem_nodup i 0)]; simp [others_set]
theorem bits_word (U : Finset (Fin N)) : bits N (word U) = U := by ext p; simp [bits, Sd.testBit_word]
theorem bits_inj {a b : ℕ} (ha : a < 2 ^ N) (hb : b < 2 ^ N) (h : bits N a = bits N b) : a = b := Nat.eq_of_testBit_eq fun p => by
  by_cases c : p < N
  · have := congrArg (⟨p, c⟩ ∈ ·) h
    simp only [bits, mem_filter, mem_univ, true_and, eq_iff_iff] at this
    exact Bool.eq_iff_iff.2 this
  · have := Nat.pow_le_pow_right (show 0 < 2 by omega) (Nat.le_of_not_lt c)
    rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]
theorem card_bits {w : ℕ} (h : w < 2 ^ N) (hN : N ≤ 64) : ((List.range 64).filter w.testBit).length = #(bits N w) := by
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _), ← card_map Fin.valEmbedding]
  congr 1; ext p
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range, mem_map, bits, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply]
  refine ⟨fun ⟨_, b⟩ => ⟨⟨p, by_contra fun c => ?_⟩, b, rfl⟩, fun ⟨a, b, e⟩ => e ▸ ⟨by omega, b⟩⟩
  have := Nat.pow_le_pow_right (show 0 < 2 by omega) (Nat.le_of_not_lt c)
  rw [Nat.testBit_lt_two_pow (by omega)] at b; cases b
theorem sub_iff {g w : ℕ} (_ : g < 2 ^ N) (hw : w < 2 ^ N) : w &&& g = w ↔ bits N w ⊆ bits N g := by
  refine ⟨fun h p hp => ?_, fun h => bits_inj (Nat.lt_of_le_of_lt Nat.and_le_left hw) hw ?_⟩
  · simp only [bits, mem_filter, mem_univ, true_and] at hp ⊢
    rw [← h, Nat.testBit_and] at hp; simp_all
  · ext p; have := @h p
    simp only [bits, mem_filter, mem_univ, true_and, Nat.testBit_and, Bool.and_eq_true] at this ⊢; tauto

theorem pos_lt {α : Type} [DecidableEq α] {l : List α} (hl : l.Nodup) (m : ℕ) (S : Finset α) (h : #(S ∩ l.toFinset) ≤ m) :
    pos l m S < lines l.length m := by rw [← tab_length]; exact (List.getElem?_eq_some_iff.1 (tab_pos hl m S h)).1
theorem line_spec (h : IsSums s N M E t c) (i : Fin N) (hi : s.party.val = i) (w : U64) (k : Usize) (hk : k.val ≤ M)
    (hw : #(bits N w.val ∩ (others i).toFinset) ≤ k.val) : ramp.rests.Sums.line s w k ⦃ x => x.val = pos (others i) k.val (bits N w.val) ⦄ := by
  obtain ⟨n, -, -, -, hN, -⟩ := h.sizes
  have := i.2
  have big := @usize_big
  have top := (pos_lt (rem_nodup i 0) _ _ hw).trans_le ((lines_le _ _).trans (Nat.pow_le_pow_right (show 0 < 2 by omega)
    (show (rem i 0).length ≤ 25 by have := others_length i; unfold others at this; omega)))
  unfold ramp.rests.Sums.line ramp.rests.Sums.line_loop
  step as ⟨r, hr⟩
  refine index_loop _ (fun p (x : Usize × Usize × Usize) => x.1.val ≤ M ∧ x.2.2.val = (rem i p).length ∧ #(bits N w.val ∩ (rem i p).toFinset) ≤ x.1.val ∧
    x.2.1.val + pos (rem i p) x.1.val (bits N w.val) = pos (others i) k.val (bits N w.val)) _ _ _ _ (by simp)
    ⟨hk, by have := others_length i; unfold others at this; simp; omega, hw, by simp [others]⟩ ?_ ?_
  · rintro p it it' ⟨m, out, r⟩ hp e ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    simp only [ramp.rests.Sums.line_loop.body, e, bind_tc_ok, lift]
    have st := rem_step i ⟨p.val, by omega⟩
    have nd := rem_nodup i p.val
    have ln : (rem i (p.val + 1)).length < N := by
      have := List.length_filter_le (fun x => decide (x ≠ i)) ((List.finRange N).drop (p.val + 1))
      simp only [List.length_drop, List.length_finRange] at this; unfold rem; omega
    dsimp only at st
    simp only [uncurry_apply_pair]
    split
    · next c =>
      rw [if_pos (fun x => by have := congrArg Fin.val x; scalar_tac)] at st
      rw [st] at h2 h3 h4 nd
      simp only [List.length_cons, List.toFinset_cons, pos] at h2 h3 h4
      step as ⟨r1, hr1⟩
      step with Rp.bit_iff w p (by omega) as ⟨y, hy⟩
      split
      · next b =>
        have mem : (⟨p.val, by omega⟩ : Fin N) ∈ bits N w.val := by simpa [bits] using hy.1 b
        rw [if_pos mem] at h4
        rw [inter_insert_of_mem mem, card_insert_of_notMem (by simp [(List.nodup_cons.1 nd).1])] at h3
        refine h.read r1 m (by omega) h1 fun x hx => ?_
        rw [show r1.val = (rem i (p.val + 1)).length by omega] at hx
        have top' : out.val + x.val < 2 ^ 25 := by unfold others at h4; omega
        step as ⟨o, ho⟩; step as ⟨m1, hm1⟩
        exact ⟨(_, _, _), rfl, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by
          dsimp only; rw [show m1.val = m.val - 1 by omega]; omega⟩
      · next b =>
        have mem : (⟨p.val, by omega⟩ : Fin N) ∉ bits N w.val := by simpa [bits] using fun x => b (hy.2 x)
        rw [if_neg mem] at h4
        rw [inter_insert_of_notMem mem] at h3
        exact (spec_ok _).2 ⟨(_, _, _), rfl, h1, by dsimp only; omega, h3, h4⟩
    · next c =>
      rw [if_neg (by simp only [ne_eq, not_not]; exact Fin.ext (by scalar_tac))] at st
      rw [st] at h2 h3 h4
      exact (spec_ok _).2 ⟨(_, _, _), rfl, h1, h2, h3, h4⟩
  · rintro it it' ⟨m, out, r⟩ e ⟨-, -, -, h4⟩
    simp only [ramp.rests.Sums.line_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    simpa [n, rem, pos] using h4

abbrev Lines := zeroize.Zeroizing (alloc.vec.Vec Line)
theorem add_term (x : Lines) (noise : Slice I32) (hn : noise.length = 16) (k : Usize) (hk : k.val < x.val.length) (term : U64) :
    ramp.rests.Sums.pass_loop0_loop0_loop0 ⟨0#usize, ramp.rests.SIDE⟩ x noise k term ⦃ y => ∃ a, y.val.val = x.val.val.set k.val a ∧
      ln a = ln x.val.val[k.val]! + (fun _ => z term) * fun n => ((noise.val[n.val]!).val : Z) ⦄ := by
  unfold ramp.rests.Sums.pass_loop0_loop0_loop0
  rw [side]
  refine index_loop _ (fun j (y : Lines) => ∃ a, y.val.val = x.val.val.set k.val a ∧
    ∀ n : Fin 16, ln a n = ln x.val.val[k.val]! n + if n.val < j then z term * (noise.val[n.val]!).val else 0) _ _ _ _ (by simp)
    ⟨x.val.val[k.val]!, by simp [hk], by simp⟩ ?_ ?_
  · rintro i it it' y hi e ⟨a, hy, ha⟩
    simp only [ramp.rests.Sums.pass_loop0_loop0_loop0.body, e, bind_tc_ok, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
    have : i.val < 16 := hi
    have ly : k.val < y.val.val.length := by simpa [hy] using hk
    step as ⟨u, hu⟩; step as ⟨v, hv⟩; step as ⟨w, hw⟩; step as ⟨u', back, hu', hback⟩; step as ⟨o, ho⟩
    have eu : u = a := by simp [hu, hy]
    have eu' : u' = a := by simp [hu', hy]
    subst eu; subst eu'
    refine ⟨_, rfl, o, by simp [hback, hy], fun j => ?_⟩
    have := ha j
    by_cases ej : j.val = i.val
    · rw [if_neg (by omega), add_zero] at this
      rw [if_pos (by omega), ← this]
      simp only [ln, ho, ej, Array.set_val_eq]
      rw [getElem!_pos _ _ (by simpa), List.getElem_set_self, z_add, z_mul, z_hcast, hv, hw, getElem!_pos _ _ (by simpa),
        getElem!_pos noise.val _ (by simp at hn; omega)]
    · simp only [ln, ho, Array.set_val_eq, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm ej)] at this ⊢
      rw [this]; simp only [show j.val < i.val + 1 ↔ j.val < i.val by omega]
  · rintro it it' y e ⟨a, hy, ha⟩
    simp only [ramp.rests.Sums.pass_loop0_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, a, hy, funext fun i => by simpa using ha i⟩

theorem parts_loop (h : IsSums s N M E t c) (i : Fin N) (hi : s.party.val = i) (x : Lines) (X) (hx : Holds x.val.val (others i) E X)
    (g : U64) (hg : g.val < 2 ^ N) (hs : bits N g.val ⊆ (others i).toFinset) (hc : #(bits N g.val) ≤ E) (noise : Slice I32) (hn : noise.length = 16) :
    ramp.rests.Sums.pass_loop0_loop0 s.n s.party s.idle s.members s.lines s.pieces s.noises x g noise g true ⦃ y => Holds y.val.val (others i) E
      fun T => X T + if T ⊆ bits N g.val then (fun _ => c #T) * fun n => ((noise.val[n.val]!).val : Z) else 0 ⦄ := by
  obtain ⟨-, -, m, hE, hN, -⟩ := h.sizes
  have hc' := h.noises
  unfold ramp.rests.Sums.pass_loop0_loop0
  refine loop.spec_decr_nat (fun y => if y.2.2 then y.2.1.val + 1 else 0) (fun y => y.2.1.val &&& g.val = y.2.1.val ∧ Holds y.1.val.val (others i) E
    fun T => X T + if ∃ w, w &&& g.val = w ∧ (y.2.2 → y.2.1.val < w) ∧ bits N w = T then (fun _ => c #T) * fun n => ((noise.val[n.val]!).val : Z) else 0)
    _ _ _ ?_ ⟨Nat.and_self _, hx.congr fun T _ => by
      rw [if_neg, add_zero]; rintro ⟨w, a, b, -⟩; have : g.val < w := b rfl; have := Nat.and_le_right (n := w) (m := g.val); omega⟩
  rintro ⟨y, part, more⟩ ⟨h1, h2⟩
  dsimp only at h1 h2
  have le (w : ℕ) (hw : w &&& g.val = w) : w < 2 ^ N := by have := Nat.and_le_right (n := w) (m := g.val); omega
  simp only [ramp.rests.Sums.pass_loop0_loop0.body, lift, bind_tc_ok]
  split
  · next hm =>
    subst hm
    have sub := (sub_iff hg (le _ h1)).1 h1
    have e1 : bits N part.val ∩ (others i).toFinset = bits N part.val := inter_eq_left.2 (sub.trans hs)
    have c1 : #(bits N part.val) ≤ E := (card_le_card sub).trans hc
    step with line_spec h i hi part s.members (by omega) (by rw [e1]; omega) as ⟨k, hk⟩
    have at' := tab_pos (rem_nodup i 0) E (bits N part.val) (by show #(_ ∩ (others i).toFinset) ≤ E; rw [e1]; omega)
    rw [m] at hk
    change (tab (others i) E)[pos (others i) E _]? = some (_ ∩ (others i).toFinset) at at'
    rw [e1, ← hk] at at'
    step as ⟨n, hn'⟩
    rw [card_bits (le _ h1) (by omega)] at hn'
    have cn : (UScalar.cast .Usize n).val = #(bits N part.val) := by rw [UScalar.cast_val_mod_pow_greater_numBits_eq _ _ (by simp), hn']
    generalize UScalar.cast .Usize n = n' at cn
    step as ⟨term, ht⟩
    have kl : k.val < y.val.val.length := by rw [h2.length, ← tab_length]; exact (List.getElem?_eq_some_iff.1 at').1
    step with add_term y noise hn k kl term as ⟨a, y', hy, ha⟩
    have tz : z term = c #(bits N part.val) := by rw [← cn, ← hc'.2 _ (by omega), ht, getElem!_pos _ _ (by simp at hc'; omega)]
    have old : ln y.val.val[k.val]! = X (bits N part.val) := by
      have : (y.val.val.map ln)[k.val]? = _ := congrArg (fun l : List (Fin 16 → Z) => l[k.val]?) h2
      simp only [List.getElem?_map, at', Option.map_some, List.getElem?_eq_getElem kl, Option.some.injEq] at this
      rw [getElem!_pos y.val.val k.val kl, this, if_neg, add_zero]
      rintro ⟨w, a, b, e⟩
      have := bits_inj (le _ a) (le _ h1) e; have := b trivial; omega
    have nx : (core.num.U64.wrapping_sub part 1#u64 &&& g).val = (if part.val = 0 then g.val else (part.val - 1) &&& g.val) := by
      have := part.hBounds
      rw [UScalar.val_and, core.num.U64.wrapping_sub_val_eq, size64]
      split
      · next z0 =>
        rw [z0, show (0 + (2 ^ 64 - (1#u64).val)) % 2 ^ 64 = 2 ^ 64 - 1 by simp, Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod]
        exact Nat.mod_eq_of_lt g.hBounds
      · refine congrArg (· &&& g.val) ?_
        show (part.val + (2 ^ 64 - 1)) % 2 ^ 64 = _
        have : part.val < 2 ^ 64 := this
        omega
    refine ⟨by rw [nx]; split; exacts [Nat.and_self _, by rw [Nat.and_assoc, Nat.and_self]], ?_, ?_⟩
    · rw [Holds, hy, List.map_set, h2, set_map (tab_nodup (l := others i) (rem_nodup i 0) E) at']
      refine List.map_congr_left fun T _ => ?_
      have nz : (part != 0#u64) = true ↔ part.val ≠ 0 := by simp [UScalar.eq_equiv]
      by_cases e : T = bits N part.val
      · subst e
        rw [Function.update_self, ha, old, tz, if_pos ⟨part.val, h1, fun b => by
          rw [nx, if_neg (nz.1 b)]; have := Nat.and_le_left (n := part.val - 1) (m := g.val); have := nz.1 b; omega, rfl⟩]
      · rw [Function.update_of_ne e]
        refine congrArg (X T + ·) (if_congr ?_ rfl rfl)
        refine ⟨fun ⟨w, a, b, c⟩ => ⟨w, a, fun d => ?_, c⟩, fun ⟨w, a, b, c⟩ => ⟨w, a, fun _ => ?_, c⟩⟩
        · rw [nx, if_neg (nz.1 d)]; have := Nat.and_le_left (n := part.val - 1) (m := g.val); have := b rfl; omega
        · have ne : w ≠ part.val := fun x => e (by rw [← c, x])
          by_contra lt
          by_cases z0 : part.val = 0
          · omega
          · have := b (nz.2 z0); rw [nx, if_neg z0] at this
            have := next_part g.val part.val w h1 a (by omega); omega
    · split
      · next b =>
        have : part.val ≠ 0 := by simpa [UScalar.eq_equiv] using b
        rw [nx, if_neg this]; have := Nat.and_le_left (n := part.val - 1) (m := g.val); simp; omega
      · simp
  · next hm =>
    refine (spec_ok _).2 (h2.congr fun T _ => ?_)
    refine congrArg (X T + ·) (if_congr ?_ rfl rfl)
    refine ⟨fun ⟨w, a, _, c⟩ => c ▸ (sub_iff hg (le _ a)).1 a, fun a => ⟨word T, (sub_iff hg (Sd.word_lt T)).2 (by rwa [bits_word]),
      fun x => absurd x hm, bits_word T⟩⟩

abbrev Noises := alloc.vec.Vec (U64 × alloc.vec.Vec (Std.Array I32 256#usize))
def groupAt (l : Noises) (i : Fin N) (a : ℕ) : Finset (Fin N) := (bits N (l.val[a]!).1.val).erase i
def noiseAt (l : Noises) (j o a : ℕ) : Fin 16 → Z := fun n => (((((l.val[a]!).2.val[j]!).val[o + n.val]!).val : ℤ) : Z)
def Fine (l : Noises) (i : Fin N) (E : ℕ) : Prop := ∀ y ∈ l.val, y.1.val < 2 ^ N ∧ i ∈ bits N y.1.val ∧ #(bits N y.1.val) = E + 1 ∧ y.2.length = 11
theorem clone_arr {T : Type} {n : Usize} (inst : core.clone.Clone T) (h : ∀ x, inst.clone x = ok x) (a : Std.Array T n) :
    (core.clone.CloneArray n inst).clone a = ok a := by
  obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec inst a fun x _ => h x); exact e
theorem ln_zero : ln (Array.repeat 16#usize 0#u64) = 0 := funext fun n => by fin_cases n <;> simp [ln, z]
theorem holds_zero {α : Type} [DecidableEq α] (l : List α) (m : ℕ) : Holds (.replicate (lines l.length m) (Array.repeat 16#usize 0#u64)) l m fun _ => 0 := by
  simp [Holds, ln_zero, tab_length, List.map_const']

theorem pass_spec (h : IsSums s N M E t c) (i : Fin N) (hi : s.party.val = i) (l : Noises) (hl : Fine l i E) (j o : Usize) (hj : j.val < 11)
    (ho : o.val + 16 ≤ 256) (table : Slice Line) (f) (hf : Holds table.val (others i) M f) (x : Lines) (hx : x.val.length = lines (N - 1) E) :
    ramp.rests.Sums.pass s table x l j o ⦃ y x' => Holds y.val (others i) M (spread (fun a _ => t a) (univ.erase i) M f
      fun T => ∑ a ∈ range l.length, if T ⊆ groupAt l i a then (fun _ => c #T) * noiseAt l j.val o.val a else 0) ∧ x'.val.length = lines (N - 1) E ⦄ := by
  obtain ⟨n, hM, m, hE, hN, -⟩ := h.sizes
  have := i.2
  have ol := others_length i
  unfold ramp.rests.Sums.pass
  simp only [bind_tc_ok, lift, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
    alloc.vec.Vec.deref_mut]
  step with core.slice.Slice.fill.spec (core.clone.CloneArray 16#usize core.clone.CloneU64) x.val.slice (Array.repeat 16#usize 0#u64)
    (by rw [clone_arr _ (fun _ => rfl)]; simp) as ⟨v, _, hv⟩
  have lp : ramp.rests.Sums.pass_loop0 ⟨0#usize, l.len⟩ s ⟨⟨v⟩⟩ l j o ⦃ s' y => s' = s ∧ Holds y.val.val (others i) E
      fun T => ∑ a ∈ range l.length, if T ⊆ groupAt l i a then (fun _ => c #T) * noiseAt l j.val o.val a else 0 ⦄ := by
    unfold ramp.rests.Sums.pass_loop0
    refine index_loop _ (fun b (y : Lines) => Holds y.val.val (others i) E
      fun T => ∑ a ∈ range b, if T ⊆ groupAt l i a then (fun _ => c #T) * noiseAt l j.val o.val a else 0) _ _ _ _ (by simp) ?_ ?_ ?_
    · show Holds v.val _ _ _
      rw [hv, show x.val.slice.length = lines (others i).length E from ol ▸ hx]; simpa using holds_zero (others i) E
    · intro a it it' y ha e hy
      simp only [ramp.rests.Sums.pass_loop0.body, e, bind_tc_ok, lift, side, uncurry_apply_pair]
      have la : a.val < l.val.length := by simpa using ha
      obtain ⟨f1, f2, f3, f4⟩ := hl _ (List.getElem_mem la)
      obtain ⟨q, eq, hq⟩ := spec_imp_exists (alloc.vec.Vec.index_usize_spec l a la)
      obtain ⟨w, nv⟩ := q
      simp only [alloc.vec.Vec.index_slice_index, eq, bind_tc_ok, uncurry_apply_pair]
      rw [← hq] at f1 f2 f3 f4
      dsimp only at f1 f2 f3 f4
      step as ⟨b, hb, _⟩
      have gb (p : ℕ) : (w &&& ~~~b).val.testBit p = (w.val.testBit p && decide (p ≠ i.val)) := by
        have e64 : b.val = 2 ^ i.val := by
          rw [hb, hi, Nat.shiftLeft_eq, one_mul]
          exact Nat.mod_eq_of_lt ((Nat.pow_lt_pow_right (by omega) (show i.val < 64 by omega)).trans_eq (by simp [U64.size, U64.numBits]))
        rw [UScalar.val_and, Nat.testBit_and]
        by_cases p64 : p < 64
        · congr 1
          show (~~~b.bv).getLsbD p = _
          rw [BitVec.getLsbD_not]
          show (decide (p < 64) && !b.val.testBit p) = _
          simp [e64, p64, Nat.testBit_two_pow, eq_comm]
        · rw [Nat.testBit_lt_two_pow (w.hBounds.trans_le (Nat.pow_le_pow_right (by omega) (by simpa using p64)))]; simp
      have gs : bits N (w &&& ~~~b).val = (bits N w.val).erase i := by
        ext p; simp only [bits, gb, mem_filter, mem_univ, true_and, mem_erase]; simp [Fin.ext_iff, and_comm]
      have gl : (w &&& ~~~b).val < 2 ^ N := by rw [UScalar.val_and]; exact Nat.lt_of_le_of_lt Nat.and_le_left f1
      have ne : (w &&& ~~~b != w) = true := by
        simp only [bne_iff_ne, ne_eq]; intro x; rw [x] at gs; exact absurd (gs ▸ f2) (notMem_erase _ _)
      step as ⟨u, hu⟩; step as ⟨e', he'⟩; step as ⟨noise, hno, hnl⟩
      rw [ne]
      step with parts_loop h i hi y _ hy _ gl (by rw [gs, others_set]; exact erase_subset_erase _ (subset_univ _))
        (by rw [gs, card_erase_of_mem f2]; omega) noise (by omega) as ⟨y', hy'⟩
      refine ⟨_, rfl, hy'.congr fun T _ => ?_⟩
      rw [sum_range_succ, gs, groupAt, getElem!_pos l.val _ la, ← hq]
      congr 3
      funext n
      have := n.2
      rw [noiseAt, getElem!_pos l.val a.val la, ← hq, hno, hu]
      rw [getElem!_pos nv.val j.val (by simp at f4; omega), List.getElem!_slice _ _ _ _ (by simp; omega), Array.val_to_slice]
    · intro it it' y e hy
      simp only [ramp.rests.Sums.pass_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, rfl, by simpa using hy⟩
  step with lp as ⟨s', y, es, hy⟩
  subst es
  step as ⟨r', hr'⟩
  refine spec_bind (spread_spec h (others i) (rem_nodup i 0) (by omega) r' s'.idle s'.members (by omega) (by omega) (by omega) table _ f _
    (hM ▸ hf) (.inr ⟨by rw [deref_val, m]; exact hy, fun T _ c => sum_eq_zero fun a ha => if_neg fun x => ?_⟩)) fun z hz => (spec_ok _).2
      ⟨by simpa only [hM, Nat.sub_self, zero_add, others_set] using hz, ol ▸ hy.length⟩
  have la : a < l.val.length := by simpa using ha
  obtain ⟨-, f2, f3, -⟩ := hl _ (List.getElem_mem la)
  have := card_le_card x
  rw [groupAt, getElem!_pos l.val _ la, card_erase_of_mem f2] at this; omega

end Refine.Pingo.Rs

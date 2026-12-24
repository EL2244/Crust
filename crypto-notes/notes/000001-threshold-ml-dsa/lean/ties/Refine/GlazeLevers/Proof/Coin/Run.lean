import Refine.GlazeLevers.Proof.Coin.Tape
/-! # start, open and take on cells of any width -/
noncomputable section
namespace Refine.GlazeLevers.Coin
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_levers
open Glaze (F Words64)
open MoulinUnaided (Word)
open MoulinUnaided.Wire (Holding)
open GlazeLasting (TermsAre Terms Alike need)
open GlazeLasting.Coin hiding Word.congr
open _root_.Glaze.Lasting (root)

theorem add_spec {w n : ℕ} {g : ℕ → ℕ → F} {f : ℕ → F} {cells out : Slice U64} {cell : Usize} {c} {y : F} (hg : Grid cells.val w n g) (hc : cell.val < n) (hy : Word c y)
    (ho : Has out.val w f) : program.Tape.add cells cell c out ⦃ r => Has r.val w (f + y • g cell.val) ⦄ :=
  (show glaze_lasting.program.Tape.add = program.Tape.add by with_unfolding_all rfl) ▸ GlazeLasting.Coin.add_spec hg hc hy ho
section
variable {w n : ℕ} {g : ℕ → ℕ → F} {f : ℕ → F}
variable {t : program.Tape} {L : Layout} {far : ℕ}
theorem one_spec (hL : L.Good) (h : TapeIs t L far) : t.one ⦃ r => r.val = L.one ⦄ := by
  have := hL.squares_le; have := h.2.1; have := h.2.2.1
  unfold program.Tape.one program.Tape.plain Layout.one Layout.squares at *
  step*
theorem crossed_spec (hL : L.Good) (h : TapeIs t L far) : t.crossed ⦃ r => r.val = L.crossed ⦄ := by
  have := hL.atoms_le; have := h.2.2.1
  unfold program.Tape.crossed Layout.atoms Layout.crossed at *
  step with one_spec hL h; step*
theorem crosses_len (h : TapeIs t L far) : t.crosses.val.length = L.crosses.length := by rw [← h.2.2.2.2.2]; simp [threes]
theorem atoms_spec (hL : L.Good) (h : TapeIs t L far) : t.atoms ⦃ r => r.val = L.atoms ⦄ := by
  have := hL.atoms_le; have := crosses_len h
  unfold program.Tape.atoms Layout.atoms at *
  step with crossed_spec hL h; step*
theorem add_sum_spec (hL : L.Good) (h : TapeIs t L far) {a c : ℕ → ℕ → F} {cells out : Slice U64} {sum : alloc.vec.Vec (Usize × U64)} {s x} {y : F}
    (hg : Grid cells.val w (L.atoms + 55) (join L.atoms a c)) (hs : TermsAre sum.val s) (lt : ∀ z ∈ s, z.1 < 55) (hy : Word x y) (ho : Has out.val w f) :
    t.add_sum cells sum x out ⦃ r => Has r.val w (f + y • GlazeLasting.Layout.value c s) ⦄ := by
  unfold program.Tape.add_sum program.Tape.add_sum_loop
  have e1 := hs.length_eq; have := hL.atoms_le
  refine index_loop _ (fun k (o : Slice U64) => Has o.val w (f + y • GlazeLasting.Layout.value c (s.take k))) _ _ _ _ (by simp)
    (ho.congr (by simp [GlazeLasting.Layout.value])) ?_ ?_
  · intro i it it' o hi e hx
    have hi : i.val < sum.val.length := by simpa using hi
    have q := hs.get hi (by omega)
    have := lt _ (List.getElem_mem (show i.val < s.length by omega))
    simp only [List.get_eq_getElem] at q
    simp only [program.Tape.add_sum_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step with atoms_spec hL h as ⟨A, hA⟩; step as ⟨p, p', hp⟩
    have e2 : p.val = s[i.val].1 := by rw [← q.1, ← hp]
    step as ⟨b, hb⟩; step as ⟨u', u, hu⟩
    have wu : Word u s[i.val].2 := by have := q.2; rwa [← hu] at this
    step with MoulinUnaided.fp_mul hy wu as ⟨m, hm⟩
    step with add_spec (cell := b) hg (by omega) hm hx as ⟨z, hz⟩
    refine ⟨z, rfl, hz.congr fun j _ => ?_⟩
    rw [value_snoc c s (by omega), hb, hA, join_cell, e2, smul_add, smul_smul, add_assoc]
  · intro it it' x e hx
    simp only [program.Tape.add_sum_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by simpa [e1] using hx⟩
theorem put_spec (hL : L.Good) (h : TapeIs t L far) {a c : ℕ → ℕ → F} {cells value : Slice U64} {x : Usize}
    (hg : Grid cells.val w (L.atoms + 55) (join L.atoms a c)) (hx : x.val < 55) (hv : Has value.val w f) :
    t.put cells x value ⦃ r => Grid r.val w (L.atoms + 55) (join L.atoms a (Function.update c x.val f)) ⦄ := by
  unfold program.Tape.put
  have := hL.atoms_le; have e1 := hv.1; have e2 := hg.1; have e3 := cells.property
  have := cell_le w (show L.atoms + x.val < L.atoms + 55 by omega)
  step with atoms_spec hL h as ⟨A, hA⟩; step as ⟨b, hb⟩
  step as ⟨p, hp⟩
  have hp : p.val = (L.atoms + x.val) * w := by rw [hp, hb, hA]; simp [e1]
  step as ⟨q, hq⟩; step as ⟨s, back, h1, h2, h3⟩
  have : s.length = value.length := by rw [h2, hq]; simp
  step as ⟨z, hz⟩
  rw [← join_update, h3, hz, hp, Slice.setSlice!_val]
  exact hg.put hv (by omega)

end
variable {t : program.Tape} {L : Layout} {far w : ℕ} {a c : ℕ → ℕ → F} {q τ : ℕ → F} {cells : Slice U64} {width : Usize}
theorem atom_lt (L : Layout) : L.sources + L.masks < L.one ∧ L.one < L.atoms ∧ L.atoms = L.one + 1 + L.masks + L.crosses.length ∧ L.crossed = L.one + 1 + L.masks := by
  unfold Layout.atoms Layout.crossed Layout.one Layout.squares; omega
theorem add_atom {out : Slice U64} {i : Usize} {x} {y : F} {f} (hg : Grid cells.val w (L.atoms + 55) (join L.atoms a c)) (hi : i.val < L.atoms) (hy : Word x y)
    (ho : Has out.val w f) : program.Tape.add cells i x out ⦃ r => Has r.val w (f + y • a i.val) ⦄ :=
  spec_mono (add_spec hg (by omega) hy ho) fun r hr => by rwa [join_atom a c hi] at hr

/-- The list of cells and values that start writes. -/
def written (L : Layout) (a : ℕ → ℕ → F) (q : ℕ → F) : List (ℕ × (ℕ → F)) :=
  (List.range L.sources).map (fun i => (L.bitCell i, (oneHalf * (root (q i))⁻¹) • a i + oneHalf • a L.one)) ++ [(low 0, a L.one), (high 0, a L.one)]
theorem written_get (L : Layout) (a : ℕ → ℕ → F) (q : ℕ → F) {i} (hi : i < (written L a q).length) : (written L a q)[i] =
    (if i < L.sources then L.bitCell i else if i = L.sources then 23 else 31,
      if i < L.sources then (oneHalf * (root (q i))⁻¹) • a i + oneHalf • a L.one else a L.one) := by
  unfold written at *
  by_cases r : i < L.sources
  · rw [List.getElem_append_left (by simpa)]; simp [r]
  · rw [List.getElem_append_right (by simpa using r)]
    have : i = L.sources ∨ i = L.sources + 1 := by simp at hi; omega
    rcases this with rfl | rfl <;> simp [low, high]
theorem bits_spec (hL : L.Good) (h : TapeIs t L far) (hw : width.val = w) {inv : Slice U64} (hi : L.sources ≤ inv.length)
    (hq : ∀ i < L.sources, Word inv.val[i]! (root (q i))⁻¹) (hg : Grid cells.val w (L.atoms + 55) (join L.atoms a 0)) :
    ∀ n : Usize, n.val = L.sources + 2 → program.Tape.start_loop0 ⟨0#usize, n⟩ t.chain t.sources t.masks t.crosses t.rounds t.end cells width inv ⦃ r =>
      Grid r.val w (L.atoms + 55) (join L.atoms a ((written L a q).foldl (fun c x => Function.update c x.1 x.2) 0)) ⦄ := by
  intro n hn
  unfold program.Tape.start_loop0
  have := hL.sources_le; have e1 := h.1; have e2 := h.2.1; have := atom_lt L; have := low_val
  have e3 : L.sources = L.chain + L.index := rfl
  obtain ⟨-, -, -, -, c1, c2, c3, -⟩ := id hL.1
  have len : (written L a q).length = L.sources + 2 := by simp [written]
  refine index_loop _ (fun k (x : Slice U64) => Grid x.val w (L.atoms + 55)
    (join L.atoms a (((written L a q).take k).foldl (fun c x => Function.update c x.1 x.2) 0))) _ _ _ _ (by simp) hg ?_ ?_
  · intro i it it' x hi e hx
    simp only [program.Tape.start_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, secret_new, secret_deref, secret_deref_mut, Std.lift,
      alloc.vec.Vec.deref_mut]
    step with zeros_spec as ⟨z, hz⟩
    rw [hw] at hz
    refine spec_bind (Pₘ := fun v => Has v.val w ((written L a q)[i.val]'(by omega)).2) ?_ fun v hv => ?_
    · rw [written_get]
      dsimp only
      split
      · rw [if_pos (show i.val < L.sources by scalar_tac)]
        step as ⟨u, hu⟩
        have wu : Word u (root (q i.val))⁻¹ := by have := hq i.val (by scalar_tac); rwa [getElem!_pos _ _ (by scalar_tac), ← hu] at this
        step with half_spec as ⟨m, hm⟩; step with MoulinUnaided.fp_mul hm wu as ⟨p, hp⟩
        step with add_atom (out := z.slice) (i := i) hx (by scalar_tac) hp hz as ⟨s, hs⟩
        step with one_spec hL h as ⟨o, ho⟩; step with half_spec as ⟨m', hm'⟩
        step with add_atom (i := o) hx (by omega) hm' hs as ⟨s', hs'⟩
        exact hs'.congr fun j _ => by simp [ho]
      · rw [if_neg (show ¬ i.val < L.sources by scalar_tac)]
        step with one_spec hL h as ⟨o, ho⟩
        step with add_atom (out := z.slice) (i := o) hx (by omega) word_one hz as ⟨s, hs⟩
        exact hs.congr fun j _ => by simp [ho]
    refine spec_bind (Pₘ := fun f => f.val = ((written L a q)[i.val]'(by omega)).1 ∧ f.val < 55) ?_ fun f hf => ?_
    · rw [written_get]
      simp only [Layout.bitCell, low, high]
      split
      · rw [if_pos (show i.val < L.sources by scalar_tac), if_pos (show i.val < L.chain by scalar_tac)]; simp; scalar_tac
      step as ⟨d, hd⟩
      split
      · rw [if_pos (show i.val < L.sources by scalar_tac), if_neg (show ¬ i.val < L.chain by scalar_tac), if_pos (show i.val < L.chain + 3 by scalar_tac)]
        step as ⟨u, hu⟩; step with shl_spec u (by scalar_tac) as ⟨p, hp, hp'⟩; step as ⟨y, hy⟩
        rw [← e1, ← hu]; omega
      split
      · rw [if_pos (show i.val < L.sources by scalar_tac), if_neg (show ¬ i.val < L.chain by scalar_tac), if_neg (show ¬ i.val < L.chain + 3 by scalar_tac)]
        step as ⟨u, hu⟩; step as ⟨u', hu'⟩; step with shl_spec u' (by scalar_tac) as ⟨p, hp, hp'⟩; step as ⟨y, hy⟩; step as ⟨y', hy'⟩
        rw [← e1, ← hu, show u.val - 3 = u'.val by omega]; omega
      rw [if_neg (show ¬ i.val < L.sources by scalar_tac)]
      split
      · rw [if_pos (show i.val = L.sources by scalar_tac)]; simp
      · rw [if_neg (show ¬ i.val = L.sources by scalar_tac)]; step; omega
    step with put_spec (value := alloc.vec.Vec.deref v) hL h hx hf.2 (by rwa [deref_val]) as ⟨y, hy⟩
    exact ⟨y, rfl, by rwa [foldl_snoc _ _ _ (by omega), ← hf.1]⟩
  · intro it it' x e hx
    simp only [program.Tape.start_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by rwa [List.take_of_length_le (by omega)] at hx⟩

theorem start_spec (hL : L.Good) (h : TapeIs t L far) (hw : width.val = w) {inv : Slice U64} (hi : L.sources ≤ inv.length)
    (hq : ∀ i < L.sources, Word inv.val[i]! (root (q i))⁻¹) (hg : Grid cells.val w (L.atoms + 55) (join L.atoms a 0)) :
    t.start cells width inv ⦃ r => Grid r.val w (L.atoms + 55) (join L.atoms a (L.start a q)) ⦄ := by
  have := hL.sources_le; have e2 := h.2.1; have := atom_lt L; have := hL.atoms_le; have len := crosses_len h
  unfold program.Tape.start program.Tape.start_loop1 Layout.start
  step as ⟨n, hn⟩
  step with bits_spec (q := q) hL h hw hi hq hg n (by omega) as ⟨c1, h1⟩
  rw [List.foldl_append]
  generalize hB : (L.crosses.zipIdx.map _ : List (ℕ × (ℕ → F))) = B
  have lB : B.length = L.crosses.length := by simp [← hB]
  refine index_loop _ (fun k (x : Slice U64) => Grid x.val w (L.atoms + 55) (join L.atoms a ((B.take k).foldl (fun c x => Function.update c x.1 x.2)
    ((written L a q).foldl (fun c x => Function.update c x.1 x.2) 0)))) _ _ _ _ (by simp) h1 ?_ ?_
  · intro i it it' x hj e hx
    have hj : i.val < L.crosses.length := by simpa [len] using hj
    obtain ⟨b1, b2, b3⟩ := hL.crosses.2.2 _ (List.getElem_mem hj)
    simp only [program.Tape.start_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair, secret_new, secret_deref, secret_deref_mut, Std.lift,
      alloc.vec.Vec.deref_mut]
    step as ⟨y, hy⟩; step with zeros_spec as ⟨z, hz⟩
    rw [hw] at hz
    step as ⟨s, hs⟩; step as ⟨u, hu⟩; step as ⟨g, hg'⟩
    have ex : L.crosses[i.val]'hj = (s.val, u.val, g.val) := by simp [← h.2.2.2.2.2, threes, hs, hu, hg', hy]
    rw [ex] at b1 b2 b3
    dsimp only at b1 b2 b3
    have inv_at (j : Usize) (hj : j.val < L.sources) : Slice.index_usize inv j ⦃ r => Word r (root (q j.val))⁻¹ ⦄ := by
      step as ⟨r, hr⟩
      have := hq j.val hj; rwa [getElem!_pos _ _ (by scalar_tac), ← hr] at this
    step with inv_at s (by omega) as ⟨f, hf⟩; step with half_spec as ⟨m1, hm1⟩; step with MoulinUnaided.fp_mul hm1 hf as ⟨f2, hf2⟩
    step with inv_at u b2 as ⟨f3, hf3⟩; step with half_spec as ⟨m2, hm2⟩; step with MoulinUnaided.fp_mul hm2 hf3 as ⟨f4, hf4⟩
    step with one_spec hL h as ⟨o, ho⟩; step with half_spec as ⟨m3, hm3⟩; step with half_spec as ⟨m4, hm4⟩; step with MoulinUnaided.fp_mul hm3 hm4 as ⟨f7, hf7⟩
    step with add_atom (out := z.slice) (i := o) hx (by omega) hf7 hz as ⟨s2, h2⟩
    step with half_spec as ⟨m5, hm5⟩; step with MoulinUnaided.fp_mul hm5 hf2 as ⟨f9, hf9⟩
    step with add_atom (i := s) hx (by omega) hf9 h2 as ⟨s4, h4⟩
    step with half_spec as ⟨m6, hm6⟩; step with MoulinUnaided.fp_mul hm6 hf4 as ⟨f11, hf11⟩
    step with add_atom (i := u) hx (by omega) hf11 h4 as ⟨s6, h6⟩
    step with crossed_spec hL h as ⟨i4, hi4⟩; step as ⟨i5, hi5⟩; step with MoulinUnaided.fp_mul hf2 hf4 as ⟨f12, hf12⟩
    step with add_atom (i := i5) hx (by omega) hf12 h6 as ⟨s8, h8⟩
    step with put_spec (value := alloc.vec.Vec.deref ⟨s8⟩) hL h hx b3 (by rwa [deref_val]) as ⟨y', hy'⟩
    refine ⟨y', rfl, ?_⟩
    rw [foldl_snoc _ _ _ (by omega)]
    simp only [← hB, List.getElem_map, List.getElem_zipIdx, ex, Nat.zero_add]
    rw [show ∀ x : ℕ → F, (fun _ => 0) + x = x from zero_add, ho, hi5, hi4, ← hB] at hy'
    exact hy'
  · intro it it' x e hx
    simp only [program.Tape.start_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp [len, lB])] at hx⟩

/-- Round r of the tape. -/
theorem round_at (hL : L.Good) (h : TapeIs t L far) {r : ℕ} (hr : r < L.rounds) : ∃ hr' : r < t.rounds.val.length,
    List.Forall₂ TimesIs t.rounds.val[r].val ((rounds L.chain L.index L.tree far).getD r []) := by
  have e := h.2.2.2.1.length_eq
  have e' := hL.length_rounds far
  refine ⟨by omega, ?_⟩
  rw [List.getD_eq_getElem _ _ (by omega)]
  exact h.2.2.2.1.get (by omega) (by omega)
theorem round_mem (hL : L.Good) {r : ℕ} (hr : r < L.rounds) : (rounds L.chain L.index L.tree far).getD r [] ∈ rounds L.chain L.index L.tree far := by
  rw [List.getD_eq_getElem _ _ (by rw [hL.length_rounds]; exact hr)]; exact List.getElem_mem _
theorem rounds_len (hL : L.Good) (h : TapeIs t L far) : t.rounds.val.length = L.rounds := h.2.2.2.1.length_eq.trans (hL.length_rounds far)

theorem take_spec (hL : L.Good) (h : TapeIs t L far) (hw : width.val = w) {r used : Usize} (hr : r.val < L.rounds) (hu : used.val = L.served r.val)
    {opened : Slice U64} (ho : L.asked[r.val]! ≤ opened.length) (ht : ∀ j < L.asked[r.val]!, Word opened.val[j]! (τ (L.served r.val + j)))
    (hg : Grid cells.val w (L.atoms + 55) (join L.atoms a c)) :
    t.take cells width r used opened ⦃ x => Grid x.val w (L.atoms + 55) (join L.atoms a (L.take far a τ r.val c)) ⦄ := by
  unfold program.Tape.take program.Tape.take_loop Layout.take
  obtain ⟨lt, hR⟩ := round_at hL h hr
  have e0 := hL.length_round far hr
  have ok := (cells_lt hL far).1 _ (round_mem hL hr)
  generalize (rounds L.chain L.index L.tree far).getD r.val [] = R at *
  have e1 := hR.length_eq; have e2 := h.2.1; have := atom_lt L; have := hL.atoms_le
  have := Layout.served_le (L := L) (r.val + 1); rw [Layout.served_succ hr] at this
  step as ⟨v, hv⟩
  subst hv
  refine index_loop _ (fun k (x : Slice U64) => Grid x.val w (L.atoms + 55) (join L.atoms a ((R.zipIdx.take k).foldl (fun c (y : Times × ℕ) =>
    Function.update c y.1.target ((oneHalf * τ (L.served r.val + y.2) * τ (L.served r.val + y.2)) • a L.one + τ (L.served r.val + y.2) • a (L.sources + (L.served r.val + y.2)) +
      oneHalf • a (L.one + 1 + (L.served r.val + y.2)) - oneHalf • GlazeLasting.Layout.value c y.1.squares)) c))) _ _ _ _ (by simp) hg ?_ ?_
  · intro j it it' x hj e hx
    have hj : j.val < R.length := by simpa [e1] using hj
    have T := hR.get (by omega : j.val < _) hj
    have ok := ok _ (List.getElem_mem hj)
    simp only [List.get_eq_getElem] at T
    simp only [program.Tape.take_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, secret_new, secret_deref, secret_deref_mut, Std.lift,
      alloc.vec.Vec.deref_mut]
    step with zeros_spec as ⟨z, hz⟩
    rw [hw] at hz
    step as ⟨u, hu'⟩
    have wu : Word u (τ (L.served r.val + j.val)) := by have := ht j.val (by omega); rwa [getElem!_pos _ _ (by scalar_tac), ← hu'] at this
    step with one_spec hL h as ⟨o, ho'⟩; step with half_spec as ⟨m, hm⟩
    step with MoulinUnaided.fp_mul hm wu as ⟨p, hp⟩; step with MoulinUnaided.fp_mul hp wu as ⟨p', hp'⟩
    step with add_atom (out := z.slice) (i := o) hx (by omega) hp' hz as ⟨s1, h1⟩
    step as ⟨i4, h4⟩; step as ⟨i5, h5⟩
    step with add_atom (i := i5) hx (by omega) wu h1 as ⟨s3, h3⟩
    step with one_spec hL h as ⟨o2, ho2⟩; step as ⟨i7, h7⟩; step as ⟨i8, h8⟩; step as ⟨i9, h9⟩
    step with half_spec as ⟨m2, hm2⟩
    step with add_atom (i := i9) hx (by omega) hm2 h3 as ⟨s5, h5'⟩
    step as ⟨v8, hv8⟩; subst hv8; step as ⟨t1, ht1⟩; subst ht1
    step with half_spec as ⟨m3, hm3⟩; step with MoulinUnaided.fp_neg hm3 as ⟨m4, hm4⟩
    step with add_sum_spec hL h hx T.2.1 (fun y hy => ok.2.2.2 y (List.mem_append_right _ hy)) hm4 h5' as ⟨s7, h7'⟩
    step as ⟨v11, hv11⟩; subst hv11; step as ⟨t2, ht2⟩; subst ht2
    step with put_spec (value := alloc.vec.Vec.deref ⟨s7⟩) hL h hx (T.2.2 ▸ ok.1) (by rwa [deref_val]) as ⟨y, hy⟩
    refine ⟨y, rfl, ?_⟩
    rw [foldl_snoc _ _ _ (by simpa using hj)]
    simp only [List.getElem_zipIdx, Nat.zero_add]
    rw [T.2.2, ho', show i5.val = L.sources + (L.served r.val + j.val) by omega, show i9.val = L.one + 1 + (L.served r.val + j.val) by omega] at hy
    convert hy using 3
    rw [neg_smul, sub_eq_add_neg]; congr 3; exact (zero_add _).symm
  · intro it it' x e hx
    simp only [program.Tape.take_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp [e1])] at hx⟩

/-- What opens from the cells c. -/
def shown (L : Layout) (far : ℕ) (a c : ℕ → ℕ → F) (r : ℕ) : List (ℕ → F) :=
  (if r < L.rounds then ((rounds L.chain L.index L.tree far).getD r []).map (·.sum) else [ending L.chain L.index]).zipIdx.map fun (s, j) =>
    GlazeLasting.Layout.value c s - a (L.sources + L.served r + j)
theorem shown_length (hL : L.Good) (r) : (shown L far a c r).length = L.each r := by
  unfold shown Layout.each
  split
  · rename_i hr; simp only [List.length_map, List.length_zipIdx]; exact hL.length_round far hr
  · rfl
theorem open_spec [Ext] (hL : L.Good) (h : TapeIs t L far) (hw : width.val = w) (hw' : w ≤ 185) {r used : Usize} (hr : r.val ≤ L.rounds)
    (hu : used.val = L.served r.val) (hg : Grid cells.val w (L.atoms + 55) (join L.atoms a c)) {out : alloc.vec.Vec U64} {x : List (ℕ → F)}
    (hn : x.length * w ≤ 2 ^ 22) (ho : Grid out.val w x.length (x[·]!)) :
    t.open cells width r used out ⦃ y => Grid y.val w (x.length + L.each r.val) ((x ++ shown L far a c r.val)[·]!) ⦄ := by
  unfold program.Tape.open program.Tape.open_loop
  have e0 := rounds_len hL h; have e2 := h.2.1; have := atom_lt L; have := hL.atoms_le; have := Layout.served_each hr; have := hL.each_le r.val
  have len := shown_length (L := L) (far := far) (a := a) (c := c) hL r.val
  refine spec_bind (Pₘ := fun k => k.val = L.each r.val) ?_ fun k hk => ?_
  · unfold Layout.each
    split
    · have hr : r.val < L.rounds := by scalar_tac
      obtain ⟨lt, hR⟩ := round_at hL h hr
      step as ⟨v, hv⟩
      rw [if_pos hr, ← hL.length_round far hr, ← hR.length_eq, hv]; simp
    · rw [if_neg (by scalar_tac)]; simp
  refine index_loop _ (fun j (y : alloc.vec.Vec U64) => Grid y.val w (x.length + j) ((x ++ shown L far a c r.val)[·]!)) _ _ _ _ (by simp)
    (ho.congr fun i hi j _ => by rw [List.getElem!_append_left _ _ _ hi]) ?_ ?_
  · intro j it it' y hj e hy
    simp only [program.Tape.open_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, secret_new, secret_deref, secret_deref_mut, Std.lift,
      alloc.vec.Vec.deref_mut]
    step with zeros_spec as ⟨z, hz⟩
    rw [hw] at hz
    refine spec_bind (Pₘ := fun v => ∃ s, TermsAre v.val s ∧ (∀ y ∈ s, y.1 < 55) ∧
      (shown L far a c r.val)[j.val]! = GlazeLasting.Layout.value c s - a (L.sources + L.served r.val + j.val)) ?_ ?_
    · rw [getElem!_pos _ _ (by omega)]
      split
      · have hr : r.val < L.rounds := by scalar_tac
        obtain ⟨lt, hR⟩ := round_at hL h hr
        have e1 := hR.length_eq
        have hj' : j.val < ((rounds L.chain L.index L.tree far).getD r.val []).length := by
          rw [hL.length_round far hr]; rwa [hk, Layout.each, if_pos hr] at hj
        step as ⟨v, hv⟩; subst hv; step as ⟨u, hu⟩; subst hu
        exact ⟨_, (hR.get (by omega) hj').1, fun y hy => ((cells_lt hL far).1 _ (round_mem hL hr) _ (List.getElem_mem hj')).2.2.2 y (List.mem_append_left _ hy),
          by simp [shown, hr]⟩
      · have hr : ¬ r.val < L.rounds := by scalar_tac
        have : j.val = 0 := by rw [hk, Layout.each, if_neg hr] at hj; omega
        exact (spec_ok _).2 ⟨_, h.2.2.2.2.1, (cells_lt hL far).2, by simp [shown, hr, this]⟩
    rintro v ⟨s, hs, lt, es⟩
    step with add_sum_spec (out := z.slice) hL h hg hs lt word_one hz as ⟨s1, h1⟩
    step as ⟨i4, h4⟩; step as ⟨i5, h5⟩; step with MoulinUnaided.fp_neg word_one as ⟨m, hm⟩
    step with add_atom (i := i5) hg (by omega) hm h1 as ⟨s3, h3⟩
    have : (x.length + j.val) * w + w ≤ 2 ^ 23 := by have := Nat.mul_le_mul (show j.val ≤ 62 by omega) hw'; rw [Nat.add_mul]; omega
    have hb : y.val.length + (alloc.vec.Vec.deref ⟨s3⟩).val.length ≤ 2 ^ 30 := by rw [deref_mk, hy.1, h3.1]; omega
    step with extend_spec y _ hb as ⟨y', hy'⟩
    refine ⟨y', rfl, ?_⟩
    rw [hy', deref_mk]
    refine hy.push (h3.congr fun i _ => ?_)
    rw [List.getElem!_append_right _ _ _ (by omega), Nat.add_sub_cancel_left, es, show i5.val = L.sources + L.served r.val + j.val by omega]
    simp [sub_eq_add_neg]
  · intro it it' y e hy
    simp only [program.Tape.open_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, hk ▸ hy⟩

end Refine.GlazeLevers.Coin

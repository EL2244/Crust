import Refine.GlazeLasting.Proof.Coin.Cells
/-! # start, open and take on cells of any width -/
noncomputable section
namespace Refine.GlazeLasting.Coin
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting
open Glaze (F)
open MoulinUnaided (Word)
open _root_.Glaze.Lasting (root)

theorem deref_mk {T : Type} (s : Slice T) : (alloc.vec.Vec.deref ⟨s⟩).val = s.val := deref_val _
theorem foldl_snoc {α β : Type} (f : β → α → β) (b : β) (l : List α) {k} (hk : k < l.length) : (l.take (k + 1)).foldl f b = f ((l.take k).foldl f b) l[k] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, List.foldl_append]; rfl
variable {t : program.Tape} {L : Layout} {far w : ℕ} {a c : ℕ → ℕ → F} {q τ : ℕ → F} {cells : Slice U64} {width : Usize}
theorem atom_lt (L : Layout) : L.sources + L.masks < L.one ∧ L.one < L.atoms ∧ L.atoms = L.one + 1 + L.masks := by
  unfold Layout.atoms Layout.one Layout.squares; omega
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
theorem shl_spec (u : Usize) (h : u.val ≤ 3) : 1#usize <<< u ⦃ p => p.val = 2 ^ u.val ∧ p.val ≤ 8 ⦄ := by
  have b : 32 ≤ System.Platform.numBits := by cases System.Platform.numBits_eq <;> omega
  refine spec_mono (Usize.ShiftLeft_spec _ _ (by omega)) fun p hp => ?_
  have : 2 ^ u.val ≤ 2 ^ 3 := Nat.pow_le_pow_right (by omega) h
  have e : p.val = 2 ^ u.val := by rw [hp.1, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by scalar_tac)]; simp
  omega
theorem start_spec (hL : L.Fits) (h : TapeIs t L far) (hw : width.val = w) {inv : Slice U64} (hi : L.sources ≤ inv.length)
    (hq : ∀ i < L.sources, Word inv.val[i]! (root (q i))⁻¹) (hg : Grid cells.val w (L.atoms + 55) (join L.atoms a 0)) :
    t.start cells width inv ⦃ r => Grid r.val w (L.atoms + 55) (join L.atoms a (L.start a q)) ⦄ := by
  unfold program.Tape.start program.Tape.start_loop
  have := hL.sources_le; have e1 := h.1; have e2 := h.2.1; have := atom_lt L; have := low_val
  have e3 : L.sources = L.chain + L.index := rfl
  obtain ⟨-, -, -, -, c1, c2, c3, -⟩ := id hL
  have len : (written L a q).length = L.sources + 2 := by simp [written]
  step as ⟨n, hn⟩
  refine index_loop _ (fun k (x : Slice U64) => Grid x.val w (L.atoms + 55)
    (join L.atoms a (((written L a q).take k).foldl (fun c x => Function.update c x.1 x.2) 0))) _ _ _ _ (by simp) hg ?_ ?_
  · intro i it it' x hi e hx
    simp only [program.Tape.start_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, secret_new, secret_deref, secret_deref_mut, Std.lift,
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
    simp only [program.Tape.start_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by rwa [List.take_of_length_le (by omega)] at hx⟩

/-- Round r of the tape. -/
theorem round_at (h : TapeIs t L far) {r : ℕ} (hr : r < L.rounds) : ∃ hr' : r < t.rounds.val.length,
    List.Forall₂ TimesIs t.rounds.val[r].val ((rounds L.chain L.index L.tree far).getD r []) := by
  have e := h.2.2.2.1.length_eq
  have e' := L.length_rounds far
  refine ⟨by omega, ?_⟩
  rw [List.getD_eq_getElem _ _ (by omega)]
  exact h.2.2.2.1.get (by omega) (by omega)
theorem round_mem {r : ℕ} (hr : r < L.rounds) : (rounds L.chain L.index L.tree far).getD r [] ∈ rounds L.chain L.index L.tree far := by
  rw [List.getD_eq_getElem _ _ (by rw [L.length_rounds]; exact hr)]; exact List.getElem_mem _
theorem rounds_len (h : TapeIs t L far) : t.rounds.val.length = L.rounds := h.2.2.2.1.length_eq.trans (L.length_rounds far)

theorem take_spec (hL : L.Fits) (h : TapeIs t L far) (hw : width.val = w) {r used : Usize} (hr : r.val < L.rounds) (hu : used.val = L.served r.val)
    {opened : Slice U64} (ho : L.asked[r.val]! ≤ opened.length) (ht : ∀ j < L.asked[r.val]!, Word opened.val[j]! (τ (L.served r.val + j)))
    (hg : Grid cells.val w (L.atoms + 55) (join L.atoms a c)) :
    t.take cells width r used opened ⦃ x => Grid x.val w (L.atoms + 55) (join L.atoms a (L.take far a τ r.val c)) ⦄ := by
  unfold program.Tape.take program.Tape.take_loop Layout.take
  obtain ⟨lt, hR⟩ := round_at h hr
  have e0 := L.length_round far hr
  have ok := (cells_lt hL far).1 _ (round_mem hr)
  generalize (rounds L.chain L.index L.tree far).getD r.val [] = R at *
  have e1 := hR.length_eq; have e2 := h.2.1; have := atom_lt L; have := hL.atoms_le
  have := Layout.served_le (L := L) (r.val + 1); rw [Layout.served_succ hr] at this
  step as ⟨v, hv⟩
  subst hv
  refine index_loop _ (fun k (x : Slice U64) => Grid x.val w (L.atoms + 55) (join L.atoms a ((R.zipIdx.take k).foldl (fun c (y : Times × ℕ) =>
    Function.update c y.1.target ((oneHalf * τ (L.served r.val + y.2) * τ (L.served r.val + y.2)) • a L.one + τ (L.served r.val + y.2) • a (L.sources + (L.served r.val + y.2)) +
      oneHalf • a (L.one + 1 + (L.served r.val + y.2)) - oneHalf • Layout.value c y.1.squares)) c))) _ _ _ _ (by simp) hg ?_ ?_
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

theorem extend_spec [Ext] (v : alloc.vec.Vec U64) (s : Slice U64) (h : v.val.length + s.val.length ≤ 2 ^ 30) :
    moulin_core.secret.SecretVec.extend_from_slice moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes v s ⦃ r => r.val = v.val ++ s.val ⦄ :=
  MoulinUnaided.secret_extend _ (fun _ => rfl) v s (by have := usize_big; omega)
/-- What opens from the cells c. -/
def shown (L : Layout) (far : ℕ) (a c : ℕ → ℕ → F) (r : ℕ) : List (ℕ → F) :=
  (if r < L.rounds then ((rounds L.chain L.index L.tree far).getD r []).map (·.sum) else [ending L.chain L.index]).zipIdx.map fun (s, j) =>
    Layout.value c s - a (L.sources + L.served r + j)
theorem shown_length (r) : (shown L far a c r).length = L.each r := by
  unfold shown Layout.each
  split
  · rename_i hr; simp only [List.length_map, List.length_zipIdx]; exact L.length_round far hr
  · rfl
theorem open_spec [Ext] (hL : L.Fits) (h : TapeIs t L far) (hw : width.val = w) (hw' : w ≤ 154) {r used : Usize} (hr : r.val ≤ L.rounds)
    (hu : used.val = L.served r.val) (hg : Grid cells.val w (L.atoms + 55) (join L.atoms a c)) {out : alloc.vec.Vec U64} {x : List (ℕ → F)}
    (hn : x.length * w ≤ 2 ^ 22) (ho : Grid out.val w x.length (x[·]!)) :
    t.open cells width r used out ⦃ y => Grid y.val w (x.length + L.each r.val) ((x ++ shown L far a c r.val)[·]!) ⦄ := by
  unfold program.Tape.open program.Tape.open_loop
  have e0 := rounds_len h; have e2 := h.2.1; have := atom_lt L; have := hL.atoms_le; have := Layout.served_each hr; have := hL.each_le r.val
  have len := shown_length (L := L) (far := far) (a := a) (c := c) r.val
  refine spec_bind (Pₘ := fun k => k.val = L.each r.val) ?_ fun k hk => ?_
  · unfold Layout.each
    split
    · have hr : r.val < L.rounds := by scalar_tac
      obtain ⟨lt, hR⟩ := round_at h hr
      step as ⟨v, hv⟩
      rw [if_pos hr, ← L.length_round far hr, ← hR.length_eq, hv]; simp
    · rw [if_neg (by scalar_tac)]; simp
  refine index_loop _ (fun j (y : alloc.vec.Vec U64) => Grid y.val w (x.length + j) ((x ++ shown L far a c r.val)[·]!)) _ _ _ _ (by simp)
    (ho.congr fun i hi j _ => by rw [List.getElem!_append_left _ _ _ hi]) ?_ ?_
  · intro j it it' y hj e hy
    simp only [program.Tape.open_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, secret_new, secret_deref, secret_deref_mut, Std.lift,
      alloc.vec.Vec.deref_mut]
    step with zeros_spec as ⟨z, hz⟩
    rw [hw] at hz
    refine spec_bind (Pₘ := fun v => ∃ s, TermsAre v.val s ∧ (∀ y ∈ s, y.1 < 55) ∧
      (shown L far a c r.val)[j.val]! = Layout.value c s - a (L.sources + L.served r.val + j.val)) ?_ ?_
    · rw [getElem!_pos _ _ (by omega)]
      split
      · have hr : r.val < L.rounds := by scalar_tac
        obtain ⟨lt, hR⟩ := round_at h hr
        have e1 := hR.length_eq
        have hj' : j.val < ((rounds L.chain L.index L.tree far).getD r.val []).length := by
          rw [L.length_round far hr]; rwa [hk, Layout.each, if_pos hr] at hj
        step as ⟨v, hv⟩; subst hv; step as ⟨u, hu⟩; subst hu
        exact ⟨_, (hR.get (by omega) hj').1, fun y hy => ((cells_lt hL far).1 _ (round_mem hr) _ (List.getElem_mem hj')).2.2.2 y (List.mem_append_left _ hy),
          by simp [shown, hr]⟩
      · have hr : ¬ r.val < L.rounds := by scalar_tac
        have : j.val = 0 := by rw [hk, Layout.each, if_neg hr] at hj; omega
        exact (spec_ok _).2 ⟨_, h.2.2.2.2, (cells_lt hL far).2, by simp [shown, hr, this]⟩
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

end Refine.GlazeLasting.Coin

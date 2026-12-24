import Refine.MoulinUnaided.Statement.Load
import Refine.MoulinUnaided.Proof.Mac
/-! # src/load.rs after the final check, and check_share -/
noncomputable section
namespace Refine.MoulinUnaided
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin _root_.MoulinUnaided Rust moulin_unaided moulin_mpc Finset

theorem group_zero {m : ℕ} (g : ℕ) : group (0 : Fin m → Fp) g = 0 := by
  refine coords.injective (funext fun a => ?_)
  simp [group]
theorem append_low {α : Type} {m n : ℕ} (f : Fin m → α) (g : Fin n → α) {i : ℕ} (h : i < m) (h' : i < m + n) :
    Fin.append f g ⟨i, h'⟩ = f ⟨i, h⟩ := Fin.append_left f g ⟨i, h⟩
theorem append_high {α : Type} {m n : ℕ} (f : Fin m → α) (g : Fin n → α) {i j : ℕ} (h : j < n) (e : i = m + j) (h' : i < m + n) :
    Fin.append f g ⟨i, h'⟩ = g ⟨j, h⟩ := by subst e; exact Fin.append_right f g ⟨j, h⟩

/-! ## The values of K -/
theorem auth_key (D : Auth) {j : ℕ} (hj : j < 982) (c : Fin 3) (h) : authValues D ⟨3 * j + c, h⟩ = coords (D.1 ⟨j, hj⟩) c := by
  have := c.isLt
  rw [authValues, append_low _ _ (by omega), append_low _ _ (by omega), ungroup_at _ hj]
theorem auth_mac (D : Auth) (c : Fin 3) (h) : authValues D ⟨3 * 982 + c, h⟩ = coords D.2.1 c := by
  have := c.isLt
  rw [authValues, append_low _ _ (by omega), append_high _ _ c.isLt (by omega)]
theorem auth_tag (D : Auth) {j : ℕ} (hj : j < 982) (c : Fin 3) (h) :
    authValues D ⟨2949 + (3 * j + c), h⟩ = coords (D.2.2 ⟨j, hj⟩) c := by
  have := c.isLt
  rw [authValues, append_high _ _ (j := 3 * j + c) (by omega) (by omega), ungroup_at _ hj]
theorem auth_linear (l : Fp) (sh M : Auth) (i) : authValues (l • sh - M) i = l * authValues sh i - authValues M i := by
  have un (u v : KeyVec) (k : Fin 2946) : ungroup (l • u - v) k = l * ungroup u k - ungroup v k := by
    have : k.val / 3 < 982 := by omega
    simp [ungroup, this]
  unfold authValues
  refine Fin.addCases (fun i => Fin.addCases (fun i => ?_) (fun i => ?_) i) (fun i => ?_) i <;>
    simp only [Fin.append_left, Fin.append_right]
  · exact un _ _ _
  · exact un _ _ _
  · simp

theorem size_ok {r : Result Usize} {v : Usize} (h : r ⦃ x => x.val = v.val ⦄) : r = ok v := by
  obtain ⟨x, e, hx⟩ := spec_imp_exists h
  rw [e, UScalar.eq_of_val_eq hx]
theorem with_macs : placement.KEY_WITH_MACS = ok 5895#usize := size_ok (by
  unfold placement.KEY_WITH_MACS placement.KEY_VECTOR; step*)
theorem key_rows : placement.KEY_ROWS = ok 982#usize := by
  unfold placement.KEY_ROWS placement.KEY_VECTOR; rfl

/-- Three words in a row that hold the coordinates of y. -/
theorem element_of {l : Slice U64} {i : Usize} {y : F} (hl : 3 * i.val + 2 < l.val.length)
    (h : ∀ c : Fin 3, Word l.val[3 * i.val + c.val]! (coords y c)) : mac.element l i ⦃ e => Elt e y ⦄ := by
  have three := keys_val
  have le := l.property
  have read (k : Usize) (c : Fin 3) (e : k.val = 3 * i.val + c.val) : Slice.index_usize l k ⦃ w => Word w (coords y c) ⦄ := by
    have := c.isLt
    step as ⟨w, hw⟩
    have := h c
    rw [← e, getElem!_pos l.val k.val (by omega)] at this
    rw [hw]; exact this
  unfold mac.element
  refine spec_bind (Usize.mul_spec (by rw [three]; omega)) fun i1 h1 => ?_
  rw [three] at h1
  refine spec_bind (read i1 0 (by simpa using h1)) fun f0 h0 => ?_
  refine spec_bind (Usize.mul_spec (by rw [three]; omega)) fun i2 h2 => ?_
  rw [three] at h2
  refine spec_bind (Usize.add_spec (by simp; omega)) fun i3 h3 => ?_
  refine spec_bind (read i3 1 (by simpa [h2] using h3)) fun f1 h1' => ?_
  refine spec_bind (Usize.mul_spec (by rw [three]; omega)) fun i4 h4 => ?_
  rw [three] at h4
  refine spec_bind (Usize.add_spec (by simp; omega)) fun i5 h5 => ?_
  refine spec_bind (read i5 2 (by simpa [h4] using h5)) fun f2 h2' => ?_
  exact (spec_ok _).2 (Elt.make h0 h1' h2')

/-- A word of a list whose first places hold x. -/
theorem word_take {ty m n} {l : List (UScalar ty)} {x : Fin n → ZMod m} (h : Below m (l.take n) x) {i : ℕ} (hi : i < n) :
    n ≤ l.length ∧ Word l[i]! (x ⟨i, hi⟩) := by
  have len := h.upto.1
  rw [List.length_take] at len
  have le : n ≤ l.length := by omega
  have := h.at ⟨i, hi⟩
  rw [getElem!_pos _ _ (by simp; omega), List.getElem_take] at this
  exact ⟨le, by rwa [getElem!_pos l i (by omega)]⟩

/-! ## The claims on the key rows -/
/-- The factors on the nine masks of a key row. -/
def keyFactor (dk d : F) (k : Fin 9) : F :=
  if h : k.val < 3 then dk * basis ⟨k, h⟩ else if h : k.val < 6 then d * basis ⟨k - 3, by omega⟩ else basis ⟨k - 6, by omega⟩
theorem keyFactor_sum (dk d : F) (v : Fin 9 → F) : ∑ k, keyFactor dk d k * v k =
    ∑ i : Fin 3, ![1, dk, d] i * ∑ a : Fin 3, basis a * v (![6, 0, 3] i + a.castLE (by norm_num)) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  show dk * basis 0 * v 0 + (dk * basis 1 * v 1 + (dk * basis 2 * v 2 + (d * basis 0 * v 3 + (d * basis 1 * v 4 +
      (d * basis 2 * v 5 + (basis 0 * v 6 + (basis 1 * v 7 + (basis 2 * v 8 + 0)))))))) =
    1 * (basis 0 * v 6 + (basis 1 * v 7 + (basis 2 * v 8 + 0))) + (dk * (basis 0 * v 0 + (basis 1 * v 1 + (basis 2 * v 2 + 0))) +
      (d * (basis 0 * v 3 + (basis 1 * v 4 + (basis 2 * v 5 + 0))) + 0))
  ring

theorem key_row {dk d : F} {ek ed} (hk : Elt ek dk) (hd : Elt ed d) {a : Fin 982 → Fin 9 → F} (b : Fin 982)
    (ha : a b = keyFactor dk d) {f : alloc.vec.Vec _} (hf : Upto Elt (b.val * 9) f.val (flat a)) :
    load.key_claims_loop0_loop0 ⟨0#usize, load.KEY_ROW_MASKS⟩ ek f ed ⦃ f' => Upto Elt (b.val * 9 + 9) f'.val (flat a) ⦄ := by
  have nine : load.KEY_ROW_MASKS.val = 9 := by unfold load.KEY_ROW_MASKS; rfl
  have hb := b.isLt
  have big : 10000 ≤ Usize.max := by scalar_tac
  unfold load.key_claims_loop0_loop0
  refine index_loop _ (fun k (f : alloc.vec.Vec _) => Upto Elt (b.val * 9 + k) f.val (flat a)) _ _ _ _ (by simp) hf ?_ ?_
  · intro k it it' f hk9 e hf
    rw [nine] at hk9
    have push (x) (hx : Elt x (keyFactor dk d ⟨k, hk9⟩)) : (do let f1 ← alloc.vec.Vec.push f x; ok (cont (it', f1))) ⦃
        (r : ControlFlow _ (alloc.vec.Vec moulin_core.field.F3)) => ∃ s', r = cont (it', s') ∧ Upto Elt (b.val * 9 + (k.val + 1)) s'.val (flat a) ⦄ := by
      refine spec_bind (alloc.vec.Vec.push_spec f x (by rw [hf.1]; omega)) fun f1 h1 => (spec_ok _).2 ⟨f1, rfl, ?_⟩
      rw [h1]
      exact hf.push (by omega) (by rw [flat_eq a _ b ⟨k, hk9⟩ rfl, ha]; exact hx)
    simp only [load.key_claims_loop0_loop0.body, e, bind_tc_ok]
    change (if k < 3#usize then _ else if k < 6#usize then _ else _) ⦃ _ ⦄
    split
    · have h3 : k.val < 3 := by scalar_tac
      refine spec_bind (power_spec h3) fun p hp => spec_bind (f3_mul hk hp) fun x hx => push x (hx.congr ?_)
      simp only [keyFactor, h3, dif_pos]
    · have h3 : ¬ k.val < 3 := by scalar_tac
      split
      · have h6 : k.val < 6 := by scalar_tac
        refine spec_bind (Usize.sub_spec (by simp; omega)) fun i hi => ?_
        have hi' : i.val = k.val - 3 := by simpa using hi.1
        refine spec_bind (power_spec (k := i) (by omega)) fun p hp => spec_bind (f3_mul hd hp) fun x hx => push x (hx.congr ?_)
        simp only [keyFactor, h3, h6, dif_pos, dif_neg, not_false_eq_true, hi']
      · have h6 : ¬ k.val < 6 := by scalar_tac
        refine spec_bind (Usize.sub_spec (by simp; omega)) fun i hi => ?_
        have hi' : i.val = k.val - 6 := by simpa using hi.1
        refine spec_bind (power_spec (k := i) (by omega)) fun x hx => push x (hx.congr ?_)
        simp only [keyFactor, h3, h6, dif_neg, not_false_eq_true, hi']
  · intro it it' f e hf
    simp only [load.key_claims_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨f, rfl, by rwa [nine] at hf⟩

variable [X : Ext]
theorem key_claims_spec {kept first M rows} {sums : Slice U64} {D} (hk : KeptIs kept first M rows)
    (hs : Below P (sums.val.take 5895) (authValues D)) :
    load.key_claims kept sums ⦃ o => OpensAs o first (.refl _) rows (keyRowClaim D) fun j => -(keyRowClaim D j).target ⦄ := by
  obtain ⟨-, S, hS, hrows⟩ := hk
  have len : 5895 ≤ sums.val.length := (word_take hs (i := 0) (by omega)).1
  have big : 10000 ≤ Usize.max := by scalar_tac
  let a (j : Fin 982) := keyFactor D.2.1 (D.1 j)
  let y₀ (j : Fin 982) := -(keyRowClaim D j).target
  unfold load.key_claims
  have ge : sums.len ≥ 5895#usize := by scalar_tac
  simp only [with_macs, key_rows, massert, ge, if_true, bind_tc_ok]
  refine spec_bind (element_of (y := D.2.1) (by simp; omega) fun c => ?_) fun ek hek => ?_
  · have := c.isLt
    exact (word_take hs (i := 3 * 982 + c) (by omega)).2.congr (auth_mac D c _)
  refine spec_bind (Usize.mul_spec (by unfold load.KEY_ROW_MASKS; simp; omega)) fun _ _ => ?_
  refine spec_bind (Pₘ := fun r => Elts r.1.val (flat a) ∧ Elts r.2.val y₀) ?_ ?_
  · unfold load.key_claims_loop0
    refine index_loop _ (fun j (s : alloc.vec.Vec _ × alloc.vec.Vec _) => Upto Elt (j * 9) s.1.val (flat a) ∧ Upto Elt j s.2.val y₀)
      _ _ _ _ (by simp) ⟨Upto.nil, Upto.nil⟩ ?_ ?_
    · rintro j it it' ⟨f, c⟩ hj e ⟨hf, hc⟩
      replace hj : j.val < 982 := hj
      simp only [load.key_claims_loop0.body, e, bind_tc_ok, with_macs]
      refine spec_bind (element_of (y := D.1 ⟨j, hj⟩) (by omega) fun c => ?_) fun ed hed => ?_
      · have := c.isLt
        exact (word_take hs (i := 3 * j + c) (by omega)).2.congr (auth_key D hj c _)
      refine spec_bind (key_row hek hed ⟨j, hj⟩ rfl hf) fun f1 hf1 => ?_
      refine spec_bind (f3_mul hek hed) fun m hm => ?_
      refine spec_bind (Usize.add_spec (by unfold placement.KEY_VECTOR; rw [keys_val]; simp; omega)) fun i hi => ?_
      have hi' : i.val = 2949 := by rw [hi, keys_val]; unfold placement.KEY_VECTOR; rfl
      step as ⟨s, hs1, hs2⟩
      refine spec_bind (element_of (y := D.2.2 ⟨j, hj⟩) (by simp at hs2; omega) fun c => ?_) fun et het => ?_
      · have := c.isLt
        have w := (word_take hs (i := 2949 + (3 * j + c)) (by omega)).2.congr (auth_tag D hj c _)
        rw [hs1, hi', List.slice, getElem!_pos _ _ (by simp; omega), List.getElem_take, List.getElem_drop]
        rwa [getElem!_pos _ _ (by omega)] at w
      refine spec_bind (f3_sub hm het) fun t ht => ?_
      refine spec_bind (alloc.vec.Vec.push_spec c t (by rw [hc.1]; omega)) fun c1 h1 => (spec_ok _).2 ⟨(f1, c1), rfl, ?_, ?_⟩
      · exact (show j.val * 9 + 9 = (j.val + 1) * 9 by ring) ▸ hf1
      · rw [h1]; exact hc.push hj (ht.congr (neg_neg _).symm)
    · rintro it it' ⟨f, c⟩ e ⟨hf, hc⟩
      simp only [load.key_claims_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨(f, c), rfl, hf.elts, hc.elts⟩
  rintro ⟨f, c⟩ ⟨hf, hc⟩
  refine spec_mono (combine_spec hS (c := c.deref) (by simpa using hc) hf) fun o ho => ⟨9, S, a, ho, fun j y => ?_⟩
  rw [hrows]
  exact ⟨keyFactor_sum _ _ _, congrArg (· - y * _) (keyFactor_sum _ _ _)⟩

theorem checkShare : CheckShare := by
  intro first sets δ h
  have len := h.length_eq
  unfold mac.check_share mac.check_share_loop
  refine spec_bind (sum_loop Elt (fun k : Fin δ.length => δ[k.val]) _ (o := 0) rfl (by simpa using len) f3_zero
    (fun i k it it' s y hi e hs => ?_) fun it it' s e => ?_) fun r hr => ?_
  · have hk := k.isLt
    have lt : i.val < sets.val.length := by omega
    obtain ⟨n, w, S, a, y₀, x, ho, hx, hδ⟩ := (List.forall₂_iff_get.1 h).2 i.val lt (by omega)
    simp only [List.get_eq_getElem] at ho hx hδ
    have read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) sets i = ok sets.val[i.val] := by
      simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, lt]
    have e' : δ[k.val] = δ[i.val]'(by omega) := by congr 1; omega
    simp only [mac.check_share_loop.body, e, bind_tc_ok]
    change (_ >>= _) ⦃ _ ⦄
    simp only [read, bind_tc_ok, alloc.vec.Vec.is_empty]
    change (_ >>= _) ⦃ _ ⦄
    refine spec_bind (Pₘ := fun f => Elt f δ[k.val]) ?_ fun f hf =>
      spec_bind (f3_add hs hf) fun s' h => (spec_ok _).2 ⟨s', rfl, h⟩
    rw [e', hδ]
    split
    · have nil : (sets.val[i.val]).2.val = [] := List.isEmpty_iff.1 ‹_›
      have zero : x = 0 := by
        rcases hx with hx | hx
        · have := hx.upto.1; rw [nil] at this
          exact funext fun j => absurd j.isLt (by simp at this; omega)
        · exact hx.2
      refine spec_mono (zero_terms_spec ho) fun f hf => hf.congr ?_
      simp only [zero, group_zero, zero_sub]
    · rcases hx with hx | hx
      · exact terms_spec ho (l := (sets.val[i.val]).2.deref) (by simpa using hx)
      · exact absurd (List.isEmpty_iff.2 hx.1) ‹_›
  · simp only [mac.check_share_loop.body, e, bind_tc_ok]; rfl
  · rw [secret_new]
    exact (spec_ok _).2 (hr.congr (by rw [zero_add, Fin.sum_univ_getElem]))

theorem shown : Shown := by
  rintro ι κ _ _ n o first e h c y₀ ⟨w, S, a, ho, hh⟩ hn
  have sum (x : Fin (3 * n) → Fp) : checks h (fun i => ⟨(c i).a, group x (e i) - y₀ i⟩) =
      ∑ r, (S.held first r).check ⟨a r, group x r - (y₀ ∘ e.symm) r⟩ := by
    rw [← e.sum_comp]
    exact sum_congr rfl fun i _ => by rw [(hh i _).2]; simp
  refine ⟨spec_mono (shares_spec ho hn) fun s hs => hs.congr (congrArg _ (funext fun r => ?_)),
    fun l x hl => ⟨n, w, S, a, _, x, ho, .inl hl, sum x⟩, n, w, S, a, _, 0, ho, .inr ⟨rfl, rfl⟩, ?_⟩
  · obtain ⟨i, rfl⟩ := e.surjective r
    rw [(hh i 0).1]
    cases first <;> simp [openings]
  · rw [← sum 0]; simp only [group_zero, zero_sub]

theorem opened_share_spec {w} {l : Fp} {share : Slice U64} {sh kept first M rows} (hw : Word w l)
    (hs : Below P share.val (authValues sh)) (hk : KeptIs kept first M rows) :
    load.opened_share w share kept ⦃ v => Below P v.val (authValues (l • sh - M)) ⦄ := by
  have big : 10000 ≤ Usize.max := by scalar_tac
  have e1 : share.len = 5895#usize := UScalar.eq_of_val_eq (by simpa using hs.upto.1)
  have e2 : alloc.vec.Vec.len kept.shares = 5895#usize := UScalar.eq_of_val_eq (by simpa using hk.1.upto.1)
  unfold load.opened_share load.opened_share_loop
  simp only [with_macs, massert, e1, e2, if_true, bind_tc_ok, secret_deref, secret_new]
  refine spec_mono (push_loop Word (fun p : alloc.vec.Vec U64 => p.val) (n := 2946 + 3 + 2946) _ _ rfl rfl (fun i it it' p lt e hp => ?_)
    fun it it' s e => ?_) fun _ h => h.below
  · simp only [load.opened_share_loop.body, e, bind_tc_ok, secret_deref]
    refine spec_bind (hs.upto.slice_index lt) fun f hf => spec_bind (fp_mul hw hf) fun f1 h1 => ?_
    refine spec_bind (hk.1.upto.vec_index lt) fun f2 h2 => spec_bind (fp_sub h1 h2) fun f3 h3 => ?_
    exact spec_bind (secret_push _ p f3 (by omega)) fun p' hp' =>
      (spec_ok _).2 ⟨p', f3, rfl, hp', h3.congr (auth_linear _ _ _ _).symm⟩
  · simp only [load.opened_share_loop.body, e, bind_tc_ok]; rfl

theorem signing_share_spec {w} {l : Fq} {share : Slice U32} {sq : Vec 5 Fq} (hw : Word w l) (hs : Below q share.val sq) :
    load.signing_share w share ⦃ v => Below q v.val (l • sq) ⦄ := by
  have big : 10000 ≤ Usize.max := by scalar_tac
  unfold load.signing_share load.signing_share_loop
  simp only [bind_tc_ok, secret_new]
  refine spec_mono (push_loop Word (fun p : alloc.vec.Vec U32 => p.val) _ _ (by simpa using hs.upto.1) rfl
    (fun i it it' p lt e hp => ?_) fun it it' s e => ?_) fun _ h => h.below
  · simp only [load.signing_share_loop.body, e, bind_tc_ok]
    refine spec_bind (hs.upto.slice_index lt) fun f hf => spec_bind (fq_mul hw hf) fun f1 h1 => ?_
    exact spec_bind (secret_push _ p f1 (by omega)) fun p' hp' => (spec_ok _).2 ⟨p', f1, rfl, hp', h1⟩
  · simp only [load.signing_share_loop.body, e, bind_tc_ok]; rfl

theorem loads : Load := ⟨fun _ _ _ _ _ _ _ _ => opened_share_spec, fun _ _ _ _ => signing_share_spec,
  fun _ _ _ _ _ _ => key_claims_spec⟩
end Refine.MoulinUnaided

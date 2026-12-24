import Refine.SeedEngine.Proof.Setup.Base
/-! # The set-up: the keys that a holder derives and sends -/
noncomputable section
namespace Refine.SeedEngine.Proof.Setup
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open Common (Bytes)
open Refine.Mldsa (Gives Took read)
variable {s : setup.Setup} {h : Holder}

/-- The keys after the maker and the next holder have derived theirs. -/
def newKey (h : Holder) (u : Entry) : Bytes :=
  if h.me = maker h.n u.set ∨ h.me = next h.n u.set then h.toStock.derived u else h.key u
/-- The place of a key, and the holders that do not get it. -/
def Notes (t : Ground) (j : ℕ) (x : Usize × U32) (u : Entry) : Prop :=
  (heldBy t j)[x.1.val]? = some u ∧ x.2.val = u.set ||| 2 ^ next t.n.val u.set
/-- The list of the keys that j makes. -/
def Made (t : Ground) (j : ℕ) (made : alloc.vec.Vec (Usize × U32)) : Prop :=
  List.Forall₂ (Notes t j) made.val ((heldBy t j).filter fun u => maker t.n.val u.set = j)
theorem Made.length {t j made} (V : t.Good) (M : Made t j made) : made.val.length ≤ 2 ^ 32 := by
  rw [List.Forall₂.length_eq M]; exact (List.length_filter_le ..).trans (heldBy_length V j)
/-- One key from the stream of the maker and the next holder. -/
theorem derive_one {u : Entry} (H : Is s h) (i mk nx me : Usize) (set : U32) (hu : (heldBy h.terms h.me)[i.val]? = some u)
    (hs : set.val = u.set) (hmk : mk.val = maker h.n u.set) (hnx : nx.val = next h.n u.set) (hm : me.val = h.me)
    (c : mk = me ∨ nx = me) (it : Span) : (do
      let label ← if i < alloc.vec.Vec.len s.keys.sets then ok (Rust.toStr "seed-engine/setup-key") else ok (Rust.toStr "seed-engine/cover-key")
      let i3 ← mk + nx
      let i4 ← i3 - me
      let a ← lift (core.num.U32.to_le_bytes set)
      let p ← lift (Array.to_slice a)
      let s1 ← lift (Array.to_slice (Array.make 1#usize [ p ]))
      let seed ← keys.Keys.stream s.keys i4 label s1
      let (a1, key_back) ← setup.Setup.key s i
      let (s2, to_slice_mut_back) ← lift (Array.to_slice_mut a1)
      let (_, s3) ← mldsa.keccak.Stream.squeeze seed s2
      ok (key_back (to_slice_mut_back s3), it)) ⦃ s' it' =>
      it' = it ∧ Is s' { h with key := Function.update h.key u (h.toStock.derived u) } ⦄ := by
  have mem := (mem_heldBy.1 (List.mem_of_getElem? hu)).1
  obtain ⟨m1, m2, -, -, m3⟩ := makers_hold H.keys.good mem
  have hn := H.keys.n_le
  have cv := H.keys.cover hu
  have c : mk.val = me.val ∨ nx.val = me.val := c.imp (congrArg _) (congrArg _)
  change maker h.n u.set < h.n at m1
  change next h.n u.set < h.n at m2
  change maker h.n u.set ≠ next h.n u.set at m3
  obtain ⟨label, L, e1, e2⟩ : ∃ label, Label label ∧ label = (if u.cover then "seed-engine/cover-key" else "seed-engine/setup-key") ∧
      (if i < alloc.vec.Vec.len s.keys.sets then ok (Rust.toStr "seed-engine/setup-key") else ok (Rust.toStr "seed-engine/cover-key")) =
        ok (Rust.toStr label) := by
    cases hc : u.cover
    · exact ⟨_, label_key, rfl, if_pos (by simpa [hc] using cv)⟩
    · exact ⟨_, label_coverKey, rfl, if_neg (by simpa [hc] using cv)⟩
  rw [e2, bind_tc_ok]
  have : mk.val + nx.val ≤ Usize.max := by have := usize_big; omega
  step as ⟨i3, hi3⟩
  have : me.val ≤ i3.val := by omega
  step as ⟨i4, hi4⟩
  have e4 : i4.val = if h.me = maker h.n u.set then next h.n u.set else maker h.n u.set := by split <;> omega
  simp only [lift, bind_tc_ok]
  step with tape_spec H.keys i4 (by omega) (by omega) L as ⟨seed, G⟩
  step with key_spec H i hu as ⟨a, back, _, _, hb⟩
  simp only [Array.to_slice_mut, uncurry_apply_pair]
  step with Refine.Mldsa.squeeze_spec seed _ G as ⟨st', y, y1, y2, _⟩
  have l0 : a.to_slice.val.length = 32 := by simp
  rw [l0] at y1 y2
  have e : bytes (a.from_slice y).val = h.toStock.derived u := by
    rw [filled _ _ y1, y2, Stock.derived, ← e1, ← e4, ← hs, ← u32_to_le]
    simp [joined, parts, Array.make]
  exact e ▸ hb _
theorem derive_spec (W : Words64) (H : Is s h) (c n me : Usize) (hc : c.val = (heldBy h.terms h.me).length) (hn : n.val = h.n)
    (hm : me.val = h.me) : setup.Setup.seeds_loop0 ⟨0#usize, c⟩ s n me (alloc.vec.Vec.new (Usize × U32)) ⦃ s' made =>
      Is s' { h with key := newKey h } ∧ Made h.terms h.me made ⦄ := by
  have V := H.keys.good
  have hl := heldBy_length V h.me
  have big := usize_max W
  have hn' := H.keys.n_le
  unfold setup.Setup.seeds_loop0
  refine index_loop _ (fun k (x : setup.Setup × alloc.vec.Vec (Usize × U32)) =>
    Is x.1 { h with key := fun u => if u ∈ (heldBy h.terms h.me).take k then newKey h u else h.key u } ∧
    List.Forall₂ (Notes h.terms h.me) x.2.val (((heldBy h.terms h.me).take k).filter fun u => maker h.n u.set = h.me)) _ _ _ _ (by simp)
    ⟨by simpa using H, by simp⟩ ?_ ?_
  · rintro i it it' ⟨x, made⟩ hi e ⟨I, M⟩
    dsimp only at I M
    rw [hc] at hi
    obtain ⟨u, hu⟩ : ∃ u, (heldBy h.terms h.me)[i.val]? = some u := ⟨_, List.getElem?_eq_getElem hi⟩
    have mem := (mem_heldBy.1 (List.mem_of_getElem? hu)).1
    have tk : (heldBy h.terms h.me).take (i.val + 1) = (heldBy h.terms h.me).take i.val ++ [u] := by rw [List.take_add_one, hu]; rfl
    have ml : made.val.length ≤ 2 ^ 32 := by
      rw [M.length_eq]; exact (List.length_filter_le ..).trans ((List.length_take_le' ..).trans hl)
    have nl := (makers_hold V mem).2.1
    simp only [setup.Setup.seeds_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    step with lacking_spec I i hu as ⟨set, hs⟩
    step with lacking_spec I i hu as ⟨set', hs'⟩
    step with makers_spec n set' (by omega) (by rw [hn, hs']; exact family_outside V mem) as ⟨mk, nx, hmk, hnx⟩
    rw [hn, hs'] at hmk hnx
    refine spec_bind (Pₘ := fun r : setup.Setup × Span => r.2 = it' ∧
      Is r.1 { h with key := fun u => if u ∈ (heldBy h.terms h.me).take (i.val + 1) then newKey h u else h.key u }) ?_ ?_
    · have up : mk = me ∨ nx = me → (Function.update (fun u => if u ∈ (heldBy h.terms h.me).take i.val then newKey h u else h.key u) u
          (h.toStock.derived u)) = fun u => if u ∈ (heldBy h.terms h.me).take (i.val + 1) then newKey h u else h.key u := fun c => by
        funext w
        by_cases cw : w = u
        · subst cw
          have : h.me = maker h.n w.set ∨ h.me = next h.n w.set := by rcases c with rfl | rfl <;> omega
          simp [tk, newKey, this]
        · simp [tk, cw]
      split
      · rename_i c
        refine spec_mono (derive_one I i mk nx me set hu hs hmk hnx hm (.inl c) it') ?_
        rintro ⟨s', it2⟩ ⟨a, b⟩
        exact ⟨a, up (.inl c) ▸ b⟩
      · split
        · rename_i c
          refine spec_mono (derive_one I i mk nx me set hu hs hmk hnx hm (.inr c) it') ?_
          rintro ⟨s', it2⟩ ⟨a, b⟩
          exact ⟨a, up (.inr c) ▸ b⟩
        · rename_i c1 c2
          have c1 : mk.val ≠ me.val := fun c => c1 (UScalar.eq_of_val_eq c)
          have c2 : nx.val ≠ me.val := fun c => c2 (UScalar.eq_of_val_eq c)
          have : ¬ (h.me = maker h.n u.set ∨ h.me = next h.n u.set) := by omega
          refine (spec_ok _).2 ⟨rfl, ?_⟩
          convert I using 3
          funext w
          by_cases cw : w = u
          · subst cw; simp [tk, newKey, this]
          · simp [tk, cw]
    · rintro ⟨s', it2⟩ ⟨rfl, I'⟩
      simp only [uncurry_apply_pair]
      split
      · rename_i c
        have c : maker h.n u.set = h.me := by rw [← hmk, c, hm]
        change next h.n u.set < h.n at nl
        step as ⟨y, hy⟩
        have p : 2 ^ nx.val ≤ 2 ^ 31 := Nat.pow_le_pow_right (by norm_num) (by omega)
        have hy' : y.val = 2 ^ nx.val := by
          rw [hy, Nat.shiftLeft_eq]; simp [U32.size, U32.numBits]; omega
        step as ⟨z, hz⟩
        step as ⟨made', hm'⟩
        refine ⟨_, rfl, I', ?_⟩
        dsimp only
        rw [hm', tk, List.filter_append]
        refine List.rel_append M ?_
        simp only [List.filter_cons, c, decide_true, if_true, List.filter_nil]
        exact .cons ⟨hu, by dsimp only; rw [hz, UScalar.val_or, hs, hy', hnx]⟩ .nil
      · rename_i c
        have c : ¬ maker h.n u.set = h.me := fun c' => c (UScalar.eq_of_val_eq (by omega))
        refine (spec_ok _).2 ⟨_, rfl, I', ?_⟩
        dsimp only
        rw [tk, List.filter_append]
        simpa [c] using M
  · rintro it it' ⟨x, made⟩ e ⟨I, M⟩
    simp only [setup.Setup.seeds_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    rw [hc, List.take_length] at I M
    exact ⟨_, rfl, I.congr (fun _ _ => rfl) (key := newKey h) (fun u hu => if_pos hu) fun _ _ => rfl, M⟩
/-- The part for one other holder. -/
theorem part_spec (W : Words64) (H : Is s h) {made} (M : Made h.terms h.me made) (v c : Usize) (hv : v.val < h.n) (ne : v.val ≠ h.me)
    (hc : c.val = made.val.length) (out : alloc.vec.Vec U8) (ho : out.val.length ≤ 2 ^ 60) {T : Tape} (st : mldsa.keccak.Stream)
    (G : Gives st T 0) : setup.Setup.seeds_loop1_loop0 ⟨0#usize, c⟩ s made out v st ⦃ s' o => s' = s ∧
      bytes o.val = bytes out.val ++ padded T ((sends h.terms h.me v.val).flatMap h.key) ⦄ := by
  have V := H.keys.good
  have ml := M.length V
  have big := usize_max W
  have hn := H.keys.n_le
  obtain ⟨m, hm⟩ : ∃ m, m = (heldBy h.terms h.me).filter fun u => maker h.terms.n.val u.set = h.me := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : Entry → Bool, g = fun u => !(u.set ||| 2 ^ next h.terms.n.val u.set).testBit v.val := ⟨_, rfl⟩
  have es : sends h.terms h.me v.val = m.filter g := by
    rw [sends_eq V, hm, hg, List.filter_filter]
    refine List.filter_congr fun u _ => ?_
    rw [Bool.eq_iff_iff]
    simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.or_eq_false_iff,
      decide_eq_false_iff_not, ne_eq]
    exact ⟨fun ⟨a, b, _, d⟩ => ⟨⟨b, fun e => d e.symm⟩, a⟩, fun ⟨⟨b, d⟩, a⟩ => ⟨a, b, ne, fun e => d e.symm⟩⟩
  rw [Made, ← hm] at M
  have el := M.length_eq
  unfold setup.Setup.seeds_loop1_loop0
  refine index_loop _ (fun k (x : setup.Setup × alloc.vec.Vec U8 × mldsa.keccak.Stream) => x.1 = s ∧
    bytes x.2.1.val = bytes out.val ++ padded T (((m.take k).filter g).flatMap h.key) ∧
    Gives x.2.2 T (((m.take k).filter g).flatMap h.key).length ∧ (((m.take k).filter g).flatMap h.key).length ≤ 32 * k) _ _ _ _ (by simp)
    ⟨rfl, by simp, by simpa using G, by simp⟩ ?_ ?_
  · rintro i it it' ⟨x, o, p⟩ hi e ⟨rfl, I1, I2, I3⟩
    dsimp only at I1 I2 I3
    rw [hc] at hi
    obtain ⟨hu, hx⟩ := (List.forall₂_iff_get.1 M).2 i.val hi (el ▸ hi)
    simp only [List.get_eq_getElem] at hu hx
    have tk : m.take (i.val + 1) = m.take i.val ++ [m[i.val]'(el ▸ hi)] := List.take_succ_eq_append_getElem _
    generalize m[i.val]'(el ▸ hi) = u at hu hx tk
    have kl := H.keys.key_length (List.mem_of_getElem? hu)
    have ol : o.val.length ≤ 2 ^ 60 + 32 * i.val := by
      have := congrArg List.length I1
      simp only [bytes_length, List.length_append, padded_length] at this
      omega
    simp only [setup.Setup.seeds_loop1_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨a0, b0, hab⟩
    step as ⟨y, hy⟩
    step as ⟨z, hz⟩
    have hb := bit_test hy hz
    have eb : b0.val = u.set ||| 2 ^ next h.terms.n.val u.set := by rw [← hx, ← hab]
    rw [eb] at hb
    split
    · rename_i c0
      have gu : g u = true := by
        rw [hg]; cases hc : (u.set ||| 2 ^ next h.terms.n.val u.set).testBit v.val <;> simp_all
      step as ⟨a1, b1, hab1⟩
      have ea : a1 = (made.val[i.val]).1 := by rw [← hab1]
      step with key_spec H a1 (ea ▸ hu) as ⟨a, back, k1, k2, _⟩
      step as ⟨sl, hsl⟩
      step with hidden_spec sl p (by simp [hsl]) I2 as ⟨w, p', w1, w2⟩
      step as ⟨sw, hsw⟩
      step as ⟨o', ho'⟩
      have ef : ((m.take (i.val + 1)).filter g).flatMap h.key = ((m.take i.val).filter g).flatMap h.key ++ h.key u := by
        simp [tk, gu]
      refine ⟨_, rfl, k2, ?_, ?_, ?_⟩ <;> (try dsimp only) <;> rw [ef]
      · rw [ho', bytes_append, I1, padded_append, kl, List.append_assoc, hsw, to_slice_val, w1, hsl, to_slice_val, k1]
      · rw [List.length_append, kl]; exact w2
      · rw [List.length_append, kl]; omega
    · rename_i c0
      have gu : g u = false := by
        rw [hg]
        cases hc : (u.set ||| 2 ^ next h.terms.n.val u.set).testBit v.val
        · exact absurd (UScalar.eq_of_val_eq (by rw [hb, hc]; rfl)) c0
        · simp [hc]
      have ef : (m.take (i.val + 1)).filter g = (m.take i.val).filter g := by simp [tk, gu]
      refine (spec_ok _).2 ⟨_, rfl, rfl, ?_⟩
      dsimp only
      rw [ef]
      exact ⟨I1, I2, by omega⟩
  · rintro it it' ⟨x, o, p⟩ e ⟨rfl, I1, -⟩
    simp only [setup.Setup.seeds_loop1_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    rw [hc, el, List.take_length, ← es] at I1
    exact ⟨_, rfl, rfl, I1⟩
theorem send_spec (W : Words64) (H : Is s h) (n me : Usize) (hn : n.val = h.n) (hm : me.val = h.me) {made} (M : Made h.terms h.me made)
    (out : alloc.vec.Vec U8) (ho : out.val = []) : setup.Setup.seeds_loop1 ⟨0#usize, n⟩ s me made out ⦃ o s' => s' = s ∧
      bytes o.val = (others h.n h.me).flatMap fun v =>
        padded (h.tape v "seed-engine/setup-send" (le 1 h.me ++ le 1 v)) ((sends h.terms h.me v).flatMap h.key) ⦄ := by
  have V := H.keys.good
  have hn' := H.keys.n_le
  unfold setup.Setup.seeds_loop1
  refine index_loop _ (fun k (x : setup.Setup × alloc.vec.Vec U8) => x.1 = s ∧ bytes x.2.val = (others k h.me).flatMap fun v =>
    padded (h.tape v "seed-engine/setup-send" (le 1 h.me ++ le 1 v)) ((sends h.terms h.me v).flatMap h.key)) _ _ _ _ (by simp)
    ⟨rfl, by simp [ho]⟩ ?_ ?_
  · rintro v it it' ⟨x, o⟩ hv e ⟨rfl, I⟩
    dsimp only at I
    simp only [setup.Setup.seeds_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
    split
    · rename_i c
      have c : v.val ≠ h.me := by simpa [← hm] using c
      have ol : o.val.length ≤ 2 ^ 60 := by
        rw [← bytes_length, I, flatMap_length (len := fun v => 32 * (sends h.terms h.me v).length) fun l _ => by
          rw [padded_length, flatMap_const_length _ 32 _ fun u hu => H.keys.key_length
            (List.mem_of_mem_filter (sends_eq V h.me l ▸ hu))]]
        refine (total_le (c := 2 ^ 37) fun l => ?_).trans (by omega)
        have := sends_length V h.me l
        omega
      step with pads_spec H me v (l := v.val) (by omega) c (.inl ⟨hm, rfl⟩) as ⟨st, G⟩
      step with part_spec W H M v _ (by omega) c (vec_len_val made) o ol st G as ⟨s', o', e1, e2⟩
      refine ⟨_, rfl, e1, ?_⟩
      dsimp only
      rw [others_succ, if_neg c, List.flatMap_append, e2, I, hm]
      simp
    · rename_i c
      have c : v.val = h.me := by simpa [← hm] using c
      refine (spec_ok _).2 ⟨_, rfl, rfl, ?_⟩
      dsimp only
      rw [others_succ, if_pos c, List.append_nil, I]
  · rintro it it' ⟨x, o⟩ e ⟨rfl, I⟩
    simp only [setup.Setup.seeds_loop1.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, rfl, hn ▸ I⟩

end Refine.SeedEngine.Proof.Setup

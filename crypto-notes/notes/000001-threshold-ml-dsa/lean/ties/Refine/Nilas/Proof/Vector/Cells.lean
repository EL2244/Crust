import Refine.Nilas.Proof.Vector.Words
/-! # Calls that work word by word -/
namespace Refine.Nilas
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust Rust.Scalar nilas Refine.Flurry

theorem set_get {T : Type} [Inhabited T] {N : Usize} (w : Std.Array T N) (i : Usize) (v : T) (j : ℕ) (h : i.val < N.val) :
    (w.set i v).val[j]! = if j = i.val then v else w.val[j]! := by
  have : w.val.length = N.val := w.property
  simp only [Array.set_val_eq]
  split_ifs with c
  · subst c; simp_lists
  · simp_lists

/-- A loop that writes each word of polynomial i of a vector. -/
theorem cell_loop (body : Span × WordsK → Result (ControlFlow (Span × WordsK) WordsK)) (i : Usize) (hi : i.val < 6)
    (P : ℕ → U32 → Prop) (s : WordsK)
    (hs : ∀ (j : Usize) it it' (x : WordsK), j.val < 256 → nextOf it = ok (some j, it') →
      body (it, x) ⦃ r => ∃ v, P j.val v ∧ r = cont (it', x.set i ((x.val[i.val]!).set j v)) ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done x ⦄) :
    loop body (⟨0#usize, 256#usize⟩, s) ⦃ r => (∀ j < 256, P j (r.val[i.val]!).val[j]!) ∧
      ∀ k, k ≠ i.val → r.val[k]! = s.val[k]! ⦄ := by
  refine index_loop body (fun n x => (∀ j < n, P j (x.val[i.val]!).val[j]!) ∧ ∀ k, k ≠ i.val → x.val[k]! = s.val[k]!) _
    _ _ s (by simp) ⟨fun j hj => by simp at hj, fun _ _ => rfl⟩ ?_ ?_
  · rintro j it it' x hj e ⟨h1, h2⟩
    have hj' : j.val < 256 := by simpa using hj
    refine spec_mono (hs j it it' x hj' e) ?_
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨_, rfl, fun n hn => ?_, fun k hk => ?_⟩
    · rw [set_get _ _ _ _ hi, if_pos rfl, set_get _ _ _ _ hj']
      split_ifs with c
      · exact c ▸ hv
      · exact h1 n (by omega)
    · rw [set_get _ _ _ _ hi, if_neg hk]; exact h2 k hk
  · rintro it it' x e h
    exact spec_mono (hd it it' x e) fun _ h' => ⟨x, h', h⟩

/-- A loop over the six polynomials, whose turn i writes polynomial i alone. -/
theorem rows_loop (body : Span × WordsK → Result (ControlFlow (Span × WordsK) WordsK)) (P : ℕ → ℕ → U32 → Prop) (s : WordsK)
    (hs : ∀ (i : Usize) it it' (x : WordsK), i.val < 6 → nextOf it = ok (some i, it') →
      body (it, x) ⦃ r => ∃ y : WordsK, ((∀ j < 256, P i.val j (y.val[i.val]!).val[j]!) ∧
        ∀ k, k ≠ i.val → y.val[k]! = x.val[k]!) ∧ r = cont (it', y) ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done x ⦄) :
    loop body (⟨0#usize, 6#usize⟩, s) ⦃ r => ∀ i < 6, ∀ j < 256, P i j (r.val[i]!).val[j]! ⦄ := by
  refine index_loop body (fun n x => ∀ i < n, ∀ j < 256, P i j (x.val[i]!).val[j]!) _ _ _ s (by simp)
    (fun i hi => by simp at hi) ?_ ?_
  · rintro i it it' x hi e h
    refine spec_mono (hs i it it' x (by simpa using hi) e) ?_
    rintro _ ⟨y, ⟨h1, h2⟩, rfl⟩
    refine ⟨_, rfl, fun n hn => ?_⟩
    by_cases c : n = i.val
    · exact c ▸ h1
    · rw [h2 n c]; exact h n (by omega)
  · rintro it it' x e h
    exact spec_mono (hd it it' x e) fun _ h' => ⟨x, h', h⟩

theorem within_at {m n : ℕ} {v : List Words} (h : Within m n v) {i j : ℕ} (hi : i < n) (hj : j < 256) :
    ((v[i]!).val[j]!).val < m := within_one.1 (within_iff.1 h i hi) j hj

@[step] theorem enc_vector_spec (w : WordsK) (b : U32) (hb : b.val ≤ 23) (hw : Within q 6 w.val) :
    vector.enc_vector w b ⦃ r => Within (2 ^ b.val) 6 r.val ∧ modB b.val 6 r.val = ShortLived.enc b.val (modQ 6 w.val) ⦄ := by
  unfold vector.enc_vector vector.enc_vector_loop0
  rw [K_val]
  refine spec_mono (rows_loop _ (fun i j v => v.val = enc b.val ((w.val[i]!).val[j]!).val) _ ?_ ?_) fun r h => ?_
  · intro i it it' x hi e
    simp only [vector.enc_vector_loop0.body, e, bind_tc_ok, vector.enc_vector_loop0_loop0]
    refine spec_bind (cell_loop _ i hi (fun j v => v.val = enc b.val ((w.val[i.val]!).val[j]!).val) x ?_ ?_)
      fun y hy => (spec_ok _).2 ⟨y, hy, rfl⟩
    · intro j it it' x hj e
      simp only [vector.enc_vector_loop0_loop0.body, e, bind_tc_ok]
      step with read_spec as ⟨a, ea⟩
      step with read_spec as ⟨u, eu⟩
      step with enc_spec u b (by rw [eu, ea]; exact within_at hw hi hj) hb as ⟨v, ev⟩
      step as ⟨a1, back, e1, eb⟩
      step as ⟨a2, e2⟩
      exact ⟨v, by rw [ev, eu, ea], by rw [eb, e2, e1, getElem!_pos]⟩
    · intro it it' x e
      simp [vector.enc_vector_loop0_loop0.body, e]
  · intro it it' x e
    simp [vector.enc_vector_loop0.body, e]
  · have h' (i : ℕ) (hi : i < 256 * 6) : nat r.val i = enc b.val (nat w.val i) :=
      h (i / 256) (by omega) _ (Nat.mod_lt _ (by decide))
    refine ⟨fun i hi => by rw [h' i hi]; exact Nat.mod_lt _ (by positivity), funext fun i => ?_⟩
    have hi : i.val < 256 * 6 := i.isLt
    rw [modB, h' i hi, enc, ZMod.natCast_mod, ShortLived.enc, modQ, ZMod.val_natCast_of_lt (hw i hi)]

@[step] theorem dec_vector_spec (x : WordsK) (b : U32) (hb : b.val ≤ 23) (hx : Within (2 ^ b.val) 6 x.val) :
    vector.dec_vector x b ⦃ r => Within q 6 r.val ∧ modQ 6 r.val = ShortLived.dec (modB b.val 6 x.val) ⦄ := by
  unfold vector.dec_vector vector.dec_vector_loop0
  rw [K_val]
  refine spec_mono (rows_loop _ (fun i j v => v.val = dec b.val ((x.val[i]!).val[j]!).val ∧ v.val < q) _ ?_ ?_) fun r h => ?_
  · intro i it it' o hi e
    simp only [vector.dec_vector_loop0.body, e, bind_tc_ok, vector.dec_vector_loop0_loop0]
    refine spec_bind (cell_loop _ i hi (fun j v => v.val = dec b.val ((x.val[i.val]!).val[j]!).val ∧ v.val < q) o ?_ ?_)
      fun y hy => (spec_ok _).2 ⟨y, hy, rfl⟩
    · intro j it it' o hj e
      simp only [vector.dec_vector_loop0_loop0.body, e, bind_tc_ok]
      step with read_spec as ⟨a, ea⟩
      step with read_spec as ⟨u, eu⟩
      step with dec_spec u b hb (by rw [eu, ea]; exact within_at hx hi hj) as ⟨v, ev, ev'⟩
      step as ⟨a1, back, e1, eb⟩
      step as ⟨a2, e2⟩
      exact ⟨v, by rw [ev, eu, ea], ev', by rw [eb, e2, e1, getElem!_pos]⟩
    · intro it it' o e
      simp [vector.dec_vector_loop0_loop0.body, e]
  · intro it it' o e
    simp [vector.dec_vector_loop0.body, e]
  · have h' (i : ℕ) (hi : i < 256 * 6) : nat r.val i = dec b.val (nat x.val i) ∧ nat r.val i < q :=
      h (i / 256) (by omega) _ (Nat.mod_lt _ (by decide))
    refine ⟨fun i hi => (h' i hi).2, funext fun i => ?_⟩
    have hi : i.val < 256 * 6 := i.isLt
    rw [modQ, (h' i hi).1, dec, ShortLived.dec, modB, ZMod.val_natCast_of_lt (hx i hi)]

@[step] theorem poly_below_q_spec (p : Words) : vector.poly_below_q p ⦃ r => r = true ↔ Within q 1 [p] ⦄ := by
  unfold vector.poly_below_q vector.poly_below_q_loop
  refine spec_mono (all_loop _ (fun j => (p.val[j]!).val < q) _ _ _ (by simp) ?_ ?_) fun r h => ?_
  · intro j it it' x _ hj e
    have hj' : j.val < 256 := by simpa using hj
    simp only [vector.poly_below_q_loop.body, e, bind_tc_ok]
    step with read_spec as ⟨u, eu⟩
    have : u ≥ mldsa.ring.Q ↔ q ≤ (p.val[j.val]!).val := by rw [← eu, q_val, ← Q_val]; rfl
    simp only [this]
    split_ifs with c
    · exact (spec_ok _).2 ⟨false, rfl, ⟨nofun, fun h => absurd h.2 (by omega)⟩⟩
    · exact (spec_ok _).2 ⟨x, rfl, ⟨fun h => ⟨h, by omega⟩, fun h => h.1⟩⟩
  · intro it it' x e
    simp [vector.poly_below_q_loop.body, e]
  · rw [h, within_one]
    exact ⟨fun h j hj => h.2 j (by simp) (by simpa using hj), fun h => ⟨rfl, fun j _ hj => h j (by simpa using hj)⟩⟩

@[step] theorem below_q_spec (v : Slice Words) (n : Usize) (hn : n.val ≤ v.val.length) :
    vector.below_q v n ⦃ r => r = true ↔ Within q n.val v.val ⦄ := by
  unfold vector.below_q vector.below_q_loop
  refine spec_mono (all_loop _ (fun i => Within q 1 [v.val[i]!]) _ _ _ (by simp) ?_ ?_) fun r h => ?_
  · intro i it it' x _ hi e
    simp only [vector.below_q_loop.body, e, bind_tc_ok]
    step with read_slice v i (by omega) as ⟨a, ea⟩
    step with poly_below_q_spec as ⟨c, ec⟩
    rw [ea] at ec
    split_ifs with c'
    · exact (spec_ok _).2 ⟨x, rfl, ⟨fun h => ⟨h, ec.1 c'⟩, fun h => h.1⟩⟩
    · exact (spec_ok _).2 ⟨false, rfl, ⟨nofun, fun h => absurd (ec.2 h.2) c'⟩⟩
  · intro it it' x e
    simp [vector.below_q_loop.body, e]
  · rw [h, within_iff]
    exact ⟨fun h j hj => h.2 j (by simp) hj, fun h => ⟨rfl, fun j _ hj => h j hj⟩⟩

@[step] theorem offset_spec (z : Ints) (b : U32) (hb1 : 1 ≤ b.val) (hb : b.val ≤ 23) :
    vector.offset z b ⦃ p => ∀ j < 256, (p.val[j]!).val = (((z.val[j]!).val + 2 ^ (b.val - 1)) % 2 ^ b.val).toNat ⦄ := by
  unfold vector.offset vector.offset_loop
  have s32 : U32.size = 4294967296 := by simp [U32.size, U32.numBits]
  have hB := pow_bits (show b.val - 1 ≤ 23 by omega)
  refine spec_mono (fill_loop _ (fun j v => v.val = (((z.val[j]!).val + 2 ^ (b.val - 1)) % 2 ^ b.val).toNat) _ _ _
    (by simp) (by simp) ?_ ?_) fun r h j hj => h.1 j (by simp) (by simpa using hj)
  · intro j it it' x _ hj e _ _
    have hj' : j.val < 256 := by simpa using hj
    simp only [vector.offset_loop.body, e, bind_tc_ok, lift]
    step with read_spec as ⟨u, eu⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3, _⟩
    rw [Nat.shiftLeft_eq, one_mul, s32, e2, Nat.mod_eq_of_lt (by omega)] at e3
    refine mask_spec b hb _ _ fun m hm => ?_
    step as ⟨y, ey⟩
    refine ⟨_, ?_, by rw [ey]⟩
    rw [and_low hm, core.num.U32.wrapping_add, UScalar.wrapping_add_val_eq, Refine.Mldsa.size32, e3, IScalar.hcast_val_eq, ← eu,
      Nat.mod_mod_of_dvd _ (show 2 ^ b.val ∣ 4294967296 from pow_dvd_pow 2 (show b.val ≤ 32 by omega))]
    have d : (2 : ℤ) ^ b.val ∣ 2 ^ 32 := pow_dvd_pow 2 (by omega)
    have p0 : (0 : ℤ) ≤ u.val % 2 ^ 32 := Int.emod_nonneg _ (by positivity)
    apply Nat.cast_injective (R := ℤ)
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))]
    simp only [UScalarTy.numBits]
    push_cast
    rw [Int.toNat_of_nonneg (by exact_mod_cast p0), Int.add_emod, Int.emod_emod_of_dvd _ (by exact_mod_cast d), ← Int.add_emod]
  · intro it it' x e
    simp [vector.offset_loop.body, e]

@[step] theorem recentre_spec (p : Words) (b : U32) (hb1 : 1 ≤ b.val) (hb : b.val ≤ 23) (hp : Within (2 ^ b.val) 1 [p]) :
    vector.recentre p b ⦃ z => ∀ j < 256, (z.val[j]!).val = centre b.val (p.val[j]!).val ⦄ := by
  rw [within_one] at hp
  unfold vector.recentre vector.recentre_loop
  have hB := pow_bits hb
  have hB' := pow_bits (show b.val - 1 ≤ 23 by omega)
  refine spec_mono (fill_loop _ (fun j v => v.val = centre b.val (p.val[j]!).val) _ _ _
    (by simp) (by simp) ?_ ?_) fun r h j hj => h.1 j (by simp) (by simpa using hj)
  · intro j it it' x _ hj e _ _
    have hj' : j.val < 256 := by simpa using hj
    simp only [vector.recentre_loop.body, e, bind_tc_ok, lift]
    step with read_spec as ⟨u, eu⟩
    have hu := eu ▸ hp _ hj'
    have ec : (UScalar.hcast .I32 u).val = u.val := by
      rw [UScalar.hcast_val_eq]; simp only [IScalarTy.numBits]; exact Int.bmod_eq_of_le (by omega) (by omega)
    step as ⟨i2, e2⟩
    step as ⟨i3, e3, _⟩
    have e3' : i3.val = ((2 ^ (b.val - 1) : ℕ) : ℤ) := by
      have s : I32.size = 4294967296 := by simp [I32.size, I32.numBits]
      rw [e3, s, e2, Int.shiftLeft_eq, one_mul, show (2 : ℤ) ^ (b.val - 1) = ((2 ^ (b.val - 1) : ℕ) : ℤ) by push_cast; rfl]
      generalize 2 ^ (b.val - 1) = B at hB'
      exact Int.bmod_eq_of_le (by omega) (by omega)
    step as ⟨i4, e4⟩
    step as ⟨y, ey⟩
    exact ⟨i4, by rw [e4, ec, e3', eu, centre]; push_cast; rfl, by rw [ey]⟩
  · intro it it' x e
    simp [vector.recentre_loop.body, e]

end Refine.Nilas

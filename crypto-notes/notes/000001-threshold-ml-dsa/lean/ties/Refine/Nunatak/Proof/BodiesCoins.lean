import Refine.Nunatak.Proof.Bodies
import Refine.Nunatak.Proof.Gf
/-! # The coins of the proofs in src/hash.rs -/
noncomputable section
namespace Refine.Nunatak
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust Refine.Mldsa Classical

theorem read_length (f : Flow) (i n : ℕ) : (read f i n).length = n := by simp [Mldsa.read]
theorem read_part (f : Flow) (i n a b : ℕ) (h : a + b ≤ n) : ((read f i n).drop a).take b = read f (i + a) b := by
  refine List.ext_getElem (by simp [read_length]; omega) fun k h₁ h₂ => ?_
  simp [Mldsa.read, Nat.add_assoc]
theorem number_four (x : Bytes) (l : x.length = 32) : number x = number (x.take 8) + 2 ^ 64 * (number ((x.drop 8).take 8) +
    2 ^ 64 * (number ((x.drop 16).take 8) + 2 ^ 64 * number ((x.drop 24).take 8))) := by
  have e : (256 : ℕ) ^ 8 = 2 ^ 64 := by norm_num
  rw [Gf.number_split x 8 (by omega), Gf.number_split (x.drop 8) 8 (by simp; omega), List.drop_drop,
    Gf.number_split (x.drop (8 + 8)) 8 (by simp; omega), List.drop_drop,
    List.take_of_length_le (l := x.drop 24) (by simp; omega), e]
theorem wordsAt_eq (f : Flow) (a : ℕ) : wordsAt f a = [number (read f a 8), number (read f (a + 8) 8),
    number (read f (a + 16) 8), number (read f (a + 24) 8)] := rfl
/-- The number of 32 bytes from its four words. -/
theorem number_words (f : Flow) (a : ℕ) : number (read f a 32) = number (read f a 8) + 2 ^ 64 * (number (read f (a + 8) 8) +
    2 ^ 64 * (number (read f (a + 16) 8) + 2 ^ 64 * number (read f (a + 24) 8))) := by
  rw [number_four _ (read_length ..), read_part _ _ _ 8 8 (by omega), read_part _ _ _ 16 8 (by omega),
    read_part _ _ _ 24 8 (by omega), ← List.drop_zero (l := read f a 32), read_part _ _ _ 0 8 (by omega), Nat.add_zero]
theorem gf_words {a : Std.Array U64 4#usize} {f : Flow} {j : ℕ} (h : nats a.val = wordsAt f j) :
    gf a = fieldAt (read f j 32) 0 := by
  rw [gf, h, fieldAt, List.drop_zero, List.take_of_length_le (read_length ..).le, number_words, wordsAt_eq,
    Nat.ofDigits_cons, Nat.ofDigits_cons, Nat.ofDigits_cons, Nat.ofDigits_singleton]

theorem four_words_spec {f : Flow} {i : ℕ} (s : mldsa.keccak.Stream) (hs : Mldsa.Gives s f i) :
    nunatak_hash.hash.four_words s ⦃ a s' => nats a.val = wordsAt f i ∧ Mldsa.Gives s' f (i + 32) ⦄ := by
  unfold nunatak_hash.hash.four_words nunatak_hash.hash.four_words_loop
  simp only [Std.lift, bind_tc_ok, Array.to_slice_mut]
  step with squeeze_array s hs as ⟨t, y, hy, g⟩
  generalize (Array.repeat 32#usize 0#u8).from_slice y = b at hy
  have loop (a : Std.Array U64 4#usize) : loop (fun x => nunatak_hash.hash.four_words_loop.body b x.1 x.2)
      (⟨0#usize, 4#usize⟩, a) ⦃ r => ∀ j < 4, (r.val[j]!).val = number (((bytes b.val).drop (8 * j)).take 8) ⦄ := by
    refine spec_mono (fill_loop _ (fun j v => v.val = number (((bytes b.val).drop (8 * j)).take 8)) _ _ a
      (by simp) (by simp) ?_ ?_) fun r hr j hj => hr.1 j (by simp) hj
    · intro k it it' y _ hk e _ _
      have hk : k.val < 4 := hk
      simp only [nunatak_hash.hash.four_words_loop.body, e, bind_tc_ok]
      step*
      refine ⟨_, ?_, by rw [a1_post]⟩
      have : i4.val = (core.num.U64.from_le_bytes (to_slice_mut_back s2)).val := congrArg BitVec.toNat i4_post
      rw [this, u64_from_le, to_slice_mut_back_post, Array.from_slice_val _ _ (by rw [s2_post]; scalar_tac), s2_post, s1_post,
        List.slice, i3_post, i2_post, i1_post, Nat.add_sub_cancel_left, bytes_take, bytes_drop, to_slice_val]
    · intro it it' y e
      simp [nunatak_hash.hash.four_words_loop.body, e]
  step with loop as ⟨a, ha⟩
  refine ⟨nats_iff.2 ⟨a.property, fun k => ?_⟩, g⟩
  rw [ha k k.isLt, hy, read_part _ _ _ _ _ (by have := k.isLt; simp; omega)]

/-- A loop whose body goes on or never returns never returns. -/
theorem loop_div' {α β : Type} (body : α → Result (ControlFlow α β)) (I : α → Prop)
    (h : ∀ x, I x → body x = div ∨ body x ⦃ r => ∃ x', r = cont x' ∧ I x' ⦄) (x : α) (hx : I x) : loop body x = div := by
  have : ∀ x, I x → dspec (loop body x) fun _ => False := by
    refine loop.fixpoint_induct body (fun g => ∀ x, I x → dspec (g x) fun _ => False) ?_ ?_
    · refine Lean.Order.admissible_pi_apply (fun x y => I x → dspec y fun _ => False) fun x c hc hy hi => ?_
      exact dspec_admissible _ c hc fun y m => hy y m hi
    · intro g ih x hx
      rcases h x hx with e | h
      · simp only [e, bind_div]; exact .div _
      · obtain ⟨r, e, x', rfl, hx'⟩ := spec_imp_exists h
        simp only [e, bind_ok]
        exact ih x' hx'
  have d := this x hx
  generalize loop body x = m at d
  cases d with
  | ret a => exact a.elim
  | div => rfl
/-- A loop that draws again while the last draw is a node. -/
theorem node_loop {A : Type} (f : Flow) (pos : ℕ → ℕ) (Is : A → ℕ → Prop) (Node Has : ℕ → Prop)
    (body : mldsa.keccak.Stream × A → Result (ControlFlow (mldsa.keccak.Stream × A) (A × mldsa.keccak.Stream)))
    (more : ∀ s a m, Is a m → Node m → Mldsa.Gives s f (pos (m + 1)) → if Has (m + 1) then
      body (s, a) ⦃ r => ∃ s' a', r = cont (s', a') ∧ Is a' (m + 1) ∧ Mldsa.Gives s' f (pos (m + 2)) ⦄ else body (s, a) = div)
    (stop : ∀ s a m, Is a m → ¬ Node m → body (s, a) = ok (done (a, s))) (down : ∀ m, Has (m + 1) → Has m)
    (s : mldsa.keccak.Stream) (a : A) (ha : Is a 0) (hs : Mldsa.Gives s f (pos 1)) :
    (∀ m, Has m → ¬ Node m → (∀ j < m, Node j) → loop body (s, a) ⦃ a' s' => Is a' m ∧ Mldsa.Gives s' f (pos (m + 1)) ⦄) ∧
    (Has 0 → (∀ m, ¬ (Has m ∧ ¬ Node m ∧ ∀ j < m, Node j)) → loop body (s, a) = div) := by
  refine ⟨fun m hm n all => ?_, fun h0 none => ?_⟩
  · have has : ∀ d k, k + d = m → Has k := by
      intro d
      induction d with
      | zero => rintro k rfl; exact hm
      | succ d ih => exact fun k e => down k (ih (k + 1) (by omega))
    suffices ∀ d k s a, k + d = m → Is a k → Mldsa.Gives s f (pos (k + 1)) →
        loop body (s, a) ⦃ a' s' => Is a' m ∧ Mldsa.Gives s' f (pos (m + 1)) ⦄ from this m 0 s a (by omega) ha hs
    intro d
    induction d with
    | zero =>
      rintro k s a rfl ha hs
      rw [loop.eq_def, stop s a _ ha n]; simp only [bind_ok]
      exact (spec_ok _).2 ⟨ha, hs⟩
    | succ d ih =>
      intro k s a e ha hs
      have := more s a k ha (all k (by omega)) hs
      rw [if_pos (has d (k + 1) (by omega))] at this
      obtain ⟨r, e', s', a', rfl, ha', hs'⟩ := spec_imp_exists this
      rw [loop.eq_def, e']; simp only [bind_ok]
      exact ih (k + 1) s' a' (by omega) ha' hs'
  · refine loop_div' body (fun x => ∃ m, Is x.2 m ∧ Has m ∧ (∀ j < m, Node j) ∧ Mldsa.Gives x.1 f (pos (m + 1))) ?_ _
      ⟨0, ha, h0, fun j h => absurd h (by omega), hs⟩
    rintro ⟨s, a⟩ ⟨m, ha, hm, all, hs⟩
    have n : Node m := by_contra fun n => none m ⟨hm, n, all⟩
    have := more s a m ha n hs
    split at this
    · rename_i h
      refine .inr (spec_mono this ?_)
      rintro _ ⟨s', a', rfl, ha', hs'⟩
      refine ⟨_, rfl, m + 1, ha', h, fun j hj => ?_, hs'⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with c | rfl
      exacts [all j c, n]
    · exact .inl this

/-- The test of coin_words. -/
theorem word_node {a : Std.Array U64 4#usize} {f : Flow} {j : ℕ} (h : nats a.val = wordsAt f j) (s : mldsa.keccak.Stream) :
    nunatak_hash.hash.coin_words_loop.body s a = if number (read f j 32) < 2 ^ 16 then
      (do let (a1, stream1) ← nunatak_hash.hash.four_words s; ok (cont (stream1, a1))) else ok (done (a, s)) := by
  have w := (nats_iff.1 h).2
  have w0 : (a.val[0]!).val = number (read f j 8) := w 0
  have w1 : (a.val[1]!).val = number (read f (j + 8) 8) := w 1
  have w2 : (a.val[2]!).val = number (read f (j + 16) 8) := w 2
  have w3 : (a.val[3]!).val = number (read f (j + 24) 8) := w 3
  unfold nunatak_hash.hash.coin_words_loop.body
  obtain ⟨y0, e0, v0⟩ := spec_imp_exists (read_spec a 0#usize (by decide))
  obtain ⟨y1, e1, v1⟩ := spec_imp_exists (read_spec a 1#usize (by decide))
  obtain ⟨y2, e2, v2⟩ := spec_imp_exists (read_spec a 2#usize (by decide))
  obtain ⟨y3, e3, v3⟩ := spec_imp_exists (read_spec a 3#usize (by decide))
  have sh : (1#u64 <<< 16#i32 : Result U64) = ok 65536#u64 := rfl
  simp only [e0, e1, e2, e3, sh, Std.lift, ct.open, bind_tc_ok]
  refine if_congr ?_ rfl rfl
  rw [number_words, ← w0, ← w1, ← w2, ← w3]
  subst v0 v1 v2 v3
  simp only [Bool.and_eq_true, decide_eq_true_eq, UScalar.eq_equiv, UScalar.val_or, UScalar.lt_equiv]
  show (_ ||| _ ||| _ = 0 ∧ _ < 65536) ↔ _
  simp only [Nat.or_eq_zero_iff]
  constructor
  · rintro ⟨⟨⟨x, y⟩, z⟩, u⟩; show (a.val[0]!).val + _ * ((a.val[1]!).val + _ * ((a.val[2]!).val + _ * (a.val[3]!).val)) < _
    rw [show (a.val[1]!).val = 0 from x, show (a.val[2]!).val = 0 from y, show (a.val[3]!).val = 0 from z]; exact u
  · intro u
    show (((a.val[1]!).val = 0 ∧ (a.val[2]!).val = 0) ∧ (a.val[3]!).val = 0) ∧ (a.val[0]!).val < 65536
    omega
theorem coin_words_spec {f : Flow} {i : ℕ} (s : mldsa.keccak.Stream) (hs : Mldsa.Gives s f i) :
    (∀ m, WordPoint f i m → nunatak_hash.hash.coin_words s ⦃ a s' => nats a.val = wordsAt f (i + 32 * m) ∧
      gf a = fieldAt (read f (i + 32 * m) 32) 0 ∧ Mldsa.Gives s' f (i + 32 * (m + 1)) ⦄) ∧
    ((∀ m, ¬ WordPoint f i m) → nunatak_hash.hash.coin_words s = div) := by
  obtain ⟨⟨a, t⟩, e, ha, g⟩ := spec_imp_exists (four_words_spec s hs)
  have L := node_loop f (i + 32 * ·) (fun (a : Std.Array U64 4#usize) m => nats a.val = wordsAt f (i + 32 * m))
    (fun m => number (read f (i + 32 * m) 32) < 2 ^ 16) (fun _ => True)
    (fun x => nunatak_hash.hash.coin_words_loop.body x.1 x.2) (fun s a m ha n hs => by
      rw [if_pos trivial, word_node ha, if_pos n]
      step with four_words_spec s hs as ⟨a', s', ha', g'⟩
      exact ⟨_, _, rfl, ha', by rwa [Nat.add_assoc] at g'⟩)
    (fun s a m ha n => by rw [word_node ha, if_neg n]) (fun _ _ => trivial) t a ha g
  simp only [nunatak_hash.hash.coin_words, nunatak_hash.hash.coin_words_loop, e, bind_tc_ok]
  exact ⟨fun m h => spec_mono (L.1 m trivial (Nat.not_lt.2 h.1) h.2) fun r x => ⟨x.1, gf_words x.1, x.2⟩,
    fun h => L.2 trivial fun m x => h m ⟨Nat.not_lt.1 x.2.1, x.2.2⟩⟩

theorem eleven_spec {f : Flow} {i m : ℕ} (s : mldsa.keccak.Stream) (hs : Mldsa.Gives s f (Rule.modq.place f i (11 * m)))
    (before : Rule.modq.Serves f i (11 * m)) :
    if Rule.modq.Serves f i (11 * (m + 1)) then nunatak_hash.hash.eleven_residues s ⦃ c s' => nats c.val = eleven f i m ∧
      Mldsa.Gives s' f (Rule.modq.place f i (11 * (m + 1))) ⦄ else nunatak_hash.hash.eleven_residues s = div := by
  unfold nunatak_hash.hash.eleven_residues nunatak_hash.hash.eleven_residues_loop
  have turn (k : Usize) (it it' : Span) (t) (c : Std.Array U32 11#usize) (hk : k.val < 11) (e : nextOf it = ok (some k, it'))
      (g : Mldsa.Gives t f (Rule.modq.place f i (11 * m + k.val))) : if Rule.modq.Finds f (Rule.modq.place f i (11 * m + k.val)) then
        nunatak_hash.hash.eleven_residues_loop.body it t c ⦃ r => ∃ t' z, r = cont (it', t', c.set k z) ∧
          z.val = Rule.modq.kept f i (11 * m + k.val) ∧ Mldsa.Gives t' f (Rule.modq.place f i (11 * m + (k.val + 1))) ⦄
      else nunatak_hash.hash.eleven_residues_loop.body it t c = div := by
    have := hash_below_q_spec t g
    simp only [nunatak_hash.hash.eleven_residues_loop.body, e, bind_tc_ok]
    split
    · rename_i h
      rw [if_pos h, Rule.kept_add, Rule.place_add] at this
      step with this as ⟨z, t', ez, g'⟩
      step as ⟨c', ec⟩
      exact ⟨t', z, by rw [ec], ez, g'⟩
    · rename_i h
      rw [if_neg h] at this
      simp only [this, bind_tc_div]; rfl
  split
  · rename_i h
    refine index_loop _ (fun k (x : mldsa.keccak.Stream × Std.Array U32 11#usize) =>
      (∀ u < k, (x.2.val[u]!).val = Rule.modq.kept f i (11 * m + u)) ∧ Mldsa.Gives x.1 f (Rule.modq.place f i (11 * m + k)))
      _ _ _ _ (by simp) ⟨fun u hu => by simp at hu, hs⟩ ?_ ?_
    · rintro k it it' ⟨t, c⟩ hk e ⟨a, g⟩
      have hk : k.val < 11 := hk
      have := turn k it it' t c hk e g
      rw [if_pos (h _ (by omega))] at this
      refine spec_mono this ?_
      rintro _ ⟨t', z, rfl, ez, g'⟩
      refine ⟨_, rfl, fun u hu => ?_, g'⟩
      rw [Array.set_val_eq, set_at _ _ _ _ (by rw [c.property]; exact hk)]
      split_ifs with x
      exacts [x ▸ ez, a u (by omega)]
    · rintro it it' ⟨t, c⟩ e ⟨a, g⟩
      simp only [nunatak_hash.hash.eleven_residues_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, nats_iff.2 ⟨c.property, fun u => a u u.isLt⟩, g⟩
  · rename_i h
    refine loop_div' _ (fun (x : Span × mldsa.keccak.Stream × Std.Array U32 11#usize) => x.1.end = 11#usize ∧
      x.1.start.val ≤ 11 ∧ Rule.modq.Serves f i (11 * m + x.1.start.val) ∧
      Mldsa.Gives x.2.1 f (Rule.modq.place f i (11 * m + x.1.start.val))) ?_ _ ⟨rfl, Nat.zero_le _, before, hs⟩
    rintro ⟨it, t, c⟩ ⟨h₁, h₂, h₃, g⟩
    dsimp only at h₁ h₂ h₃ g
    have lt : it.start.val < 11 := by
      refine lt_of_le_of_ne h₂ fun x => h ?_
      rw [x] at h₃; exact h₃
    obtain ⟨⟨o, it'⟩, e, e₁, e₂⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_spec it)
    rw [h₁] at e₁ e₂
    rw [if_pos (by simpa using lt)] at e₁
    obtain ⟨rfl, e₃⟩ := e₁
    have := turn it.start it it' t c lt e g
    split at this
    · rename_i x
      refine .inr (spec_mono this ?_)
      rintro _ ⟨t', z, rfl, -, g'⟩
      refine ⟨_, rfl, e₂, by dsimp only; omega, fun u hu => ?_, by dsimp only; rwa [e₃]⟩
      dsimp only at hu
      rcases Nat.lt_succ_iff_lt_or_eq.1 (show u < 11 * m + it.start.val + 1 by omega) with y | rfl
      exacts [h₃ u y, x]
    · exact .inl this

/-- The test of coin_residues. -/
theorem constant_spec (c : Std.Array U32 11#usize) :
    nunatak_hash.hash.is_constant_node c ⦃ b => b = true ↔ Constant (nats c.val) ⦄ := by
  unfold nunatak_hash.hash.is_constant_node nunatak_hash.hash.is_constant_node_loop
  have L : loop (fun x => nunatak_hash.hash.is_constant_node_loop.body c x.1 x.2) (⟨1#usize, 11#usize⟩, 0#u32) ⦃ h =>
      h.val = 0 ↔ ∀ u, 1 ≤ u → u < 11 → (c.val[u]!).val = 0 ⦄ := by
    refine index_loop _ (fun k (h : U32) => 1 ≤ k ∧ (h.val = 0 ↔ ∀ u, 1 ≤ u → u < k → (c.val[u]!).val = 0)) _ _ _ _ (by decide)
      ⟨le_rfl, iff_of_true rfl fun u a b => absurd b (Nat.not_lt.2 a)⟩ ?_ ?_
    · rintro k it it' h hk e ⟨a, b⟩
      have hk : k.val < 11 := hk
      simp only [nunatak_hash.hash.is_constant_node_loop.body, e, bind_tc_ok]
      step with read_spec as ⟨y, ey⟩
      step as ⟨h', eh, _⟩
      refine ⟨_, rfl, by omega, ?_⟩
      rw [eh, UScalar.val_or, Nat.or_eq_zero_iff, b, ey]
      refine ⟨fun x u p q => ?_, fun x => ⟨fun u p q => x u p (by omega), x _ a (by omega)⟩⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 q with w | rfl
      exacts [x.1 u p w, x.2]
    · rintro it it' h e ⟨-, b⟩
      simp only [nunatak_hash.hash.is_constant_node_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, b⟩
  step with L as ⟨h, hh⟩
  step with read_spec as ⟨y, ey⟩
  have sh : (1#u32 <<< 16#i32 : Result U32) = ok 65536#u32 := rfl
  simp only [sh, bind_tc_ok, spec_ok, Bool.and_eq_true, decide_eq_true_eq, UScalar.eq_equiv, UScalar.lt_equiv]
  have l : c.val.length = 11 := c.property
  have get (u : ℕ) (hu : u < 11) : (nats c.val)[u]! = (c.val[u]!).val := by simp [nats, l, hu]
  refine and_congr (hh.trans ⟨fun x v hv => ?_, fun x u p q => ?_⟩) (by rw [get 0 (by omega), ey]; rfl)
  · obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem hv
    have hu' : u + 1 < 11 := by simp [nats, l] at hu; omega
    rw [List.getElem_tail, ← x (u + 1) (by omega) hu', ← get _ hu', getElem!_pos]
  · rw [← get u q, getElem!_pos _ _ (by simp [nats, l, q])]
    exact x _ (List.mem_iff_getElem.2 ⟨u - 1, by simp [nats, l]; omega, by simp [List.getElem_tail, Nat.sub_add_cancel p]⟩)
theorem coin_residues_spec {f : Flow} {i : ℕ} (s : mldsa.keccak.Stream) (hs : Mldsa.Gives s f i) :
    (∀ m, ResiduePoint f i m → nunatak_hash.hash.coin_residues s ⦃ c s' => nats c.val = eleven f i m ∧
      Mldsa.Gives s' f (Rule.modq.place f i (11 * (m + 1))) ⦄) ∧
    ((∀ m, ¬ ResiduePoint f i m) → nunatak_hash.hash.coin_residues s = div) := by
  have first := eleven_spec (m := 0) s hs fun _ h => absurd h (by omega)
  unfold nunatak_hash.hash.coin_residues nunatak_hash.hash.coin_residues_loop
  split at first
  swap
  · rename_i h
    exact ⟨fun m x => absurd (x.1.mono (by omega)) h, fun _ => by simp only [first, bind_tc_div]⟩
  rename_i h0
  obtain ⟨⟨c, t⟩, e, hc, g⟩ := spec_imp_exists first
  have L := node_loop f (fun m => Rule.modq.place f i (11 * m))
    (fun (c : Std.Array U32 11#usize) m => nats c.val = eleven f i m ∧ Rule.modq.Serves f i (11 * (m + 1)))
    (fun m => Constant (eleven f i m)) (fun m => Rule.modq.Serves f i (11 * (m + 1)))
    (fun x => nunatak_hash.hash.coin_residues_loop.body x.1 x.2) (fun s c m hc n hs => by
      obtain ⟨b, eb, hb⟩ := spec_imp_exists (constant_spec c)
      have next := eleven_spec s hs hc.2
      simp only [nunatak_hash.hash.coin_residues_loop.body, eb, ct.open, bind_tc_ok, hb.2 (hc.1 ▸ n), if_true]
      split
      · rename_i h
        rw [if_pos h] at next
        step with next as ⟨c', s', hc', g'⟩
        exact ⟨_, _, rfl, hc', h, g'⟩
      · rename_i h
        rw [if_neg h] at next
        simp only [next, bind_tc_div])
    (fun s c m hc n => by
      obtain ⟨b, eb, hb⟩ := spec_imp_exists (constant_spec c)
      simp only [nunatak_hash.hash.coin_residues_loop.body, eb, ct.open, bind_tc_ok]
      rw [if_neg fun x => n (hc.1 ▸ hb.1 x)])
    (fun m h => h.mono (by omega)) t c ⟨hc, h0⟩ g
  simp only [e, bind_tc_ok]
  exact ⟨fun m h => spec_mono (L.1 m h.1 h.2.1 h.2.2) fun r x => ⟨x.1.1, x.2⟩, fun h => L.2 h0 h⟩
theorem samplers {f : Flow} {i : ℕ} (s : mldsa.keccak.Stream) (hs : Mldsa.Gives s f i) : Samplers s f i :=
  ⟨hash_below_q_spec s hs, hash_below_spec s hs, hash_uniform_spec s hs,
    fun low count mask out => hash_range_spec s hs low count mask out, hash_small_spec s hs, coin_words_spec s hs,
    coin_residues_spec s hs⟩

/-- A loop that pushes count draws of a stream. -/
theorem push_draws {A : Type} {f : Flow} (pos : ℕ → ℕ) (val : A → List ℕ) (g : ℕ → List ℕ) (count : Usize)
    (draw : mldsa.keccak.Stream → Result (A × mldsa.keccak.Stream))
    (hd : ∀ s k, k < count.val → Mldsa.Gives s f (pos k) → draw s ⦃ a s' => val a = g k ∧ Mldsa.Gives s' f (pos (k + 1)) ⦄)
    (body : Span × mldsa.keccak.Stream × alloc.vec.Vec A →
      Result (ControlFlow (Span × mldsa.keccak.Stream × alloc.vec.Vec A) (alloc.vec.Vec A)))
    (turn : ∀ k it it' s out, nextOf it = ok (some k, it') → body (it, s, out) = do
      let (a, s1) ← draw s
      let out1 ← alloc.vec.Vec.push out a
      ok (cont (it', s1, out1)))
    (last : ∀ it it' s out, nextOf it = ok (none, it') → body (it, s, out) = ok (done out))
    (s : mldsa.keccak.Stream) (hs : Mldsa.Gives s f (pos 0)) :
    loop body (⟨0#usize, count⟩, s, alloc.vec.Vec.with_capacity A count) ⦃ r => r.val.map val = (List.range count.val).map g ⦄ := by
  refine index_loop body (fun k x => x.2.val.map val = (List.range k).map g ∧ Mldsa.Gives x.1 f (pos k)) _ _ _ _ (by simp)
    ⟨by simp [alloc.vec.Vec.with_capacity], hs⟩ ?_ ?_
  · rintro k it it' ⟨t, out⟩ hk e ⟨a, b⟩
    have l : out.val.length = k.val := by simpa using congrArg List.length a
    rw [turn k it it' t out e]
    step with hd t k hk b as ⟨y, t', hy, b'⟩
    step as ⟨out', eo⟩
    exact ⟨_, rfl, by rw [eo, List.map_append, List.range_succ, List.map_append, ← a, List.map_singleton, hy]; rfl, b'⟩
  · rintro it it' ⟨t, out⟩ e ⟨a, -⟩
    rw [last it it' t out e]
    exact (spec_ok _).2 ⟨_, rfl, a⟩
theorem draw_words {f : Flow} (s k) (h : Mldsa.Gives s f (32 * k)) : nunatak_hash.hash.four_words s ⦃ a s' =>
    nats a.val = wordsAt f (32 * k) ∧ Mldsa.Gives s' f (32 * (k + 1)) ⦄ := four_words_spec s h
theorem draw_residues {f : Flow} {n : ℕ} (all : Rule.modq.Serves f 0 (11 * n)) (s k) (hk : k < n)
    (h : Mldsa.Gives s f (Rule.modq.place f 0 (11 * k))) : nunatak_hash.hash.eleven_residues s ⦃ c s' =>
      nats c.val = eleven f 0 k ∧ Mldsa.Gives s' f (Rule.modq.place f 0 (11 * (k + 1))) ⦄ := by
  have := eleven_spec s h (all.mono (by omega))
  rwa [if_pos (all.mono (by omega))] at this
theorem coins : Coins where
  head s x := by
    unfold nunatak_hash.hash.coin_head
    simp only [Std.lift, bind_tc_ok, Array.to_slice_mut]
    step with coin_body as ⟨r, hr⟩
    step with squeeze_array r hr as ⟨t, y, hy, _⟩
    exact hy
  weightWords seed count := by
    unfold nunatak_hash.hash.weight_words nunatak_hash.hash.weight_words_loop
    step with weights_body as ⟨r, hr⟩
    exact push_draws (32 * ·) _ _ count _ (fun s k _ => draw_words s k) _
      (fun _ _ _ _ _ e => by simp only [nunatak_hash.hash.weight_words_loop.body, e, bind_tc_ok]; rfl)
      (fun _ _ _ _ e => by simp only [nunatak_hash.hash.weight_words_loop.body, e, bind_tc_ok]; rfl) r hr
  oracleWords s first count := by
    unfold nunatak_hash.hash.oracle_words nunatak_hash.hash.oracle_words_loop
    simp only [Std.lift, bind_tc_ok]
    step with coin_body as ⟨r, hr⟩
    rw [to_slice_val] at hr
    exact push_draws (32 * ·) _ _ count _ (fun s k _ => draw_words s k) _
      (fun _ _ _ _ _ e => by simp only [nunatak_hash.hash.oracle_words_loop.body, e, bind_tc_ok]; rfl)
      (fun _ _ _ _ e => by simp only [nunatak_hash.hash.oracle_words_loop.body, e, bind_tc_ok]; rfl) r hr
  weightResidues seed count := by
    intro f h
    unfold nunatak_hash.hash.weight_residues nunatak_hash.hash.weight_residues_loop
    step with weights_body as ⟨r, hr⟩
    exact push_draws (fun k => Rule.modq.place f 0 (11 * k)) _ _ count _ (draw_residues h) _
      (fun _ _ _ _ _ e => by simp only [nunatak_hash.hash.weight_residues_loop.body, e, bind_tc_ok]; rfl)
      (fun _ _ _ _ e => by simp only [nunatak_hash.hash.weight_residues_loop.body, e, bind_tc_ok]; rfl) r hr
  oracleResidues s first count := by
    intro f h
    unfold nunatak_hash.hash.oracle_residues nunatak_hash.hash.oracle_residues_loop
    simp only [Std.lift, bind_tc_ok]
    step with coin_body as ⟨r, hr⟩
    rw [to_slice_val] at hr
    exact push_draws (fun k => Rule.modq.place f 0 (11 * k)) _ _ count _ (draw_residues h) _
      (fun _ _ _ _ _ e => by simp only [nunatak_hash.hash.oracle_residues_loop.body, e, bind_tc_ok]; rfl)
      (fun _ _ _ _ e => by simp only [nunatak_hash.hash.oracle_residues_loop.body, e, bind_tc_ok]; rfl) r hr
  pointWords s x m := by
    intro f h
    unfold nunatak_hash.hash.point_words
    step with coin_body as ⟨r, hr⟩
    step with (coin_words_spec r hr).1 m h as ⟨a, t, h₁, h₂, _⟩
    rw [Nat.zero_add] at h₁ h₂
    exact ⟨h₁, h₂⟩
  pointResidues s x m := by
    intro f h
    unfold nunatak_hash.hash.point_residues
    step with coin_body as ⟨r, hr⟩
    step with (coin_residues_spec r hr).1 m h as ⟨a, t, h₁, _⟩
    exact h₁

end Refine.Nunatak

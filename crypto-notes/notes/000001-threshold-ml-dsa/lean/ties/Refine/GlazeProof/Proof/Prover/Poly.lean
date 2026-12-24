import Refine.GlazeProof.Proof.Prover.Leaf
/-! # Polynomials and trees -/
noncomputable section
namespace Refine.Glaze.Safe
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_proof Refine.Glaze.Argument
open Mldsa (Took Gives)

/-- The basis has a row of coefficients for each of the n points. -/
def Based (ip : poly.Interp) (n : ℕ) : Prop := ip.points.val.length = n ∧ Mx ip.basis.val n n
@[step] theorem coeffs_safe (ip : poly.Interp) (v : Slice field.Fp) (n : ℕ) (h : Based ip n) (hv : v.val.length ≤ n) :
    poly.Interp.coeffs ip v ⦃ r => r.val.length = n ⦄div := by
  unfold poly.Interp.coeffs poly.Interp.coeffs_loop0
  obtain ⟨h1, h2, h3⟩ := h
  step as ⟨c, hc, _⟩
  refine dspan _ (fun _ s => s.val.length = n)
    _ _ _ _ (by sizes) (by sizes) (fun i _ it' c ha hi e hI => ?_) fun _ _ c e hI => by
      simp only [poly.Interp.coeffs_loop0.body, e, plain] at hI ⊢; sizes
  simp only [poly.Interp.coeffs_loop0.body, e, plain] at hI ⊢
  step; step as ⟨b, _, mb⟩
  have := h3 b mb
  refine dspec_bind' (Pₘ := fun r => r.val.length = n) ?_ fun r hr => .ret (turn_cont.2 hr)
  unfold poly.Interp.coeffs_loop0_loop0
  refine dspan _ (fun _ s => s.val.length = n)
    _ _ _ _ (by sizes) (by sizes) (fun i _ it' c ha hi e hI => ?_) fun _ _ c e hI => by
      simp only [poly.Interp.coeffs_loop0_loop0.body, e, plain] at hI ⊢; sizes
  simp only [poly.Interp.coeffs_loop0_loop0.body, e, plain] at hI ⊢
  onward
@[step] theorem butterflies_safe (a t : Slice field.Fp) (h : 0 < t.val.length) (h' : t.val.length ≤ 2 ^ 17) (ha : a.val.length ≤ 2 ^ 17) :
    poly.butterflies a t ⦃ r => r.val.length = a.val.length ⦄div := by
  unfold poly.butterflies poly.butterflies_loop0
  step as ⟨d, hd⟩; step as ⟨n, hn⟩
  refine dspan _ (fun _ s => s.val.length = a.val.length)
    _ _ _ _ (by sizes) (by sizes) (fun i _ it' x ha hi e hI => ?_) fun _ _ x e hI => by
      simp only [poly.butterflies_loop0.body, e, plain] at hI ⊢; sizes
  simp only [poly.butterflies_loop0.body, e, plain] at hI ⊢
  have b : 2 * t.val.length * (i.val + 1) ≤ a.val.length := by
    have : d.val = 2 * t.val.length := by scalar_tac
    rw [← this, Nat.mul_comm]; exact (Nat.le_div_iff_mul_le (by omega)).1 (by scalar_tac)
  rw [Nat.mul_succ] at b
  step as ⟨d', hd'⟩
  have : d'.val * i.val = 2 * t.val.length * i.val := by rw [hd']; simp
  step as ⟨st, hst⟩
  refine dspec_bind' (Pₘ := fun r => r.val.length = a.val.length) ?_ fun r hr => .ret (turn_cont.2 hr)
  unfold poly.butterflies_loop0_loop0
  refine dspan _ (fun _ s => s.val.length = a.val.length)
    _ _ _ _ (by sizes) (by sizes) (fun i _ it' x ha hi e hI => ?_) fun _ _ x e hI => by
      simp only [poly.butterflies_loop0_loop0.body, e, plain] at hI ⊢; sizes
  simp only [poly.butterflies_loop0_loop0.body, e, plain] at hI ⊢
  onward
@[step] theorem set_powers_safe (v : Fps) (x) (n : Usize) (h : n.val ≤ 2 ^ 17) : poly.set_powers v x n ⦃ r => r.val.length = n.val ⦄div := by
  unfold poly.set_powers poly.set_powers_loop alloc.vec.Vec.clear
  simp only [bind_tc_ok]
  refine dspan _ (fun k s => s.1.val.length = k)
    _ _ _ _ (by sizes) (by sizes) (fun i _ it' ⟨o, t⟩ ha hi e hI => ?_) fun _ _ ⟨o, t⟩ e hI => by
      simp only [poly.set_powers_loop.body, e, plain] at hI ⊢; sizes
  simp only [poly.set_powers_loop.body, e, plain] at hI ⊢
  onward
theorem next_reversed_safe (j n : Usize) (k : ℕ) (hn : n.val = 2 ^ k) (hj : j.val < 2 ^ k) : poly.next_reversed j n ⦃ r => r.val < 2 ^ k ⦄div := by
  unfold poly.next_reversed poly.next_reversed_loop
  step as ⟨b, hb⟩
  refine dspec_bind' (Pₘ := fun r => r.1.val < 2 ^ k ∧ r.2.val < 2 ^ k) ?_ fun r hr => .ret ?_
  · refine dloop _ (fun x => x.1.val < 2 ^ k ∧ x.2.val < 2 ^ k) _ _ ⟨hj, ?_⟩ ?_
    · have : 0 < 2 ^ k := by positivity
      dsimp only; omega
    rintro ⟨j, b⟩ ⟨h1, h2⟩
    simp only [poly.next_reversed_loop.body, lift, bind_tc_ok]
    split
    · step as ⟨c, hc⟩
      refine .ret ⟨?_, by dsimp only at h2 ⊢; omega⟩
      simpa using Nat.xor_lt_two_pow h1 h2
    · exact .ret ⟨h1, h2⟩
  · simpa using Nat.or_lt_two_pow hr.1 hr.2
theorem ntt_safe (a : Slice field.Fp) (w) (k : ℕ) (hk : k ≤ 13) (h : a.val.length = 2 ^ k) : poly.ntt a w ⦃ r => r.val.length = 2 ^ k ⦄div := by
  unfold poly.ntt; simp only [plain]
  have p : 0 < 2 ^ k := by positivity
  have q : 2 ^ k ≤ 2 ^ 13 := Nat.pow_le_pow_right two_pos hk
  have z : a.len &&& core.num.Usize.wrapping_sub a.len 1#usize = 0#usize := by
    have e : (core.num.Usize.wrapping_sub a.len 1#usize).val = 2 ^ k - 1 := by
      have : 2 ^ 32 ≤ UScalar.size .Usize := by rw [Scalar.size_eq]; cases System.Platform.numBits_eq <;> simp [*]
      rw [core.num.Usize.wrapping_sub_val_eq, show (1#usize).val = 1 from by simp, show a.len.val = 2 ^ k by simp [h],
        show 2 ^ k + (UScalar.size .Usize - 1) = 2 ^ k - 1 + UScalar.size .Usize by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [UScalar.eq_equiv, Scalar.and_low e]; simp [h]
  simp only [z, massert, if_true, bind_tc_ok]
  refine dspec_bind' (Pₘ := fun r => r.val.length = 2 ^ k) ?_ fun r hr => ?_
  · unfold poly.ntt_loop0
    refine dspan _ (fun _ s => s.1.val.length = 2 ^ k ∧ s.2.val < 2 ^ k)
      _ _ _ _ (by sizes) (by sizes) (fun i _ it' ⟨x, j⟩ ha hi e hI => ?_) fun _ _ ⟨x, j⟩ e hI => by
        simp only [poly.ntt_loop0.body, e, plain] at hI ⊢; sizes
    simp only [poly.ntt_loop0.body, e, plain] at hI ⊢
    step with next_reversed_safe j a.len k (by simp [h]) hI.2 as ⟨j1, hj⟩
    onward
  step
  unfold poly.ntt_loop1
  refine dloop _ (fun x => x.1.val.length = 2 ^ k ∧ 2 ≤ x.2.1.val) _ _ ⟨hr, le_rfl⟩ ?_
  rintro ⟨x, len, t⟩ ⟨h1, h2⟩
  simp only [poly.ntt_loop1.body, lift, bind_tc_ok, deref_eq] at *
  split
  · have : len.val ≤ 2 ^ k := by scalar_tac
    onward
  · exact .ret h1
theorem intt_safe (a : Slice field.Fp) (w) (k : ℕ) (hk : k ≤ 13) (h : a.val.length = 2 ^ k) : poly.intt a w ⦃ r => r.val.length = 2 ^ k ⦄div := by
  unfold poly.intt poly.intt_loop
  step as ⟨f⟩
  step with ntt_safe a f k hk h as ⟨b, hb⟩
  step; step; step
  refine dspan _ (fun _ s => s.val.length = 2 ^ k)
    _ _ _ _ (by sizes) (by sizes) (fun i _ it' x ha hi e hI => ?_) fun _ _ x e hI => by
      simp only [poly.intt_loop.body, e, plain] at hI ⊢; sizes
  simp only [poly.intt_loop.body, e, plain] at hI ⊢
  onward
@[step] theorem coset_evals_safe (c : Slice field.Fp) (n : Usize) (x) (hn : n.val = 8192) (h : c.val.length ≤ 8192) :
    poly.coset_evals c n x ⦃ r => r.val.length = 8192 ⦄div := by
  unfold poly.coset_evals; simp only [plain]
  step as ⟨a, ha, _⟩
  refine dspec_bind' (Pₘ := fun r => r.val.length = 8192) ?_ fun r hr => ?_
  · unfold poly.coset_evals_loop
    refine dspan _ (fun _ s => s.1.val.length = 8192)
      _ _ _ _ (by sizes) (by sizes) (fun i _ it' ⟨x, y⟩ ha hi e hI => ?_) fun _ _ ⟨x, y⟩ e hI => by
        simp only [poly.coset_evals_loop.body, e, plain] at hI ⊢; sizes
    simp only [poly.coset_evals_loop.body, e, plain] at hI ⊢
    onward
  step with root_safe n ⟨13, hn⟩ (by omega) as ⟨f⟩
  step with ntt_safe r.slice f 13 le_rfl hr as ⟨s, hs⟩
  exact .ret hs
@[step] theorem div_rem_safe (a m : Slice field.Fp) (h : 0 < m.val.length) : poly.div_rem a m ⦃ _ => True ⦄div := by
  unfold poly.div_rem
  step as ⟨dm, hd⟩
  split
  · onward
  step as ⟨r, hr⟩; step as ⟨n, hn⟩; step as ⟨q, hq, _⟩
  refine dspec_bind' (Pₘ := fun _ => True) ?_ fun r hr => by onward
  unfold poly.div_rem_loop0
  have := a.property
  refine dspan _ (fun _ s => s.1.val.length = a.val.length ∧ s.2.val.length = n.val)
    _ _ _ _ (by sizes) (by sizes) (fun i _ it' ⟨x, y⟩ ha hi e hI => ?_) fun _ _ ⟨x, y⟩ e hI => by
      simp only [poly.div_rem_loop0.body, e, plain] at hI ⊢
  simp only [poly.div_rem_loop0.body, e, plain] at hI ⊢
  step; step as ⟨j, hj⟩; step; step; step as ⟨xy, _, _, hb⟩; obtain ⟨u, back⟩ := xy; simp only [uncurry_apply_pair] at *; step as ⟨d, hd⟩
  refine dspec_bind' (Pₘ := fun r => r.val.length = a.val.length) ?_ fun r hr => .ret (turn_cont.2 ⟨hr, by simp [*]⟩)
  unfold poly.div_rem_loop0_loop0
  refine dspan _ (fun _ s => s.val.length = a.val.length)
    _ _ _ _ (by sizes) (by sizes) (fun i _ it' x ha hi e hI => ?_) fun _ _ x e hI => by
      simp only [poly.div_rem_loop0_loop0.body, e, plain] at hI ⊢; sizes
  simp only [poly.div_rem_loop0_loop0.body, e, plain] at hI ⊢
  onward
@[step] theorem eval_safe (c : Slice field.Fp) (x) : poly.eval c x ⦃ _ => True ⦄div := by
  unfold poly.eval poly.eval_loop
  refine dspan _ (fun _ _ => True)
    _ _ _ _ (by sizes) (by sizes) (fun i _ it' x ha hi e hI => ?_) fun _ _ x e hI => by
      simp only [poly.eval_loop.body, e, plain] at hI ⊢
  simp only [poly.eval_loop.body, e, plain] at hI ⊢
  onward
@[step] theorem dot_safe (a b : Slice field.Fp) (n : Usize) (h : n.val ≤ a.val.length) (h' : n.val ≤ b.val.length) : poly.dot a b n ⦃ _ => True ⦄div := by
  unfold poly.dot poly.dot_loop
  refine dspan _ (fun _ _ => True)
    _ _ _ _ (by sizes) (by sizes) (fun i _ it' x ha hi e hI => ?_) fun _ _ x e hI => by
      simp only [poly.dot_loop.body, e, plain] at hI ⊢
  simp only [poly.dot_loop.body, e, plain] at hI ⊢
  onward

/-! ## The setup -/
theorem bind_eq {α β : Type} {x : Result α} {f : α → Result β} {r} (h : (x >>= f) = ok r) : ∃ a, x = ok a ∧ f a = ok r := by
  cases x <;> simp_all
theorem ok_inj {α : Type} {a b : α} (h : ok a = ok b) : a = b := by simpa using h
theorem rows_of_basis (v : Fps) (X) (h : Holds v.val X) (hn : X.length ≤ 4096) : poly.Interp.new v ⦃ ip => Based ip X.length ⦄div := by
  unfold poly.Interp.new; simp only [plain]
  have l := h.length
  refine dspec_bind' (total (from_roots_pol v.slice X (by simpa using h) hn) fun _ h => h) ?_
  rintro m ⟨M, m1, m2, -⟩
  refine dspec_bind' (Pₘ := fun s => Mx s.1.val X.length X.length ∧ s.2.val.length = X.length ∧ ∀ w ∈ s.2.val, Canon w) ?_ ?_
  · unfold poly.Interp.new_loop0
    refine dspan _ (fun k s => Mx s.1.val k X.length ∧ s.2.val.length = k ∧ ∀ w ∈ s.2.val, Canon w)
      _ _ _ _ (by sizes) (by exact ⟨Mx.nil _, rfl, nofun⟩) (fun i _ it' ⟨b, d⟩ ha hi e hI => ?_) fun _ _ ⟨b, d⟩ e hI => by
        simp only [poly.Interp.new_loop0.body, e, plain] at hI ⊢; sizes
    simp only [poly.Interp.new_loop0.body, e, plain] at hI ⊢
    obtain ⟨h1, h2, h3⟩ := hI
    have := h1.1
    step as ⟨f, _, mf⟩
    refine dspec_bind' (total (over_root_spec m.slice f v.len M (by simpa using m1) (h.1 f mf) (by simp; omega)) fun _ h => h) ?_
    rintro q ⟨Q, _, q1, q2, -⟩
    step as ⟨g, _, mg⟩
    step with total (eval_spec q.slice g Q (by simpa using q1) (h.1 g mg)) fun _ h => h as ⟨y, cy, _⟩
    step as ⟨d', hd⟩; step as ⟨b', hb⟩
    refine .ret (turn_cont.2 ⟨hb ▸ h1.push (by have := q1.length; scalar_tac), by simp [*], fun w q => ?_⟩)
    exact (List.mem_append.1 (hd ▸ q)).elim (h3 w) fun q => List.mem_singleton.1 q ▸ cy
  rintro ⟨b, d⟩ ⟨h1, h2, h3⟩
  simp only [uncurry_apply_pair] at *
  step with total (batch_inverse_spec d.slice (Holds.of h3)) fun _ h => h.length as ⟨s, hs⟩
  refine dspec_bind' (Pₘ := fun s => Mx s.val X.length X.length) ?_ fun r hr => .ret ⟨l, hr⟩
  unfold poly.Interp.new_loop1
  have : (⟨s⟩ : Fps).val.length = X.length := h2 ▸ (by simpa using hs : s.val.length = d.slice.val.length)
  refine dspan _ (fun _ s => Mx s.val X.length X.length)
    _ _ _ _ (by sizes) (by sizes) (fun i _ it' b ha hi e hI => ?_) fun _ _ b e hI => by
      simp only [poly.Interp.new_loop1.body, e, plain] at hI ⊢; sizes
  simp only [poly.Interp.new_loop1.body, e, plain] at hI ⊢
  have := hI.1
  step as ⟨u, _, mu⟩; step as ⟨f⟩
  refine dspec_bind' (Pₘ := fun s => s.val.length = X.length) ?_ fun r hr => ?_
  · unfold poly.scaled poly.scaled_loop
    have := hI.2 u mu
    refine dspan _ (fun k s => s.val.length = k)
      _ _ _ _ (by sizes) (by sizes) (fun i _ it' o ha hi e hI => ?_) fun _ _ o e hI => by
        simp only [poly.scaled_loop.body, e, plain] at hI ⊢; sizes
    simp only [poly.scaled_loop.body, e, plain] at hI ⊢
    onward
  step as ⟨xy, _, _, hb⟩; obtain ⟨u', back⟩ := xy; simp only [uncurry_apply_pair] at *
  exact .ret (turn_cont.2 (hb _ ▸ hI.set _ hr))
theorem based_of {v ip n} (e : poly.Interp.new v = ok ip) (h : InterpIs ip n) (hn : n ≤ 4096) : Based ip n := by
  have p : ip.points = v := by
    unfold poly.Interp.new at e
    obtain ⟨_, -, e⟩ := bind_eq e; obtain ⟨_, -, e⟩ := bind_eq e; obtain ⟨_, -, e⟩ := bind_eq e
    obtain ⟨_, -, e⟩ := bind_eq e; obtain ⟨_, -, e⟩ := bind_eq e
    rw [← ok_inj e]
  have := dspec_imp_forall (rows_of_basis v _ (p ▸ h.points) (by simpa)) ip e
  rwa [List.length_map, List.length_range] at this
/-- The setup at a level, with the lengths that the prover reads. -/
structure Ready (su : proof.Setup) (L : Level) : Prop extends SetupIs su L where
  (level : L ∈ levels) (rows : Based su.frame.rows (16 + L.points)) (omega : Based su.frame.omega 16)
  (lvcs : Based su.shape.lvcs (L.nc + L.queries)) (vanish : 0 < su.frame.vanish.val.length)
@[step] theorem setup_safe (p) : proof.setup p ⦃ Good fun su => su.p = p ∧ ∃ L, Ready su L ⦄div := by
  unfold proof.setup
  step with known_spec p as ⟨b, hb⟩
  split
  swap; · exact .ret trivial
  obtain ⟨L, m, h⟩ := hb.1 ‹_›
  have s := small m
  obtain ⟨su, e, h1, h2⟩ := spec_imp_exists (setup_spec p L s h)
  rw [e, bind_tc_ok]
  unfold proof.Setup.new at e
  obtain ⟨l, -, e⟩ := bind_eq e; obtain ⟨fr, e1, e⟩ := bind_eq e; obtain ⟨_, -, e⟩ := bind_eq e; obtain ⟨sh, e2, e⟩ := bind_eq e
  obtain rfl := ok_inj e
  unfold lppc.Frame.new at e1
  obtain ⟨_, -, e1⟩ := bind_eq e1; obtain ⟨_, -, e1⟩ := bind_eq e1; obtain ⟨_, r1, e1⟩ := bind_eq e1
  obtain ⟨_, -, e1⟩ := bind_eq e1; obtain ⟨_, r2, e1⟩ := bind_eq e1
  iterate 9 obtain ⟨_, -, e1⟩ := bind_eq e1
  obtain rfl := ok_inj e1
  unfold pcs.Shape.new at e2
  iterate 8 obtain ⟨_, -, e2⟩ := bind_eq e2
  obtain ⟨_, r3, e2⟩ := bind_eq e2; obtain ⟨_, -, e2⟩ := bind_eq e2
  obtain rfl := ok_inj e2
  have := s.points; have := s.width
  refine .ret ⟨rfl, L, h2, m, based_of r1 h2.frame.rows (by omega), based_of r2 h2.frame.omega (by omega),
    based_of r3 h2.shape.lvcs (by omega), ?_⟩
  obtain ⟨x, hx, ev⟩ := h2.frame.vanish
  rw [hx.length, List.length_pos_iff]
  rintro rfl
  exact absurd (ev 0) (by rw [eval_nil]; decide +kernel)

/-! ## Trees -/
@[step] theorem above_safe (v : Slice Digest) (h) (f : Fit h) : hash.above v h ⦃ r => r.val.length = v.val.length / 2 ⦄div := by
  unfold hash.above hash.above_loop
  have := v.property
  step; step as ⟨n, hn⟩
  refine dspan _ (fun k s => s.val.length = k)
    _ _ _ _ (by sizes) (by sizes) (fun i _ it' x ha hi e hI => ?_) fun _ _ x e hI => by
      simp only [hash.above_loop.body, e, plain] at hI ⊢; sizes
  simp only [hash.above_loop.body, e, plain] at hI ⊢
  onward
/-- The first m levels of a tree over 2^13 leaves. -/
def Levels (t : List (alloc.vec.Vec Digest)) (m : ℕ) : Prop := t.length = m ∧ ∀ j (h : j < t.length), t[j].val.length = 2 ^ (13 - j)
theorem Levels.push {t m} (a : Levels t m) {w : alloc.vec.Vec Digest} (b : w.val.length = 2 ^ (13 - m)) : Levels (t ++ [w]) (m + 1) :=
  ⟨by simp [a.1], fun j hj => by
    by_cases q : j < t.length
    · rw [List.getElem_append_left q]; exact a.2 j q
    · obtain rfl : j = m := by have := a.1; simp at hj; omega
      rw [List.getElem_append_right (by omega)]; simpa using b⟩
@[step] theorem build_safe (v : alloc.vec.Vec Digest) (h) (f : Fit h) (hv : v.val.length = 8192) :
    hash.Tree.build v h ⦃ t => Levels t.levels.val 14 ⦄div := by
  unfold hash.Tree.build hash.Tree.build_loop
  have p2 : v.len.val.isPowerOfTwo := ⟨13, by simp [hv]⟩
  simp only [core.num.Usize.is_power_of_two, p2, decide_true, bind_tc_ok, massert, if_true]
  refine dspec_bind' (Pₘ := fun x => Levels x.1.val 13 ∧ x.2.val.length = 1) ?_ ?_
  · refine dloop _ (fun x => ∃ m ≤ 13, Levels x.1.val m ∧ x.2.val.length = 2 ^ (13 - m)) _ _ ⟨0, by omega, ⟨rfl, nofun⟩, hv⟩ ?_
    rintro ⟨t, w⟩ ⟨m, h1, h2, l⟩
    simp only [hash.Tree.build_loop.body, deref_eq] at *
    have := h2.1
    split
    · rename_i c
      have c : 1 < 2 ^ (13 - m) := by rw [← l]; scalar_tac
      have lt : m < 13 := by by_contra q; simp [show 13 - m = 0 by omega] at c
      have e : 2 ^ (13 - m) = 2 * 2 ^ (13 - (m + 1)) := by rw [← pow_succ']; congr 1; omega
      step as ⟨u, hu⟩; step as ⟨t', et⟩
      exact .ret ⟨m + 1, lt, et ▸ h2.push l, by simp [hu, l, e]⟩
    · rename_i c
      have c : 2 ^ (13 - m) ≤ 1 := by rw [← l]; scalar_tac
      have : 13 - m = 0 := by by_contra q; have := Nat.one_lt_two_pow q; omega
      obtain rfl : m = 13 := by omega
      exact .ret ⟨h2, l⟩
  · rintro ⟨t, w⟩ ⟨h2, h3⟩
    have := h2.1
    simp only [uncurry_apply_pair] at *
    step as ⟨t', et⟩
    exact .ret (et ▸ h2.push h3)
@[step] theorem tree_root_safe (t : hash.Tree) (h : Levels t.levels.val 14) : hash.Tree.root t ⦃ _ => True ⦄div := by
  unfold hash.Tree.root
  have := h.1
  step as ⟨i, hi⟩; step as ⟨v, hv, _⟩
  have : 0 < v.val.length := by rw [hv, h.2]; positivity
  onward

end Refine.Glaze.Safe

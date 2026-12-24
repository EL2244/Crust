import Refine.Graupel.Proof.HashSha
import Refine.Graupel.Proof.HashTables
import Refine.Mldsa.Proof.Sample
/-! # The oracles -/
noncomputable section
namespace Refine.Graupel.Hash
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust _root_.Graupel Finset
open Fips204.Keccak hiding State
open Refine.Mldsa (Took Gives)
open graupel_hash ControlFlow
/-! ## The matrix -/
theorem isMatrix_unique {m : mldsa.ring.Matrix} {A B : Vector (Vector Fips204.Rq 5) 6} (h : Refine.Mldsa.IsMatrix m A)
    (h' : Refine.Mldsa.IsMatrix m B) : A = B :=
  Vector.ext fun i hi => ((h.2.2.2.2 ⟨i, hi⟩).2.symm.trans (h'.2.2.2.2 ⟨i, hi⟩).2)
/-- The matrix that the code gives, also where ExpandA runs out of its bound. -/
def matrixAt (ρ : Key) : Mat :=
  if h : ∃ A, ∃ m, hash.matrix (arr 32#usize ρ) = .ok m ∧ IsMat m A then h.choose else 0
theorem arr_fixed {N : Usize} (a : Str N) : arr N (Rust.fixed N.val a.val) = a := by
  apply Aeneas.Std.Array.ext; apply bytes_injective; rw [bytes_arr, ofFn_fixed _ _ (by simp)]
theorem matrix_spec (ρ : Str 32#usize) : hash.matrix ρ ⦃ m => IsMat m (matrixAt (Rust.fixed 32 ρ.val)) ∧
    ∀ A ∈ Fips204.expandA Fips204.ml65 Fips204.real Refine.Mldsa.used (bytes ρ.val),
      matrixAt (Rust.fixed 32 ρ.val) = Fips204.toMat A ⦄ := by
  obtain ⟨m, e, ⟨B, hB⟩, hA⟩ := spec_imp_exists (Refine.Mldsa.expand_a_spec .MlDsa65 ρ)
  have e' : hash.matrix ρ = .ok m := e
  have h : ∃ A, ∃ m, hash.matrix (arr 32#usize (Rust.fixed 32 ρ.val)) = .ok m ∧ IsMat m A :=
    ⟨_, m, by rw [show arr 32#usize (Rust.fixed 32 ρ.val) = ρ from arr_fixed ρ, e'], B, hB, rfl⟩
  obtain ⟨m', e1, C, hC, eC⟩ := h.choose_spec
  rw [show arr 32#usize (Rust.fixed 32 ρ.val) = ρ from arr_fixed ρ, e'] at e1
  obtain rfl : m = m' := by simpa using e1
  rw [e', spec_ok, matrixAt, dif_pos h, ← eC]
  exact ⟨⟨C, hC, rfl⟩, fun A a => by rw [isMatrix_unique hC (hA A a)]⟩

/-- The table of the standard functions. -/
def table (σ : Reading) : (z : Oracle) → z.Ans
  | .H x => start (shake256 x) 256
  | .expandA ρ => matrixAt ρ
  | .halvesSk _ => 0
  | .halvesOk _ => 0
  | .coinCommit tid j r => let l := [List.ofFn tid, party j, List.ofFn r]
      (start (xof "graupel/commit-coin" l) 64, start (xof "graupel/coin-piece" l) 64)
  | .coin tid L pieces => start (xof "graupel/coin" [List.ofFn tid, numbers (support L), row (entries L), row pieces]) 64
  | .blockId coin b => start (xof "graupel/block" [List.ofFn coin, two b]) 48
  | .streams id => σ fun n => (residues id (n / 512)).getD (n % 512) 0
  | .wCommit rid a j r => let l := [List.ofFn rid, two a, party j, List.ofFn r]
      (start (xof "graupel/commit-w" l) 64, below _ _ (xof "graupel/hide-w" l))
  | .gate view j κ a => start (xof "graupel/view-mask" [List.ofFn view, party j, List.ofFn κ, two a]) 48
  | .lockMatrix rid a c tag => let v := below P (64 * 4 * 256) (xof "graupel/lock"
        ([List.ofFn rid, two a, List.ofFn c] ++ tag.elim [two 4] fun x => [two x.1, two x.2.val]))
      fun (r : Fin 64) (k : Fin 4) (i : Fin 256) => v (.ofNat _ (1024 * r + 256 * k + i)) - 384
  | .zMask rid a j uk => below _ _ (xof "graupel/mask-z" [List.ofFn rid, two a, party j, List.ofFn uk])
theorem standard (σ : Reading) : Standard σ (table σ) := fun z => by
  cases z with
  | expandA ρ =>
    obtain ⟨m, -, -, h⟩ := spec_imp_exists (matrix_spec (arr 32#usize ρ))
    rw [show Rust.fixed 32 (arr 32#usize ρ).val = ρ from fixed_arr 32#usize ρ,
      show bytes (arr 32#usize ρ).val = List.ofFn ρ from bytes_arr 32#usize ρ] at h
    exact h
  | halvesSk | halvesOk => trivial
  | _ => rfl

/-! ## The lock's matrices -/
theorem parts_number_spec (p : wire.Parts) (d : Usize) {l : List Bytes} (h : Holds p l) (hl : l.length ≤ 16)
    (hd : d.val < 2 ^ 16) : wire.Parts.number p d ⦃ q => Holds q (l ++ [two d.val]) ⦄ := by
  unfold wire.Parts.number
  step as ⟨i, ei⟩
  step as ⟨y, ey⟩
  step as ⟨s, es⟩
  have e : bytes s.val = two d.val := by
    have : i.val = d.val := by rw [ei]; simp; omega
    rw [es, to_slice_val, ey, two, ← this]; exact toLE_bytes 2 i.bv
  exact part_spec _ _ h hl e (by simp [two])
theorem ofFn_flat {α : Type} (n m : ℕ) (f : ℕ → α) :
    (List.ofFn fun r : Fin n => List.ofFn fun i : Fin m => f (m * r + i)).flatten = List.ofFn fun k : Fin (n * m) => f k := by
  rw [List.ofFn_mul]; simp only [Nat.mul_comm]
theorem ofFn_flat3 {α β : Type} (a b c s N : ℕ) (hs : s = b * c) (hN : N = a * (b * c)) (f : ℕ → α) (g : α → β) :
    ((List.ofFn fun (r : Fin a) (k : Fin b) (i : Fin c) => f (s * r + c * k + i)).flatMap fun r =>
      (List.ofFn r).flatMap fun x => List.ofFn fun i => g (x i)) = List.ofFn fun n : Fin N => g (f n) := by
  subst hs hN
  rw [← ofFn_flat a (b * c) fun n => g (f n), List.flatMap_def, List.map_ofFn]
  congr 2; funext r
  rw [← ofFn_flat b c fun n => g (f (b * c * r + n)), Function.comp, List.flatMap_def, List.map_ofFn]
  congr 2; funext k
  simp only [Function.comp, Nat.add_assoc]
theorem matrixValues_eq (g : ℕ → ZP) : matrixValues (fun r k i => g (1024 * r + 256 * k + i)) =
    List.ofFn fun n : Fin (64 * 4 * 256) => (g n).valMinAbs := by
  unfold matrixValues; exact ofFn_flat3 64 4 256 1024 _ (by norm_num) (by norm_num) g ZMod.valMinAbs
theorem centred_sub : ∀ v : ℕ, v < 769 → ((v : ZP) - 384).valMinAbs = (v : ℤ) - 384 := by decide +kernel
theorem centred_draws (N : ℕ) [NeZero N] (f : Stream) (n : ℕ) (h : n ≤ N) :
    (draws (width 769) (keepBelow 769) f n 0).map (fun x : ℕ => (x : ℤ) - 384) =
      (List.ofFn fun k : Fin N => (below P N f (.ofNat _ k) - 384).valMinAbs).take n := by
  have hl := draws_length (w := width 769) (keep := keepBelow 769) (f := f) N 0
  have hlt := draws_lt (w := width 769) (f := f) (by omega) (keepBelow_lt 769) N 0
  rw [← draws_take _ _ _ h, List.map_take]
  refine congrArg _ (List.ext_getElem (by rw [List.length_map, hl, List.length_ofFn]) fun i h1 h2 => ?_)
  have hi : i < N := by rwa [List.length_map, hl] at h1
  rw [List.getElem_map, List.getElem_ofFn, ← centred_sub _ (hlt _ (List.getElem_mem _))]
  refine congrArg (fun x : ZP => (x - 384).valMinAbs) ?_
  simp only [below, Fin.ofNat, Nat.mod_eq_of_lt hi]
  exact congrArg _ (List.getD_eq_getElem _ _ (hl.symm ▸ hi)).symm
theorem lock_values (f : Stream) (n : ℕ) (h : n ≤ 64 * 4 * 256) :
    (draws (width 769) (keepBelow 769) f n 0).map (fun x : ℕ => (x : ℤ) - 384) = (matrixValues fun r k i =>
      below P (64 * 4 * 256) f (.ofNat _ (1024 * r + 256 * k + i)) - 384).take n :=
  (centred_draws _ f n h).trans (congrArg _ (matrixValues_eq fun k => below P (64 * 4 * 256) f (.ofNat _ k) - 384).symm)

/-! ## The generator's streams -/
theorem residues_spec (id : Str 48#usize) (place : Str 3#usize) (k : ℕ)
    (h : bytes place.val = [.ofNat _ (k / 384), .ofNat _ (k / 48 % 8), .ofNat _ (k % 48)]) :
    hash.residues id place ⦃ v => nats v.val = residues (Rust.fixed 48 id.val) k ⦄ := by
  unfold hash.residues
  step as ⟨x0, h0⟩
  step as ⟨x1, h1⟩
  step as ⟨s, es⟩
  step as ⟨x2, h2⟩
  step as ⟨s', es'⟩
  step as ⟨x3, h3⟩
  step as ⟨t, ht⟩
  refine spec_mono (read_residues_spec t ht) fun v hv => ?_
  rw [hv, es, es', to_slice_val, to_slice_val, h, List.nil_append, ← sponge_eq_spongeP, ← ofFn_fixed 48 id.val (by simp),
    show bytes hash.label.GENERATOR.val = ascii "graupel/generator" by unfold hash.label.GENERATOR; decide,
    ← shake128_form]
  rfl
theorem map_range_eq {α : Type} (n : ℕ) (f : ℕ → α) : (List.range n).map f = List.ofFn fun i : Fin n => f i :=
  List.ext_getElem (by simp) fun i _ _ => by simp
theorem residues_length (id : Seed) (k : ℕ) : (residues id k).length = 512 := draws_length _ _
theorem streams_spec (σ : Reading) (id : Str 48#usize) : hash.streams id 8#usize 8#usize 48#usize ⦃ v =>
    nats v.val = vals (σ.symm (table σ (.streams (Rust.fixed 48 id.val)))) ⦄ := by
  have := usize_big
  have goal : vals (σ.symm (table σ (.streams (Rust.fixed 48 id.val)))) =
      (List.range 3072).flatMap (residues (Rust.fixed 48 id.val)) := by
    generalize Rust.fixed 48 id.val = s
    have lt (k) : ∀ v ∈ residues s k, v < 769 := draws_lt (by omega) (fun x v hv => by
      split at hv <;> cases hv; exact Nat.mod_lt _ (by omega)) _ _
    rw [table, Equiv.symm_apply_apply, vals,
      show (List.ofFn fun i : Fin (8 * 8 * 48 * 512) => (((residues s (i / 512)).getD (i % 512) 0 : ℕ) : ZP).val) = _ from
        (ofFn_flat 3072 512 fun n => (((residues s (n / 512)).getD (n % 512) 0 : ℕ) : ZP).val).symm,
      List.flatMap_def, map_range_eq]
    refine congrArg _ (congrArg _ (funext fun r => ?_))
    rw [← vals_getD (m := 769) (residues s r) (residues_length s r) (lt r), vals]
    refine congrArg _ (funext fun i => ?_)
    rw [show (512 * r.val + i.val) / 512 = r.val by omega, show (512 * r.val + i.val) % 512 = i.val by omega]
  rw [goal]
  unfold hash.streams
  step*
  unfold hash.streams_loop
  refine index_loop _ (fun k x => nats x.val = (List.range k).flatMap (residues (Rust.fixed 48 id.val))) _ _ _ _ (by simp)
    (by simp [alloc.vec.Vec.with_capacity, nats]) ?_ ?_
  · intro k it it' v hk e hv
    have lv : v.val.length = 512 * k.val := by
      rw [← nats_length, hv, flatMap_length _ 512 _ fun _ _ => residues_length _ _, List.length_range]
    have hk' : k.val < 3072 := by scalar_tac
    simp only [hash.streams_loop.body, e, bind_tc_ok]
    step as ⟨a1, e1⟩
    step as ⟨a2, e2⟩
    step as ⟨a3, e3⟩
    step as ⟨a4, e4⟩
    step as ⟨a5, e5⟩
    step as ⟨a6, e6⟩
    step as ⟨a7, e7⟩
    step as ⟨a8, e8⟩
    have ep : bytes [a3, a6, a8] = [.ofNat _ (k.val / 384), .ofNat _ (k.val / 48 % 8), .ofNat _ (k.val % 48)] := by
      simp only [bytes_cons, bytes_nil, List.cons.injEq, and_true]
      refine ⟨Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩ <;> simp [*]
    step with residues_spec id (Array.make 3#usize [a3, a6, a8]) k.val (by simpa [Array.make] using ep) as ⟨w, hw⟩
    have lw : w.val.length = 512 := by rw [← nats_length, hw, residues_length]
    have : v.val.length + w.deref.val.length ≤ Usize.max := by simp only [alloc.vec.Vec.deref, Slice.from_val]; omega
    step with extend_spec' core.clone.CloneU16 (fun _ => rfl) as ⟨v', hv'⟩
    refine ⟨_, rfl, ?_⟩
    rw [hv', nats_append, hv, List.range_succ, List.flatMap_append, List.flatMap_singleton, ← hw]
    simp [alloc.vec.Vec.deref]
  · intro it it' v e hv
    simp only [hash.streams_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hv, show i4.val = 3072 by scalar_tac]⟩

theorem oracles (σ : Reading) : Oracles own σ (table σ) where
  h x := by
    show hash.h x ⦃ _ ⦄
    unfold hash.h
    step as ⟨x0, h0⟩
    step as ⟨x1, h1⟩
    step as ⟨t, ht⟩
    refine spec_mono (bytes_spec _ _ ht) fun a ha => ?_
    rw [Are, ha, List.nil_append, ← sponge_eq_spongeP, ← shake256_form]; rfl
  matrix ρ := spec_mono (matrix_spec ρ) fun m hm => hm.1
  commit_coin tid i r j o hi hr := by
    show hash.commit_coin tid i r ⦃ _ ⦄
    unfold hash.commit_coin
    step with new_spec as ⟨p0, h0⟩
    step as ⟨s1, e1⟩
    step with with_spec _ _ h0 (by simp) (show bytes s1.val = _ by rw [e1, to_slice_val, dig_bytes]) (by simp) as ⟨p1, h1⟩
    step as ⟨c2, ec2⟩
    step with party_spec _ _ _ ec2 hi as ⟨a2, n2⟩
    step as ⟨s2, e2⟩
    step with with_spec _ _ h1 (by simp) (show bytes s2.val = _ by rw [e2, to_slice_val, n2]) (by simp [party, two]) as ⟨p2, h2⟩
    step with with_spec _ _ h2 (by simp) hr (by simp) as ⟨p3, h3⟩
    step with cshake_spec hash.label.COMMIT_COIN _ "graupel/commit-coin" h3 (by unfold hash.label.COMMIT_COIN; decide) (by decide) as ⟨t, ht⟩
    exact spec_mono (bytes_spec _ _ ht) fun a ha => fixed_eq ha
  coin_piece tid i r j o hi hr := by
    show hash.coin_piece tid i r ⦃ _ ⦄
    unfold hash.coin_piece
    step with new_spec as ⟨p0, h0⟩
    step as ⟨s1, e1⟩
    step with with_spec _ _ h0 (by simp) (show bytes s1.val = _ by rw [e1, to_slice_val, dig_bytes]) (by simp) as ⟨p1, h1⟩
    step as ⟨c2, ec2⟩
    step with party_spec _ _ _ ec2 hi as ⟨a2, n2⟩
    step as ⟨s2, e2⟩
    step with with_spec _ _ h1 (by simp) (show bytes s2.val = _ by rw [e2, to_slice_val, n2]) (by simp [party, two]) as ⟨p2, h2⟩
    step with with_spec _ _ h2 (by simp) hr (by simp) as ⟨p3, h3⟩
    step with cshake_spec hash.label.COIN_PIECE _ "graupel/coin-piece" h3 (by unfold hash.label.COIN_PIECE; decide) (by decide) as ⟨t, ht⟩
    exact spec_mono (bytes_spec _ _ ht) fun a ha => fixed_eq ha
  coin tid s c y L pieces g1 g2 g3 hp := by
    show hash.coin tid s c y ⦃ _ ⦄
    unfold hash.coin
    step with new_spec as ⟨p0, h0⟩
    step as ⟨s1, e1⟩
    step with with_spec _ _ h0 (by simp) (show bytes s1.val = _ by rw [e1, to_slice_val, dig_bytes]) (by simp) as ⟨p1, h1⟩
    step with with_spec _ _ h1 (by simp) g1 ((numbers_le _).trans (by norm_num)) as ⟨p2, h2⟩
    step with with_spec _ _ h2 (by simp) g2 ((row_entries_le _).trans (by norm_num)) as ⟨p3, h3⟩
    step with with_spec _ _ h3 (by simp) g3 (by rw [row_length]; omega) as ⟨p4, h4⟩
    step with cshake_spec hash.label.COIN _ "graupel/coin" h4 (by unfold hash.label.COIN; decide) (by decide) as ⟨t, ht⟩
    exact spec_mono (bytes_spec _ _ ht) fun a ha => fixed_eq ha
  block_id c j b hj := by
    show hash.block_id c j ⦃ _ ⦄
    unfold hash.block_id
    step with new_spec as ⟨p0, h0⟩
    step as ⟨s1, e1⟩
    step with with_spec _ _ h0 (by simp) (show bytes s1.val = _ by rw [e1, to_slice_val, dig_bytes]) (by simp) as ⟨p1, h1⟩
    step with number_spec _ (hj.trans_lt (b.2.trans (by norm_num))) as ⟨a2, n2⟩
    step as ⟨s2, e2⟩
    step with with_spec _ _ h1 (by simp) (show bytes s2.val = _ by rw [e2, to_slice_val, n2, hj]) (by simp [two]) as ⟨p2, h2⟩
    step with cshake_spec hash.label.BLOCK _ "graupel/block" h2 (by unfold hash.label.BLOCK; decide) (by decide) as ⟨t, ht⟩
    exact bytes_spec _ _ ht
  streams id := streams_spec σ id
  commit_w rid n i r a j o hn hi hr := by
    show hash.commit_w rid n i r ⦃ _ ⦄
    unfold hash.commit_w
    step with new_spec as ⟨p0, h0⟩
    step as ⟨s1, e1⟩
    step with with_spec _ _ h0 (by simp) (show bytes s1.val = _ by rw [e1, to_slice_val, dig_bytes]) (by simp) as ⟨p1, h1⟩
    step with number_spec _ (hn.trans_lt (a.2.trans (by norm_num))) as ⟨a2, n2⟩
    step as ⟨s2, e2⟩
    step with with_spec _ _ h1 (by simp) (show bytes s2.val = _ by rw [e2, to_slice_val, n2, hn]) (by simp [two]) as ⟨p2, h2⟩
    step as ⟨c3, ec3⟩
    step with party_spec _ _ _ ec3 hi as ⟨a3, n3⟩
    step as ⟨s3, e3⟩
    step with with_spec _ _ h2 (by simp) (show bytes s3.val = _ by rw [e3, to_slice_val, n3]) (by simp [party, two]) as ⟨p3, h3⟩
    step with with_spec _ _ h3 (by simp) hr (by simp) as ⟨p4, h4⟩
    step with cshake_spec hash.label.COMMIT_W _ "graupel/commit-w" h4 (by unfold hash.label.COMMIT_W; decide) (by decide) as ⟨t, ht⟩
    step with bytes_spec _ _ ht as ⟨d, hd⟩
    step with cshake_spec hash.label.HIDE_W _ "graupel/hide-w" h4 (by unfold hash.label.HIDE_W; decide) (by decide) as ⟨u, hu⟩
    step as ⟨m, hm⟩
    have em : m.val = 2 ^ 14 := by rw [hm]; simp [U64.size, U64.numBits]
    step with below_spec _ _ _ hu (show 2 ≤ m.val by omega) as ⟨z, hz⟩
    exact ⟨fixed_eq hd, by rw [hz, em]; exact (vals_below (2 ^ 14) (6 * 256) _).symm⟩
  view_mask view i k n j κ a hi hk hn := by
    show hash.view_mask view i k n ⦃ _ ⦄
    unfold hash.view_mask
    step with new_spec as ⟨p0, h0⟩
    step as ⟨s1, e1⟩
    step with with_spec _ _ h0 (by simp) (show bytes s1.val = _ by rw [e1, to_slice_val, dig_bytes]) (by simp) as ⟨p1, h1⟩
    step as ⟨c2, ec2⟩
    step with party_spec _ _ _ ec2 hi as ⟨a2, n2⟩
    step as ⟨s2, e2⟩
    step with with_spec _ _ h1 (by simp) (show bytes s2.val = _ by rw [e2, to_slice_val, n2]) (by simp [party, two]) as ⟨p2, h2⟩
    step with with_spec _ _ h2 (by simp) hk (by simp) as ⟨p3, h3⟩
    step with number_spec _ (hn.trans_lt (a.2.trans (by norm_num))) as ⟨a4, n4⟩
    step as ⟨s4, e4⟩
    step with with_spec _ _ h3 (by simp) (show bytes s4.val = _ by rw [e4, to_slice_val, n4, hn]) (by simp [two]) as ⟨p4, h4⟩
    step with cshake_spec hash.label.VIEW_MASK _ "graupel/view-mask" h4 (by unfold hash.label.VIEW_MASK; decide) (by decide) as ⟨t, ht⟩
    exact bytes_spec _ _ ht
  lock_matrix rid n c k digit count a ct tag hn hc hk hd hcount := by
    show hash.lock_matrix rid n c k digit count ⦃ _ ⦄
    unfold hash.lock_matrix
    step with new_spec as ⟨p0, h0⟩
    step as ⟨s1, e1⟩
    step with with_spec _ _ h0 (by simp) (show bytes s1.val = _ by rw [e1, to_slice_val, dig_bytes]) (by simp) as ⟨p1, h1⟩
    step with number_spec _ (hn.trans_lt (a.2.trans (by norm_num))) as ⟨a2, n2⟩
    step as ⟨s2, e2⟩
    step with with_spec _ _ h1 (by simp) (show bytes s2.val = _ by rw [e2, to_slice_val, n2, hn]) (by simp [two]) as ⟨p2, h2⟩
    step with with_spec _ _ h2 (by simp) hc (by simp) as ⟨p3, h3⟩
    step with number_spec _ (hk.trans_lt (by cases tag <;> simp only [Option.elim] <;> omega)) as ⟨a4, n4⟩
    step as ⟨s4, e4⟩
    step with with_spec _ _ h3 (by simp) (show bytes s4.val = _ by rw [e4, to_slice_val, n4, hk]) (by simp [two]) as ⟨p4, h4⟩
    rcases digit with _ | d <;> rcases tag with _ | x <;> simp only [Option.map, reduceCtorEq, Option.some.injEq] at hd
    · simp only [bind_tc_ok]
      step with cshake_spec hash.label.LOCK _ "graupel/lock" h4 (by unfold hash.label.LOCK; decide) (by decide) as ⟨t, ht⟩
      refine spec_mono (below_spec _ _ _ ht (by simp)) fun v hv => ?_
      rw [hv]; exact lock_values _ _ hcount
    · step with parts_number_spec _ d h4 (by simp) (hd.trans_lt ((ZMod.val_lt _).trans (by norm_num))) as ⟨q, hq⟩
      step with cshake_spec hash.label.LOCK _ "graupel/lock" hq (by unfold hash.label.LOCK; decide) (by decide) as ⟨t, ht⟩
      refine spec_mono (below_spec _ _ _ ht (by simp)) fun v hv => ?_
      rw [hv, hd]; exact lock_values _ _ hcount
  mask_z rid n i k m a j uk hn hi hk hm := by
    show hash.mask_z rid n i k m ⦃ _ ⦄
    unfold hash.mask_z
    step with new_spec as ⟨p0, h0⟩
    step as ⟨s1, e1⟩
    step with with_spec _ _ h0 (by simp) (show bytes s1.val = _ by rw [e1, to_slice_val, dig_bytes]) (by simp) as ⟨p1, h1⟩
    step with number_spec _ (hn.trans_lt (a.2.trans (by norm_num))) as ⟨a2, n2⟩
    step as ⟨s2, e2⟩
    step with with_spec _ _ h1 (by simp) (show bytes s2.val = _ by rw [e2, to_slice_val, n2, hn]) (by simp [two]) as ⟨p2, h2⟩
    step as ⟨c3, ec3⟩
    step with party_spec _ _ _ ec3 hi as ⟨a3, n3⟩
    step as ⟨s3, e3⟩
    step with with_spec _ _ h2 (by simp) (show bytes s3.val = _ by rw [e3, to_slice_val, n3]) (by simp [party, two]) as ⟨p3, h3⟩
    step with with_spec _ _ h3 (by simp) hk (by simp) as ⟨p4, h4⟩
    step with cshake_spec hash.label.MASK_Z _ "graupel/mask-z" h4 (by unfold hash.label.MASK_Z; decide) (by decide) as ⟨t, ht⟩
    refine spec_mono (below_spec _ _ _ ht (by rw [hm]; decide)) fun v hv => ?_
    rw [hv, hm]; exact (vals_below (2 ^ 8 * q) (5 * 256) _).symm
end Refine.Graupel.Hash

import Refine.Nilas.Statement.Bodies
import Refine.Nilas.Statement
import Refine.Mldsa.Proof.Keccak
import Refine.Mldsa.Proof.Sample
import Refine.Mldsa.Proof.Keys
import Refine.Mldsa.Proof.Sign
import Refine.Mldsa.Proof.Verify
import Refine.Mldsa.Proof.Listed
import Rust.Std.Spec
/-! # Proofs of what the crate's hashes compute -/
noncomputable section
namespace Refine.Nilas
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust Fips204 Fips204.Keccak Refine.Mldsa

@[step] theorem h_body (x : Slice U8) :
    nilas_hash.hash.h x ⦃ o => fixed 256 o.val = fun i => real.H (bytes x.val) i.val ⦄ := by
  unfold nilas_hash.hash.h
  step*
  have hs1 : s1.val.length = 256 := by rw [s1_post]; exact (Array.repeat 256#usize 0#u8).property
  have hl : s2.val.length = (256#usize).val := by rw [__post, hs1]; rfl
  rw [to_slice_mut_back_post, Array.from_slice_val _ _ hl]
  funext i
  show (bytes s2.val).getD i 0 = _
  rw [__post1, hs1, List.nil_append, Mldsa.read, shake256_eq, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [i.isLt]

@[step] theorem g_body (l x : Slice U8) (n : Usize) (hl : l.val ≠ []) (hl' : l.val.length < 2 ^ 61) :
    nilas_hash.hash.g l x n ⦃ v => bytes v.val = first (cshake256 (bytes l.val) (bytes x.val)) n.val ⦄ := by
  unfold nilas_hash.hash.g
  step*
  simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok, Std.uncurry_apply_pair]
  step*
  show bytes s2.val = _
  have ho : out.slice.val.length = n.val := by rw [← out_post1]; rfl
  rw [__post1, ho, Mldsa.read, labelled_eq _ _ (by simpa [bytes] using hl), first]
  simp only [Nat.zero_add]

@[step] theorem matrix_body (ρ : Std.Array U8 32#usize) : nilas_hash.hash.matrix ρ ⦃ m => (∃ A, IsMat m A) ∧
    ∀ A ∈ expandA ml65 real Refine.Mldsa.used (bytes ρ.val), IsMat m (toMat A) ⦄ := by
  unfold nilas_hash.hash.matrix
  have e : nilas_hash.suite.SET = mldsa.params.Set.MlDsa65 := by unfold nilas_hash.suite.SET; rfl
  rw [e]
  refine spec_mono (expand_a_spec _ ρ) fun m ⟨⟨B, hB⟩, h⟩ =>
    ⟨⟨toMat B, B, hB, fun _ _ _ => rfl⟩, fun A hA => ⟨A, h A hA, fun _ _ _ => rfl⟩⟩

@[step] theorem keygen_body (s : mldsa.params.Set) (seed : Std.Array U8 32#usize) : nilas_hash.ext.keygen s seed ⦃ r =>
    r.map (fun k => (bytes k.1.val, bytes k.2.val)) = screened (par s) (keyGen (par s) real Refine.Mldsa.used (bytes seed.val)) ⦄ := by
  unfold nilas_hash.ext.keygen
  step*
  simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
  apply WP.spec_bind (keygen_spec s seed _ _)
  rintro ⟨b, pk', sk'⟩ ⟨h1, h2, h3⟩
  have lp : (public.slice.val).length = (par s).pkLen := by rw [← i_post, ← public_post1]; rfl
  have ls : (secret.slice.val).length = (par s).skLen := by rw [← i1_post, ← secret_post1]; rfl
  cases b
  · have : (keyGen (par s) real Mldsa.used (bytes seed.val)) = none := by
      simpa [lp, ls] using h1
    simp only
    exact (WP.spec_ok _).2 (by rw [this]; rfl)
  · refine WP.spec_bind (filled_spec s _) fun f hf => ?_
    rw [show ∀ v : alloc.vec.Vec U8, v.deref.val = v.val from fun _ => by simp [alloc.vec.Vec.deref]] at hf
    subst hf
    rw [h3 rfl, screened, Option.filter_some]
    split
    · next c => exact (WP.spec_ok _).2 (Eq.symm (if_pos (by exact c)))
    · next c => exact (WP.spec_ok _).2 (Eq.symm (if_neg (by exact c)))

@[step] theorem sign_body (s : mldsa.params.Set) (sk ctx M : Slice U8) (rnd : Std.Array U8 32#usize) :
    nilas_hash.ext.sign s sk ctx M rnd ⦃ r => r.map (fun σ => bytes σ.val) = if sk.val.length = (par s).skLen then
      (Fips204.sign (par s) real Refine.Mldsa.used (bytes sk.val) (bytes M.val) (bytes ctx.val) (bytes rnd.val)).join
    else none ⦄ := by
  unfold nilas_hash.ext.sign
  step*
  simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
  apply WP.spec_bind (sign_spec s sk ctx M rnd _)
  rintro ⟨b, σ⟩ ⟨h1, h2, h3⟩
  have lg : (sig.slice.val).length = (par s).sigLen := by rw [← i_post, ← sig_post1]; rfl
  cases b
  · simp only
    refine (WP.spec_ok _).2 ?_
    by_cases c : sk.val.length = (par s).skLen
    · rw [if_pos c]
      have : ¬ (sign (par s) real Mldsa.used (bytes sk.val) (bytes M.val) (bytes ctx.val) (bytes rnd.val)).join.isSome := by
        simpa [c, lg] using h1
      exact (Option.not_isSome_iff_eq_none.1 this).symm
    · rw [if_neg c]; rfl
  · simp only
    refine (WP.spec_ok _).2 ?_
    have c : sk.val.length = (par s).skLen := (h1.1 rfl).1
    rw [if_pos c, h3 rfl]; rfl

@[step] theorem verify_body (s : mldsa.params.Set) (pk ctx M σ : Slice U8) : nilas_hash.ext.verify s pk ctx M σ ⦃ b =>
    b = true ↔ Filled (par s) (bytes pk.val) ∧
      Fips204.verify (par s) real Refine.Mldsa.used (bytes pk.val) (bytes M.val) (bytes σ.val) (bytes ctx.val) = some (some true) ⦄ := by
  unfold nilas_hash.ext.verify
  step as ⟨f, hf⟩
  split
  · next c => exact spec_mono (verify_spec s pk ctx M σ) fun b h => h.trans (and_iff_right (of_decide_eq_true (hf ▸ c))).symm
  · next c => exact (spec_ok _).2 (iff_of_false nofun fun h => c (hf.trans (decide_eq_true h.1)))
theorem stock_body (pk ctx M σ : Slice U8) : nilas_hash.ext.verify_stock pk ctx M σ ⦃ b => b = true ↔
    Fips204.verify ml65 real Refine.Mldsa.used (bytes pk.val) (bytes M.val) (bytes σ.val) (bytes ctx.val) = some (some true) ⦄ := by
  unfold nilas_hash.ext.verify_stock nilas_hash.suite.SET
  exact verify_spec .MlDsa65 pk ctx M σ
theorem screened_some {p k x} : screened p k = some x ↔ k = some x ∧ Filled p x.1 := by
  rw [screened, Option.filter_eq_some_iff, decide_eq_true_iff]
theorem setNo_ne (s : mldsa.params.Set) : setNo s ≠ 0 := by cases s <;> decide

/-! ## Rejection from a stream -/
open Refine.Mldsa.Sample in
theorem keep_body (x : ℕ → Fin 256) (t : ℕ) (a : Poly) (j : Usize) (block : Std.Array U8 168#usize)
    (hb : ∀ k < 168, (block.val[k]!).val = (x (3 * t + k)).val) (h : Holds x t a j.val) :
    nilas_hash.hash.keep_below_q a j block ⦃ r => Holds x (t + 56) r.2 r.1.val ⦄ := by
  unfold nilas_hash.hash.keep_below_q nilas_hash.hash.keep_below_q_loop
  refine range_loop _ 56 (fun u s => Holds x (t + u) s.1 s.2.val) _ _ _ rfl (by simp) (by exact h) ?_ ?_
  · rintro i it it' ⟨a, j⟩ hi e ⟨hj, hr, hv⟩
    dsimp only at hj hr hv ⊢
    simp only [nilas_hash.hash.keep_below_q_loop.body, e, bind_tc_ok, ct.open]
    step as ⟨i0, h0⟩
    step with read_spec as ⟨y0, e0⟩
    step as ⟨w0, c0⟩
    step as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    step with read_spec as ⟨y1, e1⟩
    step as ⟨w1, c1⟩
    have b0 : w0.val = (x (3 * (t + i.val))).val := by
      rw [show 3 * (t + i.val) = 3 * t + i0.val by omega, ← hb _ (by omega), ← e0, c0]; scalar_tac
    have b1 : w1.val = (x (3 * (t + i.val) + 1)).val := by
      rw [show 3 * (t + i.val) + 1 = 3 * t + i4.val by omega, ← hb _ (by omega), ← e1, c1]; scalar_tac
    have l0 := (x (3 * (t + i.val))).isLt
    have l1 := (x (3 * (t + i.val) + 1)).isLt
    clear c0 c1 e0 e1
    step as ⟨i7, h7, _⟩
    step as ⟨i8, h8, _⟩
    step as ⟨i9, h9⟩
    step as ⟨i10, h10⟩
    step with read_spec as ⟨y2, e2⟩
    step as ⟨w2, c2⟩
    have b2 : w2.val = (x (3 * (t + i.val) + 2)).val := by
      rw [show 3 * (t + i.val) + 2 = 3 * t + i10.val by omega, ← hb _ (by omega), ← e2, c2]; scalar_tac
    clear c2 e2
    step as ⟨i13, h13, _⟩
    step as ⟨i14, h14, _⟩
    step as ⟨z, hz, _⟩
    have ez : z.val = Fips204.candidate x (t + i.val) := by
      have sz : U32.size = 2 ^ 32 := by simp [U32.size, U32.numBits]
      have v13 : i13.val = w2.val % 2 ^ 7 := h13.trans (Rust.Scalar.and_low (k := 7) rfl)
      have v7 : i7.val = w1.val * 2 ^ 8 := by rw [h7, sz, Nat.shiftLeft_eq]; omega
      have v14 : i14.val = i13.val * 2 ^ 16 := by rw [h14, sz, Nat.shiftLeft_eq]; omega
      have v8 : i8.val = w0.val + w1.val * 2 ^ 8 := h8.trans (Rust.Scalar.or_high (by omega) v7)
      rw [hz, Rust.Scalar.or_high (k := 16) (by omega) v14, Fips204.candidate]; omega
    have hq : mldsa.ring.Q.val = q := by unfold mldsa.ring.Q; rfl
    have ks := kept_succ x (t + i.val)
    rw [← ez] at ks
    split
    · rename_i d
      have d' : z.val < q := hq ▸ of_decide_eq_true d
      rw [if_pos d'] at ks
      split
      · rename_i c
        have c' : j.val < 256 := c
        step as ⟨a1, ha⟩
        step as ⟨j1, hj1⟩
        refine ⟨_, rfl, by rw [← Nat.add_assoc, ks, List.length_append, List.length_singleton]; dsimp only; omega,
          ha ▸ hr.set j z c' d', fun k hk => ?_⟩
        dsimp only at hk ⊢
        rw [ha, set_get _ _ _ _ c', ← Nat.add_assoc, ks]
        split_ifs with g
        · rw [List.getD_append_right _ _ _ _ (by omega), show k - (kept x (t + i.val)).length = 0 by omega]; rfl
        · rcases Nat.lt_or_gt_of_ne g with g | g
          · rw [List.getD_append _ _ _ _ (by omega)]; exact hv k hk
          · rw [hv k hk, List.getD_eq_default (kept x (t + i.val)) 0 (by omega),
              List.getD_eq_default (kept x (t + i.val) ++ [z.val]) 0 (by simp; omega)]
      · rename_i c
        have c' : ¬ j.val < 256 := c
        refine (WP.spec_ok _).2 ⟨_, rfl, by rw [← Nat.add_assoc, ks, List.length_append]; dsimp only; omega, hr, fun k hk => ?_⟩
        dsimp only at hk ⊢
        rw [← Nat.add_assoc, ks, List.getD_append _ _ _ _ (by omega)]; exact hv k hk
    · rename_i d
      have d' : ¬ z.val < q := fun w => d (decide_eq_true (show z.val < mldsa.ring.Q.val from hq ▸ w))
      rw [if_neg d', List.append_nil] at ks
      exact (WP.spec_ok _).2 ⟨_, rfl, by unfold Holds; rw [← Nat.add_assoc, ks]; exact ⟨hj, hr, hv⟩⟩
  · rintro it ⟨a, j⟩ e h
    simp only [nilas_hash.hash.keep_below_q_loop.body, e, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, h⟩

theorem gathered_eq (f : ℕ → Fin 256) (i k : ℕ) : gathered f i k = (kept (fun j => f (i + j)) (56 * k)).map Nat.cast :=
  kept_eq (fun j => f (i + j)) (56 * k)
theorem blocks_eq {f : ℕ → Fin 256} {i m : ℕ} (h6 : m ≤ 6) (he : 256 ≤ (gathered f i m).length ∨ m = 6)
    (hu : ∀ u < m, (gathered f i u).length < 256) : blocks f i = m := by
  unfold blocks
  rcases e : (List.range 6).find? fun k => decide (256 ≤ (gathered f i k).length) with _ | k
  · have := fun c => List.find?_eq_none.1 e m (List.mem_range.2 c)
    simp only [decide_eq_true_eq] at this
    show 6 = m
    omega
  · obtain ⟨h1, h2, h3⟩ := List.find?_range_eq_some.1 e
    have a := hu k
    have b := h3 m
    simp only [decide_eq_true_eq, List.mem_range, Bool.not_eq_true', decide_eq_false_iff_not] at h1 h2 b
    show k = m
    omega

open Refine.Mldsa.Sample in
theorem uniform_body {f i} (s : mldsa.keccak.Stream) (h : Gives s f i) : nilas_hash.hash.uniform s ⦃ r =>
    (∀ k < 256, (r.1.val[k]!).val < q ∧ ((r.1.val[k]!).val : Fq) = (gathered f i (blocks f i)).getD k 0) ∧
      Gives r.2 f (i + 168 * blocks f i) ⦄ := by
  have len : ∀ k, (gathered f i k).length = (kept (fun j => f (i + j)) (56 * k)).length := fun k => by
    rw [gathered_eq, List.length_map]
  unfold nilas_hash.hash.uniform nilas_hash.hash.uniform_loop
  refine range_loop _ 6 (fun u (p : mldsa.keccak.Stream × Poly × Std.Array U8 168#usize × Usize) => ∃ m ≤ u,
    Gives p.1 f (i + 168 * m) ∧ Holds (fun j => f (i + j)) (56 * m) p.2.1 p.2.2.2.val ∧ (p.2.2.2.val = 256 ∨ m = u) ∧
    ∀ v < m, (gathered f i v).length < 256) _ _ _ rfl (by simp)
    ⟨0, le_rfl, h, ⟨rfl, fun k hk => by rw [repeat_get (n := 256#usize) _ hk]; decide,
      fun k hk => by rw [repeat_get (n := 256#usize) _ hk]; simp [kept]⟩, .inr rfl, fun u hu => absurd hu (Nat.not_lt_zero u)⟩
    ?_ ?_
  · rintro u it it' ⟨s, a, block, j⟩ hu e ⟨m, hm, hg, hh, hc, hv⟩
    dsimp only at hg hh hc ⊢
    simp only [nilas_hash.hash.uniform_loop.body, e, bind_tc_ok]
    split
    · rename_i c
      have c' : j.val < 256 := c
      step as ⟨s0, back, hs0, hback⟩
      step as ⟨st, s1, hl, hr, hg1⟩
      have l0 : s0.val.length = 168 := by rw [hs0]; exact block.property
      have hb : ∀ k < 168, ((back s1).val[k]!).val = (f (i + (3 * (56 * m) + k))).val := fun k hk => by
        rw [hback, Array.from_slice_val _ _ (by rw [hl, l0]; rfl), read_get hr (l0 ▸ hk)]; congr 2; omega
      step with keep_body (fun j => f (i + j)) (56 * m) a j (back s1) hb hh as ⟨j1, a1, h1⟩
      rw [l0] at hg1
      refine ⟨_, rfl, m + 1, by omega, by rw [show i + 168 * (m + 1) = i + 168 * m + 168 by omega]; exact hg1,
        by rw [show 56 * (m + 1) = 56 * m + 56 by omega]; exact h1, .inr (by omega), fun v hv' => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hv' with hv' | rfl
      · exact hv v hv'
      · have := hh.1; rw [len]; omega
    · rename_i c
      have c' : ¬ j.val < 256 := c
      exact (WP.spec_ok _).2 ⟨_, rfl, m, by omega, hg, hh, .inl (by have := hh.1; dsimp only; omega), hv⟩
  · rintro it ⟨s, a, block, j⟩ e ⟨m, hm, hg, hh, hc, hv⟩
    dsimp only at hg hh hc ⊢
    simp only [nilas_hash.hash.uniform_loop.body, e, bind_tc_ok]
    rw [blocks_eq hm (by have := hh.1; rw [len]; omega) hv]
    refine (WP.spec_ok _).2 ⟨_, rfl, fun k hk => ⟨hh.2.1 k hk, ?_⟩, hg⟩
    rw [hh.2.2 k hk, gathered_eq, show (0 : Fq) = ((0 : ℕ) : Fq) from Nat.cast_zero.symm, List.getD_map]

theorem g_mod_q_body (l x : Slice U8) (hl : l.val ≠ []) (hl' : l.val.length < 2 ^ 61) :
    nilas_hash.hash.g_mod_q l x ⦃ r => Rust.fixed 64 r.1.val = (padOfStream (cshake256 (bytes l.val) (bytes x.val))).1 ∧
      Within q 6 r.2.val ∧ modQ 6 r.2.val = (padOfStream (cshake256 (bytes l.val) (bytes x.val))).2 ⦄ := by
  unfold nilas_hash.hash.g_mod_q
  step as ⟨x0, h0⟩
  step as ⟨x1, h1⟩
  step as ⟨s, hs⟩
  rw [labelled_eq _ _ (by simpa [bytes] using hl)] at hs
  generalize cshake256 (bytes l.val) (bytes x.val) = f at hs ⊢
  step as ⟨s0, back, hs0, hback⟩
  step as ⟨s1, y, hy, hr, hg⟩
  have l0 : s0.val.length = 64 := by rw [hs0]; exact (Array.repeat 64#usize 0#u8).property
  rw [l0] at hy hr hg
  have hK : nilas_hash.suite.K.val = 6 := by unfold nilas_hash.suite.K; rfl
  refine WP.spec_bind (Pₘ := fun pad => ∀ j < 6, ∀ k < 256, ((pad.val[j]!).val[k]!).val < q ∧
    (((pad.val[j]!).val[k]!).val : Fq) = (gathered f (starts f j) (blocks f (starts f j))).getD k 0) ?_ fun pad hp => (WP.spec_ok _).2 ⟨?_, ?_, ?_⟩
  · unfold nilas_hash.hash.g_mod_q_loop
    refine range_loop _ 6 (fun u (p : mldsa.keccak.Stream × Std.Array (Std.Array U32 256#usize) 6#usize) =>
      Gives p.1 f (starts f u) ∧ ∀ j < u, ∀ k < 256, ((p.2.val[j]!).val[k]!).val < q ∧
        (((p.2.val[j]!).val[k]!).val : Fq) = (gathered f (starts f j) (blocks f (starts f j))).getD k 0) _ _ _ hK (by simp)
      ⟨hg, fun j hj => absurd hj (Nat.not_lt_zero j)⟩ ?_ ?_
    · rintro i it it' ⟨st, pad⟩ hi e ⟨g1, g2⟩
      simp only [nilas_hash.hash.g_mod_q_loop.body, e, bind_tc_ok]
      step with uniform_body st g1 as ⟨a, st', u1, u2⟩
      step as ⟨p1, hp1⟩
      refine ⟨_, rfl, u2, fun j hj => ?_⟩
      dsimp only
      rw [hp1, set_get _ _ _ _ hi]
      split_ifs with c
      · subst c; exact u1
      · exact g2 j (by omega)
    · rintro it ⟨st, pad⟩ e ⟨-, g2⟩
      simp only [nilas_hash.hash.g_mod_q_loop.body, e, bind_tc_ok]
      exact (WP.spec_ok _).2 ⟨_, rfl, g2⟩
  · show fix 64 (bytes (back y).val) = fix 64 (first f 64)
    rw [hback, Array.from_slice_val _ _ (by rw [hy]; rfl), hr, Mldsa.read, first]
    simp only [Nat.zero_add]
  · exact fun i hi => (hp (i / 256) (by omega) (i % 256) (by omega)).1
  · funext i
    exact (hp (i.val / 256) (by have := i.isLt; omega) (i.val % 256) (by omega)).2

theorem bodies : Bodies := ⟨h_body, fun l x n h => g_body l x n h.1 (by have := h.2; omega),
  fun l x h => g_mod_q_body l x h.1 (by have := h.2; omega), matrix_body, keygen_body, sign_body, verify_body, stock_body⟩

/-! ## The bodies meet Runs -/
def setOf (n : ℕ) : mldsa.params.Set := if n = 44 then .MlDsa44 else if n = 65 then .MlDsa65 else .MlDsa87
theorem setOf_setNo (s : mldsa.params.Set) : setOf (setNo s) = s := by cases s <;> rfl
theorem ofFn_fixed32 (a : Std.Array U8 32#usize) : List.ofFn (Rust.fixed 32 a.val) = bytes a.val :=
  ofFn_fix _ _ (by rw [bytes_length]; exact a.property)
theorem array_eq {a b : Std.Array U8 32#usize} (h : Rust.fixed 32 a.val = Rust.fixed 32 b.val) : a = b := by
  have e : bytes a.val = bytes b.val := by rw [← ofFn_fixed32, ← ofFn_fixed32, h]
  have : a.val = b.val := List.map_injective_iff.2 (fun x y c => UScalar.eq_of_val_eq (congrArg Fin.val c)) e
  exact Std.Array.ext a b this
theorem formatted_eq (ctx M : Bytes) :
    integerToBytes 0 1 ++ integerToBytes ctx.length 1 ++ ctx ++ M = Nilas.formatted ctx M := by
  simp only [integerToBytes_one]; rfl

open Classical in
/-- The standards' functions, with the matrix of the body where ExpandA does not end. -/
def standardOracles (domain : Fin 32 → Fin 256) : Oracles where
  g := cshake256
  gq l x := padOfStream (cshake256 l x)
  h x i := real.H x i.val
  mat ρ := match expandA ml65 real Mldsa.used (List.ofFn ρ) with
    | some A => toMat A
    | none => epsilon fun A => ∀ a m, Rust.fixed 32 a.val = ρ → nilas_hash.hash.matrix a = ok m → IsMat m A
  keygen n seed := screened (par (setOf n)) (keyGen (par (setOf n)) real Mldsa.used (List.ofFn seed))
  sign n sk M' rnd :=
    if sk.length = (par (setOf n)).skLen then signInternal (par (setOf n)) real Mldsa.used sk M' (List.ofFn rnd) else none
  verify n pk M' σ := if n = 0 then decide (verifyInternal ml65 real Mldsa.used pk M' σ = some true) else
    decide (Filled (par (setOf n)) pk ∧ verifyInternal (par (setOf n)) real Mldsa.used pk M' σ = some true)
  domain := domain

open Classical in
theorem standard_mat (domain : Fin 32 → Fin 256) (ρ : Rho) : (standardOracles domain).mat ρ =
    (expandA ml65 real Mldsa.used (List.ofFn ρ)).elim
      (epsilon fun A => ∀ a m, Rust.fixed 32 a.val = ρ → nilas_hash.hash.matrix a = ok m → IsMat m A) toMat := by
  have e : (standardOracles domain).mat = (standardOracles domain).mat := rfl
  conv at e => rhs; whnf
  rewrite [e]; beta_reduce
  generalize expandA ml65 real Mldsa.used (List.ofFn ρ) = o
  cases o <;> rfl

theorem real_isReal (domain : Fin 32 → Fin 256) : IsReal (standardOracles domain) where
  g := rfl
  h _ _ := rfl
  gq _ _ := rfl
  mat ρ A h := by rw [standard_mat, Option.mem_def.1 h, Option.elim_some]
  keygen s _ := by simp only [standardOracles, setOf_setNo]
  sign s _ _ _ := by simp only [standardOracles, setOf_setNo]
  verify s _ _ _ := by simp only [standardOracles, if_neg (setNo_ne s), setOf_setNo, decide_eq_true_eq]
  stock _ _ _ := by simp only [standardOracles, if_true, decide_eq_true_eq]

open Classical in
theorem real_runs (domain : Fin 32 → Fin 256) : Runs made (standardOracles domain) := by
  refine ⟨fun l x n h => spec_imp_exists (bodies.2.1 l x n h), fun l x hl => ?_, fun x => spec_imp_exists (h_body x), fun ρ => ?_, fun s seed => ?_,
    fun s sk ctx m rnd => ?_, fun s pk ctx m σ => ?_, fun pk ctx m σ => ?_⟩
  · obtain ⟨⟨d, w⟩, e, h⟩ := spec_imp_exists (bodies.2.2.1 l x hl)
    exact ⟨d, w, e, h⟩
  · obtain ⟨m, e, ⟨A, hA⟩, h⟩ := spec_imp_exists (matrix_body ρ)
    refine ⟨m, e, ?_⟩
    rw [standard_mat, ofFn_fixed32]
    rcases hB : expandA ml65 real Mldsa.used (bytes ρ.val) with _ | B
    swap
    · exact h B hB
    · refine Classical.epsilon_spec (p := fun A => ∀ a m, Rust.fixed 32 a.val = Rust.fixed 32 ρ.val →
        nilas_hash.hash.matrix a = ok m → IsMat m A) ⟨A, fun a m' ha e' => ?_⟩ ρ m rfl e
      rw [array_eq ha, e] at e'
      obtain rfl : m = m' := by simpa using e'
      exact hA
  · obtain ⟨r, e, h⟩ := spec_imp_exists (keygen_body s seed)
    exact ⟨r, e, by simpa only [standardOracles, setOf_setNo, ofFn_fixed32] using h⟩
  · obtain ⟨r, e, h⟩ := spec_imp_exists (sign_body s sk ctx m rnd)
    refine ⟨r, e, h.trans ?_⟩
    simp only [standardOracles, setOf_setNo, ofFn_fixed32, Fips204.sign, bytes_length, ← formatted_eq]
    by_cases c : ctx.val.length ≤ 255
    · rw [if_pos c, if_neg (not_lt.2 c)]
      split_ifs
      · cases signInternal (par s) real Mldsa.used _ _ _ <;> rfl
      · rfl
    · rw [if_neg c, if_pos (not_le.1 c)]; split_ifs <;> rfl
  · obtain ⟨b, e, h⟩ := spec_imp_exists (verify_body s pk ctx m σ)
    refine e.trans (congrArg ok (Bool.eq_iff_iff.2 (h.trans ?_)))
    simp only [standardOracles, if_neg (setNo_ne s), setOf_setNo, Fips204.verify, bytes_length, ← formatted_eq, Bool.and_eq_true, decide_eq_true_eq]
    by_cases c : ctx.val.length ≤ 255
    · rw [if_neg (not_lt.2 c)]
      cases verifyInternal (par s) real Mldsa.used _ _ _ <;> simp [c]
    · rw [if_pos (not_le.1 c)]; simp [c]
  · obtain ⟨b, e, h⟩ := spec_imp_exists (stock_body pk ctx m σ)
    refine e.trans (congrArg ok (Bool.eq_iff_iff.2 (h.trans ?_)))
    simp only [standardOracles, if_true, Fips204.verify, bytes_length, ← formatted_eq, Bool.and_eq_true, decide_eq_true_eq]
    by_cases c : ctx.val.length ≤ 255
    · rw [if_neg (not_lt.2 c)]
      cases verifyInternal ml65 real Mldsa.used _ _ _ <;> simp [c]
    · rw [if_pos (not_le.1 c)]; simp [c]

theorem joins : Joins := fun domain => ⟨standardOracles domain, rfl, real_isReal domain, real_runs domain⟩

theorem onBodies_of (H : Claim) : OnBodies := fun domain => by
  obtain ⟨O, hd, hr, hX⟩ := joins domain
  have ret : ∀ {α : Type} {r : Result α} {p : α → Prop}, r ⦃ v => p v ⦄ → Returns r := fun h =>
    let ⟨v, e, _⟩ := spec_imp_exists h; ⟨v, e⟩
  obtain ⟨-, -, hG, -, hS⟩ := H.2.2.2.2.2.2 O
  refine ⟨O, hd, hr, hr.h, fun ρ A h r c k => by rw [hr.mat ρ A h]; rfl, fun x d e => ret (hG.2.2 made x d hX (e.trans hd.symm)),
    fun set P L grp q g l => ?_⟩
  obtain ⟨-, h1, -, h2, -, h3, h4, -, -, -, -, -, -, -, -, -, h5, -⟩ := hS set P L
  exact ⟨fun x r τ h => ret (h1 made grp x r q τ hX g h l), fun x r h => ret (h2 made grp x r q hX g h),
    fun x r o n e h a b => ⟨fun c ctx M w => ret (h3 made grp x r c n e o q ctx M hX g h a b w),
      fun c w => ret (h4 made grp x r c n e o q hX g h a b w)⟩, fun v h => ret (h5 made v q hX h l)⟩

end Refine.Nilas

import Refine.SeedEngine.Statement.Bytes
import Refine.SeedEngine.Proof.Digits
import Refine.SeedEngine.Proof.Hash.Residues
/-! # Hashes -/
noncomputable section
namespace Refine.SeedEngine.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine _root_.SeedEngine
open Refine.Mldsa (Gives Took read cshakeHead)
open Refine.Mldsa (absorb_spec with_spec finish_spec squeeze_spec labelled_spec kmac256_spec finish_kmac_xof_spec labelled_eq kmac_eq)

theorem toStr_text {s : String} (h : Label s) : bytes (toStr s).val = text s := by
  have := h.2
  refine toStr_bytes s ?_
  simp only [text, List.length_map] at this
  omega
theorem absorb_from {r n d M} (p : Slice (Slice U8)) : ∀ (k : ℕ) (x : mldsa.keccak.Xof) (i : Usize), i.val + k = p.val.length →
    Took x r n d (M ++ ((Rust.parts p.val).take i.val).flatten) → hash.absorb x p i ⦃ y => Took y r n d (M ++ joined p) ⦄ := by
  intro k
  induction k with
  | zero =>
    intro x i e h
    rw [hash.absorb]
    rw [if_neg (by scalar_tac), spec_ok]
    rwa [List.take_of_length_le (by simp [Rust.parts]; omega)] at h
  | succ k ih =>
    intro x i e h
    rw [hash.absorb]
    have hi : i.val < p.val.length := by omega
    rw [if_pos (by scalar_tac)]
    step as ⟨s, hs⟩
    step as ⟨s', hs'⟩
    step with absorb_spec x s h as ⟨y, hy⟩
    step as ⟨j, hj⟩
    refine ih y j (by omega) ?_
    rw [hj, List.take_succ_eq_append_getElem (by simpa [Rust.parts] using hi), List.flatten_append, ← List.append_assoc]
    simpa [Rust.parts, hs] using hy
theorem absorb_parts_spec {r n d M} (x : mldsa.keccak.Xof) (p : Slice (Slice U8)) (h : Took x r n d M) :
    hash.absorb x p 0#usize ⦃ y => Took y r n d (M ++ joined p) ⦄ :=
  absorb_from p p.val.length x _ (by simp) (by simpa using h)
theorem label_facts {s : String} (h : Label s) :
    (toStr s).val ≠ [] ∧ (toStr s).val.length < 2 ^ 61 ∧ text s ≠ [] := by
  have e := congrArg List.length (toStr_text h)
  rw [bytes_length] at e
  obtain ⟨h1, h2⟩ := h
  exact ⟨List.ne_nil_of_length_pos (by omega), by omega, List.ne_nil_of_length_pos h1⟩
theorem as_bytes_spec (s : Str) : core.str.Str.as_bytes s ⦃ r => r.val = Slice.val (α := U8) s ⦄ := (spec_ok _).2 rfl
@[step] theorem oracle_spec (s : String) (p : Slice (Slice U8)) (h : Label s) :
    hash.oracle (toStr s) p ⦃ r => Gives r (oracle s (joined p)) 0 ⦄ := by
  obtain ⟨h1, h2, h3⟩ := label_facts h
  unfold hash.oracle
  step with as_bytes_spec as ⟨b, hb⟩
  step with labelled_spec b (hb ▸ h1) (hb ▸ h2) as ⟨x, hx⟩
  rw [hb] at hx
  step with absorb_parts_spec x p hx as ⟨y, hy⟩
  step with finish_spec y hy as ⟨z, hz⟩
  rwa [toStr_text h, labelled_eq _ _ h3] at hz
/-- A squeeze into an array of N bytes. -/
theorem squeeze_array {N : Usize} {t i} (st : mldsa.keccak.Stream) (a : Array U8 N) (h : Gives st t i) :
    mldsa.keccak.Stream.squeeze st a.to_slice ⦃ st' y => bytes (a.from_slice y).val = read t i N.val ∧ Gives st' t (i + N.val) ⦄ := by
  have l : a.to_slice.val.length = N.val := by simp
  step with squeeze_spec st a.to_slice h as ⟨u, y, h1, h2, h3⟩
  rw [l] at h1 h2 h3
  refine ⟨?_, h3⟩
  simp only [Array.from_slice]
  rw [dif_pos h1]
  simpa using h2
@[step] theorem digest_spec (s : String) (p : Slice (Slice U8)) (h : Label s) :
    hash.digest (toStr s) p ⦃ r => bytes r.val = digest s (joined p) ⦄ := by
  unfold hash.digest
  step as ⟨st, hs⟩
  simp only [Array.to_slice_mut, lift, bind_tc_ok]
  step with squeeze_array st _ hs as ⟨u, y, h1, h2⟩
  exact h1
@[step] theorem prf_spec (key : Array U8 32#usize) (s : String) (p : Slice (Slice U8)) (h : Label s) :
    hash.prf key (toStr s) p ⦃ r => Gives r (prf (bytes key.val) s (joined p)) 0 ⦄ := by
  obtain ⟨h1, h2, h3⟩ := label_facts h
  simp only [hash.prf, lift, bind_tc_ok]
  step with as_bytes_spec as ⟨b, hb⟩
  step with kmac256_spec key.to_slice b (by simp) (hb ▸ h2) as ⟨x, hx⟩
  rw [hb] at hx
  step with absorb_parts_spec x p hx as ⟨y, hy⟩
  step with finish_kmac_xof_spec y hy as ⟨z, hz⟩
  rwa [toStr_text h, kmac_eq, to_slice_val] at hz
@[step] theorem short_spec (key : Array U8 32#usize) (s : String) (p : Slice (Slice U8)) (h : Label s) :
    hash.short key (toStr s) p ⦃ r => bytes r.val = short (bytes key.val) s (joined p) ⦄ := by
  unfold hash.short
  step as ⟨st, hs⟩
  simp only [Array.to_slice_mut, lift, bind_tc_ok]
  step with squeeze_array st _ hs as ⟨u, y, h1, h2⟩
  exact h1
theorem le_mod (n k : ℕ) : le n (k % 256 ^ n) = le n k := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [le_succ, le_succ, pow_succ', Nat.mod_mul_right_div_self, ih]
    congr 1
    exact Fin.ext (by simp [Fin.ofNat])
@[step] theorem chain_spec (r : Usize) (g : Array U8 64#usize) : hash.chain r g ⦃ x => Chains x r.val (bytes g.val) [] ⦄ := by
  simp only [hash.chain, lift, bind_tc_ok]
  step with labelled_spec as ⟨x, hx⟩
  step with with_spec x _ hx as ⟨y, hy⟩
  step with with_spec y _ hy as ⟨z, hz⟩
  rw [to_slice_val, to_slice_val, to_slice_val, u16_to_le, UScalar.cast_val_eq] at hz
  have e : le 2 (r.val % 2 ^ UScalarTy.U16.numBits) = le 2 r.val := le_mod 2 r.val
  rw [e] at hz
  have e2 : bytes (Array.make 17#usize [115#u8, 101#u8, 101#u8, 100#u8, 45#u8, 101#u8, 110#u8, 103#u8, 105#u8,
    110#u8, 101#u8, 47#u8, 99#u8, 104#u8, 97#u8, 105#u8, 110#u8]).val = text "seed-engine/chain" := by decide +kernel
  rw [e2] at hz
  simpa [Chains] using hz
theorem Chains.absorb {x r g e} (h : Chains x r g e) (data : Slice U8) :
    mldsa.keccak.Xof.absorb x data ⦃ y => Chains y r g (e ++ bytes data.val) ⦄ := by
  step with absorb_spec x data h as ⟨y, hy⟩
  simpa [Chains] using hy
theorem close_spec {x r g e} (h : Chains x r g e) : hash.close x ⦃ d coins =>
    bytes d.val = read (oracle "seed-engine/chain" (le 2 r ++ g ++ e)) 0 64 ∧ Gives coins (oracle "seed-engine/chain" (le 2 r ++ g ++ e)) 64 ⦄ := by
  unfold hash.close
  step with finish_spec x h as ⟨st, hs⟩
  rw [labelled_eq _ _ (by decide +kernel)] at hs
  simp only [Array.to_slice_mut, lift, bind_tc_ok]
  step with squeeze_array st _ hs as ⟨u, y, h1, h2⟩
  exact ⟨h1, h2⟩
@[step] theorem same_spec (a b : Slice U8) : hash.same a b ⦃ r => (r = true ↔ a.val = b.val) ⦄ := by
  unfold hash.same
  step as ⟨d, hd⟩
  step as ⟨m, hm⟩
  have hm' : m.val = min a.val.length b.val.length := by rw [hm]; simp
  have key : hash.same_loop ⟨0#usize, m⟩ a b d ⦃ r => (r.val = 0 ↔ d.val = 0 ∧ ∀ j < m.val, a.val[j]! = b.val[j]!) ⦄ := by
    unfold hash.same_loop
    refine index_loop _ (fun k x => x.val = 0 ↔ d.val = 0 ∧ ∀ j < k, a.val[j]! = b.val[j]!) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro i it it' x hi e hx
      simp only [hash.same_loop.body, e, bind_tc_ok]
      step as ⟨u, hu⟩
      step as ⟨v, hv⟩
      step as ⟨w, hw⟩
      step as ⟨y, hy⟩
      refine ⟨y, rfl, ?_⟩
      have e1 : a.val[i.val]! = u := by rw [hu]; simp_lists
      have e2 : b.val[i.val]! = v := by rw [hv]; simp_lists
      rw [hy, UScalar.val_or, Nat.or_eq_zero_iff, hx, hw, UScalar.val_xor, Nat.xor_eq_zero_iff, Nat.forall_lt_succ_right, e1, e2,
        and_assoc, UScalar.eq_equiv u v]
    · intro it it' x e hx
      simp only [hash.same_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨x, rfl, hx⟩
  step with key as ⟨r, hr⟩
  step as ⟨c, hc⟩
  rw [hc, decide_eq_true_iff, UScalar.eq_equiv, show (0#u8 : U8).val = 0 from rfl, hr, hd, hm']
  constructor
  · rintro ⟨h1, h2⟩
    have hl : a.val.length = b.val.length := by
      by_contra c
      rw [show (a.len != b.len) = true by simp [bne_iff_ne, c]] at h1
      simp at h1
    refine List.ext_getElem hl fun j ja jb => ?_
    have := h2 j (by omega)
    rwa [getElem!_pos a.val j ja, getElem!_pos b.val j jb] at this
  · intro e
    refine ⟨?_, fun j _ => by rw [e]⟩
    rw [show (a.len != b.len) = false by simp [UScalar.eq_equiv, e]]; rfl
theorem hashes : Hashes :=
  ⟨fun s h key p => ⟨oracle_spec s p h, digest_spec s p h, prf_spec key s p h, short_spec key s p h⟩,
    fun st _ _ out _ _ h e => residues_spec st out h e, chain_spec, fun _ _ _ _ b h => Chains.absorb h b,
    fun _ _ _ _ h => close_spec h, same_spec⟩
theorem ended_length (s : String) (x : Common.Bytes) : (ended s x).length = x.length + 64 := by simp [ended, digest, Refine.Mldsa.read]
theorem ended_inj {s : String} {x y : Common.Bytes} (h : ended s x = ended s y) : x = y := by
  have l := congrArg List.length h
  rw [ended_length, ended_length] at l
  exact (List.append_inj h (by omega)).1
theorem ended_take (s : String) (x : Common.Bytes) : (ended s x).take x.length = x := by simp [ended]
theorem end_spec (s : String) (h : Label s) (v : alloc.vec.Vec U8) (hv : v.val.length + 64 ≤ Usize.max) :
    hash.end (toStr s) v ⦃ r => bytes r.val = ended s (bytes v.val) ⦄ := by
  unfold hash.end
  simp only [lift, bind_tc_ok]
  step with digest_spec s _ h as ⟨d, hd⟩
  step with extend_spec v d.to_slice (by simpa using hv) as ⟨r, hr⟩
  obtain ⟨y, hy⟩ := Refine.Mldsa.array_zeroize_returns (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes) (fun _ => ⟨_, rfl⟩) d
  rw [hy, bind_tc_ok]
  refine (spec_ok _).2 ?_
  rw [hr, bytes_append, to_slice_val, hd, ended]
  simp [joined, Rust.parts, deref_val]
theorem whole_spec (s : String) (h : Label s) (b : Slice U8) : hash.whole (toStr s) b ⦃ r => match r with
    | some n => n.val + 64 = b.val.length ∧ bytes b.val = ended s ((bytes b.val).take n.val)
    | none => ¬ ∃ x, bytes b.val = ended s x ⦄ := by
  unfold hash.whole
  dsimp only
  split
  · refine (spec_ok _).2 ?_
    rintro ⟨x, e⟩
    have l := congrArg List.length e
    rw [ended_length, bytes_length] at l
    scalar_tac
  step as ⟨n, hn⟩
  have hn' : n.val + 64 = b.val.length := by scalar_tac
  step as ⟨u, hu⟩
  simp only [lift, bind_tc_ok]
  step with digest_spec s _ h as ⟨d, hd⟩
  step as ⟨w, hw⟩
  step with same_spec as ⟨g, hg⟩
  obtain ⟨y, hy⟩ := Refine.Mldsa.array_zeroize_returns (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes) (fun _ => ⟨_, rfl⟩) d
  rw [hy, bind_tc_ok]
  have j : joined (Array.make 1#usize [u]).to_slice = (bytes b.val).take n.val := by
    simp [joined, Rust.parts, hu, bytes_take, List.slice]
  rw [j] at hd
  have key : g = true ↔ bytes b.val = ended s ((bytes b.val).take n.val) := by
    rw [hg, to_slice_val, hw, ended, ← hd]
    constructor
    · intro e
      rw [e, bytes_drop, List.take_append_drop]
    · intro e
      refine bytes_injective ?_
      have := congrArg (List.drop n.val) e
      rw [List.drop_left' (by simp; omega)] at this
      rw [bytes_drop, this]
  split
  · exact (spec_ok _).2 ⟨hn', key.1 ‹_›⟩
  · refine (spec_ok _).2 ?_
    rintro ⟨x, e⟩
    have l := congrArg List.length e
    rw [ended_length, bytes_length] at l
    refine ‹¬ _› (key.2 ?_)
    rw [show n.val = x.length by omega]
    conv_rhs => rw [e, ended_take]
    exact e
theorem endsStrings_holds : EndsStrings := fun s h =>
  ⟨fun W v hv => end_spec s h v (by
    simp only [Usize.max, Usize.numBits, UScalarTy.numBits, show System.Platform.numBits = 64 from W]; omega), whole_spec s h⟩

end Refine.SeedEngine.Proof

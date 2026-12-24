import Refine.Frazil.Proof.Garble.Base
import Refine.SeedEngine.Proof.ListsK
import Refine.Mldsa.Proof.Wipe
/-! # Lists, and vectors that are wiped -/
noncomputable section
namespace Refine.Frazil.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Refine.SeedEngine.Proof Classical
open Common (Bytes)
open Refine.Mldsa (read Gives)
open frazil.profile (Profile)
open frazil.key (Group Share)
open frazil.small (Modulus)
open seed_engine (Abort)

theorem mapM_some {α β : Type} [Inhabited β] {f : α → Option β} : ∀ {l : List α} {m}, l.mapM f = some m →
    m.length = l.length ∧ ∀ i (h : i < l.length), f l[i] = some m[i]!
  | [], m, e => by simp at e; subst e; simp
  | a :: l, m, e => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
    obtain ⟨b, hb, c, hc, rfl⟩ := e
    obtain ⟨h1, h2⟩ := mapM_some hc
    refine ⟨by simp [h1], fun i h => ?_⟩
    cases i with
    | zero => simpa using hb
    | succ i => simpa using h2 i (by simpa using h)
theorem mapM_range {β : Type} [Inhabited β] {f : ℕ → Option β} {n m} (e : (List.range n).mapM f = some m) :
    m.length = n ∧ ∀ i < n, f i = some m[i]! := by
  obtain ⟨h1, h2⟩ := mapM_some e
  exact ⟨by simpa using h1, fun i h => by have := h2 i (by simpa); rwa [List.getElem_range] at this⟩
theorem nats_get {ty} (l : List (UScalar ty)) {i : ℕ} (h : i < l.length) : (nats l)[i]! = l[i].val := by simp [nats, h]
theorem nats_of {ty} {l : List (UScalar ty)} {n : ℕ} {f : ℕ → ℕ} (h : l.length = n) (e : ∀ j < n, (l[j]!).val = f j) :
    nats l = (List.range n).map f := by
  refine List.ext_getElem (by simp [h]) fun j h1 h2 => ?_
  have h3 : j < l.length := by simpa using h1
  have := e j (h ▸ h3)
  rw [getElem!_pos l j h3] at this
  simp [nats, this]
theorem word_lt {l : List U64} {m k : ℕ} (h : ∀ a ∈ nats l, a < m) (hm : m ≤ k) : ∀ a ∈ l, a.val < k :=
  fun a ha => (h _ (List.mem_map_of_mem ha)).trans_le hm
theorem word_res {l : List U64} {m n : ℕ} {f} (e : nats l = vecMod m n f) (h0 : 0 < m) (h : m ≤ 2 ^ 32) : ∀ a ∈ l, a.val < 2 ^ 32 :=
  word_lt (e ▸ residues_lt h0 f) h
theorem cast_size (x : U64) (h : x.val < 2 ^ 32) : (UScalar.cast .Usize x).val = x.val := by
  rw [UScalar.cast_val_eq]
  refine Nat.mod_eq_of_lt (h.trans_le (Nat.pow_le_pow_right (by norm_num) ?_))
  rcases System.Platform.numBits_eq with e | e <;> simp [UScalarTy.numBits, e]
theorem zeros_spec {T : Type} (c : core.clone.Clone T) (x : T) (n : Usize) (h : c.clone x = ok x) :
    alloc.vec.from_elem c x n ⦃ v => v.val = List.replicate n.val x ⦄ := by
  step as ⟨v, hv⟩
  exact hv
theorem deref_mk {T : Type} (s : Slice T) : alloc.vec.Vec.deref ⟨s⟩ = s := by simp [alloc.vec.Vec.deref]
@[simp] theorem slice_val {T : Type} (v : alloc.vec.Vec T) : v.slice.val = v.val := rfl
theorem wipe_bytes {N : Usize} (a : Std.Array U8 N) :
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes) a ⦃ _ => True ⦄ := by
  obtain ⟨b, hb⟩ := Refine.Mldsa.array_zeroize_returns (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes) (fun _ => ⟨_, rfl⟩) a
  rw [hb]; exact (spec_ok _).2 trivial
theorem set_get {T : Type} [Inhabited T] (l : List T) {i : ℕ} (h : i < l.length) (v : T) (j : ℕ) :
    (l.set i v)[j]! = if j = i then v else l[j]! := by
  split
  · subst j; simp [h]
  · simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm ‹_›)]
theorem splice {T : Type} {s t : List T} {i : ℕ} (h : i + t.length ≤ s.length) : s.setSlice! i t = s.take i ++ t ++ s.drop (i + t.length) := by
  simp only [List.setSlice!]
  rw [min_eq_left (by omega), List.take_length]
theorem flat_by_index {α β : Type} [Inhabited α] (l : List α) (f : α → List β) : l.flatMap f = (List.range l.length).flatMap fun i => f l[i]! := by
  conv_lhs => rw [show l = (List.range l.length).map (l[·]!) from List.ext_getElem (by simp) fun i h _ => by simp [h]]
  rw [List.flatMap_map]
theorem range_snoc {β : Type} (n : ℕ) (f : ℕ → List β) : (List.range (n + 1)).flatMap f = (List.range n).flatMap f ++ f n := by
  simp [List.range_succ]
theorem nats_zeros {ty} (n : ℕ) (x : UScalar ty) : nats (List.replicate n x) = List.replicate n x.val := by simp [nats]
theorem bytes_len {a : List U8} {b : Bytes} (h : bytes a = b) : a.length = b.length := by rw [← h, bytes_length]
theorem flatMap_len {α β : Type} {l : List α} {f : α → List β} {n : ℕ} (h : ∀ a ∈ l, (f a).length = n) : (l.flatMap f).length = n * l.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.flatMap_cons, List.length_append, List.length_cons, h a (by simp), ih fun b hb => h b (by simp [hb])]; ring
theorem big (W : Words64) : 2 ^ 63 ≤ Usize.max := by
  have := Usize.max_def; have h : System.Platform.numBits = 64 := W
  simp [Usize.max, Usize.numBits, h]

end Refine.Frazil.Proof

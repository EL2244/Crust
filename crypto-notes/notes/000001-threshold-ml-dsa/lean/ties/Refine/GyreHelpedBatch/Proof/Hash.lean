import Refine.GyreHelpedBatch.Statement.Hash
import Refine.GyreHelped.Proof.Hash
/-! # The streams -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open List (ofFn)
open Mldsa (accepted)

theorem accepted_getD (x : ℕ → Fin 256) {t u i : ℕ} (h : i < (accepted x t).length) (h' : i < (accepted x u).length) :
    (accepted x t).getD i 0 = (accepted x u).getD i 0 := by
  rw [List.getD_eq_getElem _ _ h, List.getD_eq_getElem _ _ h']
  rcases le_total t u with c | c
  · exact (accepted_prefix _ c).getElem _
  · exact ((accepted_prefix _ c).getElem _).symm

/-- A stream that never runs dry gives its accepted values. -/
theorem real_yields (K : KemCalls) {x : ℕ → Fin 256} {f : ℕ → Fq} (long : ∀ n, ∃ t, n ≤ (accepted x t).length)
    (hf : ∀ t, ∀ i < (accepted x t).length, f i = (accepted x t).getD i 0) (s) (h : Mldsa.Gives s x 0) : Yields (real K) s f := by
  let Good (n : ℕ) (s : mldsa.keccak.Stream) : Prop := ∃ t, Mldsa.Gives s x (3 * t) ∧ (accepted x t).length = n
  have turn (n s) (h : Good n s) : ∃ r : U32 × mldsa.keccak.Stream,
      gyre_helped_hash.hash.uniform s = ok r ∧ r.1.val = (f n).val ∧ Good (n + 1) r.2 := by
    obtain ⟨t, h1, h2⟩ := h
    obtain ⟨u, hu⟩ := long (n + 1)
    obtain ⟨⟨a, s'⟩, e, t', y, f1, f2, f3⟩ := WP.spec_imp_exists (uniform_spec (u := u) s h1 (by omega))
    refine ⟨_, e, ?_, t', f2, by simp [f3, h2]⟩
    rw [hf t' n (by simp [f3, h2]), f3, ← h2]
    simpa [Is] using f1
  choose next e1 e2 e3 using turn
  let σ : (n : ℕ) → {s // Good n s} := Nat.rec ⟨s, 0, h, rfl⟩ fun n y => ⟨(next n y.1 y.2).2, e3 n y.1 y.2⟩
  refine ⟨fun n => (σ n).1, rfl, fun n => ?_⟩
  show gyre_helped_hash.hash.uniform (σ n).1 ⦃ _ ⦄
  rw [e1 n _ (σ n).2]
  exact (WP.spec_ok _).2 ⟨e2 n _ _, rfl⟩

theorem realDraws [Wide] : RealDraws := by
  refine ⟨fun K l p h => ⟨fun s i => Mldsa.Gives s (stream (bytes l.val) (parts p.val)) i, stream_spec l p h, fun s i out g =>
    WP.spec_mono (squeeze_eq ▸ Mldsa.squeeze_spec s out g) fun ⟨_, _⟩ r => r.2⟩, fun long => ?_⟩
  obtain ⟨t, ht⟩ : ∃ t : Bytes → List Bytes → ℕ → ℕ, ∀ l p n, n ≤ (accepted (stream l p) (t l p n)).length := by
    choose t ht using long; exact ⟨t, ht⟩
  let O : Oracles := ⟨fun l p i => stream l p i, fun l p i => stream l p i, fun l p c => (accepted (stream l p) (t l p (c + 1))).getD c 0⟩
  have values (l p u) (i) (hi : i < (accepted (stream l p) u).length) : O.values l p i = (accepted (stream l p) u).getD i 0 :=
    accepted_getD _ (ht l p (i + 1)) hi
  refine ⟨O, fun K => ⟨⟨fun l p h => (hashes l p h).1, fun l p h => (hashes l p h).2.1, fun l p n h hn => ?_⟩, fun l p h => ?_⟩,
    fun l p => ⟨fun _ => rfl, fun _ => rfl, fun u => ?_⟩⟩
  · refine WP.spec_mono ((hashes l p h).2.2 n _ hn (ht _ _ _)) fun r hr => ?_
    convert hr using 1
    have h1 := ht (bytes l.val) (parts p.val) n.val
    apply List.ext_getElem (by simpa using h1)
    intro i i1 i2
    have i0 : i < n.val := by simpa using i1
    rw [List.getElem_map, List.getElem_range, List.getElem_take, values _ _ _ i (i0.trans_le h1), List.getD_eq_getElem]
  · exact WP.spec_mono (stream_spec l p h) (real_yields K (long _ _) (values _ _))
  · apply List.ext_getElem (by simp)
    intro i i1 i2
    rw [List.getElem_map, List.getElem_range, values l p u i i1, List.getD_eq_getElem]

/-- A stream as its label and parts with the counts of values and of bytes read. -/
@[reducible] def ideal (O : Oracles) (raw : Bytes → List Bytes → ℕ → Fin 256) (K : KemCalls) : Streams where
  toExt := O.ext
  Stream := Bytes × List Bytes × ℕ × ℕ
  hash_stream l p := ok (bytes l.val, parts p.val, 0, 0)
  hash_uniform s := ok (⟨BitVec.ofNat 32 (O.values s.1 s.2.1 s.2.2.1).val⟩, s.1, s.2.1, s.2.2.1 + 1, s.2.2.2)
  hash_squeeze s out := ok ((s.1, s.2.1, s.2.2.1, s.2.2.2 + out.val.length),
    .from (unbytes (Mldsa.read (raw s.1 s.2.1) s.2.2.2 out.val.length)) (by simp [Mldsa.read]))
  kem_key := K.key
  encapsulate := K.encapsulate
  decapsulate := K.decapsulate
theorem anyDraws [Wide] : AnyDraws := by
  refine fun O raw K => ⟨ideal O raw K, ⟨plays_ext O, fun l p _ => (WP.spec_ok _).2 ⟨fun n => (bytes l.val, parts p.val, n, 0), rfl,
    fun n => (WP.spec_ok _).2 ⟨Nat.mod_eq_of_lt ((ZMod.val_lt _).trans (by decide)), rfl⟩⟩⟩, fun l p _ =>
    ⟨fun s i => s = (bytes l.val, parts p.val, 0, i), (WP.spec_ok _).2 rfl, ?_⟩, rfl⟩
  rintro _ i out rfl
  exact (WP.spec_ok _).2 ⟨by simp, rfl⟩
end Refine.GyreHelpedBatch

import Refine.Nunatak.Proof.Keygen.Split
import Refine.Nunatak.Proof.Keygen.Bind.Digest
import Refine.Nunatak.Proof.Keygen.Bind.Names
/-! # The owner's seed of the pieces -/
noncomputable section
namespace Refine.Nunatak.Keygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust _root_.Nunatak _root_.Nunatak.Protocol
open _root_.Nunatak.Engine.Keygen
open nunatak (Abort)

theorem owner_names : OwnerNames := fun sk sk' keys keys' l k e => by
  simp only [ownerInput, Honest.flat3, List.append_assoc, List.append_cancel_left_eq] at e
  obtain ⟨e₀, e⟩ := List.append_inj e l
  obtain ⟨k₀, e⟩ := sized_inj (k 0).1 (k 0).2 e
  obtain ⟨k₁, e⟩ := sized_inj (k 1).1 (k 1).2 e
  obtain ⟨k₂, -⟩ := sized_inj (s := []) (t := []) (k 2).1 (k 2).2 (by simpa using e)
  refine ⟨e₀, funext fun p => ?_⟩
  fin_cases p; exacts [k₀, k₁, k₂]

variable {H : Hashes} [nunatak.Ext] (R : Runs H) (sk : Slice U8) (seed : Std.Array U8 32#usize)
  (keys : Std.Array (alloc.vec.Vec U8) 3#usize) (short : ∀ p, (identityKeys keys p).length < 2 ^ 30)
include R short
theorem split_seed_spec (l : sk.val.length = 4032) : nunatak.keygen.split_seed sk seed keys ⦃ r =>
    bytes r.val = (H.digest (bytes seed.val) (ownerInput (bytes sk.val) (identityKeys keys))).take 32 ⦄ := by
  have big := usize_big
  have short' (j : ℕ) (h : j < 3) : (keys.val[j]!).val.length < 2 ^ 30 := by simpa [identityKeys] using short ⟨j, h⟩
  have s0 := short' 0 (by decide)
  have s1 := short' 1 (by decide)
  have s2 := short' 2 (by decide)
  unfold nunatak.keygen.split_seed
  step as ⟨i1, e1⟩
  step as ⟨v0, f0⟩
  rw [bang _ rfl] at f0
  step as ⟨i3, e3⟩
  step as ⟨v1, f1⟩
  rw [bang _ rfl] at f1
  step as ⟨i5, e5⟩
  step as ⟨v2, f2⟩
  rw [bang _ rfl] at f2
  step as ⟨i7, e7⟩
  step as ⟨s, es⟩
  have hs : bytes s.val = label "owner" := by rw [es]; decide
  have ls : s.val.length = 20 := by rw [es]; simp
  refine spec_bind (extend_spec _ s (by simp)) fun d1 h1 => ?_
  refine spec_bind (extend_spec _ sk (by simp [h1]; omega)) fun w hw => ?_
  have lw : w.val.length = 4052 := by simp [hw, h1, ls, l]
  have one : nunatak.keygen.split_seed_loop ⟨0#usize, 3#usize⟩ keys w ⦃ z => z.val.length ≤ 4052 + 3 * (2 ^ 30 + 8) ∧
      bytes z.val = bytes w.val ++ (List.range 3).flatMap fun j => le 8 (keys.val[j]!).val.length ++ bytes (keys.val[j]!).val ⦄ := by
    unfold nunatak.keygen.split_seed_loop
    refine index_loop (fun y : Span × alloc.vec.Vec U8 => nunatak.keygen.split_seed_loop.body keys y.1 y.2)
      (fun k z => z.val.length ≤ 4052 + k * (2 ^ 30 + 8) ∧ bytes z.val = bytes w.val ++
        (List.range k).flatMap fun j => le 8 (keys.val[j]!).val.length ++ bytes (keys.val[j]!).val) _ _ _ _ (by simp)
      (by simp [lw]) ?_ ?_
    · intro k it it' z hk en ⟨lz, hz⟩
      have hk : k.val < 3 := hk
      simp only [nunatak.keygen.split_seed_loop.body, en, bind_tc_ok]
      step as ⟨y, hy⟩
      rw [bang _ rfl] at hy
      have ly := short' _ hk
      rw [← hy] at ly
      step as ⟨n, hn⟩
      step as ⟨a, ha⟩
      step as ⟨s, hs⟩
      have ls : s.val.length = 8 := by simp [hs]
      have room : z.val.length + 8 + 2 ^ 30 ≤ 4052 + (k.val + 1) * (2 ^ 30 + 8) := by omega
      have top : 4052 + (k.val + 1) * (2 ^ 30 + 8) ≤ 2 ^ 32 - 1 := by omega
      have : z.val.length + s.val.length ≤ Usize.max := by omega
      step as ⟨u, hu⟩
      step as ⟨y1, hy1⟩
      rw [bang _ rfl, ← hy] at hy1
      have lu : u.val.length = z.val.length + 8 := by rw [hu, List.length_append, ls]
      have : u.val.length + y1.deref.val.length ≤ Usize.max := by rw [deref_val, hy1]; omega
      step as ⟨t, ht⟩
      refine ⟨_, rfl, by rw [ht, List.length_append, deref_val, hy1]; omega, ?_⟩
      have en : n.val = y.val.length := by scalar_tac
      have ea : bytes a.val = le 8 n.val := by rw [ha]; exact toLE_bytes 8 n.bv
      rw [ht, bytes_append, hu, bytes_append, hz, List.range_succ, List.flatMap_append, deref_val, hy1, hs, Array.val_to_slice, ea,
        en, hy]
      simp
    · intro it it' z en hz
      simp only [nunatak.keygen.split_seed_loop.body, en, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, hz⟩
  step with one as ⟨z, lz, hz⟩
  refine spec_bind (R.digest _ _) fun a ha => ?_
  step as ⟨s2, back, es2, eb⟩
  step as ⟨s4, h4, l4⟩
  step as ⟨s5, h5⟩
  step
  step
  rw [eb, Array.from_slice_val _ _ (by rw [h5]; simpa using l4), h5, h4, ownerInput, ← hs, ← bytes_append]
  simp only [deref_val, hz, hw, h1, with_capacity_val, List.nil_append] at ha
  rw [← finRange_flatMap] at ha
  simp only [identityKeys, bytes_length]
  rw [← ha, ← bytes_take]; simp [List.slice]
theorem split_spec : nunatak.keygen.split sk seed keys ⦃ r =>
    Gives r (splitFor H (bytes sk.val) (bytes seed.val) (identityKeys keys))
      fun y K => y.val.map (fun v => bytes v.val.val) = (List.finRange 3).map (K.handed H) ⦄ := by
  unfold nunatak.keygen.split splitFor
  step as ⟨n, hn⟩
  have n' : n.val = 4032 := hn.trans (by decide)
  split
  · rw [spec_ok]
    split
    · unfold splitOf
      rw [if_neg fun w => by have := w.1; rw [bytes_length] at this; scalar_tac]; rfl
    · rfl
  have l : sk.val.length = 4032 := by scalar_tac
  step with distinct_spec as ⟨b, hb⟩
  split
  · rw [if_pos (hb.1 ‹_›)]
    refine spec_bind (split_seed_spec R sk seed keys short l) fun d hd => spec_bind (split_on_spec R sk d) fun r hr => ?_
    step
    rwa [← hd]
  · rw [if_neg (mt hb.2 ‹_›), spec_ok]; rfl

end Refine.Nunatak.Keygen

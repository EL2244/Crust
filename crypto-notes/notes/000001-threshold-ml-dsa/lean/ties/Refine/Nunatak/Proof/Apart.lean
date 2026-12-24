import Refine.Nunatak.Statement.Apart
import Refine.Nunatak.Proof.BodiesExpand
import Refine.Nunatak.Proof.Bits
/-! # The inputs of the sponge lie apart -/
noncomputable section
namespace Refine.Nunatak
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust _root_.Nunatak Fips204.Keccak
open Mldsa (read)

theorem read_zero (f : Flow) (n : ℕ) : read f 0 n = List.ofFn fun i : Fin n => f i := by simp only [Mldsa.read, Nat.zero_add]
theorem sha_read (x : Bytes) : sha3 64 x = read (sponge 72 6 x) 0 64 := by rw [read_zero, sha3_fun]
theorem kmac_keyed (S : String) (k x : Bytes) : kmacXof256 k x (ascii ("nunatak/" ++ S)) = sponge 136 4 (keyed S k x) := by
  rw [kmacXof256, cshake256N, if_neg (by simp)]; rfl
theorem cshake_opener (S : String) (x : Bytes) : cshake256 (ascii ("nunatak/" ++ S)) x = sponge 136 4 (opener [] S ++ x) := by
  rw [cshake256, cshake256N, if_neg (by simp [ascii])]; rfl
theorem sponged (h : Bodies) : Sponged where
  stream k s l n := spec_mono (h.1.stream k s l n) fun _ e => by
    rw [Use.flow, Use.input, ← kmac_keyed "prf", bytes_length]; rwa [prf, bytes_length] at e
  digest k x := spec_mono (h.1.digest k x) fun _ e => e.trans (congrArg (read · 0 64) (kmac_keyed "digest" _ _))
  mac k l x := spec_mono (h.1.mac k l x) fun _ e => e.trans (by
    rw [Use.flow, Use.input, ← kmac_keyed "mac"]
    rw [read_zero]; rfl)
  sid x := spec_mono (h.1.sid x) fun _ e => e.trans (sha_read _)
  padName s x := spec_mono (h.1.padName s x) fun _ e => e.trans (sha_read _)
  coin s x := spec_mono (h.1.coin s x) fun _ e => by rw [Use.flow, Use.input, ← cshake_opener "coin"]; exact e
  weights s := spec_mono (h.1.weights s) fun _ e => by rw [Use.flow, Use.input, ← cshake_opener "weights"]; exact e
  hedge s c k := spec_mono (h.1.hedge s c k) fun _ e => e.trans (by
    simp only [Use.flow, Use.input, ← cshake_opener "hedge", ← kmac_keyed "prf"]; rfl)
  coins o k := spec_mono (h.1.coins o k) fun _ e => e.trans (congrArg (read · 0 32) (cshake_opener "kem-coins" _))
  stored x := congrArg (read · 0 32) (cshake_opener "stored-share" x)

/-- The first blocks, by the number of the call. -/
def block : Fin 8 → Bytes :=
  ![opener (ascii "KMAC") "prf", opener (ascii "KMAC") "digest", opener (ascii "KMAC") "mac", opener [] "coin", opener [] "weights",
    opener [] "hedge", opener [] "kem-coins", opener [] "stored-share"]
theorem blocks : (∀ i, (block i).length = 136) ∧ ∀ i j, block i = block j → i = j := by
  have o : opener = fun N S => bytepad (encodeString N ++ encodeString (ascii ("nunatak/" ++ S))) 136 := by funext N S; rw [opener]
  rewrite [block, o, bytepad_fun, encodeString_fun, leftEncode_fun]; decide +kernel
theorem cut {i j : Fin 8} {x y : Bytes} (e : block i ++ x = block j ++ y) : i = j ∧ x = y :=
  let h := List.append_inj e ((blocks.1 i).trans (blocks.1 j).symm); ⟨blocks.2 i j h.1, h.2⟩
theorem key_cut {k k' x y : Bytes} (a : k.length = 32) (b : k'.length = 32)
    (e : bytepad (encodeString k) 136 ++ x ++ rightEncode 0 = bytepad (encodeString k') 136 ++ y ++ rightEncode 0) : k = k' ∧ x = y := by
  replace e := List.append_cancel_right e
  simp only [bytepad, encodeString, List.length_append, a, b, List.append_assoc, List.append_cancel_left_eq] at e
  obtain ⟨h, e⟩ := List.append_inj e (a.trans b.symm)
  exact ⟨h, List.append_cancel_left e⟩
theorem short_encode : ∀ n < 256, leftEncode n = [1, .ofNat 256 n] := by rewrite [Fips204.Keccak.leftEncode_fun]; decide +kernel
theorem label_cut {l l' x y : Bytes} (a : l.length < 256) (b : l'.length < 256)
    (e : leftEncode l.length ++ (l ++ x) = leftEncode l'.length ++ (l' ++ y)) : l = l' ∧ x = y := by
  rw [short_encode _ a, short_encode _ b] at e
  obtain ⟨h, e⟩ := List.append_inj e rfl
  have := congrArg Fin.val (List.cons.inj (List.cons.inj h).2).1
  simp only [Fin.val_ofNat] at this
  exact List.append_inj e (by omega)
/-- The number of the first block, and the rest of the message. -/
def Use.split : Use → Option (Fin 8 × Bytes)
  | .stream k s l n => some (0, bytepad (encodeString k) 136 ++ (s ++ leftEncode l.length ++ l ++ le 4 n) ++ rightEncode 0)
  | .digest k x => some (1, bytepad (encodeString k) 136 ++ x ++ rightEncode 0)
  | .mac k l x => some (2, bytepad (encodeString k) 136 ++ (leftEncode l.length ++ l ++ x) ++ rightEncode 0)
  | .coin s x => some (3, s ++ x)
  | .weights seed => some (4, seed)
  | .hedge seed clock own => some (5, seed ++ le 8 clock ++ own)
  | .coins own ek => some (6, own ++ ek)
  | .stored x => some (7, x)
  | _ => none
theorem split_eq {u v : Use} (e : u.input = v.input) : u.split = v.split := by
  have h (u : Use) : (∃ y ∈ u.split, u.input = ((136, 4), block y.1 ++ y.2)) ∨ u.split = none ∧ u.input.1 = (72, 6) := by
    cases u <;> first | exact .inl ⟨_, rfl, rfl⟩ | exact .inr ⟨rfl, rfl⟩
  rcases h u with ⟨y, a, b⟩ | ⟨a, b⟩ <;> rcases h v with ⟨z, c, d⟩ | ⟨c, d⟩
  · rw [b, d] at e
    rw [a, c, Prod.ext (cut (Prod.mk.inj e).2).1 (cut (Prod.mk.inj e).2).2]
  · rw [← e, b] at d; cases d
  · rw [e, d] at b; cases b
  · rw [a, c]
theorem apart : Apart where
  calls u v a b e := by
    have s := split_eq e
    cases u <;> cases v <;> simp only [Use.split, Option.some.injEq, Prod.mk.injEq, true_and, reduceCtorEq, Fin.reduceEq, false_and] at s
    · obtain ⟨rfl, z⟩ := key_cut a.1 b.1 s
      simp only [List.append_assoc] at z
      obtain ⟨rfl, z₁⟩ := List.append_inj z (a.2.1.trans b.2.1.symm)
      obtain ⟨rfl, z₂⟩ := label_cut a.2.2.1 b.2.2.1 z₁
      rw [le_inj (n := 4) a.2.2.2 b.2.2.2 z₂]; exact .inl rfl
    · obtain ⟨rfl, rfl⟩ := key_cut a b s; exact .inl rfl
    · obtain ⟨rfl, z⟩ := key_cut a.1 b.1 s
      simp only [List.append_assoc] at z
      obtain ⟨rfl, rfl⟩ := label_cut a.2 b.2 z; exact .inl rfl
    · cases (Prod.mk.inj e).2; exact .inl rfl
    · cases (Prod.mk.inj e).2; exact .inr ⟨_, _, .inr ⟨rfl, rfl⟩⟩
    · cases (Prod.mk.inj e).2; exact .inr ⟨_, _, .inl ⟨rfl, rfl⟩⟩
    · obtain ⟨rfl, rfl⟩ := List.append_inj (Prod.mk.inj e).2 (a.trans b.symm); exact .inl rfl
    · obtain ⟨rfl, rfl⟩ := List.append_inj s (a.trans b.symm); exact .inl rfl
    · cases s; exact .inl rfl
    · simp only [List.append_assoc] at s
      obtain ⟨rfl, z⟩ := List.append_inj s (a.1.trans b.1.symm)
      obtain ⟨c, rfl⟩ := List.append_inj z (by simp)
      rw [le_inj (n := 8) a.2.1 b.2.1 c]; exact .inl rfl
    · obtain ⟨rfl, rfl⟩ := List.append_inj s (a.trans b.symm); exact .inl rfl
    · cases s; exact .inl rfl
  names := by
    refine ⟨fun ρ => ?_, fun _ _ => by simp only [Engine.requestBytes, List.append_assoc]; exact List.prefix_append ..,
      fun _ _ _ => by simp only [Keygen.runInput, List.append_assoc]; exact List.prefix_append ..⟩
    have lt : Keygen.roleByte ρ < 9 := by have := (ρ 0).isLt; have := (ρ 1).isLt; unfold Keygen.roleByte; omega
    have : ∀ b < 9, (heads b).Pairwise fun a b => ¬ (a <+: b) ∧ ¬ (b <+: a) := by decide +kernel
    exact (this _ lt).imp fun h x y => (List.prefix_or_prefix_of_prefix y.1 y.2).elim h.1 h.2
  hedge := by decide +kernel

end Refine.Nunatak

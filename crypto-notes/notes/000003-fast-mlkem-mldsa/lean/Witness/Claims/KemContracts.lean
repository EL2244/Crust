import Proof.Twin.KemApi
import TCB.Serves
import Proof.Math.KemSample
import Proof.Math.KemPack
import Proof.Math.KemLayers
import Witness.Claims.Determined
/-!
# The contracts of ML-KEM leave no room

Where FIPS 203 has a result, the precondition holds, the call may not fail, the result is the only one allowed, and the leakage is part of
the public key and the ciphertext.
-/
namespace PQ.Kem.Tight
open Spec Spec.Kem

variable [Perm] {P : Params} {K : Keys}

omit [Perm] in
theorem dot_congr {k f f' g} (h : ∀ i < k, f i = f' i) : dot k f g = dot k f' g := by
  induction k with
  | zero => simp only [dot, List.range_zero, List.foldl_nil]
  | succ k ih =>
    have := ih fun i hi => h i (by omega)
    rw [dot] at this
    rw [dot, dot, List.range_succ, List.foldl_append, List.foldl_append, this, dot]
    simp only [List.foldl_cons, List.foldl_nil, h k (by omega)]

theorem entries {k ρ A B} (h : Expands k ρ A) (h' : Expands k ρ B) : ∀ i < k, ∀ j < k, A i j = B i j :=
  fun i hi j hj => Math.Kem.SampleLoop.unique (h i hi j hj) (h' i hi j hj)

theorem encrypt_congr {ρ A B ek m r} (h : Expands P.k ρ A) (h' : Expands P.k ρ B) : pkeEncrypt P A ek m r = pkeEncrypt P B ek m r := by
  simp only [pkeEncrypt]
  rw [List.map_congr_left fun i hi => by rw [dot_congr fun j hj => entries h h' j hj i (List.mem_range.1 hi)]]

theorem KeyGen.unique {d z ek dk ek' dk'} (h : KeyGen P d z ek dk) (h' : KeyGen P d z ek' dk') : ek = ek' ∧ dk = dk' := by
  obtain ⟨A, a, e⟩ := h
  obtain ⟨B, b, e'⟩ := h'
  have : pkeKeyGen P A d = pkeKeyGen P B d := by
    simp only [pkeKeyGen]
    rw [List.map_congr_left (f := fun i => add _ _) fun i hi => by rw [dot_congr (entries a b i (List.mem_range.1 hi))]]
  rw [keyGenWith, this] at e
  exact Prod.mk.inj (e.trans e'.symm)

theorem Encaps.unique {ek m k c k' c'} (h : Encaps P ek m k c) (h' : Encaps P ek m k' c') : k = k' ∧ c = c' := by
  obtain ⟨A, a, e⟩ := h
  obtain ⟨B, b, e'⟩ := h'
  simp only [encapsWith, encrypt_congr a b] at e e'
  exact Prod.mk.inj (e.trans e'.symm)

theorem Decaps.unique {dk c k k'} (h : Decaps P dk c k) (h' : Decaps P dk c k') : k = k' := by
  obtain ⟨A, a, e⟩ := h
  obtain ⟨B, b, e'⟩ := h'
  simp only [decapsWith, encrypt_congr a b] at e e'
  exact e.trans e'.symm

theorem keygen_determined : (keygen P).Determined := fun i o o' _ l l' h => ⟨id, fun h' => by
  obtain ⟨a, b, rfl, -⟩ := lengths2 l
  obtain ⟨a', b', rfl, -⟩ := lengths2 l'
  obtain ⟨rfl, rfl⟩ : a = a' ∧ b = b' := KeyGen.unique h h'
  rfl⟩

theorem encaps_determined : (encaps P).Determined := fun i o o' _ l l' h => ⟨fun f => f h.1, fun h' => by
  obtain ⟨a, b, s, rfl, -, -, ls⟩ := lengths3 l
  obtain ⟨a', b', s', rfl, -, -, ls'⟩ := lengths3 l'
  obtain ⟨rfl, rfl⟩ : b = b' ∧ a = a' := Encaps.unique h.2.2 h'.2.2
  rw [same_word ls ls' h.2.1 h'.2.1]⟩

theorem decaps_determined : (decaps P).Determined := fun i o o' _ l l' h => ⟨fun f => f h.1, fun h' => by
  obtain ⟨a, s, rfl, -, ls⟩ := lengths2 l
  obtain ⟨a', s', rfl, -, ls'⟩ := lengths2 l'
  obtain rfl : a = a' := Decaps.unique h.2.2 h'.2.2
  rw [same_word ls ls' h.2.1 h'.2.1]⟩

theorem encapsPrepared_determined : (encapsPrepared P K).Determined := fun i o o' ⟨ek, e⟩ l l' h => ⟨id, fun h' => by
  obtain ⟨a, b, rfl, -⟩ := lengths2 l
  obtain ⟨a', b', rfl, -⟩ := lengths2 l'
  obtain ⟨rfl, rfl⟩ : b = b' ∧ a = a' := Encaps.unique (h ek e) (h' ek e)
  rfl⟩

theorem decapsPrepared_determined : (decapsPrepared P K).Determined := fun i o o' ⟨dk, e⟩ l l' h => ⟨id, fun h' => by
  obtain ⟨a, rfl, -⟩ := lengths1 l
  obtain ⟨a', rfl, -⟩ := lengths1 l'
  obtain rfl : a = a' := Decaps.unique (h dk e) (h' dk e)
  rfl⟩

omit [Perm] in
theorem length_dot {k f g} : (dot k f g).length = 256 := by
  induction k with
  | zero => exact List.length_replicate
  | succ k ih =>
    rw [dot] at ih
    rw [dot, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, add, List.length_zipWith, ih]
    simp [multiplyNTTs, List.length_flatMap, List.map_const']

omit [Perm] in
theorem length_encoded : ∀ {l : List Poly}, (∀ f ∈ l, f.length = 256) → (l.flatMap byteEncode12).length = 384 * l.length
  | [], _ => rfl
  | f :: l, h => by
    rw [List.flatMap_cons, List.length_append, byteEncode12, Math.Kem.length_byteEncode 12 (by simpa using h f (by simp)),
      length_encoded fun g m => h g (by simp [m]), List.length_cons]
    omega

/-- The seed of the matrix is the end of the encapsulation key. -/
theorem KeyGen.seed {d z ek dk} (h : KeyGen P d z ek dk) : seedOf P ek = (seeds P d).1 := by
  obtain ⟨A, -, e⟩ := h
  have l : (seeds P d).1.length = 32 := by simp [seeds, G, sha3, take]
  obtain ⟨t, rfl, lt⟩ : ∃ t : Bytes, ek = t ++ (seeds P d).1 ∧ t.length = 384 * P.k := by
    refine ⟨_, (Prod.mk.inj e).1, (length_encoded fun f m => ?_).trans (by simp)⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 m
    rw [add, List.length_zipWith, length_dot, getElem!_pos _ _ (by simpa using hi), List.getElem_map,
      Math.Kem.ntt_layers _ (by simp [noise, samplePolyCBD])]
    simp [Math.Kem.lens]
  rw [seedOf, slice, List.take_of_length_le (by rw [List.length_append]; omega), List.drop_left' lt]

theorem keygen_standard {d z ek dk} (l : d.length = 32) (h : KeyGen P d z ek dk) :
    (keygen P).pre [d ++ z] ∧ (keygen P).post [d ++ z] [ek, dk] ∧ (keygen P).seen [d ++ z] = [seedOf P ek] := by
  have e : (d ++ z).take 32 = d ∧ (d ++ z).drop 32 = z := ⟨List.take_left' l, List.drop_left' l⟩
  refine ⟨?_, ?_, ?_⟩
  · exact show Ends P (seeds P ((d ++ z).take 32)).1 from e.1.symm ▸ let ⟨A, a, _⟩ := h; ⟨A, a⟩
  · exact show KeyGen P ((d ++ z).take 32) ((d ++ z).drop 32) ek dk from e.1.symm ▸ e.2.symm ▸ h
  · exact show [(seeds P ((d ++ z).take 32)).1] = _ by rw [e.1, KeyGen.seed h]

theorem encaps_standard {ek m k c} (h : Encaps P ek m k c) :
    (encaps P).pre [ek, m] ∧ ((encaps P).post [ek, m] [c, k, one] ↔ ekValid P ek) ∧ (encaps P).seen [ek, m] = [ek] :=
  ⟨let ⟨A, a, _⟩ := h; ⟨A, a⟩, ⟨(·.1), (⟨·, rfl, h⟩)⟩, rfl⟩

theorem decaps_standard {s ek h z c k} (ls : s.length = 384 * P.k) (le : ek.length = 384 * P.k + 32) (lh : h.length = 32)
    (d : Decaps P (s ++ ek ++ h ++ z) c k) : let dk := s ++ ek ++ h ++ z
    (decaps P).pre [c, dk] ∧ ((decaps P).post [c, dk] [k, one] ↔ dkValid P dk) ∧ (decaps P).seen [c, dk] = [c, ek ++ h] ∧
      (prepareDk P K).pre [dk] ∧ (prepareDk P K).seen [dk] = [ek ++ h] := by
  have e : publicPart P (s ++ ek ++ h ++ z) = ek ++ h := by
    rw [publicPart, slice, List.take_left' (by simp only [List.length_append]; omega), List.append_assoc, List.drop_left' ls]
  have p : Ends P (seedOf P (ekOf P (s ++ ek ++ h ++ z))) := let ⟨A, a, _⟩ := d; ⟨A, a⟩
  exact ⟨p, ⟨(·.1), (⟨·, rfl, d⟩)⟩, congrArg ([c, ·]) e, p, congrArg ([·]) e⟩

/-- Preparing a key and encapsulating to it is encapsulation, and nothing is seen of the second call. -/
theorem prepared_ek {ek parts s m c k} (h : (prepareEk P K).post [ek] (parts ++ [s])) :
    Keccak.little s = 1 ∧ ¬(prepareEk P K).fails [ek] ∧ (prepareEk P K).seen [ek] = [ek] ∧ (encapsPrepared P K).pre (parts ++ [m]) ∧
      ((encapsPrepared P K).post (parts ++ [m]) [c, k] → (encaps P).post [ek, m] [c, k, one]) ∧
      (encapsPrepared P K).seen (parts ++ [m]) = [] := by
  simp only [prepareEk, encapsPrepared, List.dropLast_concat, List.getLast!_eq_getLast?_getD, List.getLast?_concat, Option.getD_some] at h ⊢
  refine ⟨h.2.1, fun f => f h.1, rfl, ⟨ek, h.2.2⟩, fun e => ⟨h.1, rfl, e ek h.2.2⟩, ?_⟩
  rw [Meaning.seen, hidden (by simp [Sig.inPublic, sig, reads, Param.output, Param.input])]; rfl

theorem seen_decapsPrepared {c parts} : (decapsPrepared P K).seen (c :: parts) = [c] := by
  have : (decapsPrepared P K).sig.inPublic = true :: (K.dk P).map fun _ => false := by
    simp [Sig.inPublic, decapsPrepared, sig, reads, Param.output, Param.input]
  rw [Meaning.seen, this, List.zip_cons_cons, List.filter_cons_of_pos rfl, List.map_cons, hidden (by simp)]; rfl

theorem prepared_dk {dk parts s c k} (h : (prepareDk P K).post [dk] (parts ++ [s])) :
    Keccak.little s = 1 ∧ ¬(prepareDk P K).fails [dk] ∧ (decapsPrepared P K).pre (c :: parts) ∧
      ((decapsPrepared P K).post (c :: parts) [k] → (decaps P).post [c, dk] [k, one]) := by
  simp only [prepareDk, decapsPrepared, List.dropLast_concat, List.getLast!_eq_getLast?_getD, List.getLast?_concat, Option.getD_some] at h ⊢
  exact ⟨h.2.1, fun f => f h.1, ⟨dk, h.2.2⟩, fun e => ⟨h.1, rfl, e dk h.2.2⟩⟩

theorem generated_dk {seed ek parts c k} (h : (keygenPrepared P K).post [seed] (ek :: parts)) :
    ¬(keygenPrepared P K).fails [seed] ∧ (keygenPrepared P K).seen [seed] = (keygen P).seen [seed] ∧ (decapsPrepared P K).pre (c :: parts) ∧
      ∃ dk, (keygen P).post [seed] [ek, dk] ∧ ((decapsPrepared P K).post (c :: parts) [k] → Decaps P dk c k) :=
  let ⟨dk, g, r⟩ := h
  ⟨id, rfl, ⟨dk, r⟩, dk, g, fun e => e dk r⟩

/-- The calls on encoded and on prepared keys have the same preconditions. -/
theorem same_pre {i m} : ((keygenPrepared P K).pre i ↔ (keygen P).pre i) ∧ ((prepareEk P K).pre [i[0]!] ↔ (encaps P).pre [i[0]!, m]) :=
  ⟨.rfl, .rfl⟩

/-- After a failure each byte of the shared key holds its old value or zero, in encapsulation and in decapsulation. -/
theorem spared {m m' p q a b} : ((encaps P).sig.Spared [.ptr p, .ptr q, a, b] m m' →
      ∀ k < 32, m'.cell q.blk (q.off + k) = m.cell q.blk (q.off + k) ∨ m'.cell q.blk (q.off + k) = .byte 0) ∧
    ((decaps P).sig.Spared [.ptr q, a, b] m m' →
      ∀ k < 32, m'.cell q.blk (q.off + k) = m.cell q.blk (q.off + k) ∨ m'.cell q.blk (q.off + k) = .byte 0) :=
  ⟨fun h => h 32 1 [] [(0, 32)] q (.tail _ (.head _)) (by simp), fun h => h 32 1 [] [(0, 32)] q (.head _) (by simp)⟩

/-! ## The hashes that may leak -/

/-- The hash from which an entry of the matrix is sampled. -/
def Entry (P : Params) (ρ : Bytes) (h : Hash) : Prop := ∃ i < P.k, ∃ j < P.k, h = (168, 0x1f, ρ ++ [.ofNat 8 j, .ofNat 8 i])

theorem expands_iff {k ρ A} : Expands k ρ A ↔
    ∀ i < k, ∀ j < k, SampleLoop (Keccak.sponge 168 0x1f (ρ ++ [.ofNat 8 j, .ofNat 8 i])) 0 [] (A i j) := .rfl

omit [Perm] in
theorem matrix (P ρ) : (matrixHashes P ρ).length ≤ P.k * P.k ∧ ∀ h ∈ matrixHashes P ρ, Entry P ρ h :=
  ⟨Nat.le_of_eq (length_grid ..), fun h m => by
    simp only [matrixHashes, List.mem_flatMap, List.mem_map, List.mem_range] at m
    obtain ⟨i, hi, j, hj, rfl⟩ := m
    exact ⟨i, hi, j, hj, rfl⟩⟩

omit [Perm] in
theorem key {ek h : Bytes} (le : ek.length = 384 * P.k + 32) : (keyHashes P (ek ++ h)).length ≤ P.k * P.k + 1 ∧
    ∀ x ∈ keyHashes P (ek ++ h), x = (136, 6, ek) ∨ Entry P (seedOf P ek) x := by
  have e : seedOf P (ek ++ h) = seedOf P ek := by rw [seedOf, seedOf, slice, slice, List.take_left' le, List.take_of_length_le (Nat.le_of_eq le)]
  rw [keyHashes, e, List.take_left' (show ek.length = ekSize P from le)]
  exact ⟨Nat.succ_le_succ (matrix ..).1, fun x m => (List.mem_cons.1 m).imp_right ((matrix ..).2 x)⟩

theorem hashes_keygen {d z ek dk} (l : d.length = 32) (h : KeyGen P d z ek dk) :
    ∀ μ ∈ [keygen P, keygenPrepared P K], μ.Lists [d ++ z] (P.k * P.k) (Entry P (seedOf P ek)) := by
  have e := (keygen_standard l h).2.2
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨⟨_, congrArg (keygen P).hashes e, matrix ..⟩, _, congrArg (keygenPrepared P K).hashes e, matrix ..⟩

theorem hashes_encaps {ek m} : (encaps P).Lists [ek, m] (P.k * P.k) (Entry P (seedOf P ek)) ∧
    (prepareEk P K).Lists [ek] (P.k * P.k) (Entry P (seedOf P ek)) := ⟨⟨_, rfl, matrix ..⟩, _, rfl, matrix ..⟩

theorem hashes_decaps {s ek h z c k} (ls : s.length = 384 * P.k) (le : ek.length = 384 * P.k + 32) (lh : h.length = 32)
    (d : Decaps P (s ++ ek ++ h ++ z) c k) : let p x := x = (136, 6, ek) ∨ Entry P (seedOf P ek) x
    (decaps P).Lists [c, s ++ ek ++ h ++ z] (P.k * P.k + 1) p ∧ (prepareDk P K).Lists [s ++ ek ++ h ++ z] (P.k * P.k + 1) p :=
  have e := decaps_standard (K := K) ls le lh d
  ⟨⟨_, congrArg (decaps P).hashes e.2.2.1, key le⟩, _, congrArg (prepareDk P K).hashes e.2.2.2.2, key le⟩

theorem hashes_prepared {i} : ∀ μ ∈ [encapsPrepared P K, decapsPrepared P K], μ.Lists i 0 fun _ => False := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨⟨[], rfl, .refl, nofun⟩, [], rfl, .refl, nofun⟩

omit [Perm] in
/-- The signatures, on which a trace may depend, are the same for all round functions. -/
theorem same_sigs (π π' : Perm) : (@functions π P K).map (·.2.sig) = (@functions π' P K).map (·.2.sig) := by
  simp only [functions, List.map, keygen, encaps, decaps, prepareEk, prepareDk, keygenPrepared, encapsPrepared, decapsPrepared]

end PQ.Kem.Tight

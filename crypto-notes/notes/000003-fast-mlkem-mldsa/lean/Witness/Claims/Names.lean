import Proof.Twin.DsaApi
import Proof.Twin.KemApi
import Spec.Sha3Api
/-! # The names of the functions that have contracts, and the sizes and alignments of their buffers as in `fastpq.h` -/
namespace PQ.Covered
variable [Perm]

def names (T : String) : List String :=
  ((["512", "768", "1024"].flatMap fun s => ["keygen", "encaps", "decaps", "prepare_ek", "prepare_dk", "keygen_prepared", "encaps_prepared",
      "decaps_prepared"].map fun e => "fastpq_mlkem" ++ s ++ "_" ++ e ++ "_" ++ T) ++
    ["44", "65", "87"].flatMap fun s => ["keygen", "sign", "sign_mu", "verify", "verify_mu", "prepare_sk", "keygen_prepared", "sign_prepared",
      "sign_prepared_mu", "prepare_pk", "verify_prepared", "verify_prepared_mu"].map fun e => "fastpq_mldsa" ++ s ++ "_" ++ e ++ "_" ++ T) ++
    ["fastpq_mldsa_mu_" ++ T, "fastpq_sha3_absorb_" ++ T, "fastpq_sha3_squeeze_" ++ T]

theorem contract {K K' Is T f} (h : f ∈ names T) : ∃ μ, Kem.api K T f μ ∨ Dsa.api K' T f μ ∨ Sha3.api Is T f μ := by
  have pick {α β : Type} {l : List (α × β)} {a} (h : a ∈ l.map (·.1)) : ∃ e ∈ l, e.1 = a := List.mem_map.1 h
  simp only [names, List.mem_append, List.mem_flatMap, List.mem_map] at h
  rcases h with (⟨s, hs, e, he, rfl⟩ | ⟨s, hs, e, he, rfl⟩) | h
  · obtain ⟨s, ms, rfl⟩ := pick (l := [("512", Spec.Kem.p512), ("768", Spec.Kem.p768), ("1024", Spec.Kem.p1024)]) hs
    obtain ⟨e, me, rfl⟩ := pick (l := Kem.functions s.2 K) he
    exact ⟨_, .inl ⟨s, ms, e, me, rfl, rfl⟩⟩
  · obtain ⟨s, ms, rfl⟩ := pick (l := [("44", Spec.Dsa.mldsa44), ("65", Spec.Dsa.mldsa65), ("87", Spec.Dsa.mldsa87)]) hs
    obtain ⟨e, me, rfl⟩ := pick (l := Dsa.functions s.2 K') he
    exact ⟨_, .inr (.inl (.inr ⟨s, ms, e, me, rfl, rfl⟩))⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact ⟨_, .inr (.inl (.inl ⟨rfl, rfl⟩))⟩
    · exact ⟨_, .inr (.inr (.inl ⟨rfl, rfl⟩))⟩
    · exact ⟨_, .inr (.inr (.inr ⟨rfl, 0, by decide, rfl⟩))⟩

/-- Size and alignment of each argument; 0 for a word and for a string of any length. -/
def shape (e : String × Meaning) : List (Nat × Nat) := e.2.sig.params.map fun
  | .buffer n a .. | .pointers n a .. => (n, a)
  | _ => (0, 0)

theorem kem_shapes {K} : ∀ e ∈ [(Spec.Kem.p512, 2, 800, 1632, 768), (Spec.Kem.p768, 3, 1184, 2400, 1088), (Spec.Kem.p1024, 4, 1568, 3168, 1568)],
    let (P, k, ek, dk, ct) := e
    let (a, b) := (576 * k * (k + 1) + 64, 576 * k * (k + 1) + 1024 * k + 128)
    (Kem.functions P K).map shape = [[(ek, 1), (dk, 1), (64, 1)], [(ct, 1), (32, 1), (ek, 1), (32, 1)], [(32, 1), (ct, 1), (dk, 1)],
      [(a, 64), (ek, 1)], [(b, 64), (dk, 1)], [(ek, 1), (b, 64), (64, 1)], [(ct, 1), (32, 1), (a, 64), (32, 1)], [(32, 1), (ct, 1), (b, 64)]] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro _ (rfl | rfl | rfl) <;> rfl

theorem dsa_shapes {K} : ∀ e ∈ [(Spec.Dsa.mldsa44, 4, 4, 1312, 2560, 2420), (Spec.Dsa.mldsa65, 6, 5, 1952, 4032, 3309),
      (Spec.Dsa.mldsa87, 8, 7, 2592, 4896, 4627)],
    let (P, k, l, pk, sk, σ) := e
    let (a, b) := (128 + 1024 * k * l + 832 * (k + l) + 1664 * k, 128 + 1024 * k * l + 1664 * k)
    let text := [(0, 1), (0, 0), (0, 1), (0, 0)]
    (Dsa.functions P K).map shape = [[(pk, 1), (sk, 1), (32, 1)], [(σ, 1), (sk, 1)] ++ text ++ [(32, 1)], [(σ, 1), (sk, 1), (64, 1), (32, 1)],
      [(pk, 1), (σ, 1)] ++ text, [(pk, 1), (σ, 1), (64, 1)], [(a, 64), (sk, 1)], [(pk, 1), (a, 64), (32, 1)],
      [(σ, 1), (a, 64)] ++ text ++ [(32, 1)], [(σ, 1), (a, 64), (64, 1), (32, 1)], [(b, 64), (pk, 1)], [(b, 64), (σ, 1)] ++ text,
      [(b, 64), (σ, 1), (64, 1)]] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro _ (rfl | rfl | rfl) <;> rfl

theorem other_shapes {Is n} : shape ("", Dsa.muC) = [(64, 1), (64, 1), (0, 0), (0, 1), (0, 0), (0, 1), (0, 0)] ∧
    shape ("", Sha3.absorbing Is) = [(220, 8), (0, 1), (0, 0)] ∧ shape ("", Sha3.squeezing Is n) = [(220, 8), (n, 1), (0, 0)] :=
  ⟨rfl, rfl, rfl⟩

omit [Perm] in
/-- Writing the tag into the first 32 bytes of a prepared key does not change what the key represents. -/
theorem tagged {m m' : NistP.Edge.Mem} {p : NistP.Edge.Ptr} (h : ∀ o, 32 ≤ o → m'.cell p.blk (p.off + o) = m.cell p.blk (p.off + o)) :
    (∀ (K : Kem.Keys) P, ∀ s ∈ K.ek P ++ K.dk P, spanCells m' p s = spanCells m p s) ∧
    ∀ (K : Dsa.Keys) P, ∀ s ∈ K.signer P ++ K.verifier P, spanCells m' p s = spanCells m p s := by
  have k (s : Span) (hs : 32 ≤ s.1) : spanCells m' p s = spanCells m p s :=
    List.map_congr_left fun i _ => by simpa only [plus, Nat.add_assoc] using h (s.1 + i) (by omega)
  exact ⟨fun K P s hs => k s (Nat.le_trans (by decide) (K.free P s hs)), fun K P s hs => k s (Nat.le_trans (by decide) (K.free P s hs))⟩

end PQ.Covered

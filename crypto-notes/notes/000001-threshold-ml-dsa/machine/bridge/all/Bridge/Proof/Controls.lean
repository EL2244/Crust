import Bridge.Proof.Verify
/-! Controls: the bounds in SameVerify can be met, and one turn or byte more or less makes the statement false. -/
namespace Bridge
open Threshold Fips204

theorem bounded : ∃ b, Bounded b := ⟨⟨if P.k = 8 then 384 else 256, 0, 336, 0⟩, rfl, rfl⟩

/-- Streams that start with u and v bytes 255, which the samplers skip, and go on with zeros. -/
def late (u v : ℕ) : Xof := ⟨fun _ i => if i < u then 255 else 0, fun _ i => if i < v then 255 else 0⟩
/-- Whether both samplers end on these streams. -/
def ends (u v ball ntt : ℕ) : Bool :=
  (rejNTTPoly (late u v) ⟨ball, 0, ntt, 0⟩ []).isSome && (sampleInBall P (late u v) ⟨ball, 0, ntt, 0⟩ []).isSome

theorem isSome_eq (u v : ℕ) (b : Bound) (M : Octets) :
    (verifyInternal P (late u v) b (.replicate P.pkLen 0) M (.replicate P.sigLen 0)).isSome = ends u v b.ball b.ntt := by
  have h : (sigDecode P (.replicate P.sigLen 0)).2.2.isSome := by
    rw [sigDecode_form, funext (hintBitUnpack_form P)]; decide +kernel
  have a (ρ) : (expandA P (late u v) b ρ).isSome = (rejNTTPoly (late u v) ⟨b.ball, 0, b.ntt, 0⟩ []).isSome := by
    show (every fun _ => every fun _ => rejNTTPoly (late u v) ⟨b.ball, 0, b.ntt, 0⟩ []).isSome = _
    cases rejNTTPoly (late u v) ⟨b.ball, 0, b.ntt, 0⟩ [] with
    | none => decide +kernel
    | some w => simp [every]
  have c (ct) : sampleInBall P (late u v) b ct = sampleInBall P (late u v) ⟨b.ball, 0, b.ntt, 0⟩ [] := rfl
  unfold verifyInternal verifyMu ends
  rw [if_neg (by simp), ← a (pkDecode P (.replicate P.pkLen 0)).1]
  generalize sigDecode P _ = s at h
  generalize pkDecode P _ = k
  obtain ⟨ct, z, _ | _⟩ := s
  · cases h
  simp only [c]
  cases expandA P (late u v) b k.1 <;> cases sampleInBall P (late u v) ⟨b.ball, 0, b.ntt, 0⟩ [] <;> rfl

theorem boundsMatter {b b' : Bound} (hb : Bounded b)
    (h : b' ∈ [{ b with ntt := 335 }, { b with ntt := 337 }, { b with ball := b.ball - 1 }, { b with ball := b.ball + 1 }]) :
    ∃ O, ∃ pk M σ : Octets, M ≠ [] ∧ ¬ Gives O (Fips.verify pk.nat M.nat σ.nat) (verifyInternal P (xof O) b' pk M σ) := by
  have key (u v : ℕ) (d : ends u v b.ball b.ntt ≠ ends u v b'.ball b'.ntt) :
      ∃ O, ∃ pk M σ : Octets, M ≠ [] ∧ ¬ Gives O (Fips.verify pk.nat M.nat σ.nat) (verifyInternal P (xof O) b' pk M σ) := by
    obtain ⟨O, e⟩ := sameHashes.onto (late u v)
    rw [← isSome_eq u v b [0], ← isSome_eq u v b' [0], ← e] at d
    generalize List.replicate P.pkLen (0 : Fin 256) = pk, List.replicate P.sigLen (0 : Fin 256) = σ at d
    refine ⟨O, pk, [0], σ, List.cons_ne_nil _ _, fun g => d ?_⟩
    rw [g.unique (sameVerify O b pk [0] σ hb), if_neg fun c => List.cons_ne_nil _ _ c.2]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact key 0 240 (by dsimp only; rw [hb.1, hb.2]; decide +kernel)
  · exact key 0 243 (by dsimp only; rw [hb.1, hb.2]; decide +kernel)
  · exact key (b.ball - P.tau) 0 (by dsimp only; rw [hb.1, hb.2]; decide +kernel)
  · exact key (b.ball + 1 - P.tau) 0 (by dsimp only; rw [hb.1, hb.2]; decide +kernel)

end Bridge

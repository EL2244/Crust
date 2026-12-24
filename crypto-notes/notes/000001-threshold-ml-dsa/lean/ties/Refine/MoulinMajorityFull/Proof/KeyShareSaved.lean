import Refine.MoulinMajorityFull.Proof.KeyShareBytes
import Refine.MoulinMajorityFull.Proof.KeyShareGame
open Common MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Refine.MoulinMajorityFull.Code
variable {G : Setup} {X : Tables}
attribute [local irreducible] pack unpack

theorem row_length {κ : ℕ → Bytes} (h : ∀ x, (κ x).length = 64) (a n : ℕ) : ((List.range' a n).flatMap κ).length = 64 * n := by
  simp [List.length_flatMap, h, Nat.mul_comm]
theorem row_at {κ : ℕ → Bytes} (h : ∀ x, (κ x).length = 64) {n x : ℕ} (hx : x < n) :
    (((List.range' 1 n).flatMap κ).drop (64 * x)).take 64 = κ (x + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = x + (m + 1) := ⟨n - x - 1, by omega⟩
  rw [← List.range'_append_1, List.flatMap_append, List.drop_left' (row_length h 1 x), List.range'_succ, List.flatMap_cons,
    List.take_left' (h _), Nat.add_comm]

theorem exists_saved (ok : G.Ok) (close : Gapless G) {d : Duty G} (key : KeyInfo) (share : Vals) {H : Here G}
    (laid : Laid G (G.committee H.l.party) d.committee) (point : d.point = G.point H.l.party) (called : H.l.digest.length = 64)
    (origin : d.origin = [] ∨ d.origin.length = 64)
    (keys : ∀ i ∈ G.members (G.committee H.l.party), i ≠ H.l.party → (H.keys i).length = 64) :
    ∃ r : Saved, r.Fits ∧ r.At H.l.party H.keys ∧ r.called = H.l.digest ∧ r.committee = d.committee ∧ r.party = G.point H.l.party ∧
      r.rho = key.rho ∧ r.t = key.t ∧ r.origin = d.origin ∧ r.share = share ∧
      storedAt X d key share H = ⟨X.hashed "cohort" [d.committee], r.bytes X, (r.report X).write⟩ ∧
      savedIn X H.l.digest (storedAt X d key share H).keyShare = some r.clear := by
  obtain ⟨fits, -, count, -⟩ := laid.fits ok ⟨H.l.party, by simp [Setup.members]⟩
  let κ (x : ℕ) : Bytes := if h : ∃ i ∈ G.members (G.committee H.l.party), i ≠ H.l.party ∧ G.point i = x then H.keys h.choose else .replicate 64 0
  have len (x) : (κ x).length = 64 := by
    simp only [κ]; split
    · next h => exact keys _ h.choose_spec.1 h.choose_spec.2.1
    · exact List.length_replicate
  let r : Saved := ⟨H.l.digest, d.committee, G.point H.l.party, key.rho, key.t, d.origin, share, (List.range' 1 (committeeSize d.committee)).flatMap κ⟩
  have hf : r.Fits := ⟨called, fits, ⟨(ok.1 _).1, count ▸ close _⟩, origin, row_length len ..⟩
  have hA : r.At H.l.party H.keys := ⟨count, rfl, fun i hi ne => by
    have home : G.committee i = G.committee H.l.party := by simpa [Setup.members] using hi
    have := (ok.1 i).1; have := home ▸ close i
    have h : ∃ i' ∈ G.members (G.committee H.l.party), i' ≠ H.l.party ∧ G.point i' = G.point i := ⟨i, hi, ne, rfl⟩
    rw [Saved.pair, row_at len (show G.point i - 1 < committeeSize d.committee by omega), Nat.sub_add_cancel (by omega)]
    simp only [κ, dif_pos h]
    rw [(ok.2 _).1.injOn h.choose_spec.1 hi h.choose_spec.2.2]⟩
  have e := storedAt_saved (X := X) ok close hf (d := d) (key := key) hA rfl rfl point.symm rfl rfl rfl
  exact ⟨r, hf, hA, rfl, rfl, rfl, rfl, rfl, rfl, rfl, e, by rw [show storedAt X d key share H = _ from e]; exact savedIn_bytes X hf⟩
end Refine.MoulinMajorityFull

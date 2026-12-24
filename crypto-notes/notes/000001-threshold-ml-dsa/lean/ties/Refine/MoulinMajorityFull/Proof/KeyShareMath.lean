import Refine.MoulinMajorityFull.Proof.TaskMath
import MoulinMajority.Proof.BytePack
open Common MoulinMajority MoulinMajority.Approvals
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Shared.Games Moulin.Proof Refine.MoulinMajorityFull.Code
open Moulin.Engine (nth)

theorem card_on_le {G : Setup} (ok : G.Ok) (ρ : ℕ) : (G.members ρ).card ≤ 128 := by
  have := Finset.card_le_card_of_injOn (s := G.members ρ) (t := Finset.Icc 1 128) G.point
    (fun j _ => by simpa using ok.1 j) (ok.2 ρ).1.injOn
  simpa using this
theorem Laid.fits {G : Setup} {ρ : ℕ} {d : Bytes} (h : Laid G ρ d) (ok : G.Ok) (ne : (G.members ρ).Nonempty) :
    CommitteeFits d ∧ committeeThreshold d = G.threshold ρ ∧ committeeSize d = (G.members ρ).card ∧ committeeClass d = Up.most (G.params ρ) := by
  obtain ⟨h1, h2, h3⟩ := h
  have n128 := card_on_le ok ρ
  obtain ⟨a, b, c⟩ := (ok.2 ρ).2.2.resolve_left ne.ne_empty
  have m : Up.most (G.params ρ) = 32 := by rw [c]; rfl
  obtain ⟨x, y, z, e, rfl⟩ : ∃ x y z e, d = x :: y :: z :: e := by
    match d, h2 with
    | _ :: _ :: _ :: _, _ => exact ⟨_, _, _, _, rfl⟩
    | [], h | [_], h | [_, _], h => simp at h
  simp only [List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil, List.cons.injEq, and_true] at h1
  obtain ⟨rfl, rfl, rfl⟩ := h1
  have et : committeeThreshold (.ofNat 256 (G.threshold ρ) :: .ofNat 256 (G.members ρ).card :: .ofNat 256 (Up.most (G.params ρ) + 65) :: e) = G.threshold ρ :=
    Nat.mod_eq_of_lt (by omega)
  have en : committeeSize (.ofNat 256 (G.threshold ρ) :: .ofNat 256 (G.members ρ).card :: .ofNat 256 (Up.most (G.params ρ) + 65) :: e) = (G.members ρ).card :=
    Nat.mod_eq_of_lt (by omega)
  have ec : committeeClass (.ofNat 256 (G.threshold ρ) :: .ofNat 256 (G.members ρ).card :: .ofNat 256 (Up.most (G.params ρ) + 65) :: e) =
      Up.most (G.params ρ) := by
    show (Up.most (G.params ρ) + 65) % 256 - 65 = _
    omega
  exact ⟨⟨by omega, by omega, by omega, by omega, by rw [en]; exact h2, by rw [en]; exact h3⟩, et, en, ec⟩
theorem CommitteeFits.apart' {d : Bytes} (h : CommitteeFits d) : ∀ j < committeeSize d, ∀ i < j, hostAt d i ≠ hostAt d j := fun j hj i hi e => by
  have := (List.nodup_map_iff_inj_on List.nodup_range).1 h.apart i (by simp; omega) j (by simpa) e
  omega
theorem apart_of {d : Bytes} {n : ℕ} (h : ∀ j < n, ∀ i < j, hostAt d i ≠ hostAt d j) : ((List.range n).map (hostAt d)).Nodup :=
  (List.nodup_map_iff_inj_on List.nodup_range).2 fun i hi j hj e => by
    rcases lt_trichotomy i j with c | c | c
    · exact (h j (by simpa using hj) i c e).elim
    · exact c
    · exact (h i (by simpa using hi) j c e.symm).elim
theorem partyOf_eq_some {d key : Bytes} (h : CommitteeFits d) {s : ℕ} :
    partyOf d key = some s ↔ 1 ≤ s ∧ s ≤ committeeSize d ∧ hostAt d (s - 1) = key := by
  simp only [partyOf, Option.map_eq_some_iff, List.find?_range_eq_some, decide_eq_true_eq, List.mem_range,
    Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
  constructor
  · rintro ⟨p, ⟨e, hp, -⟩, rfl⟩
    exact ⟨by omega, by omega, e⟩
  · rintro ⟨h1, h2, e⟩
    exact ⟨s - 1, ⟨e, by omega, fun i hi c => h.apart' _ (by omega) i hi (c.trans e.symm)⟩, by omega⟩
theorem partyOf_eq_none {d key : Bytes} : partyOf d key = none ↔ ∀ p < committeeSize d, hostAt d p ≠ key := by
  simp [partyOf]

@[simp] theorem hashed_length (X : Tables) (s : String) (p : List Bytes) : (X.hashed s p).length = 64 := by simp [Tables.hashed]
@[simp] theorem imageOf_length (X : Tables) (rho T) : (X.imageOf rho T).length = 64 := hashed_length ..
@[simp] theorem keyHash_length (X : Tables) (rho T) : (X.keyHash rho T).length = 64 := hashed_length ..
theorem packT_length (T : Vec 6 Fq) : (packT T).length = 4416 := by rw [packT, Byte.pack_length]; decide
theorem packT_inj {T T' : Vec 6 Fq} (e : packT T = packT T') : T = T' := by
  have := congrArg (MoulinMajority.unpack [(true, 1536)]) e
  rw [packT, packT, Byte.unpack_pack, Byte.unpack_pack] at this
  funext i
  have u := congrArg (fun v : Vals => (v i).2) this
  have : i.val < 1536 := i.2
  simpa [cut, Form.span, span, ofQ, nth, this] using u
def reportParts (r : Report) : List Bytes := [r.committee, r.«name», List.ofFn r.rho, packT r.t, version, r.origin]
theorem report_write (r : Report) : r.write = encode (reportParts r) := rfl
theorem report_short {r : Report} (h : r.Reads) : ∀ p ∈ reportParts r, p.length ≤ 4416 := by
  obtain ⟨a, b, c⟩ := h
  rcases c with c | c <;> simp [reportParts, packT_length, version_length, *]
theorem report_inj {r r' : Report} (h : r.Reads) (h' : r'.Reads) (e : r.write = r'.write) : r = r' := by
  have := encode_inj (fun p hp => (report_short h p hp).trans_lt (by decide)) (fun p hp => (report_short h' p hp).trans_lt (by decide)) e
  obtain ⟨_, _, _, _, _⟩ := r
  obtain ⟨_, _, _, _, _⟩ := r'
  simp only [reportParts, List.cons.injEq, and_true, true_and] at this
  obtain ⟨rfl, rfl, a, b, rfl⟩ := this
  rw [List.ofFn_injective a, packT_inj b]
theorem report_length {r : Report} (h : r.Reads) : r.write.length ≤ 6 * 4425 := by
  rw [report_write, encode_length]
  exact total_le (m := 4416) (by decide) (l := (reportParts r).map List.length) (by simpa using report_short h)

end Refine.MoulinMajorityFull

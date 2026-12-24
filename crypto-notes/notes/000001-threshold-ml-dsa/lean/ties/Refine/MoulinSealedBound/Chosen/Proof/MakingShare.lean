import Refine.MoulinSealedBound.Chosen.Proof.MakingBase
import Refine.MoulinSealedBound.Chosen.Proof.Wishes
import Refine.MoulinSealedBound.Proof.WrapperOpens
import Refine.MoulinMajority.Join.KeepsWin
/-! # Key generation: the share that the last round returns -/
noncomputable section
namespace Refine.MoulinSealedBound.Chosen
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinMajority.Sealed.OnBytes (Feed Word block Setting Point Proc Want Steps Source faceOf printed)
open MoulinMajority.Sealed.OnBytes.Chosen MoulinMajority.Sealed.OnBytes.Chosen.Making
open MoulinMajority.Sealed.OnBytes.Chosen.RealKem (Purse decaps encaps)
open MoulinMajority.Sessions (types Shares)
open Refine.Moulin (Tables Rest upper slice Laid Formed part ShareIs)
open Moulin.Proof.Box (Ora)
open Refine.Moulin (Here afterFirst keyIn ChannelIs placeOf blockAt partyList CommitteeIs)
open Refine.Moulin.ShutKey (Place InnerAt Shown keyAfter greeting)
open Refine.Moulin.Shut (bareCh)
open Refine.Moulin.Key (keepAt moveSent passed after24 after28)
open MoulinMajority.Sealed.OnBytes (taggers unframe Listing Mark)
open Aeneas.Std.WP
open Refine.MoulinSealed (Waits Tested Wrapped Cuts digest closedBytes Leaves Octets)
variable {G : Setup} {α : Type}

theorem renamed_parts (rid : Dig) (key : KeyInfo) : (renamed rid key).committee = key.committee ∧ (renamed rid key).rho = key.rho ∧ (renamed rid key).t = key.t := by
  simp only [renamed, and_self]
theorem getD_nats {ty : UScalarTy} {l : List (UScalar ty)} {n : ℕ} {f : ℕ → ℕ} (h : nats l = (List.range n).map f) (k : ℕ) :
    (l.map (·.val)).getD k 0 = if k < n then f k else 0 := by
  rw [show l.map (·.val) = _ from h]
  split
  · rw [List.getD_eq_getElem _ _ (by simpa)]; simp
  · rw [List.getD_eq_default _ _ (by simpa using Nat.le_of_not_lt ‹_›)]
theorem points_of {X : Tables} {x j key y z} (h : ShareIs (G := G) X x j key y z) : pointsOf x = z.share := by
  rw [h.rest]
  funext n
  simp only [pointsOf, cut]
  rw [getD_nats h.modP, getD_nats h.modQ]
  refine Prod.ext ?_ ?_ <;> dsimp only <;> split <;> simp
theorem key_of {X : Tables} {T : Site} {x j key y z rid} (h : ShareIs (G := G) X x j (renamed rid key) y z) (home : key.committee = T.home) :
    keyOf T rid x = renamed rid key := by
  obtain ⟨-, -, -, t, e⟩ := h.shared
  have a : block 32 (bytes x.public.key.bytes.val) 0 = key.rho := funext fun k => by
    rw [e]; simp only [block, PK.encode_form, Nat.mul_zero, Nat.zero_add]
    rw [List.getD_append _ _ _ _ (by simp), List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn, (renamed_parts rid key).2.1]
  have c : (fun n : Fin (6 * 256) => (((x.public.key.t.val.map (·.val)).getD n 0 : ℕ) : Fq)) = key.t := funext fun n => by
    rw [show x.public.key.t.val.map (·.val) = _ from t, List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact n.2), List.getElem_ofFn, (renamed_parts rid key).2.2]
    exact ZMod.natCast_zmod_val _
  rw [keyOf, a, c, ← home]; rfl
namespace Machine
variable {M : Machine G} {b : Purse G} {c : Held G} {H H' : Here G}
/-- The share of the code, written and read back, is the record of the process c. -/
theorem holds (hS : Suits M.T G M.X.K) (s : M.Standing b c H') (d : c.proc.depth ≠ 0) {x key v rid} (home : key.committee = M.T.home)
    (h : ShareIs M.X x H.l.party key c.about (Moulin.Key.storedAt H key v)) (hp : H.l.party = M.i) (hd : H.l.digest = H'.l.digest) (hk : H.keys = H'.keys) :
    letI := M.X.ext; ∃ w x', committee.Share.write x = .ok w ∧ committee.Share.read (slice (bytes w.val)) = .ok (some x') ∧ keyOf M.T rid x' = renamed rid key ∧
      bytes x'.public.name.val = List.ofFn c.proc.th ∧ cohortOf M.X x' = c.proc.parts.getD 3 [] ∧
      M.Holds b (renamed rid key, x') (List.ofFn c.proc.th, renamed rid key, v, fun j => if j ∈ G.members key.committee then c.ring j else none) := by
  let F := M.inside b c.about (fun j => if j ∈ G.members key.committee then c.ring j else none) (List.ofFn c.proc.th) [(M.i, renamed rid key, v)]
  have rn := renamed_parts rid key; have home' : (renamed rid key).committee = M.T.home := rn.1.trans home
  have g : F.Good := ⟨⟨hS.laid, s.lists.formed, fun _ => List.length_ofFn, hS.wide⟩, hS.sized, fun y m => by rw [List.mem_singleton.1 m]; exact home',
    fun y m _ => by rw [List.mem_singleton.1 m]; exact ⟨h.rest, s.member⟩⟩
  have bg := s.begun d
  have inj := (hS.laid.ok.2 M.T.home).1.injOn
  have h₁ := h.renumber rn.1 rn.2.1 rn.2.2
  rw [hp] at h₁
  have h₂ : ShareIs M.X x M.i (renamed rid key) F.N.committee (record F.N M.i F.store (renamed rid key) v) := by
    refine ⟨?_, ⟨by simp only [record], by simp only [record]⟩, h₁.home, h₁.index, h₁.modP, h₁.modQ, h₁.rest, h₁.keys.trans (List.flatMap_congr fun p m => ?_), record_sized _ _ _ _ _⟩
    · have := h₁.shared
      rwa [show (Moulin.Key.storedAt H key v).view = List.ofFn c.proc.th from hd.trans bg.2.1] at this
    have m' : p + 1 ∈ (G.members M.T.home).image G.point := by
      rw [hS.laid.dense]; have := List.mem_range.1 m; rw [home'] at this; exact mem_Icc.2 ⟨by omega, this⟩
    obtain ⟨j, hj, e⟩ := mem_image.1 m'
    have cm : G.members (G.committee H.l.party) = G.members M.T.home := by rw [hp, h₁.home, home']
    rw [← e]
    refine Eq.trans ?_ (Fixed.record_key (F := F) g s.member hj).symm
    simp only [Moulin.Key.storedAt, Fixed.listedKey]
    by_cases u : j = M.i
    · rw [dif_neg, if_pos (show j = F.i from u)]; · simp
      rintro ⟨k, mk, ek⟩
      rw [cm, hp] at mk
      exact ne_of_mem_erase mk ((inj (mem_of_mem_erase mk) hj ek).trans u)
    · have ex : ∃ k ∈ (G.members (G.committee H.l.party)).erase H.l.party, G.point k = G.point j := ⟨j, by rw [cm, hp]; exact mem_erase.2 ⟨u, hj⟩, rfl⟩
      rw [dif_pos ex, inj (cm ▸ mem_of_mem_erase ex.choose_spec.1) hj ex.choose_spec.2, hk, bg.2.2 j hj u, if_neg (show ¬ j = F.i from u)]
      show _ = List.ofFn (M.keyAt b j (if _ then _ else _))
      rw [if_pos (home ▸ hj)]
  have S := Moulin.storage M.X hS.laid
  obtain ⟨w, ew, bw⟩ := spec_imp_exists (S.write x M.i _ _ _ h₂)
  obtain ⟨r, er, -, -, rd⟩ := spec_imp_exists (S.read (slice (bytes w.val)))
  obtain ⟨x', rfl, h₃⟩ := rd x M.i _ _ _ h₂ ((bytes_slice' (by rw [bytes_length]; exact w.property)).trans bw)
  have ab : bytes x'.public.committee.bytes.val = c.about := h₃.shared.2.1.1
  exact ⟨w, x', ew, er, key_of h₃ home, h₃.shared.1, by rw [cohortOf, ab, s.parts]; rfl, rfl, h₃.shared.1.symm, points_of h₃, fun j u n k m => s.owns j u n k (by
    dsimp only at m; split at m; exacts [m, nomatch m]), ab ▸ s.lists, ab ▸ g, ab ▸ h₃⟩
end Machine
end Refine.MoulinSealedBound.Chosen

import Refine.MoulinHelpedSealed.ChosenMoves.Proof.MakingBase
/-! # Key generation: the share that the last round returns -/
noncomputable section
namespace Refine.MoulinHelpedSealed.ChosenMoves
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped.Sealed.OnBytes (Feed Word block Setting Point Proc Want Steps Source faceOf printed)
open MoulinHelped.Sealed.OnBytes.ChosenMoves MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
open MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem (Purse decaps encaps)
open MoulinHelped.Sessions (types Shares)
open Refine.Helped (Tables Rest upper slice Laid Formed part ShareIs)
open Moulin.Proof.Box (Ora)
open Refine.Helped (Here afterFirst keyIn ChannelIs placeOf blockAt partyList CommitteeIs)
open Refine.Helped.ShutKey (Place InnerAt Shown keyAfter greeting)
open Refine.Helped.Shut (bareCh)
open Refine.Helped.Key (keepAt moveSent passed after24 after28)
open MoulinHelped.Sealed.OnBytes (taggers unframe Listing Mark)
open Aeneas.Std.WP
open Refine.HelpedLayer (Waits Tested Wrapped Cuts digest closedBytes Leaves Octets)
open Refine.MoulinHelpedSealed.Keys (Fails outer getD_nats points_of isStored blocks_of zip_map pointsOf)
open Refine.MoulinHelpedSealed.Keys.Machine (piece_at list_all ofFn_blockAt lookup_self)
variable {G : Setup} {α : Type}

theorem renamed_parts (rid : Dig) (key : KeyInfo) : (renamed rid key).committee = key.committee ∧ (renamed rid key).rho = key.rho ∧ (renamed rid key).t = key.t := by
  simp only [renamed, and_self]
theorem key_of {X : Tables} {ρ : ℕ} {x j key y z rid} (h : ShareIs (G := G) X x j (renamed rid key) y z) (home : key.committee = ρ) :
    keyOf ρ rid (code rid) x = renamed rid key := by
  obtain ⟨-, -, -, t, e⟩ := h.shared
  have a : block 32 (bytes x.public.key.bytes.val) 0 = key.rho := funext fun k => by
    rw [e]; simp only [block, PK.encode_form, Nat.mul_zero, Nat.zero_add]
    rw [List.getD_append _ _ _ _ (by simp), List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn, (renamed_parts rid key).2.1]
  have c : (fun n : Fin (6 * 256) => (((x.public.key.t.val.map (·.val)).getD n 0 : ℕ) : Fq)) = key.t := funext fun n => by
    rw [show x.public.key.t.val.map (·.val) = _ from t, List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact n.2), List.getElem_ofFn, (renamed_parts rid key).2.2]
    exact ZMod.natCast_zmod_val _
  rw [keyOf, a, c, ← home]; rfl
namespace Machine
variable {M : Machine G} {b : Wallet G} {c : Held G} {H H' : Here G}
/-- The share of the code, written and read back, is the record of the process c. -/
theorem holds (hS : M.Ok) (s : M.Standing b c H') (d : c.proc.depth ≠ 0) {x key v rid} (home : key.committee = M.home)
    (h : ShareIs M.X x H.l.party key c.about.1 (Helped.Key.storedAt H key v)) (hp : H.l.party = M.i) (hd : H.l.digest = H'.l.digest) (hk : H.keys = H'.keys) :
    letI := M.X.ext; ∃ w x', committee.Share.write x = .ok w ∧ moulin_helped.committee.read_share (slice (bytes w.val)) = .ok (some x') ∧ keyOf M.home rid (code rid) x' = renamed rid key ∧
      bytes x'.public.name.val = List.ofFn c.proc.th ∧ bytes x'.public.committee.bytes.val = c.about.1 ∧
      M.Holds b (renamed rid key, x') (List.ofFn c.proc.th, renamed rid key, v, ⟨fun j => if j ∈ G.members key.committee then c.ring j else none, ∅⟩) := by
  let F := M.under b c.about.1 ⟨fun j => if j ∈ G.members key.committee then c.ring j else none, ∅⟩ (List.ofFn c.proc.th) [(M.i, renamed rid key, v)]
  have rn := renamed_parts rid key; have home' : (renamed rid key).committee = M.home := rn.1.trans home
  have g : F.Good := ⟨⟨hS.laid, s.listed.formed, fun _ => List.length_ofFn, hS.wide⟩, hS.sized, fun y m => by rw [List.mem_singleton.1 m]; exact home',
    fun y m _ => by rw [List.mem_singleton.1 m]; exact ⟨h.rest, s.member⟩⟩
  have bg := s.begun d
  have inj := (hS.laid.ok.2 M.home).1.injOn
  have h₁ := h.renumber rn.1 rn.2.1 rn.2.2
  rw [hp] at h₁
  have h₂ : ShareIs M.X x M.i (renamed rid key) F.N.committee (record F.N M.i F.store (renamed rid key) v) := by
    refine ⟨?_, ⟨by simp only [record], by simp only [record]⟩, h₁.home, h₁.index, h₁.modP, h₁.modQ, h₁.rest, h₁.keys.trans (List.flatMap_congr fun p m => ?_), record_sized _ _ _ _ _⟩
    · have := h₁.shared
      rwa [show (Helped.Key.storedAt H key v).view = List.ofFn c.proc.th from hd.trans bg.2.1] at this
    have m' : p + 1 ∈ (G.members M.home).image G.point := by
      rw [hS.laid.dense]; have := List.mem_range.1 m; rw [home'] at this; exact mem_Icc.2 ⟨by omega, this⟩
    obtain ⟨j, hj, e⟩ := mem_image.1 m'
    have cm : G.members (G.committee H.l.party) = G.members M.home := by rw [hp, h₁.home, home']
    rw [← e]
    refine Eq.trans ?_ (Fixed.record_key (F := F) g s.member hj).symm
    simp only [Helped.Key.storedAt, Fixed.listedKey]
    by_cases u : j = M.i
    · rw [dif_neg, if_pos (show j = F.i from u)]; · simp
      rintro ⟨k, mk, ek⟩
      rw [cm, hp] at mk
      exact ne_of_mem_erase mk ((inj (mem_of_mem_erase mk) hj ek).trans u)
    · have ex : ∃ k ∈ (G.members (G.committee H.l.party)).erase H.l.party, G.point k = G.point j := ⟨j, by rw [cm, hp]; exact mem_erase.2 ⟨u, hj⟩, rfl⟩
      rw [dif_pos ex, inj (cm ▸ mem_of_mem_erase ex.choose_spec.1) hj ex.choose_spec.2, hk, bg.2.2 j hj u, if_neg (show ¬ j = F.i from u)]
      show _ = List.ofFn (M.keyAt b j (if _ then _ else _))
      rw [if_pos (home ▸ hj)]
  have S := Helped.storage M.X hS.laid
  obtain ⟨w, ew, bw⟩ := spec_imp_exists (S.write x M.i _ _ _ h₂)
  obtain ⟨r, er, -, -, rd⟩ := spec_imp_exists (S.read (slice (bytes w.val)))
  obtain ⟨x', rfl, h₃⟩ := rd x M.i _ _ _ h₂ ((bytes_slice' (by rw [Rust.bytes_length]; exact w.property)).trans bw)
  have ab : bytes x'.public.committee.bytes.val = c.about.1 := h₃.shared.2.1.1
  exact ⟨w, x', ew, er, key_of h₃ home, h₃.shared.1, ab, rfl, h₃.shared.1.symm, points_of h₃, fun j k m => s.owns j k (by
    dsimp only at m; split at m; exacts [m, nomatch m]), ab ▸ s.listed, ab ▸ g, fun j n => if_neg (home ▸ n), ab ▸ h₃⟩
end Machine
end Refine.MoulinHelpedSealed.ChosenMoves

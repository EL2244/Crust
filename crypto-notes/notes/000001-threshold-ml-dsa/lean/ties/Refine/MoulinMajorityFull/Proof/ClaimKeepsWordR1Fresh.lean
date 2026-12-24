import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordDigest
import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordR1Low
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Function Shared.Games Common
variable {G : Setup} {X : Tables}

theorem laid_count {ρ : ℕ} {d : Bytes} (hG : G.Ok) (hL : Laid G ρ d) : committeeSize d = #(G.members ρ) := by
  have hn := card_on_le hG ρ
  have e : d.getD 1 0 = (d.take 3).getD 1 0 := by simp only [List.getD_eq_getElem?_getD, List.getElem?_take]; rfl
  unfold committeeSize; rw [e, hL.1]; simp [Fin.ofNat, Nat.mod_eq_of_lt (show #(G.members ρ) < 256 by omega)]
theorem laid_bytes_lt {ρ : ℕ} {d : Bytes} (hG : G.Ok) (hL : Laid G ρ d) : d.length < 2 ^ 100 := by
  have hn := card_on_le hG ρ
  rw [hL.2.1]; omega
theorem laid_parties {k : Kit G} (hk : k.Ok) {ρ : ℕ} {d : Bytes} (hL : Laid G ρ d) :
    ∀ n, 1 ≤ n → n ≤ committeeSize d → ∃ j, partyAt (G := G) ρ n = some j := by
  intro n h1 h2
  rw [laid_count hk.1 hL] at h2
  have hin : ∀ j ∈ G.members ρ, G.point j ∈ Finset.Icc 1 #(G.members ρ) := fun j hj => by
    have e : G.committee j = ρ := by simpa [Setup.members] using hj
    have := hk.2.1 j; rw [e] at this
    exact Finset.mem_Icc.2 ⟨(hk.1.1 j).1, this⟩
  obtain ⟨j, hj, e⟩ := Finset.surj_on_of_inj_on_of_card_le (s := G.members ρ) (t := Finset.Icc 1 #(G.members ρ))
    (fun j _ => G.point j) hin (fun a b ha hb e => (hk.1.2 ρ).1.injOn ha hb e) (by simp) n (Finset.mem_Icc.2 ⟨h1, h2⟩)
  have hh : G.committee j = ρ := by simpa [Setup.members] using hj
  have : (partyAt (G := G) ρ n).isSome := by
    unfold partyAt
    exact List.find?_isSome.2 ⟨j, List.mem_finRange j, by simp [hh, e]⟩
  exact Option.isSome_iff_exists.1 this

theorem label_committee_short : (label "cohort").length < 2 ^ 100 := by
  have : (label "cohort").length = 17 := by decide
  omega
theorem committee_apart {hist asked : List Point} (hc : ¬ Collides X hist asked) {a b : Bytes} (ha : a.length < 2 ^ 100)
    (hb : b.length < 2 ^ 100) (hpa : committeePt a ∈ asked) (hpb : committeePt b ∈ hist) (e : hashOf X a = hashOf X b) : a = b := by
  have e1 : X.hashOf "cohort" [a] = X.hashOf "cohort" [b] := List.ofFn_injective e
  have e2 := hash_apart hc hpa (List.mem_append_left _ hpb) e1
  obtain ⟨-, e3⟩ := encode_head label_committee_short label_committee_short e2
  exact (encode_head ha hb e3).1
theorem committee_fresh (hG : G.Ok) {hist asked : List Point} (hc : ¬ Collides X hist asked) {ws : List (ℕ × Bytes)} {s : St G}
    {d : Hosts G} (hR : CommitteesTied X hist ws s d) {ρ : ℕ} {data : Bytes} (hL : Laid G ρ data)
    (hnew : ∀ x ∈ ws, x.2 ≠ data) (hp : committeePt data ∈ asked) : ∀ x ∈ s.committees, x.2.2 ≠ hashOf X data := by
  intro x hx e
  have hw : (x.1, x.2.1) ∈ ws := by rw [← hR.world]; exact List.mem_map.2 ⟨x, hx, rfl⟩
  rw [hR.hashes x hx] at e
  exact hnew _ hw (committee_apart hc (laid_bytes_lt hG hL) (laid_bytes_lt hG (hR.bytes x hx)) hp (hR.seen x hx) e.symm).symm

def St.registered (s : St G) (ρ : ℕ) (data y : Bytes) : St G := { s with committees := (ρ, data, y) :: s.committees }

theorem committeeBy_mem {s : St G} {y : Bytes} {v : ℕ × Bytes} (h : s.committeeBy y = some v) : (v.1, v.2, y) ∈ s.committees := by
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
  have e : x.2.2 = y := by simpa using List.find?_some hx
  rw [← e]; exact List.mem_of_find?_eq_some hx
theorem committeeBy_cons {s : St G} {ρ : ℕ} {data y₀ : Bytes} (hf : ∀ x ∈ s.committees, x.2.2 ≠ y₀) {y : Bytes} {v : ℕ × Bytes}
    (h : s.committeeBy y = some v) : (s.registered ρ data y₀).committeeBy y = some v := by
  have hne : y₀ ≠ y := fun e => hf _ (committeeBy_mem h) e.symm
  unfold St.committeeBy St.registered at *
  rw [List.find?_cons_of_neg (by simpa using hne)]; exact h
theorem committeeBy_of_cons {s : St G} {ρ : ℕ} {data y₀ y : Bytes} {v : ℕ × Bytes}
    (h : (s.registered ρ data y₀).committeeBy y = some v) : (v = (ρ, data) ∧ y = y₀) ∨ s.committeeBy y = some v := by
  unfold St.committeeBy St.registered at *
  by_cases e : y₀ = y
  · rw [List.find?_cons_of_pos (by simpa using e)] at h; exact Or.inl ⟨(Option.some.inj h).symm, e.symm⟩
  · rw [List.find?_cons_of_neg (by simpa using e)] at h; exact Or.inr h

theorem CommitteesTied.registered {k : Kit G} (hk : k.Ok) {hist hist' : List Point} {ws : List (ℕ × Bytes)} {s : St G}
    {d : Hosts G} (hR : CommitteesTied X hist ws s d) {ρ : ℕ} {data : Bytes} (hL : Laid G ρ data)
    (hf : ∀ x ∈ s.committees, x.2.2 ≠ hashOf X data) (hh : ∀ z ∈ hist, z ∈ hist') (hp : committeePt data ∈ hist') :
    CommitteesTied X hist' ((ρ, data) :: ws) (s.registered ρ data (hashOf X data)) (dutyCommittee d ρ data (hashOf X data)) where
  world := by simp only [St.registered, List.map_cons, hR.world]
  hashes := fun x hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    exacts [rfl, hR.hashes x hx]
  duty := by simp only [St.registered, dutyCommittee, List.map_cons, hR.duty]
  laid := fun x hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    exacts [laid_parties hk hL, hR.laid x hx]
  bytes := fun x hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    exacts [hL, hR.bytes x hx]
  inj := fun x hx x' hx' e => by
    rcases List.mem_cons.1 hx with rfl | hx <;> rcases List.mem_cons.1 hx' with rfl | hx'
    exacts [rfl, absurd e.symm (hf x' hx'), absurd e (hf x hx), hR.inj x hx x' hx' e]
  seen := fun x hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    exacts [hp, hh _ (hR.seen x hx)]

theorem DiskTied.registered {k : Kit G} {s : St G} {d : Hosts G} {h : Party G} {disk : Dig → Option Bytes}
    (hD : DiskTied k X s d h disk) {ρ : ℕ} {data y₀ : Bytes} (hf : ∀ x ∈ s.committees, x.2.2 ≠ y₀) :
    DiskTied k X (s.registered ρ data y₀) (dutyCommittee d ρ data y₀) h disk :=
  { toStored := hD.toStored, ofStored := hD.ofStored, ofDuty := hD.ofDuty, keyShares := hD.keyShares
    committees := fun y nm r b hl e => let ⟨ρ', e'⟩ := hD.committees y nm r b hl e; ⟨ρ', committeeBy_cons hf e'⟩ }
end Refine.MoulinMajorityFull

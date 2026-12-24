import RobustTables.Witness.Controls.Audit

/-! # Control: the set of audited attempts stands before Commit -/
noncomputable section
namespace RobustTables.Witness.Controls
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open MoulinCores (Chal)
open MoulinTables.Witness (few Same Steady)
variable {X : Firm (few 0)} {G : Fix X} {key : Key} {ε : ℝ} {msg : Bytes} {c : Chal}

/-- A list on attempt 0, a second pass with `K = {0}`, and (A1). It gives the value under the lock, and the answer to (A1). -/
def signAudit (msg : Bytes) : X.Player (Vec 5 Fq × Option (Salt × X.Claimed)) := do
  let y ← serveOn 0 (auditedList msg) 1; let b ← openFirst 0 y
  act (.pass 0 0 {0}); let a ← act (.audit 0 0)
  pure (b.2, a)
/-- One batch with no audited attempt, and then `signAudit`. -/
def lateAudit (msg : Bytes) : X.Player (Vec 5 Fq × Option (Salt × X.Claimed)) := do stockUp 0 (fun _ => ∅) 1; signAudit msg
theorem signAudit_ends {r : Rules X} {F W V} (ok : X.Fine ∅ ∅ ε) (three : Threes X) (hc : Steady G.H key msg c) (h : Stocked key 0 (fun _ => ∅) 1 1 F W) :
    Ends r ∅ ∅ 1 G key (fun z s => Same V s.2.2 ∧ (V.Passes key ⟨0, 0, 0⟩ c → z.1 = answer key V 0 c) ∧ (¬ r.onePass → shownMask z.2 = (V.nonces 0).mask) ∧
      (r.onePass → z.2 = none)) (signAudit msg) (F, W, V) := by
  have nd : (auditedList msg).items.Nodup := by simp [auditedList, Listing.items]
  refine ends_then (on_serve (l := auditedList msg) ok.ok.profile ok.ok.rings rfl hc h.keyed rfl (by simp [auditedList])
    (by simp [Allows, makers, three.crew]) (by simp [auditedList, Listing.items, h.marks, h.took, number])) fun y F₁ W₁ V₁ s => ?_
  obtain ⟨D, hv⟩ := s.view
  have p0 : position y.1 0 = ⟨0, 0, 0⟩ := by rw [hv]; rfl
  obtain rfl : F₁ = F := s.front
  have same : Same V V₁ := s.same
  have last (b : Vec 5 Fq) (hb : V.Passes key ⟨0, 0, 0⟩ c → b = answer key V 0 c) : Ends r ∅ ∅ 1 G key (fun z s => Same V s.2.2 ∧
      (V.Passes key ⟨0, 0, 0⟩ c → z.1 = answer key V 0 c) ∧ (¬ r.onePass → shownMask z.2 = (V.nonces 0).mask) ∧ (r.onePass → z.2 = none))
      (do act (.pass 0 0 {0}); let a ← act (.audit 0 0); pure (b, a)) (F₁, W₁, V₁) := by
    by_cases k : r.onePass
    · refine ends_gives (a := ()) (s' := (F₁, W₁, V₁)) (by simp [moveBy, h.stage, k, fixed_pure]) (ends_gives (a := none) (s' := (F₁, W₁, V₁)) ?_
        (ends_pure ⟨same, hb, fun x => absurd k x, fun _ => rfl⟩))
      simp only [moveBy, Firm.move]; rw [if_neg (by simp [three.audits, h.chosen])]; rfl
    · refine ends_gives (a := ()) (by simp only [moveBy]; rw [if_pos (.inr ⟨k, by simp [h.stage]⟩)]; rfl)
        (on_audit ⟨by simp [three.audits, Front.move], by simp [members]⟩ (ends_pure ⟨same, hb, fun _ => funext fun i => ?_, fun x => absurd x k⟩))
      simp [shownMask, claimed, Named.atZero, Points.fill, Points.phi, same.1]
  by_cases pass : V.Passes key ⟨0, 0, 0⟩ c
  · exact on_open ok.ok.profile ok.ok.rings rfl rfl rfl nd s (by simp [auditedList]) (p0 ▸ pass) (last _ fun _ => by rw [p0])
  · simp only [openFirst, LawfulMonad.bind_assoc, pure_bind]
    exact on_hash (on_hash (last _ fun x => absurd x pass))
/-- **Played with a second pass.** One holder signs alone, and the message has the challenge `c`. If a party takes a new set `K` after its Commit, then in each
run of the script whose test passes, the released value less the mask in (A1) is `c s₁`, and some run has this test pass. In the game the same script gets no
answer to (A1). -/
theorem tally_played (ok : X.Fine ∅ ∅ ε) (three : Threes X) (hk : KeyTest key.2) (hc : Steady G.H key msg c) :
    let run := fixed G.all (runBy { onePass := False } ∅ ∅ 1 key (lateAudit msg) ({}, {}, {}))
    (∀ y ∈ run.support, y.2.2.2.Passes key ⟨0, 0, 0⟩ c → y.1.1 - shownMask y.1.2 = modq (scale c key.2.1)) ∧
    (∃ y ∈ run.support, y.2.2.2.Passes key ⟨0, 0, 0⟩ c) ∧ ∀ y ∈ (fixed G.all (played ∅ ∅ 1 key (lateAudit (X := X) msg))).support, y.1.2 = none := by
  have hK (r : Rules X) (b : Name) : (∅ : Finset Name) ⊆ {b} ∧ (r.audits → b ∉ (∅ : Finset Name)) := by simp
  have stock (r : Rules X) := stockUp_ends (G := G) (K := fun _ => ∅) ok three (notMem_empty 0) hk (hK r) (le_refl 1)
  have same {V V' : Vault (few 0)} (h : Same V V') : V'.Passes key ⟨0, 0, 0⟩ c ↔ V.Passes key ⟨0, 0, 0⟩ c := by simp only [Vault.Passes, h.1, h.2.1]
  refine ⟨ends_then (P := fun (z : Vec 5 Fq × Option (Salt × X.Claimed)) s => s.2.2.Passes key ⟨0, 0, 0⟩ c → z.1 - shownMask z.2 = _) (stock _) fun _ F W V h =>
    (signAudit_ends ok three hc h).mono fun _ _ e pass => by rw [e.2.1 ((same e.1).1 pass), e.2.2.1 id, answer, add_sub_cancel_left], ?_,
    runBy_all ∅ ∅ 1 key _ ▸ ends_then (P := fun (z : Vec 5 Fq × Option (Salt × X.Claimed)) _ => z.2 = none) (stock {}) fun _ F W V h =>
      (signAudit_ends ok three hc h).mono fun _ _ e => e.2.2.2 trivial⟩
  obtain ⟨y, hy, pass⟩ := stockUp_sure (G := G) (K := fun _ => ∅) ok three (notMem_empty 0) hk (hK { onePass := False }) (le_refl 1)
  obtain ⟨z, hz⟩ := (fixed G.all (runBy { onePass := False } ∅ ∅ 1 key (signAudit msg) y.2)).support_nonempty
  exact ⟨z, mem_seq.2 ⟨y, hy, hz⟩, (same (signAudit_ends ok three hc (stock _ y hy) z hz).1).2 (pass _ one_pos c)⟩

end RobustTables.Witness.Controls

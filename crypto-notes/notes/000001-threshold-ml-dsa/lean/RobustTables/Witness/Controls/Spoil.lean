import RobustTables.Witness.Controls.Audit

/-! # Control: a batch on which a party is ready is never spoiled -/
noncomputable section
namespace RobustTables.Witness.Controls
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open MoulinCores (Chal)
open MoulinTables.Witness (few Same Steady)

/-- **The true rule,** on single moves from any state: a party that becomes ready makes its batch live, a spoil of a live batch changes nothing, and an item of a batch that is not spoiled
does not show. -/
theorem spoil_refused {p : Profile} {X : Firm p} (C C' : Finset p.Party) (Q : ℕ) (key : Key) (F : X.Front) (W : X.Held) (V : Vault p) (b : Name) :
    (∀ j, F.stage j b = .locked → b ∉ F.spoiled → b ∈ (F.note ∅ (.ready j b)).live) ∧
    (b ∈ F.live → Firm.move C C' Q key (.spoil b) (F, W, V) = pure ((), F, W, V)) ∧
    ∀ y, X.batch y ∉ F.spoiled → Firm.move C C' Q key (.shown y) (F, W, V) = pure (none, F, W, V) :=
  ⟨fun j a n => by simp [Front.note, a, n], fun h => by simp [Firm.move, Front.note, h], fun y h => by simp [Firm.move, h]⟩
/-- **A spoil before ready is granted:** the nonces and masks of the batch then show. -/
theorem spoil_granted {p : Profile} {X : Firm p} (C C' : Finset p.Party) (Q : ℕ) (key : Key) (F : X.Front) (W : X.Held) (V : Vault p) (a : Name)
    (h : X.batch (.attempt a) ∉ F.live) (m : .attempt a ∈ W.desk.book.made) : let F' := F.note ∅ (.spoil (X.batch (.attempt a)))
    Firm.move C C' Q key (.shown (.attempt a)) (F', W, V) = pure (some ((V.nonces a).x, (V.nonces a).mask), F', W, V) := by
  simp [Firm.move, Front.note, h, m, hidden]

variable {X : Firm (few 0)} {G : Fix X} {key : Key} {ε : ℝ} {msg : Bytes} {c : Chal}
/-- A look at attempt 0, and a list on it. It gives the value under the lock, and the mask `μ` that has shown. -/
def lookAndSign (msg : Bytes) : X.Player (Vec 5 Fq × Vec 5 Fq) := do
  let v ← act (.shown (.attempt 0)); let y ← serveOn 0 (auditedList msg) 1; let b ← openFirst 0 y
  pure (b.2, (v.map Prod.snd).getD 0)
/-- **Played with a spoil after ready.** One holder signs alone, and the message has the challenge `c`. The game runs up to Commit on one batch, the batch is then marked as spoiled, and the
game runs on. In each run whose test passes, the released value less the mask that has shown is `c s₁`, and some run has this test pass. -/
theorem spoil_played (ok : X.Fine ∅ ∅ ε) (three : Threes X) (hk : KeyTest key.2) (hc : Steady G.H key msg c) :
    let stock := fixed G.all (played ∅ ∅ 1 key (stockUp (X := X) 0 (fun _ => ∅) 1))
    (∀ y ∈ stock.support, y.2.2.2.Passes key ⟨0, 0, 0⟩ c → ∀ z ∈ (fixed G.all (runBy {} ∅ ∅ 1 key (lookAndSign msg) ({ y.2.1 with spoiled := {0} }, y.2.2))).support,
      z.1.1 - z.1.2 = modq (scale c key.2.1)) ∧ ∃ y ∈ stock.support, y.2.2.2.Passes key ⟨0, 0, 0⟩ c := by
  have hK (b : Name) : (∅ : Finset Name) ⊆ {b} ∧ (({} : Rules X).audits → b ∉ (∅ : Finset Name)) := by simp
  intro stock
  rw [show stock = _ from congrArg (fixed G.all) (runBy_all ∅ ∅ 1 key _).symm]
  refine ⟨fun ⟨_, F, W, V⟩ hy pass => ?_, ?_⟩
  · have h : Stocked key 0 (fun _ => ∅) 1 1 F W := stockUp_ends (G := G) ok three (notMem_empty 0) hk hK (le_refl 1) _ hy
    have nd : (auditedList msg).items.Nodup := by simp [auditedList, Listing.items]
    show Ends {} ∅ ∅ 1 G key (fun (z : Vec 5 Fq × Vec 5 Fq) _ => z.1 - z.2 = modq (scale c key.2.1)) (lookAndSign msg) ({ F with spoiled := {0} }, W, V)
    refine ends_gives (a := some (hidden V (.attempt 0))) (s' := ({ F with spoiled := {0} }, W, V)) ?_ ?_
    · simp only [moveBy, Firm.move]; rw [if_pos (by simp [three.batch, number, h.made])]; rfl
    refine ends_then (on_serve (l := auditedList msg) ok.ok.profile ok.ok.rings rfl hc h.keyed rfl (by simp [auditedList])
      (by simp [Allows, makers, three.crew]) (by simp [auditedList, Listing.items, h.marks, h.took, number])) fun y F₁ W₁ V₁ s => ?_
    obtain ⟨D, hv⟩ := s.view
    have p0 : position y.1 0 = ⟨0, 0, 0⟩ := by rw [hv]; rfl
    refine on_open ok.ok.profile ok.ok.rings rfl rfl rfl nd s (by simp [auditedList]) (p0 ▸ pass) (ends_pure ?_)
    rw [p0]; simp [answer, hidden]
  · obtain ⟨y, hy, pass⟩ := stockUp_sure (G := G) (K := fun _ => ∅) ok three (notMem_empty 0) hk hK (le_refl 1)
    exact ⟨y, hy, pass _ one_pos c⟩

end RobustTables.Witness.Controls

import Refine.MoulinMajorityFull.Proof.JoinPlanKeysEarly
import Refine.MoulinMajorityFull.Proof.JoinPlanSignsD
import Refine.MoulinMajorityFull.Proof.StartSeamK
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common Refine.MoulinMajorityFull.Send
variable {G : Setup}
variable (K : Kem) (X : Tables) (d : Duty G) (hG : G.Ok)
include hG

theorem Send.batch_seam_packed {S key} {sz : Size} (hk : sz.slots ≠ 0) (ht : (Task.batch S key sz : MoulinMajority.Task G).Ok)
    {I : RunOf G → Cont G (Last (ReadyBatch × OutputShares)) → Prop}
    (hI : ∀ r k, Late' (fun y : ReadyBatch × OutputShares => (∀ τ, 32 ≤ τ → y.1.image τ = none) ∧ y.1.key = key) X K d
      (Task.batch S key sz : MoulinMajority.Task G).afterCommit 2 r k → r.passed = true → r.party ∈ (Task.batch S key sz : MoulinMajority.Task G).signers → I r k) :
    Seam X (.batch S key sz) (fun r => r.kind = 2 ∧ r.slots ≠ 0 ∧ ¬ r.passed ∧ r.party ∈ (Task.batch S key sz : MoulinMajority.Task G).signers)
      (fun κ => ∀ τ, 32 ≤ τ → κ.revealed τ = none) (batchRestK K d key) I := by
  rintro r H c p x κ H' L hS k5 ⟨k2, sl, np, hi⟩ few f18 hx ⟨l, seeds, bare, -⟩
  obtain ⟨K0, k0, w0⟩ := sz
  obtain ⟨k1, rfl⟩ : ∃ k1, k0 = k1 + 1 := ⟨k0 - 1, by simp at hk; omega⟩
  replace f18 : r.round = 18 := f18
  obtain ⟨z, en, parts, -, sd⟩ := hS.run k5
  have hT : H'.l.task = .batch S key ⟨K0, k1 + 1, w0⟩ := by rw [l]; exact hS.task
  have hkH : H'.l.task.slots ≠ 0 := by rw [hT]; simp [Task.slots]
  have hp : H'.passed =
      { H' with l := { H'.l with runBelow := .inr 0, task := H'.l.task.afterCommit, n := 17 }, past := (Transcript.afterCommit ⟨H'.l.task, H'.past⟩).past } :=
    if_neg hkH
  let t' : MoulinMajority.Task G := .batch (Task.batch S key ⟨K0, k1 + 1, w0⟩ : MoulinMajority.Task G).signers key K0
  have ht' : t'.Ok := Task.Ok.after hG ht
  let H₁ : Here G := H'.passed
  have fl : Flying t' r.party 2 0 17 H₁ :=
    ⟨by show H'.passed.l.task = _; rw [hp, hT]; rfl, by show H'.passed.l.party = _; rw [hp]; show H'.l.party = _; rw [l]; exact hS.party,
     by show H'.passed.bare = _; rw [hp]; exact bare.trans hS.bare, by show H'.passed.l.attempts = _; rw [hp]; show H'.l.attempts = _; rw [l]; exact z,
     .inl ⟨rfl, rfl, by show H'.passed.l.n = _; rw [hp], le_rfl, by show ∀ y ∈ H'.passed.seeds, _; rw [hp]; exact seeds ▸ sd⟩⟩
  obtain ⟨keep, word, e⟩ : ∃ keep word, Run.prog (batchRestK K d key (.done κ)) H' =
      Run.prog (late K keep (serve d keep) ((·, keep) <$> openMaskedKey t' r.party key word κ.revealed) >>= pure) H₁ := by
    refine ⟨enterKeep H'.l.task H'.l.party (passOut κ H'.l.party H'.l.task H'.own) H'.wide d.share, (H₁.reply 4).word, ?_⟩
    rw [bind_pure, ← withKeep_late, ← fl.party]
    conv_rhs => rw [← fl.task]
    simp only [Run.prog, batchRestK, StateT.run_bind, pass_run, pure_bind, StateT.run_get]
    rfl
  have R := ran (X := X) (K := K) hG ht' hi d keep fl L _ (goes_map (f := (·, keep))
    (Q := fun y : ReadyBatch × OutputShares => (∀ τ, 32 ≤ τ → y.1.image τ = none) ∧ y.1.key = key) (goes_loading hi key word κ.revealed True few))
  rw [e]
  rcases hn : next X (Run.prog (late K keep (serve d keep) ((·, keep) <$> openMaskedKey t' r.party key word κ.revealed) >>= pure) H₁) L with
    ⟨(_ | _ | _ | _ | _) | ⟨v, H₃⟩, l'⟩ | ⟨m, k', l'⟩ | _ | _ <;> rw [hn] at R <;> try exact R.elim
  · obtain ⟨s, k, es⟩ : ∃ s k, (·, keep) <$> openMaskedKey t' r.party key word κ.revealed = .send s k := ⟨_, _, rfl⟩
    obtain ⟨m, em, -⟩ := message_ends (X := X) (H := H₁.staged s.step) (s.body keep) fl.bare fun _ => by
      rcases fl.kind with ⟨-, -, u, -, v⟩ | ⟨u, -⟩
      exacts [⟨by show H₁.l.n ≠ 0; omega, v⟩, by omega]
    rw [es, send_next keep _ s k pure H₁ L m (em L)] at hn
    split at hn <;> cases hn
  · exact absurd R.2.2.2.1 (by unfold tested; omega)
  · obtain ⟨rfl, -, one, -, H₂, kf, ek, l₂, s₂, b₂, -, -, w⟩ := R
    have hh := heard_eq (X := X) r c p
    have hkp : (r.heard X c p).kept (.batch S key ⟨K0, k1 + 1, w0⟩) (m.getD []) =
        { r.heard X c p with round := packedPassAt, passed := true } :=
      kept_pass _ _ _ (by rw [hh]; exact ⟨hk, k2, sl, np, by rw [f18]; rfl⟩)
    have dg := hS.digest (X := X) ht k5 hx
    have hl1 : H₁.l = { H'.l with runBelow := .inr 0, task := H'.l.task.afterCommit, n := 17 } := by show H'.passed.l = _; rw [hp]
    have hH₂ : H₂.l.task = (Task.batch S key ⟨K0, k1 + 1, w0⟩ : MoulinMajority.Task G).afterCommit ∧ H₂.l.party = r.party ∧ H₂.l.n = 17 ∧
        H₂.l.attempts = 0 ∧ H₂.l.parts = r.parts ∧ H₂.l.sid = (headLink X c H x).sid ∧ H₂.l.digest = (headLink X c H x).digest := by
      rw [l₂, hl1]
      refine ⟨by show H'.l.task.afterCommit = _; rw [hT], by show H'.l.party = _; rw [l]; exact hS.party, rfl,
        by show H'.l.attempts = _; rw [l]; exact z, by show H'.l.parts = _; rw [l]; exact parts,
        by show H'.l.sid = _; rw [l], by show H'.l.digest = _; rw [l]⟩
    have hb₂ : H₂.bare = false := b₂.trans (by show H'.passed.bare = false; rw [hp]; exact bare.trans hS.bare)
    refine ⟨m, k', rfl, ?_, one, fun a => by omega⟩
    rw [hkp]
    exact hI _ _ ⟨keep, H₂, kf, ek, ⟨hH₂.1, by rw [hh]; exact hH₂.2.1.trans rfl, hb₂, by rw [hh]; exact .inl k2,
      fun _ => ⟨hH₂.2.2.2.1, by rw [hH₂.2.2.1]; rfl, by rw [hh]; exact hH₂.2.2.2.2.1, fun _ => ⟨hH₂.2.2.2.2.2.1.trans dg.1.symm,
        hH₂.2.2.2.2.2.2.trans dg.2.symm⟩, fun y hy => sd y (by
        have h1 : H₂.seeds = H.seeds := s₂.trans (by show H'.passed.seeds = _; rw [hp]; exact seeds)
        rw [h1] at hy; exact hy)⟩,
      fun a => absurd (by rw [hh] at a; exact a) k5⟩, by rw [hh]; exact hi, by rw [hh]; exact k2, fun _ => by show 18 ≤ 18; omega,
      by rw [hh]; rw [show H₂.l.attempts = 0 from hH₂.2.2.2.1]; exact w⟩ rfl (by rw [hh]; exact hi)

end Refine.MoulinMajorityFull

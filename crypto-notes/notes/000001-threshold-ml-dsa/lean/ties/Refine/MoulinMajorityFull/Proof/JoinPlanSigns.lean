import Refine.MoulinMajorityFull.Proof.JoinPlanKeysEarly
import Refine.MoulinMajorityFull.Proof.JoinPlanSignsD
import Refine.MoulinMajorityFull.Proof.StartOpenLast
import Refine.MoulinMajorityFull.Proof.StartSeamK
import MoulinMajority.Proof.Packed.CallFlow
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common Refine.MoulinMajorityFull.Send
variable {G : Setup}
theorem Send.endsIn_of {Q : PrepResult G → Prop} {F : PreCommit G (PrepResult G)} (h : ∀ γ κ, F.after γ = .done κ → Q κ) : EndsIn Q F := by
  induction F with
  | done κ => exact h [] κ rfl
  | send s k ih => exact fun r l => ih r l fun γ κ e => h ((r, l) :: γ) κ e
  | _ => trivial
variable (K : Kem) (X : Tables) (d : Duty G) (hG : G.Ok)
include hG
theorem Send.batch_seam {S key} {n : ℕ} (ht : (Task.batch S key n : MoulinMajority.Task G).Ok) {I : RunOf G → Cont G (Last (ReadyBatch × OutputShares)) → Prop}
    (hI : ∀ r k, Late' (fun y : ReadyBatch × OutputShares => (∀ τ, 32 ≤ τ → y.1.image τ = none) ∧ y.1.key = key) X K d (.batch S key n) 2 r k → I r k) :
    Seam X (.batch S key n) (fun r => r.kind = 2 ∧ r.party ∈ S) (fun κ => ∀ τ, 32 ≤ τ → κ.revealed τ = none)
    (batchRestK K d key) I := by
  rintro r H c p x κ H' L hS k5 ⟨k2, hi⟩ few f17 hx ⟨l, seeds, bare, -⟩
  replace f17 : r.round = 17 := f17
  obtain ⟨z, en, -, -, sd⟩ := hS.run k5
  let H₁ : Here G := { H' with l := { H'.l with runBelow := .inr 0, live := H'.l.live } }
  have fl : Flying (.batch S key n) r.party 2 0 17 H₁ := ⟨by show H'.l.task = _; rw [l]; exact hS.task,
    by show H'.l.party = _; rw [l]; exact hS.party, bare.trans hS.bare, by show H'.l.attempts = _; rw [l]; exact z,
    .inl ⟨rfl, rfl, by show H'.l.n = _; rw [l]; exact en.trans f17, le_rfl, seeds ▸ sd⟩⟩
  obtain ⟨keep, word, e⟩ : ∃ keep word, Run.prog (batchRestK K d key (.done κ)) H' =
      Run.prog (late K keep (serve d keep) ((·, keep) <$> openMaskedKey (.batch S key n) r.party key word κ.revealed) >>= pure) H₁ := by
    refine ⟨enterKeep H'.l.task H'.l.party (passOut κ H'.l.party H'.l.task H'.own) H'.wide d.share, (H₁.reply 4).word, ?_⟩
    rw [bind_pure, ← withKeep_late, ← fl.party]
    conv_rhs => rw [← fl.task]
    have hk : H'.l.task.slots = 0 := by rw [l]; show H.l.task.slots = 0; rw [hS.task]; rfl
    simp only [Run.prog, batchRestK, StateT.run_bind, pass_run, Here.passed_of hk, pure_bind, StateT.run_get]
    rfl
  have R := ran (X := X) (K := K) hG ht hi d keep fl L _ (goes_map (f := (·, keep))
    (Q := fun y : ReadyBatch × OutputShares => (∀ τ, 32 ≤ τ → y.1.image τ = none) ∧ y.1.key = key) (goes_loading hi key word κ.revealed True few))
  rw [e]
  rcases hn : next X (Run.prog (late K keep (serve d keep) ((·, keep) <$> openMaskedKey (.batch S key n) r.party key word κ.revealed) >>= pure) H₁) L with
    ⟨(_ | _ | _ | _ | _) | ⟨v, H₃⟩, l'⟩ | ⟨m, k', l'⟩ | _ | _ <;> rw [hn] at R <;> try exact R.elim
  · obtain ⟨s, k, es⟩ : ∃ s k, (·, keep) <$> openMaskedKey (.batch S key n : MoulinMajority.Task G) r.party key word κ.revealed = .send s k := ⟨_, _, rfl⟩
    obtain ⟨m, em, -⟩ := message_ends (X := X) (H := H₁.staged s.step) (s.body keep) fl.bare fun _ => by
      rcases fl.kind with ⟨-, -, u, -, v⟩ | ⟨u, -⟩
      exacts [⟨by show H₁.l.n ≠ 0; omega, v⟩, by omega]
    rw [es, send_next keep _ s k pure H₁ L m (em L)] at hn
    split at hn <;> cases hn
  · exact absurd R.2.2.2.1 (by unfold tested; omega)
  · obtain ⟨rfl, -, one, -, H₂, kf, ek, l₂, s₂, b₂, -, -, w⟩ := R
    obtain ⟨k1, k3, k4⟩ := heard_keeps (X := X) (c := c) (p := p) r
    obtain ⟨j1, j2, j3⟩ := kept_keeps (r.heard X c p) (.batch S key n) (m.getD [])
    refine ⟨m, k', rfl, hI _ _ ⟨keep, H₂, kf, ek, hS.next ht hx _ (by rw [l₂]; show _ = _; dsimp only [H₁]; rw [l]) (s₂.trans seeds)
      (b₂.trans bare) (absurd · k5), by rw [j3, k4]; exact hi, by omega, fun _ => by omega, ?_⟩, one, fun a => by omega⟩
    rw [j2, j3, k3, k4, f17, show H₂.l.attempts = 0 by rw [l₂]; exact fl.attempts]; exact w
theorem batch_plan' {r : RunOf G} {l m l'} {S key} {n : ℕ} (ht : (Task.batch S key n : MoulinMajority.Task G).Ok) (hj : r.party ∈ S) (hk : r.kind = 2)
    (hf : r.round = 1) {k}
    (e : next X (Run.prog (startRun K d (batchRestK K d key)) (Here.begin r.party (.batch S key n) r.parts)) l = .wait m k l') :
    RoundPlan X poolView d (.batch S key n) r k := by
  let I (r k) := EarlyI K (.batch S key n) (fun r => r.kind = 2 ∧ r.party ∈ S) (fun κ => ∀ τ, 32 ≤ τ → κ.revealed τ = none)
    (batchRestK K d key) r k ∨ Late' (fun y : ReadyBatch × OutputShares => (∀ τ, 32 ≤ τ → y.1.image τ = none) ∧ y.1.key = key) X K d (.batch S key n) 2 r k
  refine ⟨I, .inl (early_start hG ht (mem_union_left _ hj) d hf (by omega) (.inl hk) ⟨hk, hj⟩
    (endsIn_of fun γ κ h τ a => by_contra fun u => by have := ByteBlame.Road.told_lt ((member_done rfl).1 h) u; have := ht.2.2.2.2.1; omega)
    (fun _ => .inr (lastAt_batch S key n rfl r.party hj 0)) e), fun r k h => ?_⟩
  rcases h with h | h
  · refine ⟨by obtain ⟨_, _, _, hS, -⟩ := h; exact hS.kind, early_turn ht (fun _ _ => .inl)
      (batch_seam K X d hG ht fun _ _ => .inr) (fun r c p m a _ => ?_)
      (fun _ => .inr fun j => lastAt_batch S key n rfl r.party (by obtain ⟨_, _, _, -, -, ⟨-, hs⟩, -⟩ := h; exact hs) j) rfl h⟩
    obtain ⟨k1, -, k3⟩ := heard_keeps (X := X) (c := c) (p := p) r
    obtain ⟨j1, -, j3⟩ := kept_keeps (r.heard X c p) (.batch S key n) m
    exact ⟨j1.trans (k1.trans a.1), by rw [j3, k3]; exact a.2⟩
  · exact ⟨by obtain ⟨_, _, _, -, hS, -⟩ := h; exact hS.kind,
      late_turn (κ := 2) hG ht (fun _ _ => .inr) ⟨fun _ y q => ⟨y.1, y.2, rfl, q⟩, nofun⟩ h⟩
end Refine.MoulinMajorityFull

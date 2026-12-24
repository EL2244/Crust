import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordTie
import Refine.MoulinMajorityFull.Proof.CodeAs
import Refine.MoulinMajorityFull.Proof.StreamHash
import MoulinMajority.Proof.PostPlan
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup}

theorem step_phases_mono {g : Tables} (L : Ledger G) (e : Logged G) : ∀ x ∈ L.sessions, x ∈ (Ledger.step g L e).sessions := by
  intro x hx
  have hs : ∀ (L' : Ledger G) h p j nm new, (L'.spend h p j nm new).sessions = L'.sessions := by
    intro L' h p j nm new; unfold Ledger.spend; split <;> rfl
  unfold Ledger.step
  cases e.call <;> simp only [] <;> (repeat' split) <;> simp_all [hs, Ledger.files, Ledger.drop]
structure Grows' {P : Program G} {g : Tables} (w w' : World P g) : Prop where
  log : w'.log = w.log ∨ ∃ e, w'.log = e :: w.log
  disk : ∀ h a b, w.disk h a = some b → w'.disk h a = some b
  committees : ∀ x ∈ w.committees, x ∈ w'.committees

theorem Grows'.refl {P : Program G} {g : Tables} (w : World P g) : Grows' w w := ⟨.inl rfl, fun _ _ _ h => h, fun _ h => h⟩

theorem take_grows {P : Program G} {g : Tables} (w : World P g) (h : Party G) (x : Public) (r : Aeneas.Std.Result (Shown × P.σ g)) :
    Grows' w (w.take h x r).2 := by
  unfold World.take
  split
  · next z s' _ =>
    split_ifs with hk
    · refine ⟨.inr ⟨_, rfl⟩, fun h' a b hb => ?_, fun _ hx => hx⟩
      by_cases e : h' = h
      · subst e; simp only [update_self]
        have := hk.1 a (by rw [hb]; simp); rw [this, hb]
      · simp only [update_of_ne e]; exact hb
    · exact ⟨.inl rfl, fun _ _ _ hb => hb, fun _ hx => hx⟩
  · exact ⟨.inl rfl, fun _ _ _ hb => hb, fun _ hx => hx⟩

theorem move_grows (k : Kit G) (N : ℕ) (P : Program G) (g : Tables) (u : Fin 3 → Sixty) (x : Move G) (w : World P g) :
    Grows' w (World.move k N P g u x w).2 := by
  cases x with
  | ora z => exact Grows'.refl w
  | fn f => exact Grows'.refl w
  | committee ρ data =>
    simp only [World.move]; split_ifs
    · exact ⟨.inl rfl, fun _ _ _ hb => hb, fun _ hx => List.mem_cons_of_mem _ hx⟩
    · exact Grows'.refl w
  | spawn h ro hedge c f =>
    simp only [World.move]; split_ifs
    · unfold World.spawn; split <;> exact ⟨.inl rfl, fun _ _ _ hb => hb, fun _ hx => hx⟩
    · exact Grows'.refl w
  | ask h x f c =>
    simp only [World.move]
    split
    · split_ifs
      · exact take_grows w h x _
      · exact Grows'.refl w
    · exact Grows'.refl w

theorem Grows'.ledger {P : Program G} {g : Tables} {w w' : World P g} (hg : Grows' w w') :
    (∀ x ∈ w.ledger.runs, x ∈ w'.ledger.runs) ∧ (∀ x ∈ w.ledger.sessions, x ∈ w'.ledger.sessions) := by
  rcases hg.log with e | ⟨e, he⟩
  · have : w'.ledger = w.ledger := by unfold World.ledger; rw [e]
    rw [this]; exact ⟨fun _ h => h, fun _ h => h⟩
  · rw [ledger_cons w w' e he]; exact ⟨step_runs_mono _ e, step_phases_mono _ e⟩

theorem Grows'.keyShare {P : Program G} {g : Tables} {w w' : World P g} (hg : Grows' w w') (k : Kit G) {h : Party G} {a : Dig} {r : Saved}
    (hr : w.HoldsShare k h a r) : w'.HoldsShare k h a r := by
  obtain ⟨h1, h2, b, hb, h3⟩ := hr
  exact ⟨h1, h2, b, hg.disk h a b hb, h3⟩

theorem partiesOf_grows {P : Program G} {g : Tables} {w w' : World P g} (hsub : ∀ x ∈ w.committees, x ∈ w'.committees)
    (hinj : ∀ x ∈ w'.committees, ∀ x' ∈ w'.committees, hashOf g x.2 = hashOf g x'.2 → x = x') (dd : Bytes)
    (hheld : ∀ q ∈ decodeParts dd, ∃ x ∈ w.committees, hashOf g x.2 = q.getD 3 []) (j : Party G) :
    w'.SignsIn dd j ↔ w.SignsIn dd j := by
  constructor
  · rintro ⟨p, hp, x', hx', e1, e2, e3⟩
    obtain ⟨x, hx, ex⟩ := hheld p hp
    obtain rfl : x' = x := hinj x' hx' x (hsub x hx) (e1.trans ex.symm)
    exact ⟨p, hp, x', hx, e1, e2, e3⟩
  · rintro ⟨p, hp, x, hx, e⟩; exact ⟨p, hp, x, hsub x hx, e⟩
end Refine.MoulinMajorityFull

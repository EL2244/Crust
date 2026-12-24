import MoulinHelped.Proof.Packed.SizeForms
import MoulinHelped.Witness.Runs.KeyLate
open MoulinMajority
noncomputable section
namespace MoulinHelped.Fast.Witness
open Classical Finset Function MoulinHelped MoulinHelped.Witness Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} (g : Oracles) (t : Task G) (D₀ : Transcript G)

section Walk
variable (i : Party G) (γ0 γ1 a γ3 : Broadcast G × (Party G → Vals)) {c1 oa c3 : ℕ → Vals}
  (h1 : fit G.point t.parties t.f γ1.2 = some c1) (ha : fit G.point t.parties t.f a.2 = some oa)
  (h3 : fit G.point t.parties t.f γ3.2 = some c3) (hreq : KeyReq g t D₀ c1 c3 γ0.1)
include h1 ha h3 hreq

theorem walk_four_list : ∃ m k, (walkLog g (keyQ t D₀ i) [γ0, γ1, a, γ3]).2 = .send m k ∧ m.spread = false ∧
    ∀ (o : OutputShares) (j : Party G), (m.body o).entry j = if i ∈ t.testers then entryCoin 6 o else 0 := by
  simp only [KeyReq] at hreq
  simp only [walkLog, servedLog, keyQ, keygenFinish, openChecked, openBatched, listing, exchange, fitted, ask, PartySteps.bind_eq,
    PartySteps.bind, Functor.map, Function.comp, h1, ha, h3, Option.elim, keyLate_pure, require, if_pos hreq.1, if_pos hreq.2,
    tested_eq, tagList]
  exact ⟨_, _, rfl, rfl, fun _ _ => rfl⟩

theorem walk_five_list (γ4 : Broadcast G × (Party G → Vals)) {c4 : ℕ → Vals}
    (h4 : fit G.point t.testers (t.degree true) γ4.2 = some c4) :
    ∃ m k, (walkLog g (keyQ t D₀ i) [γ0, γ1, a, γ3, γ4]).2 = .send m k ∧ m.spread = false ∧
      ∀ (o : OutputShares) (j : Party G), (m.body o).entry j = if i ∈ t.testers then entryKey (keyTagged γ0.1.sum) 0 (wide (c4 0)) o else 0 := by
  simp only [KeyReq] at hreq
  simp only [walkLog, servedLog, keyQ, keygenFinish, openChecked, openBatched, listing, exchange, fitted, ask, PartySteps.bind_eq,
    PartySteps.bind, Functor.map, Function.comp, h1, ha, h3, Option.elim, keyLate_pure, require, if_pos hreq.1, if_pos hreq.2,
    tested_eq, tagList, testedKey, h4]
  exact ⟨_, _, rfl, rfl, fun _ _ => rfl⟩

theorem walk_six_list (γ4 γ5 : Broadcast G × (Party G → Vals)) {c4 c5 : ℕ → Vals}
    (h4 : fit G.point t.testers (t.degree true) γ4.2 = some c4) (h5 : fit G.point t.testers (t.degree true) γ5.2 = some c5) :
    ∃ m k, (walkLog g (keyQ t D₀ i) [γ0, γ1, a, γ3, γ4, γ5]).2 = .send m k ∧ m.spread = false ∧
      ∀ (o : OutputShares) (j : Party G), (m.body o).entry j = if i ∈ t.testers then
        entryGap (keyTagged γ0.1.sum) (skip (4253, 2597) γ0.1.sum) (wide (c4 0)) (c5 0) o else 0 := by
  simp only [KeyReq] at hreq
  simp only [walkLog, servedLog, keyQ, keygenFinish, openChecked, openBatched, listing, exchange, fitted, ask, PartySteps.bind_eq,
    PartySteps.bind, Functor.map, Function.comp, h1, ha, h3, Option.elim, keyLate_pure, require, if_pos hreq.1, if_pos hreq.2,
    tested_eq, tagList, testedKey, testedGap, h4, h5]
  exact ⟨_, _, rfl, rfl, fun _ _ => rfl⟩

theorem walk_seven_list (γ4 γ5 γ6 : Broadcast G × (Party G → Vals)) {c4 c5 c6 : ℕ → Vals}
    (h4 : fit G.point t.testers (t.degree true) γ4.2 = some c4) (h5 : fit G.point t.testers (t.degree true) γ5.2 = some c5)
    (h6 : fit G.point t.testers (t.degree true) γ6.2 = some c6) :
    ∃ m k, (walkLog g (keyQ t D₀ i) [γ0, γ1, a, γ3, γ4, γ5, γ6]).2 = .send m k ∧ m.spread = false ∧
      ∀ (o : OutputShares) (j : Party G), (m.body o).entry j = if i ∈ t.testers then
        entryTest (skip (4253, 2597) γ0.1.sum) (wide (c6 0)) o else 0 := by
  simp only [KeyReq] at hreq
  simp only [walkLog, servedLog, keyQ, keygenFinish, openChecked, openBatched, listing, exchange, fitted, ask, PartySteps.bind_eq,
    PartySteps.bind, Functor.map, Function.comp, h1, ha, h3, Option.elim, keyLate_pure, require, if_pos hreq.1, if_pos hreq.2,
    tested_eq, tagList, testedKey, testedGap, testedTest, h4, h5, h6]
  exact ⟨_, _, rfl, rfl, fun _ _ => rfl⟩
end Walk

variable (S : Finset (Party G)) (own : Party G → OutputShares)

theorem heard_of_fly (m₀ : ℕ) (F : Party G → OutputShares → Vals) (hw : ∀ i, ∃ m k, lq g t S own (keyQ t D₀) m₀ i = .send m k ∧
    m.spread = false ∧ ∀ o j, (m.body o).entry j = F i o) (j i : Party G) (hi : i ∈ t.parties) :
    (heardAt g t S own (keyQ t D₀) m₀ j).2 i = F i (own i) := by
  have hns : ¬ lateSpread S (lq g t S own (keyQ t D₀) m₀) := by
    rintro ⟨j', -, f, k, h, hs⟩
    obtain ⟨m', k', h', hs', -⟩ := hw j'
    rw [h'] at h; obtain ⟨rfl, -⟩ := PartySteps.send.inj h
    rw [hs'] at hs; exact Bool.false_ne_true hs
  obtain ⟨m, k, hm, -, he⟩ := hw i
  simp [heardAt, lateGot, lateView, honest, formReply, hi, hm, he, hns]
end MoulinHelped.Fast.Witness

import Moulin.Proof.Signer.Whole.AlgRingRoot
import Moulin.Proof.Signer.Whole.Base
import MoulinMajority.Proof.Packed.SizeForms
import MoulinMajority.Witness.Runs.KeyLate
import MoulinMajority.Witness.Runs.SignsReports
noncomputable section
namespace MoulinMajority.Witness.More
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
variable {G : Setup} (g : Oracles)

def reporting (key : KeyInfo) : Broadcast G → (Party G → Vals) → PostCommit G (Option ReadyBatch) :=
  fun _ _ => .ask (.report key) fun _ => .done none

theorem walk_store (t : Task G) (key : KeyInfo) (ρ no : ℕ) (j : Party G) (γ0 γ1 γ2 : Broadcast G × (Party G → Vals))
    (h : (walkLog g ((fun _ => none) <$> resharing t j key ρ no : PostCommit G (Option ReadyBatch)) [γ0, γ1, γ2]).2 ≠ .fail) :
    walkLog g ((fun _ => none) <$> resharing t j key ρ no : PostCommit G (Option ReadyBatch)) [γ0, γ1, γ2] =
      ([.store { key with runNo := no, committee := ρ } fun o => cut (2944, 1280) (o .keyMask + γ0.1.sum)],
        .send { echo := t.receivers } (reporting { key with runNo := no, committee := ρ })) := by
  simp only [walkLog, servedLog, resharing, listing, storing, exchange, fitted, require, MoulinMajority.ask,
    PartySteps.bind_eq, PartySteps.bind, Functor.map, Function.comp] at h ⊢
  cases h1 : fit G.point t.parties t.f γ1.2 with
  | none => simp [h1, PartySteps.bind, servedLog] at h
  | some c1 =>
    simp only [h1, Option.elim, PartySteps.bind, servedLog] at h ⊢
    by_cases hj : j ∈ t.receivers
    swap
    · simp [hj, PartySteps.bind, servedLog] at h
    cases hx : fit G.point t.parties t.f γ2.2 with
    | none => simp [hj, hx, PartySteps.bind, servedLog] at h
    | some cx =>
      cases hy : fit G.point t.receivers (G.f ρ) γ2.2 with
      | none => simp [hj, hx, hy, PartySteps.bind, servedLog] at h
      | some cy =>
        simp only [hj, hx, hy, if_true, PartySteps.bind] at h ⊢
        split_ifs at h ⊢
        · rfl
        · simp [PartySteps.bind, servedLog] at h

def Waits (E : Finset (Party G)) (D : Transcript G) (key : KeyInfo) (a : OnlineRun G) : Prop :=
  a.transcript = D ∧ a.wait = some (reporting key) ∧ a.log.head? = some ({ echo := E }, {})
def Same (a b : OnlineRun G) : Prop := b.party = a.party ∧ b.transcript.task = a.transcript.task ∧ b.own = a.own

variable {E : Finset (Party G)} {D : Transcript G} {key : KeyInfo}

theorem echo_step {s : State G} {c : ℕ} {a : OnlineRun G} (hc : s.runs[c]? = some a) (ha : Waits E D key a)
    (ht : ∀ i ∈ E, (i, D, 0) ∈ s.tags) : ∃ b s', Same a b ∧
      fixed g (State.answer realHooks (.next c {} ⟨fun _ => none, 0, ∅⟩) s) = PMF.pure (.quiet, s') ∧
      s'.runs = s.runs.set c b ∧ s'.tags = s.tags ∧ (a.party, key) ∈ s'.reports := by
  obtain ⟨rfl, hw, hl⟩ := ha
  have htake := take_ok' a s.tags (fun _ => False) {} ⟨fun _ => none, 0, ∅⟩ hw hl (fun h => by cases h) rfl
    fun i hi _ => ⟨id, _, ht i (mem_of_mem_erase hi), rfl, rfl, rfl⟩
  refine ⟨{ lateHeard a {} with result := none }, _, ⟨rfl, rfl, rfl⟩, (late_one g s c a hc _ _ htake).trans (late_done g _ c none),
    ?_, rfl, List.mem_cons_self⟩
  have hlt : c < s.runs.length := (List.getElem?_eq_some_iff.1 hc).1
  show (s.runs.set c (lateHeard a {})).modify c _ = _
  rw [List.modify_eq_set_getElem?, List.getElem?_set_self hlt]
  simp only [Option.map_eq_map, Option.map_some, Option.getD_some, List.set_set]
  rfl

theorem echo_round (w : World G) (m : Bool) (d : Party G → ℕ) : ∀ (l : List (Party G)) (s : State G), (l.map d).Nodup →
    (∀ i ∈ E, (i, D, 0) ∈ s.tags) → (∀ j ∈ l, ∃ a ∈ s.runs[d j]?, a.party = j ∧ Waits E D key a) →
    ∃ xs s', Path Task.plan g (w, (s, m)) xs (w, (s', m)) ∧ (∀ j ∈ l, (j, key) ∈ s'.reports) ∧
      ∀ a ∈ s.runs, ∃ b ∈ s'.runs, Same a b
  | [], s, _, _, _ => ⟨[], s, .nil _, by simp, fun a ha => ⟨a, ha, rfl, rfl, rfl⟩⟩
  | j :: l, s, hnd, ht, hl => by
    obtain ⟨a, hc, hs, ha⟩ := hl j List.mem_cons_self
    obtain ⟨b, s₁, hab, hfix, hr, htg, hrep⟩ := echo_step g hc ha ht
    obtain ⟨hj, hnd'⟩ := List.nodup_cons.1 hnd
    obtain ⟨xs, s', hp, hrep', hsame⟩ := echo_round w m d l s₁ hnd' (by rwa [htg]) fun i hi => by
      rw [hr, List.getElem?_set_ne fun e => hj (by rw [e]; exact List.mem_map_of_mem hi)]
      exact hl i (List.mem_cons_of_mem _ hi)
    refine ⟨_ ++ xs, s', Path.append g (Path.single g (after_mem g w s m _ _ s₁ hfix)) hp, fun i hi => ?_, fun x hx => ?_⟩
    · rcases List.mem_cons.1 hi with rfl | hi
      · exact reports_path hp _ (hs ▸ hrep)
      · exact hrep' i hi
    · obtain ⟨n, hn⟩ := List.getElem?_of_mem hx
      by_cases e : d j = n
      · subst e
        obtain rfl : x = a := Option.some.inj (hn.symm.trans hc)
        obtain ⟨y, hy, h⟩ := hsame b (hr ▸ List.mem_set (List.getElem?_eq_some_iff.1 hn).1 b)
        exact ⟨y, hy, h.1.trans hab.1, h.2.1.trans hab.2.1, h.2.2.trans hab.2.2⟩
      · exact hsame x (List.mem_of_getElem? (by rw [hr, List.getElem?_set_ne e]; exact hn))
end MoulinMajority.Witness.More

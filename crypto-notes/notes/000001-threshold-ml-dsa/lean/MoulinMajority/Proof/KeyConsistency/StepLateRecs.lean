import MoulinMajority.Proof.FlowBase
import MoulinMajority.Proof.Simulation.Flow
noncomputable section
namespace MoulinMajority
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {g : Oracles}

theorem bind_ite' {β γ : Type} (c : Prop) [Decidable c] (p q : PostCommit G β) (f : β → PostCommit G γ) :
    (if c then p else q).bind f = if c then p.bind f else q.bind f := by
  split_ifs <;> rfl
theorem bind_assoc' {β γ δ : Type} (p : PostCommit G β) (f : β → PostCommit G γ) (h : γ → PostCommit G δ) :
    (p.bind f).bind h = p.bind fun a => (f a).bind h := by
  induction p with
  | done b => rfl
  | fail => rfl
  | send m k ih => simp only [PartySteps.bind, ih]
  | ask x k ih => simp only [PartySteps.bind, ih]
theorem pure_eq' {Q' : Type} {R' : Q' → Type} {β : Type} (b : β) : (pure b : PartySteps G OutputShares Q' R' β) = .done b := rfl
theorem map_eq_bind {Q' : Type} {R' : Q' → Type} {β γ : Type} (f : β → γ) (p : PartySteps G OutputShares Q' R' β) :
    (f <$> p) = p.bind fun b => .done (f b) := rfl

theorem make_store {C : Crowd G} {ρ : ℕ} (ht : C.t = .keygen ρ) {i : Party G} {d : Transcript G} {key : KeyInfo} {share : OutputShares → Vals}
    (h : .store key share ∈ (C.flow g i d).asks g) : C.at d = 4 ∧
    ((keyMore (C.W g) C.tot 0).1 = 1 ∧ (keyMore (C.W g) C.tot 1).1 = 1 ∧ ∀ c < 1536, (C.Tz g c).1.val < 2 ^ 20 * q) ∧
    (∀ l : Fin 21, (((((keyMore (C.W g) C.tot) (2 + l)).1 - ((C.rep d 1).sum (1280 + l)).1).valMinAbs -
        weigh (C.W g) (fun k => ((C.rep d 1).sum k).1.valMinAbs) l : ℤ) : Fq) =
      ((keyMore (C.W g) C.tot) l).2 + (rowsOn (C.W g) (C.rep d 1).sum l).2) ∧
    key = ⟨C.no, C.of, C.t.committee, rhoOf C.ω, reduced fun c => (C.Tz g c).1⟩ ∧ share = keyStored (C.rep d 1).sum := by
  simp only [Crowd.flow, ht] at h
  rcases hn : C.at d with _ | _ | _ | _ | _ | _ | n <;> simp only [hn] at h
  all_goals (simp only [map_eq_bind, PartySteps.bind_eq, keygenFinish, openChecked, listing, exchange, keyMid, keyEnd, openBatched, spreadRest, fitted, storing, ask, require] at h)
  case succ.succ.succ.succ.zero =>
    split_ifs at h with hA hB
    · simp only [PartySteps.bind, PartySteps.asks, List.mem_cons, List.mem_nil_iff, or_false, Ask.store.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨rfl, by simpa using hA, hB, by simp [ht], rfl⟩
    all_goals simp [PartySteps.bind, PartySteps.asks] at h
  all_goals (simp [PartySteps.bind, PartySteps.asks] at h)

theorem hand_store {C : Crowd G} {S : Finset (Party G)} {k0 : KeyInfo} {ρ : ℕ} (ht : C.t = .reshare S k0 ρ) {i : Party G} {d : Transcript G}
    {key : KeyInfo} {share : OutputShares → Vals} (h : .store key share ∈ (C.flow g i d).asks g) :
    C.at d = 3 ∧ key = { k0 with runNo := C.no, committee := ρ } ∧ share = handShare (C.rep d 1).sum := by
  simp only [Crowd.flow, ht] at h
  rcases hn : C.at d with _ | _ | _ | _ | _ | n <;> simp only [hn] at h
  all_goals (simp only [map_eq_bind, PartySteps.bind_eq, resharing, handCoin, handRows, listing, exchange, fitted, storing,
    ask, require] at h)
  case succ.succ.succ.zero =>
    simp only [PartySteps.bind, PartySteps.asks, List.mem_cons, List.mem_nil_iff, or_false, Ask.store.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl, rfl⟩
  all_goals (simp [PartySteps.bind, PartySteps.asks] at h)
theorem batch_store {C : Crowd G} {S : Finset (Party G)} {k0 : KeyInfo} {K : Size} (ht : C.t = .batch S k0 K) {i : Party G} {d : Transcript G}
    {key : KeyInfo} {share : OutputShares → Vals} : .store key share ∉ (C.flow g i d).asks g := by
  intro h
  simp only [Crowd.flow, ht] at h
  rcases hn : C.at d with _ | _ | _ | _ | _ | _ | _ | _ | _ | n <;> simp only [hn] at h
  all_goals (simp only [map_eq_bind, PartySteps.bind_eq, openMaskedKey, loadEnd, signing, signGv, signAcc, signEnd, openBatched, spreadRest,
    openChecked, listing, exchange, fitted, ask, require] at h)
  all_goals (simp [PartySteps.bind, PartySteps.asks, pure_eq', bind_ite', bind_assoc', apply_ite (PartySteps.asks g)] at h)
theorem make_report {C : Crowd G} {ρ : ℕ} (ht : C.t = .keygen ρ) {i : Party G} {d : Transcript G} {key : KeyInfo}
    (h : .report key ∈ (C.flow g i d).asks g) : C.at d = 5 ∧
    key = ⟨C.no, C.of, C.t.committee, rhoOf C.ω, reduced fun c => (C.Tz g c).1⟩ := by
  simp only [Crowd.flow, ht] at h
  rcases hn : C.at d with _ | _ | _ | _ | _ | _ | n <;> simp only [hn] at h
  all_goals (simp only [map_eq_bind, PartySteps.bind_eq, keygenFinish, openChecked, listing, exchange, keyMid, keyEnd, openBatched, spreadRest, fitted,
    storing, ask, require] at h)
  case succ.succ.succ.succ.succ.zero =>
    simp only [PartySteps.bind, PartySteps.asks, List.mem_cons, List.mem_nil_iff, or_false, Ask.report.injEq] at h
    subst h
    exact ⟨rfl, by simp [ht]⟩
  case succ.succ.succ.succ.zero =>
    split_ifs at h <;> simp [PartySteps.bind, PartySteps.asks] at h
  all_goals (simp [PartySteps.bind, PartySteps.asks] at h)
theorem hand_report {C : Crowd G} {S : Finset (Party G)} {k0 : KeyInfo} {ρ : ℕ} (ht : C.t = .reshare S k0 ρ) {i : Party G} {d : Transcript G}
    {key : KeyInfo} (h : .report key ∈ (C.flow g i d).asks g) : C.at d = 4 ∧ key = { k0 with runNo := C.no, committee := ρ } := by
  simp only [Crowd.flow, ht] at h
  rcases hn : C.at d with _ | _ | _ | _ | _ | n <;> simp only [hn] at h
  all_goals (simp only [map_eq_bind, PartySteps.bind_eq, resharing, handCoin, handRows, listing, exchange, fitted, storing,
    ask, require] at h)
  case succ.succ.succ.succ.zero =>
    simp only [PartySteps.bind, PartySteps.asks, List.mem_cons, List.mem_nil_iff, or_false, Ask.report.injEq] at h
    subst h
    exact ⟨rfl, rfl⟩
  all_goals (simp [PartySteps.bind, PartySteps.asks] at h)
theorem batch_report {C : Crowd G} {S : Finset (Party G)} {k0 : KeyInfo} {K : Size} (ht : C.t = .batch S k0 K) {i : Party G}
    {d : Transcript G} {key : KeyInfo} : .report key ∉ (C.flow g i d).asks g := by
  intro h
  simp only [Crowd.flow, ht] at h
  rcases hn : C.at d with _ | _ | _ | _ | _ | _ | _ | _ | _ | n <;> simp only [hn] at h
  all_goals (simp only [map_eq_bind, PartySteps.bind_eq, openMaskedKey, loadEnd, signing, signGv, signAcc, signEnd, openBatched, spreadRest,
    openChecked, listing, exchange, fitted, ask, require] at h)
  all_goals (simp [PartySteps.bind, PartySteps.asks, pure_eq', bind_ite', bind_assoc', apply_ite (PartySteps.asks g)] at h)
end MoulinMajority

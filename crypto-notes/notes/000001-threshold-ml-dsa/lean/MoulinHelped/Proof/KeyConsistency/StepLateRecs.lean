import MoulinHelped.Proof.FlowBase
import MoulinHelped.Proof.Simulation.Flow
open MoulinMajority
noncomputable section
namespace MoulinHelped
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
    (h : .store key share ∈ (C.flow g i d).asks g) : C.at d = 8 ∧ key = C.made g ∧ share = keyTagged (C.rep d 1).sum := by
  simp only [Crowd.flow, ht] at h
  rcases hn : C.at d with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n <;> simp only [hn] at h
  all_goals (simp only [map_eq_bind, PartySteps.bind_eq, keygenFinish, openChecked, listing, exchange, keyMid, keyEnd, openBatched, spreadRest,
    fitted, storing, ask, require, Crowd.testing, testedKey, testedGap, testedTest, tagList, tagTest] at h)
  case succ.succ.succ.succ.succ.succ.succ.succ.zero =>
    split_ifs at h with hA
    · simp only [PartySteps.bind, PartySteps.asks, List.mem_cons, List.mem_nil_iff, or_false, Ask.store.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, rfl, rfl⟩
    all_goals simp [PartySteps.bind, PartySteps.asks] at h
  all_goals (simp [PartySteps.bind, PartySteps.asks, pure_eq', bind_ite', bind_assoc', apply_ite (PartySteps.asks g)] at h)
  all_goals exact absurd h.1 (by omega)

theorem make_tested {C : Crowd G} {ρ : ℕ} (ht : C.t = .keygen ρ) {i : Party G} {d : Transcript G} (hn : C.at d = 4)
    {f : Outgoing G OutputShares} {k : Broadcast G → (Party G → Vals) → PostCommit G (Option ReadyBatch)} (h : (C.flow g i d).head g = .send f k) :
    ((keyMore (C.W g) C.tot 0).1 = 1 ∧ (keyMore (C.W g) C.tot 1).1 = 1 ∧ ∀ c < 1536, (C.Tz g c).1.val < 2 ^ 20 * q) ∧
    (∀ l : Fin 21, (((((keyMore (C.W g) C.tot) (2 + l)).1 - ((C.rep d 1).sum (1280 + l)).1).valMinAbs -
        weigh (C.W g) (fun k => ((C.rep d 1).sum k).1.valMinAbs) l : ℤ) : Fq) =
      ((keyMore (C.W g) C.tot) l).2 + (rowsOn (C.W g) (C.rep d 1).sum l).2) := by
  simp only [Crowd.flow, ht, hn, map_eq_bind, PartySteps.bind_eq, keyEnd, require, bind_assoc'] at h
  split_ifs at h with hA hB
  · exact ⟨by simpa using hA, by simpa using hB⟩
  all_goals simp [PartySteps.bind, PartySteps.head] at h

theorem hand_store {C : Crowd G} {S : Finset (Party G)} {k0 : KeyInfo} {ρ : ℕ} (ht : C.t = .reshare S k0 ρ) {i : Party G} {d : Transcript G}
    {key : KeyInfo} {share : OutputShares → Vals} (h : .store key share ∈ (C.flow g i d).asks g) :
    C.at d = 5 ∧ key = { k0 with runNo := C.no, committee := ρ } ∧ share = handShare (C.rep d 1).sum := by
  simp only [Crowd.flow, ht] at h
  rcases hn : C.at d with _ | _ | _ | _ | _ | _ | _ | n <;> simp only [hn] at h
  all_goals (simp only [map_eq_bind, PartySteps.bind_eq, resharing, handCoin, listing, exchange, fitted, storing, ask, require,
    Crowd.testing, testedKey, testedGap, testedTest, tagList, tagTest] at h)
  case succ.succ.succ.succ.succ.zero =>
    split_ifs at h with hA
    · simp only [PartySteps.bind, PartySteps.asks, List.mem_cons, List.mem_nil_iff, or_false, Ask.store.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, rfl, rfl⟩
    all_goals simp [PartySteps.bind, PartySteps.asks] at h
  all_goals (simp [PartySteps.bind, PartySteps.asks, pure_eq', bind_ite', bind_assoc', apply_ite (PartySteps.asks g)] at h)
  all_goals exact absurd h.1 (by omega)

theorem batch_store {C : Crowd G} {S : Finset (Party G)} {k0 : KeyInfo} {K : Size} (ht : C.t = .batch S k0 K) {i : Party G} {d : Transcript G}
    {key : KeyInfo} {share : OutputShares → Vals} : .store key share ∉ (C.flow g i d).asks g := by
  intro h
  simp only [Crowd.flow, ht] at h
  rcases hn : C.at d with _ | _ | _ | _ | _ | _ | _ | _ | _ | n <;> simp only [hn] at h
  all_goals (simp only [map_eq_bind, PartySteps.bind_eq, openMaskedKey, loadEnd, signing, signGv, signAcc, signEnd, openBatched, spreadRest,
    openChecked, listing, exchange, fitted, ask, require] at h)
  all_goals (simp [PartySteps.bind, PartySteps.asks, pure_eq', bind_ite', bind_assoc', apply_ite (PartySteps.asks g)] at h)
theorem make_report {C : Crowd G} {ρ : ℕ} (ht : C.t = .keygen ρ) {i : Party G} {d : Transcript G} {key : KeyInfo}
    (h : .report key ∈ (C.flow g i d).asks g) : C.at d = 9 ∧ key = C.made g := by
  simp only [Crowd.flow, ht] at h
  rcases hn : C.at d with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n <;> simp only [hn] at h
  all_goals (simp only [map_eq_bind, PartySteps.bind_eq, keygenFinish, openChecked, listing, exchange, keyMid, keyEnd, openBatched, spreadRest,
    fitted, storing, ask, require, Crowd.testing, testedKey, testedGap, testedTest, tagList, tagTest] at h)
  case succ.succ.succ.succ.succ.succ.succ.succ.succ.zero =>
    simp only [PartySteps.bind, PartySteps.asks, List.mem_cons, List.mem_nil_iff, or_false, Ask.report.injEq] at h
    exact ⟨rfl, h⟩
  all_goals (simp [PartySteps.bind, PartySteps.asks, pure_eq', bind_ite', bind_assoc', apply_ite (PartySteps.asks g)] at h)

theorem hand_report {C : Crowd G} {S : Finset (Party G)} {k0 : KeyInfo} {ρ : ℕ} (ht : C.t = .reshare S k0 ρ) {i : Party G} {d : Transcript G}
    {key : KeyInfo} (h : .report key ∈ (C.flow g i d).asks g) : C.at d = 6 ∧ key = { k0 with runNo := C.no, committee := ρ } := by
  simp only [Crowd.flow, ht] at h
  rcases hn : C.at d with _ | _ | _ | _ | _ | _ | _ | n <;> simp only [hn] at h
  all_goals (simp only [map_eq_bind, PartySteps.bind_eq, resharing, handCoin, listing, exchange, fitted, storing, ask, require,
    Crowd.testing, testedKey, testedGap, testedTest, tagList, tagTest] at h)
  case succ.succ.succ.succ.succ.succ.zero =>
    simp only [PartySteps.bind, PartySteps.asks, List.mem_cons, List.mem_nil_iff, or_false, Ask.report.injEq] at h
    exact ⟨rfl, h⟩
  all_goals (simp [PartySteps.bind, PartySteps.asks, pure_eq', bind_ite', bind_assoc', apply_ite (PartySteps.asks g)] at h)

theorem batch_report {C : Crowd G} {S : Finset (Party G)} {k0 : KeyInfo} {K : Size} (ht : C.t = .batch S k0 K) {i : Party G}
    {d : Transcript G} {key : KeyInfo} : .report key ∉ (C.flow g i d).asks g := by
  intro h
  simp only [Crowd.flow, ht] at h
  rcases hn : C.at d with _ | _ | _ | _ | _ | _ | _ | _ | _ | n <;> simp only [hn] at h
  all_goals (simp only [map_eq_bind, PartySteps.bind_eq, openMaskedKey, loadEnd, signing, signGv, signAcc, signEnd, openBatched, spreadRest,
    openChecked, listing, exchange, fitted, ask, require] at h)
  all_goals (simp [PartySteps.bind, PartySteps.asks, pure_eq', bind_ite', bind_assoc', apply_ite (PartySteps.asks g)] at h)
end MoulinHelped

import Refine.MoulinSealedBound.Proof.FormatsTags
import MoulinMajority.Proof.CallFlowLists
import MoulinMajority.Proof.LinkCoreAll
import MoulinMajority.Proof.Packed.CallFlow
/-! # The steps of a batch against the fields of its rounds -/
noncomputable section
namespace Refine.MoulinSealedBound
open Classical Finset Function Common MoulinMajority MoulinMajority.Sealed.OnBytes Shared.Games Moulin.Proof
open MoulinMajority.Sessions (Mac)
open Refine.Moulin (Tables Here RoundOk Flies Sound isListed isTagged partyList)
open Moulin.Engine (nth)
variable {G : Setup} {V : Type} {X : Tables} {H : Here G} {f : Face G} {N : Setting G V} {t : MoulinMajority.Task G} {i j : Party G}
  {x : Cut G} {c p : Bytes} {d : ℕ} {g : MoulinMajority.Field G} {l : Link G}
open MoulinMajority.ByteBlame.Road (Batch)
open MoulinMajority.Linking MoulinMajority.Linking.Core

theorem follows_after {O Q β : Type} {R : Q → Type} {ok call ans fin} {s k} : ∀ (γ : List (Got G)) {p : PartySteps G O Q R β} {past live},
    Follows ok call ans fin p past live → p.after γ = .send s k → ∃ live', ok ((γ.map (·.1)).reverse ++ past) live' s
  | [], .send .., _, _, h, e => by cases e; exact ⟨_, h.1⟩
  | r :: γ, .send .., _, _, h, e => by
    obtain ⟨v, hv⟩ := follows_after γ (h.2 r.1 r.2) e
    exact ⟨v, by simpa using hv⟩
  | [], .done _, _, _, _, e | _ :: _, .done _, _, _, _, e | [], .fail, _, _, _, e | _ :: _, .fail, _, _, _, e
  | [], .ask .., _, _, _, e | _ :: _, .ask .., _, _, _, e => nomatch e
theorem reach_short {β : Type} {Q : β → Prop} {p : Program Affine β} {n : ℕ} (h : Deep Q p n) : ∀ {cur seen} {γ : List (Got G)} {y},
    reach p cur seen γ = some (.inr y) → γ.length < n := by
  induction h with
  | done u => intro _ _ _ _ e; cases e
  | fail => intro _ _ _ _ e; cases e
  | step _ ih =>
    intro _ _ γ _ e
    rcases γ with _ | ⟨x, γ⟩
    · simp
    · have := ih _ e
      rw [List.length_cons]; omega
theorem check_lists {P : Plan} {out r L n} {γ : List (Got G)} {σ} (h : P.checkStage t out r L γ = some (.inl σ)) :
    (γ.length = 0 ∨ γ.length = 2 ∨ γ.length = 4 → i ∈ t.dealers → (P.sentAt t i n σ).lists) ∧ (γ.length = 5 → i ∈ t.parties → (P.sentAt t i n σ).lists) := by
  have d (m : i ∈ t.dealers) : decide (i ∈ t.dealers.toFinset) = true := decide_eq_true (List.mem_toFinset.2 m)
  rcases γ with _ | ⟨g₀, _ | ⟨g₁, _ | ⟨g₂, _ | ⟨g₃, _ | ⟨g₄, _ | ⟨g₅, γ⟩⟩⟩⟩⟩⟩
  all_goals simp only [Plan.checkStage] at h
  · cases h; exact ⟨fun _ => d, by simp⟩
  · exact ⟨by simp, by simp⟩
  all_goals
    rcases e₀ : t.coinOf g₀ with _ | r₀ <;> rw [e₀] at h <;> simp only [Option.elim_none, Option.elim_some] at h
    · cases h
  · cases h; exact ⟨fun _ => d, by simp⟩
  · exact ⟨by simp, by simp⟩
  all_goals
    rcases e₂ : t.coinOf g₂ with _ | r₂ <;> rw [e₂] at h <;> simp only [Option.elim_none, Option.elim_some] at h
    · cases h
  · cases h; exact ⟨fun _ => d, by simp⟩
  all_goals
    rcases e₄ : t.coinOf g₄ with _ | r₄ <;> rw [e₄] at h <;> simp only [Option.elim_none, Option.elim_some] at h
    · cases h
  · split_ifs at h; cases h; exact ⟨by simp, fun _ m => decide_eq_true m⟩
  · exact ⟨by simp, by simp⟩
theorem plain_fits {γ : List (Broadcast G)} {s k} (hb : Batch t) (k0 : t.slots = 0) (hi : i ∈ t.parties) (lt : γ.length < 17)
    (e : (t.plan.party t i).after (Packed.heardOf γ) = .send s k) :
    (∀ g ∈ t.rounds.getD γ.length [], isListed g → i ∈ g.senders t → g.entry t i ≠ [] → s.lists) ∧
    (γ.length = 3 → i ∈ t.rounders → #(γ.getD 2 {}).audited = t.audits ∧ (γ.getD 2 {}).audited ⊆ range t.candidates ∧
      ∀ o (c : Fin 64), ((s.body o).seeds c).isSome ↔ c.val ∈ (γ.getD 2 {}).audited) := by
  obtain ⟨σ, st, rfl⟩ := (member_fly k0).1 ⟨k, e⟩
  obtain ⟨ok, hb⟩ := hb
  rcases t with _ | ⟨S, key, K, k, w⟩ | _
  · cases hb
  swap; · cases hb
  obtain rfl : k = 0 := k0
  have deep : ∀ e live, Deep Short ((Task.batch S key ⟨K, 0, w⟩).plan.program e live) 7 := fun _ _ => deep_batching _ _ _ ok.2.2.2.1 _
  have K4 : 4 ≤ K := ok.2.2.2.1
  refine ⟨fun g hg li sn ne => ?_, fun h3 ro => ?_⟩
  · have at' : (γ.length = 10 ∨ γ.length = 12 ∨ γ.length = 14) ∧ i ∈ (Task.batch S key ⟨K, 0, w⟩).dealers ∨ γ.length = 15 := by
      generalize γ.length = n at *
      interval_cases n <;> simp only [Task.rounds, checkRounds, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.getD_cons_zero,
        List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hg <;> rcases hg with rfl | rfl | rfl | rfl <;>
        first | (cases li; done) | (simp [Field.entry] at ne; done) | exact .inl ⟨by simp, sn⟩ | exact .inr rfl
    rcases γ with _ | ⟨g₁, _ | ⟨g₂, _ | ⟨g₃, γ⟩⟩⟩ <;> try (simp at at'; done)
    simp only [Packed.heardOf, List.map_cons, Plan.stage, Task.receivers, if_true, Plan.engineStage] at st
    simp only [List.length_cons] at at'
    split_ifs at st
    split at st
    · cases st
    · rename_i e'
      have := reach_short (deep _ _) e'
      rw [List.length_map] at this; omega
    · rename_i out seen γ' e'
      have := ByteBlame.Road.reach_deep (deep _ _) e'
      rw [List.length_map] at this
      exact at'.elim (fun a => (check_lists st).1 (by omega) a.2) fun a => (check_lists st).2 (by omega) hi
  · rcases γ with _ | ⟨g₁, _ | ⟨g₂, _ | ⟨g₃, _ | ⟨g₄, γ⟩⟩⟩⟩ <;> try (simp at h3; done)
    simp only [Packed.heardOf, List.map_cons, List.map_nil, Plan.stage, Task.receivers, if_true, Plan.engineStage] at st
    split_ifs at st with sq
    refine ⟨sq.2.1, fun c m => ?_, ?_⟩
    · have := mem_range.1 (sq.2.2 m)
      exact mem_range.2 (show c < K + K by have : c < 2 * K := this; omega)
    split at st
    · cases st
    · cases st
      intro o c
      have z : (Task.batch S key ⟨K, 0, w⟩ : MoulinMajority.Task G).attempts ≠ 0 := show K ≠ 0 by omega
      simp [Plan.sentAt, Plan.audit, z, ro]
    · rename_i out seen γ' e'
      have := ByteBlame.Road.reach_deep (deep _ _) e'
      simp at this
theorem packed_fits {γ : List (Broadcast G)} {s k} (ok : Packed.Ok t) (hi : i ∈ t.parties)
    (e : (t.plan.party t i).after (Packed.heardOf γ) = .send s k) :
    (∀ g ∈ t.rounds.getD γ.length [], isListed g → i ∈ g.senders t → g.entry t i ≠ [] → s.lists) ∧
    (γ.length = 3 → i ∈ t.rounders → #(γ.getD 2 {}).audited = t.audits ∧ (γ.getD 2 {}).audited ⊆ range t.candidates ∧
      ∀ o (c : Fin 64), ((s.body o).seeds c).isSome ↔ c.val ∈ (γ.getD 2 {}).audited) := by
  obtain ⟨lt, go, rfl⟩ := Packed.Call.stage_fly Packed.stages ok e
  refine ⟨fun g hg li sn ne => ?_, fun h3 ro => ?_⟩
  · obtain ⟨S, key, K, k, w, rfl⟩ := Task.packed ok.packed
    generalize γ.length = n at *
    interval_cases n <;> simp only [Task.rounds, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hg <;>
      rcases hg with rfl | rfl | rfl | rfl <;>
      first | (cases li; done) | (simp [Field.entry] at ne; done) | exact decide_eq_true (List.mem_toFinset.2 sn) | exact decide_eq_true hi
  · have T := go 3 h3.ge
    rw [Packed.Test, if_pos rfl] at T
    refine ⟨T.1, T.2, fun o c => ?_⟩
    rw [h3]
    simp [Packed.sentAt, Plan.audit, ro, Packed.Call.replyOf]
/-- A step before the commit point fits its round, lists its entry where the round has a place for it, and shows the audited seeds in round 4. -/
theorem early_fits {γ : List (Broadcast G)} {s k} (hG : G.Ok) (hb : Batch t) (hi : i ∈ t.parties) (e : (t.plan.party t i).after (Packed.heardOf γ) = .send s k) :
    Linking.Shaped t i (fun _ => True) (t.rounds.getD γ.length []) s ∧ Lists t i (t.rounds.getD γ.length []) s ∧
    (γ.length = 3 → i ∈ t.rounders → #(γ.getD 2 {}).audited = t.audits ∧ (γ.getD 2 {}).audited ⊆ range t.candidates ∧
      ∀ o (c : Fin 64), ((s.body o).seeds c).isSome ↔ c.val ∈ (γ.getD 2 {}).audited) := by
  obtain ⟨_, a, b, -⟩ := follows_after _ (shapes G t i hG hb.1 (mem_union_left _ hi)).1 e
  have ln : ((List.map (fun x : Got G => x.1) (Packed.heardOf γ)).reverse ++ []).length = γ.length := by simp [Packed.heardOf]
  rw [ln] at a b
  have sp : s.spread = false := ((ByteBlame.Road.staged G t hG hb).fly i γ s k e).1
  have c := if k0 : t.slots = 0 then plain_fits hb k0 hi (by
      obtain ⟨-, hb⟩ := hb
      rcases t with _ | ⟨S, key, K⟩ | _ <;> first | exact a.trans_eq (if_pos k0) | cases hb) e
    else packed_fits ⟨hG, hb.1, k0⟩ hi e
  exact ⟨b, fun g hg li sn ne => ⟨c.1 g hg li sn ne, by simp [sp]⟩, c.2⟩
theorem shaped_any {F} {s : Outgoing G OutputShares} (h : Linking.Shaped t i Tidy F s) (e : ∀ o, ∃ o', Tidy o' ∧ s.body o = s.body o') :
    Linking.Shaped t i (fun _ => True) F s := by
  unfold Linking.Shaped at h ⊢
  split at h
  · exact h
  · exact ⟨h.1, h.2.1, fun o j _ m => by obtain ⟨o', a, b⟩ := e o; rw [b]; exact h.2.2 o' j a m⟩
/-- The two steps of the load fit rounds 18 and 19 of the plain form. -/
theorem late_fits {S key K w word told s k} (hi : i ∈ S) (e : openMaskedKey (.batch S key ⟨K, 0, w⟩) i key word told = .send s k) :
    let t : MoulinMajority.Task G := .batch S key ⟨K, 0, w⟩
    (Linking.Shaped t i (fun _ => True) (t.rounds.getD 17 []) s ∧ Lists t i (t.rounds.getD 17 []) s ∧ s.spread = true ∧ s.step = .other) ∧
    ∀ r v s' k', k r v = .send s' k' →
      Linking.Shaped t i (fun _ => True) (t.rounds.getD 18 []) s' ∧ Lists t i (t.rounds.getD 18 []) s' ∧ s'.spread = false ∧ s'.step = .other := by
  intro t
  have h := loading_shape (i := i) (S := S) (key := key) (K := K) (w := w) (past := List.replicate 17 {}) (by simp) word told
  rw [e] at h
  cases e
  refine ⟨⟨shaped_any h.1 fun o => ⟨fun y => if y = .seedCoin ∨ y = .checkCoin then 0 else o y, ⟨?_, ?_⟩, by simp⟩, fun g hg li => ?_, rfl, rfl⟩, fun r v s' k' e => ?_⟩
  · funext n; simp [cut]
  · funext n; simp [cut]
  · obtain rfl : g = .batched "load" (false, 2816) := List.mem_singleton.1 hg
    cases li
  · have h2 := h.2 r v
    erw [e] at h2
    change PartySteps.bind (PartySteps.bind (fitted t.parties t.f v) _) _ = _ at e
    rcases c : fit G.point t.parties t.f v with _ | own <;> rw [fitted, c] at e
    · cases e
    · cases e
      exact ⟨shaped_any h2.1 fun o => ⟨0, ⟨by funext n; simp [cut], by funext n; simp [cut]⟩, rfl⟩, fun g _ _ _ _ => ⟨decide_eq_true hi, by simp⟩, rfl, rfl⟩
end Refine.MoulinSealedBound

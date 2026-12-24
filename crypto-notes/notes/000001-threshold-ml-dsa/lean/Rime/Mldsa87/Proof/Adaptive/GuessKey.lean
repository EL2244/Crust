import Rime.Mldsa87.Proof.Adaptive.GuessSpec
import Rime.Proof.Adaptive.GuessList
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Model.Adaptive
open Classical Finset Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} (Φ : Face (signer ρ W)) (tr : (z : Ora (signer ρ W)) → Prog Φ.O Φ.Rep z.Ans) (x : Tests)

theorem avg_fixed_pure {β : Type} (g : (z : Φ.Z) → Φ.V z) (a : β) (F : β → ℝ≥0∞) :
    avg (fixed g (pure a : Prog Φ.Z Φ.V β)) F = F a := by
  rw [fixed_pure, avg_pure]

theorem step_name (g : (z : Φ.Z) → Φ.V z) (p : Description (setting ρ W)) : StepAt Φ tr x g (.inr (.move (.name p))) := by
  intro s u F F' hb hr hF _
  obtain ⟨s, B⟩ := s
  obtain ⟨k, t⟩ := u
  have hsub : B.bad ⊆ W.C := not_not.1 hb
  have hpar : k.params = s.description := hr.params
  have hgone : k.gone = B.bad := hr.gone
  have hvk : k.vk = s.vk := hr.vk
  by_cases c : s.description = none ∧ p.name.length < 256 ∧ Injective p.keys ∧ ∀ j ∉ B.bad, s.vk j = some (p.keys j)
  · have ck : k.params = none ∧ p.name.length < 256 ∧ Injective p.keys ∧ ∀ j ∉ k.gone, k.vk j = some (p.keys j) := by
      rw [hpar, hgone, hvk]; exact c
    have ct : t.description = none ∧ p.name.length < 256 ∧ Injective p.keys ∧ ∀ j ∉ W.C, t.vk j = some (p.keys j) := by
      refine ⟨hr.paramsOut.trans c.1, c.2.1, c.2.2.1, fun j hj => ?_⟩
      rw [show t.vk j = s.vk j from hr.vkOut j hj]
      exact c.2.2.2 j fun hjB => hj (hsub hjB)
    show avg (fixed g ((answer x (.move (.name p)) (s, B)).via Φ.text)) F ≤
      avg (fixed g ((fun r => (r.1.1, r.1.2, r.2)) <$> (reach tr x (.inr (.move (.name p))) k).serve (Model.host x Φ) t)) F'
    have e1 : (answer x (.move (.name p)) (s, B) : X (signer ρ W) _) = pure ((), ({ s with description := some p }, B)) := by
      simp only [answer, if_pos c]
    have e2 : reach tr x (.inr (.move (.name p))) k = (fun _ => ((), { k with params := some p })) <$> below (.name p) := by
      simp only [reach, if_pos ck]
    have e3 : (Model.answer x (.name p) t : X (signer ρ W) _) = pure ((), { t with description := some p }) := by
      simp only [Model.answer, if_pos ct]
    rw [e1, e2, serve_map, serve_below, e3, Hop.via_pure, Hop.via_pure]
    rw [avg_fixed_pure]
    exact (hF () ({ s with description := some p }, B) ({ k with params := some p }, { t with description := some p }) hb
      { hr with params := rfl, paramsOut := rfl }).trans_eq (avg_fixed_pure Φ g _ _).symm
  · have ck : ¬ (k.params = none ∧ p.name.length < 256 ∧ Injective p.keys ∧ ∀ j ∉ k.gone, k.vk j = some (p.keys j)) := by
      rw [hpar, hgone, hvk]; exact c
    show avg (fixed g ((answer x (.move (.name p)) (s, B)).via Φ.text)) F ≤
      avg (fixed g ((fun r => (r.1.1, r.1.2, r.2)) <$> (reach tr x (.inr (.move (.name p))) k).serve (Model.host x Φ) t)) F'
    have e1 : (answer x (.move (.name p)) (s, B) : X (signer ρ W) _) = pure ((), (s, B)) := by
      simp only [answer, if_neg c]
    have e2 : reach tr x (.inr (.move (.name p))) k = pure ((), k) := by
      simp only [reach, if_neg ck]
    rw [e1, e2, Hop.via_pure, avg_fixed_pure]
    exact (hF _ _ _ hb hr).trans_eq (avg_fixed_pure Φ g _ _).symm

theorem there_map {β γ : Type} (f : β → Fin ρ.n) (e : β → γ) (l : List β) (m : ℕ) :
    there (l.map fun r => (f r, if f r ∈ W.C then some (e r) else none)) m = (l.take m).countP fun r => decide (f r ∉ W.C) := by
  unfold there
  rw [← List.map_take, List.countP_map]
  refine List.countP_congr fun r _ => ?_
  by_cases h : f r ∈ W.C <;> simp [h]

namespace Keygen
theorem past_in {k : Kept ρ W} {B : Side ρ} (h : ∀ i ∈ W.C, k.past i = B.past i) {j : Fin ρ.n} (hj : j ∈ W.C) (c : List Bytes) :
    ∀ i ∈ W.C, (k.note j c).past i = (B.note j c).past i := fun i hi => by
  by_cases e : i = j
  · subst e; simp [Kept.note, Side.note, h i hi]
  · simp [Kept.note, Side.note, update_of_ne e, h i hi]
theorem past_out {k : Kept ρ W} {B : Side ρ} (h : ∀ i ∈ W.C, k.past i = B.past i) {j : Fin ρ.n} (hj : j ∉ W.C) (c : List Bytes) :
    ∀ i ∈ W.C, k.past i = (B.note j c).past i := fun i hi => by
  have e : i ≠ j := fun e => hj (e ▸ hi)
  simp [Side.note, update_of_ne e, h i hi]
end Keygen

variable {Φ tr}
theorem step_start (htr : ∀ z, (tr z).via Φ.shown = Φ.text z) (g : (z : Φ.Z) → Φ.V z) (j : Fin ρ.n) :
    StepAt Φ tr x g (.inr (.move (.start j))) := by
  intro s u F F' hb hr hF _
  obtain ⟨s, B⟩ := s
  obtain ⟨k, t⟩ := u
  have hsub : B.bad ⊆ W.C := not_not.1 hb
  have hpar : k.params = s.description := hr.params
  have hpar' : t.description = s.description := hr.paramsOut
  have hgone : k.gone = B.bad := hr.gone
  have hruns : k.runs = s.runs.map fun r => (r.1, if r.1 ∈ W.C then some r.2 else none) := hr.runs
  have hruns' : t.runs = s.runs.filter (·.1 ∉ W.C) := hr.runsOut
  show avg (fixed g ((answer x (.move (.start j)) (s, B)).via Φ.text)) F ≤
    avg (fixed g ((fun r => (r.1.1, r.1.2, r.2)) <$> (reach tr x (.inr (.move (.start j))) k).serve (Model.host x Φ) t)) F'
  have idle (e1 : (answer x (.move (.start j)) (s, B) : X (signer ρ W) _) = pure (none, (s, B)))
      (e2 : reach tr x (.inr (.move (.start j))) k = pure (none, k)) :
      avg (fixed g ((answer x (.move (.start j)) (s, B)).via Φ.text)) F ≤
      avg (fixed g ((fun r => (r.1.1, r.1.2, r.2)) <$> (reach tr x (.inr (.move (.start j))) k).serve (Model.host x Φ) t)) F' := by
    rw [e1, e2, Hop.via_pure, avg_fixed_pure]
    exact (hF none _ _ hb hr).trans_eq (avg_fixed_pure Φ g _ _).symm
  rcases hp : s.description with _ | p
  · exact idle (by simp only [answer, hp]) (by simp only [reach, hpar, hp])
  by_cases hj : j ∈ B.bad
  · exact idle (by simp only [answer, hp, hj, not_true_eq_false, if_false]) (by simp only [reach, hpar, hp, hgone, hj, if_true])
  have e1 : (answer x (.move (.start j)) (s, B) : X (signer ρ W) _) =
      (fun o => (o.1.map (·.1), ({ s with runs := s.runs ++ [(j, o.1.map (·.2))] }, B.note j o.2))) <$>
        drawn (round1 p (s.seed j) j).run := by
    simp only [answer, hp, hj, not_false_eq_true, if_true]
  rw [e1, Hop.via_map]
  by_cases hC : j ∈ W.C
  · have e2 : reach tr x (.inr (.move (.start j))) k = (fun o => (o.1.map (·.1),
        { k.note j o.2 with runs := k.runs ++ [(j, some (o.1.map (·.2)))] })) <$> here tr (drawn (round1 p (s.seed j) j).run) := by
      simp only [reach, hpar, hp, hgone, hj, hC, if_true, if_false, show k.seed j = s.seed j from hr.seedIn j hC]
    rw [e2, serve_map, serve_here x htr, map_map', map_map']
    refine avg_same g _ _ _ F F' fun o _ => hF _ ({ s with runs := s.runs ++ [(j, o.1.map (·.2))] }, B.note j o.2)
      ({ k.note j o.2 with runs := k.runs ++ [(j, some (o.1.map (·.2)))] }, t) hb
      { hr with past := Keygen.past_in hr.past hC o.2, runs := ?_, runsOut := ?_ }
    · show k.runs ++ _ = (s.runs ++ _).map _
      simp [hruns, hC]
    · show t.runs = (s.runs ++ _).filter _
      simp [hruns', hC]
  · have e2 : reach tr x (.inr (.move (.start j))) k =
        (fun r => (r, { k with runs := k.runs ++ [(j, none)] })) <$> below (.start j) := by
      simp only [reach, hpar, hp, hgone, hj, hC, if_false]
    have e3 : (Model.answer x (.start j) t : X (signer ρ W) _) =
        (fun o => (o.map (·.1), { t with runs := t.runs ++ [(j, o.map (·.2))] })) <$> (round1 p (s.seed j) j).run := by
      simp only [Model.answer, hpar', hp, hC, not_false_eq_true, if_true, show t.seed j = s.seed j from hr.seedOut j hC]; rfl
    rw [e2, serve_map, serve_below, e3, map_drawn _ (round1 p (s.seed j) j).run, Hop.via_map, map_map', map_map']
    refine avg_same g _ _ _ F F' fun o _ => hF _ ({ s with runs := s.runs ++ [(j, o.1.map (·.2))] }, B.note j o.2)
      ({ k with runs := k.runs ++ [(j, none)] }, { t with runs := t.runs ++ [(j, o.1.map (·.2))] }) hb
      { hr with past := Keygen.past_out hr.past hC o.2, runs := ?_, runsOut := ?_ }
    · show k.runs ++ _ = (s.runs ++ _).map _
      simp [hruns, hC]
    · show t.runs ++ _ = (s.runs ++ _).filter _
      simp [hruns', hC]

theorem step_deliver (htr : ∀ z, (tr z).via Φ.shown = Φ.text z) (g : (z : Φ.Z) → Φ.V z) (m : ℕ) (r : Reply (setting ρ W)) :
    StepAt Φ tr x g (.inr (.move (.deliver m r))) := by
  intro s u F F' hb hr hF _
  obtain ⟨s, B⟩ := s
  obtain ⟨k, t⟩ := u
  have hsub : B.bad ⊆ W.C := not_not.1 hb
  have hpar : k.params = s.description := hr.params
  have hpar' : t.description = s.description := hr.paramsOut
  have hgone : k.gone = B.bad := hr.gone
  have hruns : k.runs = s.runs.map fun r => (r.1, if r.1 ∈ W.C then some r.2 else none) := hr.runs
  have hruns' : t.runs = s.runs.filter (·.1 ∉ W.C) := hr.runsOut
  have hthere : there k.runs m = (s.runs.take m).countP fun r => decide (r.1 ∉ W.C) := by
    rw [hruns]; exact there_map (·.1) (·.2) s.runs m
  have hkm : k.runs[m]? = s.runs[m]?.map fun r => (r.1, if r.1 ∈ W.C then some r.2 else none) := by
    rw [hruns, List.getElem?_map]
  show avg (fixed g ((answer x (.move (.deliver m r)) (s, B)).via Φ.text)) F ≤
    avg (fixed g ((fun r => (r.1.1, r.1.2, r.2)) <$> (reach tr x (.inr (.move (.deliver m r))) k).serve (Model.host x Φ) t)) F'
  have idle (e1 : (answer x (.move (.deliver m r)) (s, B) : X (signer ρ W) _) = pure (none, (s, B)))
      (e2 : (reach tr x (.inr (.move (.deliver m r))) k).serve (Model.host x Φ) t = pure ((none, k), t)) :
      avg (fixed g ((answer x (.move (.deliver m r)) (s, B)).via Φ.text)) F ≤
      avg (fixed g ((fun r => (r.1.1, r.1.2, r.2)) <$> (reach tr x (.inr (.move (.deliver m r))) k).serve (Model.host x Φ) t)) F' := by
    rw [e1, e2, Hop.via_pure, avg_fixed_pure]
    exact (hF none _ _ hb hr).trans_eq (avg_fixed_pure Φ g _ _).symm
  rcases hp : s.description with _ | p
  · refine idle (by simp only [answer, hp]) ?_
    rw [show reach tr x (.inr (.move (.deliver m r))) k = pure (none, k) by simp only [reach, hpar, hp]]; rfl
  rcases hm : s.runs[m]? with _ | ⟨j, a⟩
  · refine idle (by simp only [answer, hp, hm]) ?_
    rw [show reach tr x (.inr (.move (.deliver m r))) k = pure (none, k) by simp only [reach, hpar, hp, hkm, hm, Option.map_none]]
    rfl
  rw [hm] at hkm
  by_cases hC : j ∈ W.C
  · simp only [Option.map_some, hC, if_true] at hkm
    rcases a with _ | a
    · refine idle (by simp only [answer, hp, hm]) ?_
      rw [show reach tr x (.inr (.move (.deliver m r))) k = pure (none, k) by simp only [reach, hpar, hp, hkm]]; rfl
    by_cases hj : j ∈ B.bad
    · refine idle (by simp only [answer, hp, hm, hj, not_true_eq_false, if_false]) ?_
      rw [show reach tr x (.inr (.move (.deliver m r))) k = pure (none, k) by simp only [reach, hpar, hp, hkm, hgone, hj, if_true]]
      rfl
    have e1 : (answer x (.move (.deliver m r)) (s, B) : X (signer ρ W) _) =
        (fun o => (o.1.map (·.1), ({ s with runs := s.runs.set m (j, o.1.bind (·.2)) }, B.note j o.2))) <$>
          drawn (round x p (s.seed j) j a r).run := by
      simp only [answer, hp, hm, hj, not_false_eq_true, if_true]
    have e2 : reach tr x (.inr (.move (.deliver m r))) k = (fun o => (o.1.map (·.1),
        { k.note j o.2 with runs := k.runs.set m (j, some (o.1.bind (·.2))) })) <$>
          here tr (drawn (round x p (s.seed j) j a r).run) := by
      simp only [reach, hpar, hp, hkm, hgone, hj, if_false, show k.seed j = s.seed j from hr.seedIn j hC]
    rw [e1, Hop.via_map, e2, serve_map, serve_here x htr, map_map', map_map']
    refine avg_same g _ _ _ F F' fun o _ => hF _ ({ s with runs := s.runs.set m (j, o.1.bind (·.2)) }, B.note j o.2)
      ({ k.note j o.2 with runs := k.runs.set m (j, some (o.1.bind (·.2))) }, t) hb
      { hr with past := Keygen.past_in hr.past hC o.2, runs := ?_, runsOut := ?_ }
    · show k.runs.set m _ = (s.runs.set m _).map _
      rw [hruns, List.map_set, if_pos hC]
    · show t.runs = (s.runs.set m _).filter _
      rw [hruns', Model.Adaptive.Lists.filter_set_not _ s.runs m (j, some a) _ hm (by simp [hC]) (by simp [hC])]
  · simp only [Option.map_some, hC, if_false] at hkm
    have hj : j ∉ B.bad := fun h => hC (hsub h)
    have e2 : reach tr x (.inr (.move (.deliver m r))) k = (·, k) <$> below (.deliver (there k.runs m) r) := by
      simp only [reach, hpar, hp, hkm]
    have htm : t.runs[there k.runs m]? = some (j, a) := by
      rw [hthere, hruns']; exact Model.Adaptive.Lists.getElem?_filter _ s.runs m (j, a) hm (by simp [hC])
    rcases a with _ | a
    · refine idle (by simp only [answer, hp, hm]) ?_
      rw [e2, serve_map, serve_below, show (Model.answer x (.deliver (there k.runs m) r) t : X (signer ρ W) _) = pure (none, t) by
        simp only [Model.answer, hpar', hp, htm]]
      rfl
    have e1 : (answer x (.move (.deliver m r)) (s, B) : X (signer ρ W) _) =
        (fun o => (o.1.map (·.1), ({ s with runs := s.runs.set m (j, o.1.bind (·.2)) }, B.note j o.2))) <$>
          drawn (round x p (s.seed j) j a r).run := by
      simp only [answer, hp, hm, hj, not_false_eq_true, if_true]
    have e3 : (Model.answer x (.deliver (there k.runs m) r) t : X (signer ρ W) _) = (fun o => (o.map (·.1),
        { t with runs := t.runs.set (there k.runs m) (j, o.bind (·.2)) })) <$> (round x p (s.seed j) j a r).run := by
      simp only [Model.answer, hpar', hp, htm, show t.seed j = s.seed j from hr.seedOut j hC]; rfl
    rw [e1, Hop.via_map, e2, serve_map, serve_below, e3, map_drawn _ (round x p (s.seed j) j a r).run, Hop.via_map, map_map', map_map']
    refine avg_same g _ _ _ F F' fun o _ => hF _ ({ s with runs := s.runs.set m (j, o.1.bind (·.2)) }, B.note j o.2)
      (k, { t with runs := t.runs.set (there k.runs m) (j, o.1.bind (·.2)) }) hb
      { hr with past := Keygen.past_out hr.past hC o.2, runs := ?_, runsOut := ?_ }
    · show k.runs = (s.runs.set m _).map _
      rw [List.map_set, if_neg hC, ← hruns]
      refine List.ext_getElem? fun i => ?_
      by_cases hi : m = i
      · subst hi
        rw [List.getElem?_set_self', hkm]; rfl
      · rw [List.getElem?_set_ne hi]
    · show t.runs.set _ _ = (s.runs.set m _).filter _
      rw [hthere, hruns', Model.Adaptive.Lists.filter_set _ s.runs m (j, some a) _ hm (by simp [hC]) (by simp [hC])]
end Rime.Mldsa87.MaskedForm.Model.Adaptive

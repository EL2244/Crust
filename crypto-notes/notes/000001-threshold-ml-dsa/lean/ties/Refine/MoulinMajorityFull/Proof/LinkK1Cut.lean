import Refine.MoulinMajorityFull.Proof.LinkK1Keys
import Refine.MoulinMajorityFull.Proof.LinkK1RoundBase
open Common MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof
variable {G : Setup} {t : MoulinMajority.Task G}

theorem pieces_replicate (w m : ℕ) (d : Bytes) :
    pieces (List.replicate m w) d = (List.range m).map fun k => cut w k d := by
  induction m generalizing d with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, List.range_succ_eq_map, List.map_cons]
    simp only [pieces, ih, cut, Nat.mul_zero, List.drop_zero, List.map_map]
    congr 1
    refine List.map_congr_left fun k _ => ?_
    simp [Function.comp, cut, List.drop_drop, Nat.mul_succ, Nat.add_comm]

theorem round1_sources (H : Here G) (ht : H.l.task.Ok) (hk : (∃ ρ, H.l.task = .keygen ρ) ∨ (∃ S key ρ, H.l.task = .reshare S key ρ))
    (hl0 : H.l.fields = H.l.task.rounds.getD 0 []) (hsA : H.l.party ∈ H.l.task.partyList ++ H.l.task.receiverList) :
    H.l.fields.flatMap (fun f => f.sources H.l.task H.l.party) = targetsOf H := by
  unfold targetsOf
  rw [hl0]
  have hdis : ∀ j ∈ H.l.task.partyList, j ∉ H.l.task.receiverList := fun j hj => olds_news_disjoint ht hj
  have hno := olds_nodup' H.l.task
  have hnn := news_nodup H.l.task
  revert hsA hdis hno hnn
  generalize H.l.party = i
  have fne : ∀ (L : List (Party G)), L.Nodup → L.filter (fun j => decide (j ≠ i)) = L.erase i := fun L hL => by
    rw [hL.erase_eq_filter]; congr 1; funext j; by_cases h : j = i <;> simp [h]
  rcases hk with ⟨ρ, hρ⟩ | ⟨S, key, ρ, hρ⟩ <;> rw [hρ] <;> intro hsA hdis hno hnn
  · have hn : (Task.keygen ρ : MoulinMajority.Task G).receiverList = [] := news_nil_of (by rintro ⟨_, _, _, h⟩; cases h)
    have hio : i ∈ (Task.keygen ρ : MoulinMajority.Task G).partyList := by simpa [hn] using hsA
    have e1 : (Task.keygen ρ : MoulinMajority.Task G).partyList.filter (fun j => decide (i ∈ (Task.keygen ρ : MoulinMajority.Task G).partyList.erase j)) =
        (Task.keygen ρ : MoulinMajority.Task G).partyList.erase i := by
      rw [← fne _ hno]; congr 1; funext j; simp [hno.mem_erase_iff, hio, eq_comm]
    simp [Task.rounds, Field.sources, Field.senders, Field.targets, hio, hn]
    convert e1 using 6 <;> first | exact decide_eq_decide.mpr Iff.rfl | simp
  · have hA := (allParties_nodup (t := Task.reshare S key ρ) (hρ ▸ ht))
    simp only [allParties] at hA
    by_cases hio : i ∈ (Task.reshare S key ρ : MoulinMajority.Task G).partyList
    · have hin := hdis i hio
      have e1 : (Task.reshare S key ρ : MoulinMajority.Task G).partyList.filter (fun j => decide (i ∈ (Task.reshare S key ρ : MoulinMajority.Task G).receiverList.erase j)) = [] :=
        List.filter_eq_nil_iff.2 fun j _ => by simpa using fun h => hin (List.mem_of_mem_erase h)
      have e2 : (Task.reshare S key ρ : MoulinMajority.Task G).receiverList.filter (fun j =>
          decide (i ∈ ((Task.reshare S key ρ : MoulinMajority.Task G).partyList ++ (Task.reshare S key ρ : MoulinMajority.Task G).receiverList).erase j)) =
          (Task.reshare S key ρ : MoulinMajority.Task G).receiverList :=
        List.filter_eq_self.2 fun j hj => by
          have : j ≠ i := fun e => hin (e ▸ hj)
          simp [hA.mem_erase_iff, hio, Ne.symm this]
      simp [Task.rounds, Field.sources, Field.senders, Field.targets, hio, hin, List.erase_of_not_mem hin]
      convert congrArg₂ (· ++ ·) e1 e2 using 6 <;> first | exact decide_eq_decide.mpr Iff.rfl | simp
    · have hin : i ∈ (Task.reshare S key ρ : MoulinMajority.Task G).receiverList := by simpa [hio] using hsA
      have e1 : (Task.reshare S key ρ : MoulinMajority.Task G).partyList.filter (fun j => decide (i ∈ (Task.reshare S key ρ : MoulinMajority.Task G).receiverList.erase j)) =
          (Task.reshare S key ρ : MoulinMajority.Task G).partyList :=
        List.filter_eq_self.2 fun j hj => by
          have : j ≠ i := fun e => hio (e ▸ hj)
          simp [hnn.mem_erase_iff, hin, Ne.symm this]
      have e2 : (Task.reshare S key ρ : MoulinMajority.Task G).receiverList.filter (fun j =>
          decide (i ∈ ((Task.reshare S key ρ : MoulinMajority.Task G).partyList ++ (Task.reshare S key ρ : MoulinMajority.Task G).receiverList).erase j)) =
          (Task.reshare S key ρ : MoulinMajority.Task G).receiverList.erase i := by
        rw [← fne _ hnn]; congr 1; funext j; simp [hA.mem_erase_iff, hin, eq_comm]
      simp [Task.rounds, Field.sources, Field.senders, Field.targets, hio, hin, List.erase_append_right _ hio]
      convert congrArg₂ (· ++ ·) e1 e2 using 6 <;> first | exact decide_eq_decide.mpr Iff.rfl | simp

theorem round1_forms (t' : MoulinMajority.Task G) (j : Party G) (fs : List (MoulinMajority.Field G))
    (hf : ∀ f ∈ fs, f = .nonces ∨ ∃ by' to', f = .ciphertexts by' to') :
    formsOf (privateForms t' j) fs = (fs.flatMap fun f => f.sources t' j).map fun _ => (([] : Form), 1568) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simp only [formsOf, List.flatMap_cons, List.map_append] at ih ⊢
    rw [ih fun g hg => hf g (List.mem_cons_of_mem _ hg)]
    rcases hf f List.mem_cons_self with rfl | ⟨by', to', rfl⟩
    · simp [privateForms, Field.sources, Field.targets]
    · simp [privateForms, Field.piece]

theorem cut_round1 (H : Here G) (ht : H.l.task.Ok) (hk : (∃ ρ, H.l.task = .keygen ρ) ∨ (∃ S key ρ, H.l.task = .reshare S key ρ))
    (hl0 : H.l.fields = H.l.task.rounds.getD 0 []) (hsA : H.l.party ∈ H.l.task.partyList ++ H.l.task.receiverList)
    {common private' : Bytes} {x : Cut G} (hx : H.l.cut common private' = some x) :
    x.ps.map (·.2) = ctsOf private' (targetsOf H).length ∧ x.ps.map (·.1.2) = targetsOf H := by
  have hfl : ∀ f ∈ H.l.fields, f = .nonces ∨ ∃ by' to', f = .ciphertexts by' to' := by
    rw [hl0]; rcases hk with ⟨ρ, hρ⟩ | ⟨S, key, ρ, hρ⟩ <;> simp [hρ, Task.rounds]
  have hsrc := round1_sources H ht hk hl0 hsA
  refine ⟨?_, ?_⟩
  · rw [(cut_pieces H.l hx).2, sizes, round1_forms _ _ _ hfl, hsrc, List.map_map]
    rw [show ((fun x : Form × ℕ => x.1.size + x.2) ∘ fun _ : Party G => (([] : Form), 1568)) = fun _ => 1568 from rfl,
      List.map_const', pieces_replicate]
    rfl
  · unfold Link.cut at hx
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hx
    obtain ⟨z1, -, z2, h2, rfl⟩ := hx
    have hlen : (H.l.fields.flatMap fun f => (f.sources H.l.task H.l.party).map (f, ·)).length = z2.length := by
      unfold cutBy at h2
      dsimp only at h2
      split_ifs at h2 with hc
      simp only [Option.some.injEq] at h2; subst h2; simp [pieces_length]
    show (((H.l.fields.flatMap fun f => (f.sources H.l.task H.l.party).map (f, ·)).zip z2).map (·.1.2)) = targetsOf H
    have e : ((H.l.fields.flatMap fun f => (f.sources H.l.task H.l.party).map (f, ·)).zip z2).map (·.1.2) =
        (((H.l.fields.flatMap fun f => (f.sources H.l.task H.l.party).map (f, ·)).zip z2).map Prod.fst).map Prod.snd := by
      simp [List.map_map]
    rw [e, List.map_fst_zip (le_of_eq hlen), ← hsrc]
    simp [List.map_flatMap]
end Refine.MoulinMajorityFull

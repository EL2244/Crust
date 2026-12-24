import MoulinMajority.Proof.KeyConsistency.AbovePlantFit
import MoulinMajority.Proof.KeyConsistency.StepLateLate
import MoulinMajority.Proof.KeyConsistency.StepWorldSane
noncomputable section
namespace MoulinMajority.Key
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {g : Oracles}

theorem reached_plant {z : Upst G} {n : ℕ → Omega} {C : Crowd G} {i : Party G} {d : Transcript G} (r : z.2.1.Reached C i d) :
    (z.plant n).2.1.Reached C i d := ⟨r.1, r.2, r.3, r.4, r.5⟩
theorem fine_zero {z : Upst G} {n : ℕ → Omega} {C : Crowd G} {a : OnlineRun G} (F : z.2.1.Fine g C a) :
    (z.plant n).2.1.Fine g C a where
  under := F.under
  own := F.own
  wait k hk := ⟨reached_plant (F.wait k hk).1, (F.wait k hk).2⟩
  kept p hp := by
    obtain ⟨r, n', wt, S, key, K, h1, h2, h3, h4, h5, h6⟩ := F.kept p hp
    refine ⟨reached_plant r, n', wt, S, key, K, h1, h2, h3, h4, h5, fun b hb => ?_⟩
    obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hb
    exact h6 b' hb'
  spent := F.spent
  born h := let ⟨b, hb, x⟩ := F.born h; ⟨plantRun z n b, List.mem_map_of_mem hb, x⟩
theorem fine_pending {z : Upst G} {ds : List (Due G)} (hw : Well z.1 g z.2.1 ds) {n : ℕ → Omega} {C : Crowd G}
    {a : OnlineRun G} (hC : (z.1.crowds ds)[a.own.1]? = some C) {ρ : ℕ} (ht : C.t = .keygen ρ) (hp : z.Pending a.own.1)
    (F : z.2.1.Fine g C a) : (z.plant n).2.1.Fine g (shiftE (z.shift n a.own.1) C) (plantRun z n a) where
  under := F.under
  own := by
    obtain ⟨u, hu⟩ := F.own
    exact ⟨u, by
      show a.own.2 + z.shift n a.own.1 a.party = C.E a.party + z.shift n a.own.1 a.party + Pi.single .wideMask u
      rw [hu]; abel⟩
  wait k hk := by
    obtain ⟨r, f, hf, log, tag⟩ := F.wait k hk
    have hi : a.party ∈ C.t.parties := by
      have := F.under.2.1; rw [ht] at this ⊢; simpa [Task.parties, Task.receivers] using (Finset.mem_sdiff.1 this).1
    have h0 : C.at a.transcript = 0 := by
      by_contra h0
      obtain ⟨τ, hτ, -, hτ2⟩ := tag (make_echo ht hi (by omega) hf)
      exact pending_no_tag hw hC hp ht τ hτ (hτ2 ▸ F.under.1)
    have ht' : (shiftE (z.shift n a.own.1) C).t = .keygen ρ := ht
    refine ⟨⟨r.1, r.2, r.3, r.4, fun S key ρ' h => by rw [ht'] at h; cases h⟩, f, ?_, ?_, tag⟩
    · show PartySteps.head g (Crowd.flow g (shiftE (z.shift n a.own.1) C) a.party a.transcript) = _
      rw [keygenFlow ht _ h0]; exact hf
    · show a.log.head? = some (f, f.body (a.own.2 + z.shift n a.own.1 a.party))
      rw [log]
      rcases shift_cases z n a.own.1 with h1 | ⟨I, v, ρ'', -, -, -, h2⟩
      · rw [h1]; simp
      · rw [h2, body24 ht h0 hf]
  kept p hp' := by
    obtain ⟨-, -, -, S, key, K, hb, -⟩ := F.kept p hp'
    rw [ht] at hb; cases hb
  spent S key K hb := by
    have ht' : (shiftE (z.shift n a.own.1) C).t = .keygen ρ := ht
    rw [ht'] at hb; cases hb
  born h := by
    have h1 := h.1
    have ht' : (shiftE (z.shift n a.own.1) C).t = .keygen ρ := ht
    rw [ht'] at h1; simp at h1
theorem tidy_plant {z : Upst G} {ds : List (Due G)} (hw : Well z.1 g z.2.1 ds) (n : ℕ → Omega) :
    (z.plant n).2.1.Tidy g ((z.1.crowds ds).mapIdx fun no C => shiftE (z.shift n no) C) := by
  have T := hw.tidy
  have get (k : ℕ) : ((z.1.crowds ds).mapIdx fun no C => shiftE (z.shift n no) C)[k]? =
      (z.1.crowds ds)[k]?.map (shiftE (z.shift n k)) := List.getElem?_mapIdx ..
  have kinds {k : ℕ} {C : Crowd G} (hC : (z.1.crowds ds)[k]? = some C) :
      z.shift n k = 0 ∨ (∃ ρ, C.t = .keygen ρ) ∧ z.Pending k := by
    rcases shift_cases z n k with h0 | ⟨I, v, ρ, hp, hI, hpend, -⟩
    · exact .inl h0
    · right
      obtain ⟨-, -, -, I', v', hp', hb⟩ := crowd_at hw hC
      rw [hp, Option.some.injEq, Prod.mk.injEq] at hp'
      obtain ⟨rfl, rfl⟩ := hp'
      exact ⟨⟨ρ, (rid_fst (hb (.inr (.inr ⟨ρ, hI⟩)))).symm.trans hI⟩, hpend⟩
  have keep {k : ℕ} {C : Crowd G} (hC : (z.1.crowds ds)[k]? = some C) (h0 : z.shift n k = 0) :
      ((z.1.crowds ds).mapIdx fun no C => shiftE (z.shift n no) C)[k]? = some C := by
    rw [get, hC, Option.map_some, h0, shiftE_zero]
  have mem {a : OnlineRun G} (ha : a ∈ z.2.1.runs) (h0 : z.shift n a.own.1 = 0) : a ∈ (z.plant n).2.1.runs :=
    List.mem_map.2 ⟨a, ha, plantRun_zero h0⟩
  refine ⟨⟨?_, fun k C' h => ?_⟩, fun a ha => ?_, ?_, fun τ hτ => ?_, fun x hx => ?_, fun x hx => ?_, ?_⟩
  · have : ((z.1.crowds ds).mapIdx fun no C => shiftE (z.shift n no) C).map (·.base.sid) = (z.1.crowds ds).map (·.base.sid) :=
      List.ext_getElem? fun k => by rw [List.getElem?_map, List.getElem?_map, get]; cases (z.1.crowds ds)[k]? <;> rfl
    rw [this]; exact T.crowds.1
  · rw [get] at h
    obtain ⟨C, hC, rfl⟩ := Option.map_eq_some_iff.1 h
    exact T.crowds.2 k C hC
  · obtain ⟨a, ha', rfl⟩ := List.mem_map.1 ha
    obtain ⟨C, hC, F⟩ := T.runs a ha'
    have hC' : (z.1.crowds ds)[a.own.1]? = some C := Option.mem_def.1 hC
    refine ⟨shiftE (z.shift n a.own.1) C, ?_, ?_⟩
    · show _ ∈ (List.mapIdx _ _)[a.own.1]?
      rw [get, hC']; rfl
    · show State.Fine g _ _ (plantRun z n a)
      rcases kinds hC' with h0 | ⟨⟨ρ, ht⟩, hp⟩
      · rw [plantRun_zero h0, h0, shiftE_zero]; exact fine_zero F
      · exact fine_pending hw hC' ht hp F
  · refine List.pairwise_map.2 (T.apart.imp fun {a b} h e e' C' hC => ?_)
    obtain ⟨C, hC', rfl⟩ := Option.map_eq_some_iff.1 ((get _).symm.trans hC)
    exact h e e' C hC'
  · obtain ⟨a, ha, C, hC, seat, had, r, rest⟩ := T.tags τ hτ
    rcases kinds hC with h0 | ⟨⟨ρ, ht⟩, hp⟩
    · exact ⟨a, mem ha h0, C, keep hC h0, seat, had, reached_plant r, rest⟩
    · exact absurd r.under (pending_no_tag hw hC hp ht τ hτ)
  · obtain ⟨a, ha, C, hC, d, share, seat, had, r, st, rest⟩ := T.recs x hx
    rcases kinds hC with h0 | ⟨⟨ρ, ht⟩, hp⟩
    · exact ⟨a, mem ha h0, C, keep hC h0, d, share, seat, had, reached_plant r, st, rest⟩
    · exact (pending_at hw hC hp ht r (by rw [(make_store ht st).1]; omega)).elim
  · obtain ⟨C, hC, d, r, rep⟩ := T.reports x hx
    obtain ⟨k, hk⟩ := List.getElem?_of_mem hC
    rcases kinds hk with h0 | ⟨⟨ρ, ht⟩, hp⟩
    · exact ⟨C, List.mem_of_getElem? (keep hk h0), d, reached_plant r, rep⟩
    · exact (pending_at hw hk hp ht r (by rw [(make_report ht rep).1]; omega)).elim
  · refine ⟨le_of_eq_of_le ?_ T.met.1, T.met.2⟩
    rw [plant_runs, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun a _ => ?_)
    show spends _ (plantRun z n a) = _
    unfold spends
    rw [show (plantRun z n a).own.1 = a.own.1 from rfl, get]
    cases (z.1.crowds ds)[a.own.1]? <;> rfl

theorem well_plant' (ok : G.Ok) {z : Upst G} {ds : List (Due G)} (hw : Well z.1 g z.2.1 ds) (n : ℕ → Omega) :
    Well (z.plant n).1 g (z.plant n).2.1 ds where
  sane := SW.sane_plant z n hw.sane
  owes := by
    have o := hw.owes
    refine List.forall₂_iff_get.2 ⟨by simp [Upst.plant, o.length_eq], fun k h1 h2 => ?_⟩
    have h3 : k < z.1.committed.length := o.length_eq ▸ h1
    have x := (List.forall₂_iff_get.1 o).2 k h1 h3
    refine ⟨x.1.trans ?_, x.2.1, x.2.2, x.2.3, x.2.4, x.2.5⟩
    simp [Upst.plant]
  tidy := plant_crowds hw n ▸ tidy_plant hw n
  holds := hw.holds
  keys := hw.keys
  entered a ha := by obtain ⟨a, ha', rfl⟩ := List.mem_map.1 ha; exact hw.entered a ha'
  fit C hC m := by
    rw [plant_crowds hw n] at hC
    exact fit_plant ok hw n C hC m
end MoulinMajority.Key

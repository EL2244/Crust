import MoulinHelped.Adaptive.Proof.SaneBase
/-! # Falls, named streams and new draws keep the invariants -/
open Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
universe u
variable {G : Setup} {α β : Type} {F D C : Finset (Party G)} {j : Party G}

theorem World.TidyF.named [Bad] {ρ : Task G → Plan} {w : World G} (hw : w.TidyF ρ) : w.Named :=
  fun c a hc => ⟨(hw.runs c a hc).task.2, fun r hr => ((hw.runs c a hc).nonce r hr).1⟩

/-! ## A change of runs that names streams and ends waits -/
/-- φ names streams with parties of D as they are when F have fallen, among them all streams with parties of D outside F, may end waits, and
changes nothing else. -/
structure Renames (F D : Finset (Party G)) (w : World G) (φ : PrepRun G → PrepRun G) : Prop where
  party : ∀ a, (φ a).party = a.party
  dg : ∀ a, (φ a).transcript = a.transcript
  log : ∀ a, (φ a).log = a.log
  result : ∀ a, (φ a).result = a.result
  received : ∀ a, (φ a).own.1.received = a.own.1.received
  dith : ∀ a, (φ a).own.2 = a.own.2
  wait : ∀ a, (φ a).wait = a.wait ∨ (φ a).wait = none
  named : ∀ a i, (φ a).own.1.named i = a.own.1.named i ∨ a.transcript.past ≠ [] ∧ (i ∈ D ∨ a.party ∈ D) ∧
    (φ a).own.1.named i = some ((@World.own (Bad.of F) G w a).streams i)
  all : ∀ a i, a.transcript.past ≠ [] → i ∈ D \ F ∨ a.party ∈ D \ F → (φ a).own.1.named i = some ((@World.own (Bad.of F) G w a).streams i)
namespace Renames
variable {w : World G} {φ : PrepRun G → PrepRun G} {a : PrepRun G} {d : Transcript G} {ρ : Task G → Plan} (h : Renames F D w φ)
include h
theorem mate : World.peerRun { w with runs := w.runs.map φ } d j = (w.peerRun d j).map φ := by
  simp only [World.peerRun, List.find?_map]
  congr 2; funext b; simp [h.party, h.dg]
theorem own (s : F ⊆ D) : @World.own (Bad.of D) G { w with runs := w.runs.map φ } (φ a) = @World.own (Bad.of F) G w a := by
  have key (i : Party G) : (@World.own (Bad.of D) G { w with runs := w.runs.map φ } (φ a)).streams i = (@World.own (Bad.of F) G w a).streams i := by
    by_cases hi : a.transcript.past ≠ [] ∧ i ∈ D \ F
    · show ((φ a).own.1.named i).getD _ = _
      rw [h.all a i hi.1 (.inl hi.2)]; rfl
    rcases h.named a i with e | ⟨-, -, e⟩
    swap
    · show ((φ a).own.1.named i).getD _ = _
      rw [e]; rfl
    simp only [World.own, corrupt_of, e, h.dg, h.party]
    congr 1
    by_cases hp : a.transcript.past = []
    · have : a.transcript.sid = none := by simp [Transcript.sid, hp]
      simp only [this, Option.bind_none, Option.getD_none]
      split_ifs <;> rfl
    · refine if_congr ⟨fun hD => ?_, fun hF => s hF⟩ rfl rfl
      by_contra hF
      exact hi ⟨hp, mem_sdiff.2 ⟨hD, hF⟩⟩
  have e1 := funext key
  have e2 := h.received a
  have e3 := h.dith a
  show PartyState.mk _ _ _ = PartyState.mk _ _ _
  congr 1
theorem holds (s : F ⊆ D) : @World.holds (Bad.of D) G { w with runs := w.runs.map φ } d = @World.holds (Bad.of F) G w d := by
  funext i
  simp only [World.holds, h.mate]
  cases w.peerRun d i with
  | none => rfl
  | some b => exact h.own s
theorem far {i : Party G} (hi : i ∉ D) (ha : a.party ∉ D) : (φ a).own.1.named i = a.own.1.named i :=
  (h.named a i).elim id fun e => (e.2.1.elim hi ha).elim
theorem apart (hj : j ∉ D) (ha : a.party ∉ D) : World.KeysDiffer { w with runs := w.runs.map φ } (φ a) j ↔ w.KeysDiffer a j := by
  let _ := Bad.of F
  simp only [World.KeysDiffer, h.mate, h.dg, h.party, h.far hj ha, Option.mem_def, Option.map_eq_some_iff]
  refine or_congr_right ⟨fun ⟨_, ⟨b, e, rfl⟩, t⟩ => ⟨b, e, ?_⟩, fun ⟨b, e, t⟩ => ⟨_, ⟨b, e, rfl⟩, ?_⟩⟩
  · rwa [h.far ha ((mate_spec e).2.1 ▸ hj)] at t
  · rwa [h.far ha ((mate_spec e).2.1 ▸ hj)]
theorem steps_eq : steps ρ (φ a) = steps ρ a := by simp only [steps, h.dg, h.party]
theorem fine (s : F ⊆ D) {c : ℕ} (f : @World.FineF G (Bad.of F) ρ w c a) :
    @World.FineF G (Bad.of D) ρ { w with runs := w.runs.map φ } c (φ a) := by
  obtain ⟨task, gone, nonce, mate, sent, wait, kept, length, tested, early⟩ := f
  simp only [corrupt_of] at gone tested early
  refine @World.FineF.mk G (Bad.of D) _ _ _ _ ?_ (fun hD hp i => ?_) ?_ (fun hp => ?_) ?_ (fun k hk => ?_) ?_ ?_ (fun n r y hr hy => ?_) ?_
  · rw [h.dg, h.party]; exact task
  · rw [corrupt_of, h.party] at hD; rw [h.dg] at hp
    by_cases hF : a.party ∈ F
    · rcases h.named a i with e | ⟨-, -, e⟩ <;> rw [e]
      · exact gone hF hp i
      · simp
    · rw [h.all a i hp (.inr (mem_sdiff.2 ⟨hD, hF⟩))]; simp
  · simpa only [h.dg, h.party, List.length_map] using nonce
  · rw [h.dg] at hp
    rw [h.mate, h.dg, h.party, (mate hp).1]
    exact ⟨rfl, (mate hp).2⟩
  · rw [h.log, h.steps_eq, h.dg]; exact sent
  · rw [h.steps_eq, h.dg]
    rcases h.wait a with e | e <;> rw [e] at hk
    · exact wait k hk
    · cases hk
  · rw [h.steps_eq, h.dg, h.result]; exact kept
  · rw [h.dg, h.log]; exact length
  · rw [h.dg] at hr; rw [h.log] at hy
    obtain ⟨t1, t2⟩ := tested n r y hr hy
    rw [corrupt_of, h.party, h.dg]
    refine ⟨t1, fun i hi => ?_⟩
    have hi' := mem_sdiff.1 hi
    obtain ⟨t3, t4⟩ := t2 i (mem_sdiff.2 ⟨hi'.1, fun e => hi'.2 (s e)⟩)
    exact ⟨fun hn ha q => t3 hn (fun e => ha (s e)) ((h.apart hi'.2 ha).1 q), t4⟩
  · obtain ⟨e1, e2, e3, e4⟩ := early
    rw [corrupt_of, h.party, h.dg, h.received, h.dith]
    refine ⟨fun l => funext fun i => ?_, e2, e3, fun i hi ha hn => e4 i (fun e => hi (s e)) (fun e => ha (s e)) (by rwa [h.far hi ha] at hn)⟩
    rcases h.named a i with e | ⟨hp, -⟩
    · rw [e, e1 l]
    · exact absurd (List.length_eq_zero_iff.1 (by omega)) hp
theorem tidy (s : F ⊆ D) (hw : @World.TidyF G (Bad.of F) ρ w) : @World.TidyF G (Bad.of D) ρ { w with runs := w.runs.map φ } := by
  obtain ⟨runs, count, tables, drawn, tags, passed⟩ := hw
  refine @World.TidyF.mk G (Bad.of D) _ _ (fun c a' e => ?_) ?_ tables (fun I hI => ?_) (fun τ => (tags τ).trans ?_) ⟨passed.1, fun I => (passed.2 I).trans ?_⟩
  · rw [List.getElem?_map, Option.map_eq_some_iff] at e
    obtain ⟨a, e, rfl⟩ := e
    exact h.fine s (runs c a e)
  · simpa only [List.length_map, List.countP_map, Function.comp_def, h.dg] using count
  · obtain ⟨a, ha, e⟩ := drawn I hI
    exact ⟨φ a, List.mem_map_of_mem ha, by rw [h.dg]; exact e⟩
  · simp only [List.mem_map]
    exact ⟨fun ⟨a, ha, e⟩ => ⟨_, ⟨a, ha, rfl⟩, by simpa only [h.dg, h.log, h.party] using e⟩,
      fun ⟨_, ⟨a, ha, rfl⟩, e⟩ => ⟨a, ha, by simpa only [h.dg, h.log, h.party] using e⟩⟩
  · simp only [List.mem_map]
    exact ⟨fun ⟨a, ha, e⟩ => ⟨_, ⟨a, ha, rfl⟩, by simpa only [h.dg, h.result] using e⟩,
      fun ⟨_, ⟨a, ha, rfl⟩, e⟩ => ⟨a, ha, by simpa only [h.dg, h.result] using e⟩⟩
theorem seen (s : F ⊆ D) (hw : @World.Seen (Bad.of F) G w) : @World.Seen (Bad.of D) G { w with runs := w.runs.map φ } := by
  intro a' ha' y hy
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ha'
  rw [h.own s]; rw [h.log] at hy
  exact hw a ha y hy
end Renames

/-! ## Named streams -/
section
variable {w : World G} {z : Stand G} {a : PrepRun G} {d : Transcript G} {ρ : Task G → Plan}
theorem frozen_runs : (w.frozen F D).runs = w.runs.map (w.freeze F D) := rfl
theorem without_runs : (z.without j).w.runs = z.w.runs.map (z.leave j) := rfl
theorem renames_freeze : Renames F D w (w.freeze F D) := by
  refine ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => .inl rfl, fun a i => ?_, fun a i hp hi => ?_⟩
  · by_cases e : a.transcript.past ≠ [] ∧ (i ∈ D ∨ a.party ∈ D)
    · exact .inr ⟨e.1, e.2, if_pos e⟩
    · exact .inl (if_neg e)
  · exact if_pos ⟨hp, hi.imp (fun e => (mem_sdiff.1 e).1) fun e => (mem_sdiff.1 e).1⟩
theorem renames_leave : Renames z.fallen (insert j z.fallen) z.w (z.leave j) := by
  refine ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun a => ?_, fun a i => ?_, fun a i hp hi => ?_⟩
  · by_cases e : a.party = j
    · exact .inr (if_pos e)
    · exact .inl (if_neg e)
  · by_cases e : a.transcript.past ≠ [] ∧ (i = j ∨ a.party = j)
    · exact .inr ⟨e.1, e.2.imp (fun q => mem_insert.2 (.inl q)) fun q => mem_insert.2 (.inl q), if_pos e⟩
    · exact .inl (if_neg e)
  · have one {x : Party G} (e : x ∈ insert j z.fallen \ z.fallen) : x = j := (mem_insert.1 (mem_sdiff.1 e).1).resolve_right (mem_sdiff.1 e).2
    exact if_pos ⟨hp, hi.imp one one⟩
theorem frozen_mate : (w.frozen F D).peerRun d j = (w.peerRun d j).map (w.freeze F D) := renames_freeze.mate
theorem without_mate {i : Party G} : (z.without j).w.peerRun d i = (z.w.peerRun d i).map (z.leave j) := renames_leave.mate
theorem frozen_own (s : F ⊆ D) : @World.own (Bad.of D) G (w.frozen F D) (w.freeze F D a) = @World.own (Bad.of F) G w a := renames_freeze.own s
theorem without_own : @World.own (Bad.of (z.without j).fallen) G (z.without j).w (z.leave j a) = @World.own (Bad.of z.fallen) G z.w a := by
  rw [Stand.fallen_without]; exact renames_leave.own (subset_insert _ _)
theorem frozen_holds (s : F ⊆ D) : @World.holds (Bad.of D) G (w.frozen F D) d = @World.holds (Bad.of F) G w d := renames_freeze.holds s
theorem without_holds : @World.holds (Bad.of (z.without j).fallen) G (z.without j).w d = @World.holds (Bad.of z.fallen) G z.w d := by
  rw [Stand.fallen_without]; exact renames_leave.holds (subset_insert _ _)
/-- A fall inside D does not change what a run holds with D named. -/
theorem freeze_leave (hj : j ∈ D) : ((z.without j).w.freeze (z.without j).fallen D (z.leave j a)).own = (z.w.freeze z.fallen D a).own := by
  simp only [World.freeze, without_own]
  refine Prod.ext ?_ rfl
  show Private.mk _ _ _ = Private.mk _ _ _
  congr 1
  funext i
  refine if_ctx_congr Iff.rfl (fun _ => rfl) fun e => if_neg fun e' => e ⟨e'.1, e'.2.imp (fun q => ?_) fun q => ?_⟩
  · exact (show i = j from q) ▸ hj
  · exact (show a.party = j from q) ▸ hj
/-- A fall inside D does not change the view with D named. -/
theorem frozen_without (hj : j ∈ D) : ((z.without j).w.frozen (z.without j).fallen D).sessionView ρ d = (z.w.frozen z.fallen D).sessionView ρ d := by
  simp only [World.sessionView, frozen_mate, without_mate]
  congr 1
  funext i
  cases z.w.peerRun d i with
  | none => rfl
  | some b => exact freeze_leave hj
theorem World.TidyF.frozen (s : F ⊆ D) (h : @World.TidyF G (Bad.of F) ρ w) : @World.TidyF G (Bad.of D) ρ (w.frozen F D) := renames_freeze.tidy s h
theorem World.Seen.frozen (s : F ⊆ D) (h : @World.Seen (Bad.of F) G w) : @World.Seen (Bad.of D) G (w.frozen F D) := renames_freeze.seen s h
end

/-! ## New draws in one session -/
section
variable [Bad] {ρ : Task G → Plan} {w : World G} (k : ℕ) (ω : Draw G)
theorem World.FineF.put {c : ℕ} {a : PrepRun G} (hf : w.FineF ρ c a) : (w.put k ω).FineF ρ c (w.putRun k ω a) := by
  obtain ⟨task, gone, nonce, mate, sent, wait, kept, length, tested, early⟩ := hf
  refine ⟨by simpa using task, by simpa using gone, by simpa using nonce, fun h => ?_, by simpa using sent, by simpa using wait,
    by simpa using kept, by simpa using length, fun n r y hr hy => ?_, ?_⟩
  · obtain ⟨m, i⟩ := mate (by simpa using h)
    exact ⟨by simp [put_mate, m], by simpa using i⟩
  · obtain ⟨t1, t2⟩ := tested n r y (by simpa using hr) (by simpa using hy)
    exact ⟨by simpa using t1, fun j hj => by simpa using t2 j (by simpa using hj)⟩
  · obtain ⟨e1, e2, e3, e4⟩ := early
    refine ⟨by simpa using e1, by simpa using e2, fun h => ?_, by simpa using e4⟩
    simp only [putRun_dg, putRun_seat] at h
    rw [putRun_own2]
    split_ifs with d
    · exact absurd ⟨d.2.2.1, d.1, d.2.2.2⟩ h
    · exact e3 h
theorem World.TidyF.put (hw : w.TidyF ρ) : (w.put k ω).TidyF ρ := by
  obtain ⟨runs, count, tables, drawn, tags, passed⟩ := hw
  refine ⟨fun c a' h => ?_, ?_, by simpa using tables, fun I hI => ?_, fun τ => ?_, ?_⟩
  · rw [post_put_get, Option.map_eq_some_iff] at h
    obtain ⟨a, h, rfl⟩ := h
    exact (runs c a h).put k ω
  · simp only [put_runs, List.countP_map, List.length_map, put_tables_length]
    exact ⟨count.1, by simpa [Function.comp_def] using count.2⟩
  · obtain ⟨a, ha, e⟩ := drawn I (by rwa [put_keys] at hI)
    exact ⟨_, by rw [put_runs]; exact List.mem_map_of_mem ha, by simpa using e⟩
  · simp only [put_tags, put_runs, List.mem_map]
    rw [tags τ]
    exact ⟨fun ⟨a, h, e⟩ => ⟨_, ⟨a, h, rfl⟩, by simpa using e⟩, fun ⟨_, ⟨a, h, rfl⟩, e⟩ => ⟨a, h, by simpa using e⟩⟩
  · refine ⟨by simpa using passed.1, fun I => (passed.2 I).trans ?_⟩
    simp only [put_runs, List.mem_map]
    exact ⟨fun ⟨a, h, e⟩ => ⟨_, ⟨a, h, rfl⟩, by simpa using e⟩, fun ⟨_, ⟨a, h, rfl⟩, e⟩ => ⟨a, h, by simpa using e⟩⟩
theorem World.Idle.put (hw : w.Idle) : (w.put k ω).Idle := by
  intro a' ha' hc
  rw [put_runs] at ha'
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ha'
  simpa using hw a ha (by simpa using hc)
end

theorem Stand.tidy_init : (Stand.init : Stand G).Tidy := by
  refine ⟨List.nodup_nil, fun ρ => by simp [Stand.fallen, Stand.init], ?_, fun a h => by cases h⟩
  exact @World.TidyF.mk G (Bad.of _) _ _ (fun c a h => by simp [Stand.init, GameState.init] at h) ⟨Nat.zero_le _, Nat.zero_le _⟩ List.nodup_nil
    (fun I h => by cases h) (fun τ => by simp [Stand.init, GameState.init]) ⟨List.nodup_nil, fun I => by simp [Stand.init, GameState.init]⟩
theorem Stand.sane_init : (Stand.init : Stand G).Sane := ⟨Stand.tidy_init, fun a h => by cases h⟩
section
variable {z : Stand G}
theorem Stand.Tidy.ok (h : z.Tidy) (fit : G.Fit) : @Setup.Ok (Bad.of z.fallen) G := fit.ok h.bears
theorem Stand.Tidy.without (h : z.Tidy) (may : z.May j) : (z.without j).Tidy := by
  refine ⟨?_, by rw [Stand.fallen_without]; exact may.2, ?_, fun a' ha' hc => ?_⟩
  · exact List.nodup_append.2 ⟨h.nodup, List.nodup_singleton _, fun x hx y hy e => may.1 (List.mem_toFinset.2 (List.mem_singleton.1 hy ▸ e ▸ hx))⟩
  · rw [Stand.fallen_without]; exact renames_leave.tidy (subset_insert _ _) h.tidy
  · rw [without_runs] at ha'
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ha'
    rw [corrupt_of, Stand.fallen_without] at hc
    show (if a.party = j then none else a.wait) = none
    split_ifs with e
    · rfl
    · exact h.idle a ha (by rw [corrupt_of]; exact (mem_insert.1 hc).resolve_left e)
theorem Stand.Sane.without (h : z.Sane) (may : z.May j) : (z.without j).Sane :=
  ⟨h.toTidy.without may, by rw [Stand.fallen_without]; exact renames_leave.seen (subset_insert _ _) h.seen⟩
/-- New streams and dithers in one session keep the invariant. The state after the commit point plays no part. -/
theorem Stand.Tidy.put (h : z.Tidy) (k : ℕ) (ω : Draw G) (s : State G) : Stand.Tidy { z with w := z.w.put k ω, s := s } :=
  ⟨h.nodup, h.bears, @World.TidyF.put G (Bad.of z.fallen) _ _ k ω h.tidy, @World.Idle.put G (Bad.of z.fallen) _ k ω h.idle⟩
/-- The patch of a session changes nothing, or puts new draws and changes the state after the commit point. -/
theorem Stand.patchAt_form (y : Stand G × Notes G) (no : ℕ) : (Stand.patchAt D j y no).1 = y.1 ∨
    ∃ k ω s, (Stand.patchAt D j y no).1 = { y.1 with w := y.1.w.put k ω, s := s } := by
  have key (o : Option (Stand G × Notes G)) (h : ∀ v, o = some v → ∃ k ω s, v.1 = { y.1 with w := y.1.w.put k ω, s := s }) :
      (o.getD y).1 = y.1 ∨ ∃ k ω s, (o.getD y).1 = { y.1 with w := y.1.w.put k ω, s := s } := by
    cases o with
    | none => exact .inl rfl
    | some v => exact .inr (h v rfl)
  refine key _ fun v e => ?_
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
  obtain ⟨I, -, y', -, ω, -, a, -, κ, -, u, -, rfl⟩ := e
  exact ⟨_, _, _, by rw [World.rewrite_eq]⟩
theorem Stand.Tidy.patchAt (h : z.Tidy) (n : Notes G) (no : ℕ) : (Stand.patchAt D j (z, n) no).1.Tidy := by
  rcases Stand.patchAt_form (D := D) (j := j) (z, n) no with e | ⟨k, ω, s, e⟩ <;> rw [e]
  · exact h
  · exact h.put k ω s
theorem Stand.patchAt_falls (y : Stand G × Notes G) (no : ℕ) : (Stand.patchAt D j y no).1.falls = y.1.falls := by
  rcases Stand.patchAt_form (D := D) (j := j) y no with e | ⟨k, ω, s, e⟩ <;> rw [e]
/-- All patches of one fall keep the invariant and the falls. -/
theorem Stand.Tidy.patches (l : List ℕ) (y : Stand G × Notes G) (h : y.1.Tidy) :
    (l.foldl (Stand.patchAt D j) y).1.Tidy ∧ (l.foldl (Stand.patchAt D j) y).1.falls = y.1.falls := by
  induction l generalizing y with
  | nil => exact ⟨h, rfl⟩
  | cons no l ih => exact (ih _ (h.patchAt y.2 no)).imp_right (·.trans (Stand.patchAt_falls y no))
end
end MoulinHelped.Adaptive

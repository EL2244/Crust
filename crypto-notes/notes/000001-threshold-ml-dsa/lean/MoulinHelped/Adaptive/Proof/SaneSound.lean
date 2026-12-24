import MoulinHelped.Adaptive.Proof.SaneCurve
import MoulinHelped.Adaptive.Proof.SanePass
/-! # Sound points stay sound when more parties count as fallen -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup} {F D : Finset (Party G)} {j : Party G} {ρ : Task G → Plan} {w : World G} {d : Transcript G} {a : PrepRun G} {κ : PrepResult G}

section
variable [Bad]
/-- The points of the parties of E lie on the polynomials through the points of the parties that count as honest. -/
def World.Along (ρ : Task G → Plan) (w : World G) (d : Transcript G) (E : Finset (Party G)) : Prop :=
  (d.task.slots = 0 → d.task.receivers = ∅ → d.Along (w.points ρ d) E) ∧ (d.task.slots ≠ 0 → Packed.Along d (w.pointsK d) E)
theorem World.sound_eq : w.Sound ρ d ↔ (d.task.slots = 0 → d.task.receivers = ∅ → (ρ d.task).SoundOn d (w.points ρ d)) ∧
    (d.task.slots ≠ 0 → Packed.Sound d (w.pointsK d)) := Iff.rfl
/-- Soundness reads what the parties that count as honest hold, and nothing else. -/
theorem World.sound_congr {w' : World G} (h : ∀ j ∈ d.task.parties \ G.corrupt, w'.holds d j = w.holds d j) : w'.Sound ρ d ↔ w.Sound ρ d := by
  refine and_congr (forall₂_congr fun _ hn => ?_) (forall_congr' fun _ => ?_)
  · have e (b j) (hj : j ∈ d.task.dealtTo b) (hC : j ∉ G.corrupt) : w'.points ρ d b j = w.points ρ d b j := by
      rw [World.points, World.points, h j (mem_sdiff.2 ⟨seats_subset_old hn b (List.mem_toFinset.2 hj), hC⟩)]
    have e' : w'.dealt ρ d = w.dealt ρ d := funext fun b => through_congr' _ (fun j hj =>
      have m := mem_sdiff.1 (core_sub _ b hj); e b j (List.mem_toFinset.1 m.1) m.2) 0
    rw [e']
    exact and_congr_left' (forall_congr' fun b => exists_congr fun c => forall₃_congr fun j hj hC => by rw [e b j hj hC])
  · have e (b j) (hj : j ∈ Packed.dealtTo d.task b) (hC : j ∉ G.corrupt) : w'.pointsK d b j = w.pointsK d b j := by
      rw [World.pointsK, World.pointsK, h j (mem_sdiff.2 ⟨Packed.seats_sub b (List.mem_toFinset.2 hj), hC⟩)]
    have e' (b x) : through G.point (Packed.core d.task b) (w'.pointsK d b) x = through G.point (Packed.core d.task b) (w.pointsK d b) x :=
      through_congr' _ (fun j hj => have m := List.mem_filter.1 (List.mem_of_mem_take (List.mem_toFinset.1 hj)); e b j m.1 (by simpa using m.2)) x
    have e'' : Packed.values d.task (w'.pointsK d) = Packed.values d.task (w.pointsK d) := by funext b n; simp only [Packed.values, e']
    unfold Packed.Sound
    rw [e'']
    exact and_congr_left' (forall_congr' fun b => exists_congr fun c => forall₃_congr fun j hj hC => by rw [e b j hj hC])
omit [Bad] in
theorem candidateOf_lt {t : Task G} (h : t.attempts ≠ 0) (r : Broadcast G) (k : ℕ) : candidateOf t r k < t.candidates := by
  unfold candidateOf
  rw [List.getD_eq_getElem?_getD]
  rcases e : ((List.range t.candidates).filter (· ∉ r.audited))[k]? with _ | n
  · simp only [Option.getD_none, Task.candidates]; omega
  · exact List.mem_range.1 (List.mem_filter.1 (List.mem_of_getElem? e)).1
theorem Packed.ended_curve {t : Task G} (ht : Packed.Ok t) {γ : ℕ → Broadcast G} (go : Packed.Test t γ 3) (c : ℕ → Vals) : ∃ c' : ℕ → OutputShares, ∀ j o,
    cut (Packed.place t true 11, (Packed.count t true).2 - 16) (Packed.points t j o true) = curve t.f c (G.point j) →
      (Packed.ended t γ).out j o = curve t.f c' (G.point j) := by
  have sh := Packed.shaped ht γ go
  have tries : t.attempts ≠ 0 := fun e => ht.packed (Task.plain_of_tries ht.task e)
  refine ⟨fun m x k => (((Packed.outs t γ).shared x k).linear (keptOf (c m)) + if m = 0 then (Packed.outs t γ).shared x k 0 else 0, match x with
    | .nonce τ => if (Packed.coinOf t γ τ).isSome ∧ k < 2816 then (c m (2816 * candidateOf t (γ 3) τ + k)).2 else 0
    | .macKeys => if k < t.macCount.2 then (c m (2816 * t.candidates + k)).2 else 0
    | _ => 0), fun j o h => funext fun x => ?_⟩
  have app (c' : ℕ → OutputShares) : curve t.f c' (G.point j) x = curve t.f (c' · x) (G.point j) := by simp [curve, Finset.sum_apply]
  rw [app]
  refine funext fun k => Prod.ext ?_ ?_
  · rw [curve_fst, ← held_curve, ← h]
    exact sh.outs x k _ _ fun n _ _ => (Packed.points_ends o).cut n |>.symm
  · rw [curve_snd]
    cases x with
    | nonce τ =>
      simp only [Packed.ended]
      split_ifs with e
      · have lt := candidateOf_lt tries (γ 3) τ
        rw [← curve_snd, ← h]
        simp only [cut, Packed.count, if_true]
        rw [if_pos (by omega)]
      · simp
    | macKeys =>
      simp only [Packed.ended]
      split_ifs with e
      · rw [← curve_snd, ← h]
        simp only [cut, Packed.count, if_true]
        rw [if_pos (by omega)]
      · simp
    | _ => simp [Packed.ended]
variable (hG : G.Ok) (hρ : Fitting ρ) (hw : w.TidyF ρ) (ha : a ∈ w.runs) (kept : a.result = some κ) (old : a.transcript.task.receivers = ∅)
include hG hρ hw ha kept old
/-- In a sound key generation or batch the outputs of the signers that have not fallen lie on polynomials of degree f. -/
theorem World.TidyF.outs_curve (sound : w.Sound ρ a.transcript) : ∃ c : ℕ → OutputShares,
    ∀ j ∈ a.transcript.task.holders \ G.corrupt, κ.out j (w.holds a.transcript j) = curve a.transcript.task.f c (G.point j) := by
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 ha
  have f := hw.runs n a hn
  have done := (f.kept κ).1 kept
  by_cases h0 : a.transcript.task.slots = 0
  · obtain ⟨z, hz, rfl⟩ := (stage_kept ((member_done h0).1 done)).1 old
    simp only [Plan.trace, Option.mem_def] at hz
    split_ifs at hz
    have l := walk_last _ _ _ _ z _ _ _ hz ((hρ _ f.task.1 h0).within _ _)
    obtain ⟨cs, hcs⟩ := (sound.1 h0 old).1 true
    obtain ⟨c, hc⟩ := ended_curve (a.transcript.reply 3) l.1 cs
    refine ⟨c, fun j hj => funext fun x => ?_⟩
    rw [Task.holders_plain h0] at hj
    rw [hc j _ (hcs j (by simpa [Task.dealtTo, old] using (mem_sdiff.1 hj).1) (mem_sdiff.1 hj).2) x]
    simp [curve, Finset.sum_apply]
  · obtain ⟨-, go, -, rfl⟩ := (Packed.done_iff hG f.task.1 h0).1 done
    obtain ⟨cs, hcs⟩ := (sound.2 h0).1 true
    obtain ⟨c, hc⟩ := Packed.ended_curve ⟨hG, f.task.1, h0⟩ (go 3 (by omega)) cs
    exact ⟨c, fun j hj => hc j _ (hcs j (Packed.Redraw.mem_seats.2 (mem_sdiff.1 hj).1) (mem_sdiff.1 hj).2)⟩
omit hρ in
/-- The secrets are the values at 0 of these polynomials. -/
theorem World.TidyF.secrets_curve {c : ℕ → OutputShares}
    (h : ∀ j ∈ a.transcript.task.holders \ G.corrupt, κ.out j (w.holds a.transcript j) = curve a.transcript.task.f c (G.point j)) :
    w.secrets a κ = curve a.transcript.task.f c 0 := by
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 ha
  funext x
  simp only [World.secrets, old, ne_eq, not_true, and_false, if_false]
  refine congrFun (secretOf_curve hG (hw.runs n a hn).task.1 old fun j hj => ?_) x
  obtain ⟨b, m⟩ := hw.locked hG ha kept (j := j) (Task.enters_subset _ (mem_sdiff.2 ⟨mem_union_left _ (mem_sdiff.1 hj).1, (mem_sdiff.1 hj).2⟩))
  rw [← h j hj, World.holds, m.mate]; rfl
end

theorem frozen_points (s : F ⊆ D) : @World.points (Bad.of D) G ρ (w.frozen F D) d = @World.points (Bad.of F) G ρ w d := by
  funext b j; simp only [World.points, frozen_holds s]
theorem frozen_pointsK (s : F ⊆ D) : @World.pointsK (Bad.of D) G (w.frozen F D) d = @World.pointsK (Bad.of F) G w d := by
  funext b j; simp only [World.pointsK, frozen_holds s]
section
variable (fit : G.Fit) (bears : G.Bears D) (s : F ⊆ D) (ht : d.task.Ok)
include fit bears s ht
/-- Sound for the parties outside F means sound for those outside D, with the points of D less F on the polynomials of the others. -/
theorem World.sound_iff : @World.Sound (Bad.of F) G ρ w d ↔
    @World.Sound (Bad.of D) G ρ (w.frozen F D) d ∧ @World.Along G (Bad.of D) ρ (w.frozen F D) d (D \ F) := by
  unfold World.Along
  rw [@World.sound_eq G ρ w d (Bad.of F), @World.sound_eq G ρ _ d (Bad.of D), frozen_points s, frozen_pointsK s]
  by_cases h0 : d.task.slots = 0
  · by_cases hn : d.task.receivers = ∅
    · simp only [h0, hn, ne_eq, not_true, false_imp_iff, and_true, true_imp_iff]
      exact Plan.soundOn_iff fit bears s ht hn _
    · simp only [h0, hn, ne_eq, not_true, false_imp_iff, and_true, imp_true_iff]
  · simp only [h0, ne_eq, not_false_iff, false_imp_iff, true_and, true_imp_iff]
    exact Packed.sound_iff fit bears s ht h0 fun b j => Packed.points_ends _
/-- With streams named at E, what is sound outside F is sound outside D. -/
theorem World.sound_frozen {E : Finset (Party G)} (e : E ⊆ F) (sound : @World.Sound (Bad.of F) G ρ (w.frozen E F) d) :
    @World.Sound (Bad.of D) G ρ (w.frozen E D) d :=
  (@World.sound_congr G ρ _ d (Bad.of D) _ fun j _ => by rw [frozen_holds s, frozen_holds e, frozen_holds (e.trans s)]).1
    ((World.sound_iff fit bears s ht).1 sound).1
variable (sound : @World.Sound (Bad.of F) G ρ w d)
include sound
/-- Both sets of parties fix the same dealt values. -/
theorem World.dealt_frozen (h0 : d.task.slots = 0) (hn : d.task.receivers = ∅) :
    @World.dealt (Bad.of D) G ρ (w.frozen F D) d = @World.dealt (Bad.of F) G ρ w d := by
  funext b
  simp only [World.dealt, frozen_points s]
  exact through_core_eq fit bears s ht hn (by simpa only [corrupt_of] using (sound.1 h0 hn).1 b) 0
/-- The same in a packed batch. -/
theorem World.values_frozen (hk : d.task.slots ≠ 0) : @Packed.values (Bad.of D) G d.task (@World.pointsK (Bad.of D) G (w.frozen F D) d) =
    @Packed.values (Bad.of F) G d.task (@World.pointsK (Bad.of F) G w d) := by
  rw [frozen_pointsK s]
  exact Packed.values_eq fit bears s ht hk (fun b j => Packed.points_ends _) (by simpa only [corrupt_of] using (sound.2 hk).1)
end

section
variable {z : Stand G} (fit : G.Fit) (hz : z.Tidy) (s : z.fallen ⊆ D) (ha : a ∈ z.w.runs)
include fit hz s ha
/-- What is sound for the parties that have not fallen is sound for those outside D. -/
theorem Stand.Tidy.sound (bears : G.Bears D) (sound : @World.Sound (Bad.of z.fallen) G Task.plan z.w a.transcript) :
    @World.Sound (Bad.of D) G Task.plan (z.w.frozen z.fallen D) a.transcript := by
  let _ := Bad.of z.fallen
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 ha
  exact ((World.sound_iff fit bears s (hz.tidy.runs n a hn).task.1).1 sound).1
/-- Then both sets of parties fix the same secrets. -/
theorem Stand.Tidy.secrets (bears : G.Bears D) (kept : a.result = some κ) (old : a.transcript.task.receivers = ∅)
    (sound : @World.Sound (Bad.of z.fallen) G Task.plan z.w a.transcript) :
    @World.secrets (Bad.of D) G (z.w.frozen z.fallen D) a κ = @World.secrets (Bad.of z.fallen) G z.w a κ := by
  obtain ⟨c, hc⟩ := @World.TidyF.outs_curve G _ _ _ _ (Bad.of z.fallen) (hz.ok fit) fit.fitting hz.tidy ha kept old sound
  rw [@World.TidyF.secrets_curve G _ _ _ _ (Bad.of z.fallen) (hz.ok fit) hz.tidy ha kept old c hc]
  exact @World.TidyF.secrets_curve G _ _ (z.w.freeze z.fallen D a) _ (Bad.of D) (fit.ok bears) (World.TidyF.frozen s hz.tidy)
    (List.mem_map_of_mem ha) kept old c fun j hj => by
      rw [corrupt_of] at hj hc
      exact (congrArg (κ.out j) (congrFun (frozen_holds s) j)).trans (hc j (mem_sdiff.2 ⟨(mem_sdiff.1 hj).1, fun hF => (mem_sdiff.1 hj).2 (s hF)⟩))
end
end MoulinHelped.Adaptive

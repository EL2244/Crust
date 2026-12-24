import Refine.FrazilRobust.Proof.Safe.Party.Sheets.Room
/-! # A mirror holds all that the check of a run for u reads -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.FrazilRobust.Proof.Sheets
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.key (Group Share)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open Common (Bytes)
open Refine.Frazil.Script (word vec)
open Refine.SeedEngine.Batch Refine.SeedEngineFirm
open seed_engine.program (Plan Wire Public)
open seed_engine.firm.account.sheet (Sheet)
open seed_engine.firm.account.record (Record Sent)
open seed_engine.firm.mirror (Mirror)
open frazil_robust.batch (Layout Opening)
open Refine.SeedEngineFirm.Proof.Mirror (formOne_same form_there needs_iff bent_len)
open Refine.SeedEngineFirm.Proof (rowsTotal_holds rowsFit_holds)
open Refine.SeedEngineFirm.Proof.Sheet.Run (form_same wanted_lt)
variable {g : Glass}

theorem formOne_frame {j w g'} (e : g.formOne j w = some g') :
    g'.mem.publics = g.mem.publics ∧ g'.mem.stars = g.mem.stars ∧ ∀ u ≠ w, g'.mem.points u = g.mem.points u := by
  unfold Glass.formOne at e
  dsimp only at e
  split at e <;> split_ifs at e <;> cases e
  iterate 3 exact ⟨rfl, rfl, fun _ c => Function.update_of_ne c ..⟩
  · exact ⟨rfl, rfl, fun _ _ => rfl⟩
  · unfold SeedEngine.Batch.formed; dsimp only; split <;> exact ⟨rfl, rfl, fun _ c => Function.update_of_ne c ..⟩
/-- Forming leaves the public vectors, the stars and all points that are there. -/
theorem form_frame (aes keys names want) : let z := (g.form aes keys names want).2
    z.mem.publics = g.mem.publics ∧ z.mem.stars = g.mem.stars ∧ ∀ u, (g.mem.points u).There → z.mem.points u = g.mem.points u := by
  unfold Glass.form
  dsimp only
  split
  · refine List.foldlRecOn (motive := fun s : Bool × Glass => s.2.mem.publics = g.mem.publics ∧ s.2.mem.stars = g.mem.stars ∧
      ∀ u, (g.mem.points u).There → s.2.mem.points u = g.mem.points u) _ _ ⟨rfl, rfl, fun u t => if_neg fun c => (needs_iff.1 c.2.1).1 t⟩ fun s h w _ => ?_
    split
    · rename_i c
      cases e : s.2.formOne (keys.elim 0 (·.me.val)) w with
      | none => exact h
      | some g' =>
        obtain ⟨a, b, d⟩ := formOne_frame e
        exact ⟨a.trans h.1, b.trans h.2.1, fun u t => (d u fun q => (needs_iff.1 c.2).1 (q ▸ t)).trans (h.2.2 u t)⟩
    · exact h
  · exact ⟨rfl, rfl, fun _ _ => rfl⟩
theorem form_all (W : Words64) {X : seed_engine.Ext} {aes} (A : Aes X aes) (L : Aligns X) {M keys} (names : Slice (Array U8 64#usize)) (hM : IsMirror M g)
    (F : FirmOk g.plan) (serves : SeedEngineFirm.Serves g.plan keys) {want : List ℕ} (lt : ∀ w ∈ want, w < g.plan.nodes.val.length) :
    let y := g.form aes keys (names.val.map (bytes ·.val)) want; y.1 = true → ∀ w ∈ want, (y.2.mem.points w).There := by
  have len := g.plan.nodes.property
  have big := F.lengths.1
  let v := ((List.range g.plan.nodes.val.length).filter (· ∈ want)).map word
  have ev : ∀ w, w ∈ nats v ↔ w ∈ want := fun w => by
    simp only [v, nats, List.map_map, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq, Function.comp]
    exact ⟨fun ⟨a, h, e⟩ => by rw [← e, word_val (by unfold cap at big; omega)]; exact h.2,
      fun h => ⟨w, ⟨lt w h, h⟩, word_val (by have := lt w h; unfold cap at big; omega)⟩⟩
  have sub {a b : List ℕ} (e : ∀ w, w ∈ a → w ∈ b) (w) (h : Needs g a w) : Needs g b w := by
    induction h with
    | wanted a b => exact .wanted (e _ a) b
    | read _ a b ih => exact .read ih a b
  have needs : Needs g (nats v) = Needs g want := funext fun w => propext ⟨sub (fun w => (ev w).1) w, sub (fun w => (ev w).2) w⟩
  have es : (sliceOf (vec v)).val = v := by
    rw [sliceOf_val, toVec_le (by simp [v]; exact (List.length_filter_le ..).trans (by simp))]
  have := form_there W A L (SeedEngineFirm.Proof.firmMirrored_holds _ F) hM keys names (sliceOf (vec v)) serves fun w hw =>
    lt _ ((ev _).1 (List.mem_map_of_mem (es ▸ hw)))
  have same (nm) : g.form aes keys nm (nats v) = g.form aes keys nm want := by simp only [Glass.form, needs]
  rw [es, same] at this
  exact fun y w hw => this y w (.inl ((ev w).2 hw))
/-- All that the tests read is there, if the wanted wires, the given wires and the replies are. -/
theorem ready {t s O} {c : Scene} {P b} (R : RunPlan t s O P) (e : c.P = bent P b) (hc : c.check = some 0) {last}
    (want : ∀ w ∈ c.wanted (under P 0) last, (c.x.points w).There) (stars : c.x.stars = []) (full : Filled P c.x.publics)
    (given : ∀ a ∈ O.rows.val, (c.x.points a.x.val).There ∧ (c.x.points a.key.val).There) : c.Ready := by
  obtain ⟨F, -⟩ := R.ok
  obtain ⟨-, k, ek, -⟩ := R.check
  have tl : SeedEngineFirm.tallies c.P = [k] := by rw [e, ← ek]; cases b <;> rfl
  have et : c.tests = k.tests.val := by rw [Scene.tests, hc, tl]; rfl
  have mk : k ∈ SeedEngineFirm.tallies P := by simp [ek]
  have ln (i) : line c.P i = line P i := by rw [e]; cases b <;> rfl
  have st (i) : step c.P i = step P i := by rw [e]; exact Proof.Mirror.bent_step i
  intro x hx
  rw [et] at hx
  have T := (F.tallies.2 k mk).tests x hx
  have inside (w : Wire) (h : k.wires.1.val ≤ w.val ∧ w.val < k.wires.2.val) : (c.x.points w.val).There := want _ (by
    simp only [Scene.wanted, hc, tl, Option.elim_some, List.mem_append, List.mem_range'_1]
    exact .inl (.inr (by show k.wires.1.val ≤ _ ∧ _ < k.wires.1.val + (k.wires.2.val - k.wires.1.val); omega)))
  have lasts (a) (ha : a ∈ x.lasts.val) (w) (hw : w ∈ [a.mask, a.blind]) : (c.x.points w.val).There :=
    inside w (T.inside w (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨a, ha, hw⟩))))
  have levels (l) (hl : l < x.levels.val.length) (w) (hw : w ∈ (step P (nats x.levels.val)[l]!).mask.toList ++ (step P (nats x.levels.val)[l]!).out.toList) :
      (c.x.points w.val).There :=
    inside w (T.inside w (List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨_, bang_mem (by simpa using hl), hw⟩))))
  refine ⟨⟨fun a ha => lasts a ha _ (by simp), fun i hi => ?_⟩, fun l hl => ⟨?_, fun a ha => levels l hl a (List.mem_append_left _ (Option.mem_toList.2 (st _ ▸ ha)))⟩,
    fun a ha => lasts a ha _ (by simp), fun a ha => inside a (T.inside a (List.mem_append_right _ (by simpa using .inl ha)))⟩
  · have m : line P i ∈ P.lines.val := bang_mem ((order_le F mk hx).1 i hi)
    have read (w) (hw : w ∈ readBy (line P i)) : (c.x.points w).There := want _ (by
      simp only [Scene.wanted, List.mem_append, List.mem_flatMap]
      exact .inl (.inl ⟨i, by rw [SeedEngineFirm.under, ek]; exact List.mem_flatMap.2 ⟨x, hx, hi⟩, ln i ▸ hw⟩))
    obtain ⟨dot, star⟩ := R.stars _ m
    rw [ln]
    refine ⟨fun w hw => ?_, fun a ha => read _ (by simp [readBy, nats, show _ = _ from ha]), fun u hu => full _ ((F.size.2.2.2.lines _ m).2.2 u hu),
      by simp [Check.Fresh, stars], by simp [show (line P i).dot = none from dot]⟩
    simp only [SeedEngine.Batch.reads, List.mem_append] at hw
    rcases hw with (hw | hw) | hw
    · refine read w ?_
      simp only [formWires, readBy, nats, List.map_append, List.mem_append, List.map_flatMap] at hw ⊢
      exact .inl (.inl (hw.imp .inl id))
    · obtain ⟨a, ha, rfl | rfl⟩ := star w hw
      exacts [(given a ha).1, (given a ha).2]
    · exact read w (by simp only [readBy, nats, List.map_append, List.mem_append] at hw ⊢; exact .inr hw)
  · obtain ⟨o, ho⟩ : ∃ o, (step P (nats x.levels.val)[l]!).out = some o := by
      rcases T.rules with k | k | k | ⟨-, k⟩ <;> exact let ⟨o, h, _⟩ := (k.levels.2 l (k.levels.1 ▸ hl)).2; ⟨o, h⟩
    rw [Slots.KeptThere, Check.keptAt, st, ho]
    exact levels l hl o (List.mem_append_right _ (Option.mem_toList.2 ho))
/-- g' has the points of g and more. -/
def Later (g g' : Glass) : Prop := g'.plan = g.plan ∧ g'.shadow = g.shadow ∧ g'.mem.publics = g.mem.publics ∧ g'.mem.stars = g.mem.stars ∧
  ∀ w, (g.mem.points w).There → (g'.mem.points w).There
theorem Later.trans {a b c : Glass} (h : Later a b) (k : Later b c) : Later a c :=
  ⟨k.1.trans h.1, k.2.1.trans h.2.1, k.2.2.1.trans h.2.2.1, k.2.2.2.1.trans h.2.2.2.1, fun w t => k.2.2.2.2 w (h.2.2.2.2 w t)⟩
/-- The rows of the check have a result, which fits. -/
theorem rows_some (W : Words64) {X : seed_engine.Ext} {aes} (A : Aes X aes) (L : Aligns X) (C : Coined) {t s Q M} {u : Reading} (P : RunPlan t s Q u.g.plan)
    (hM : IsMirror M u.g) (serves : SeedEngineFirm.Serves u.g.plan u.keys) {names : Slice (Array U8 64#usize)} (en : names.val.map (bytes ·.val) = u.names)
    (stars : u.g.mem.stars = []) (fill : u.closed = true → Filled u.g.plan u.g.mem.publics)
    (given : ∀ a ∈ Q.rows.val, (u.g.mem.points a.x.val).There ∧ (u.g.mem.points a.key.val).There) (p : Page) :
    ∃ z, u.rows aes p (SeedEngineFirm.under u.g.plan 0) (some 0) = some z ∧ Later u.g z.2.2 ∧ z.2.1 = { p with book := z.2.1.book } ∧
      entries z.2.1.book ≤ entries p.book + 2 ^ 29 := by
  obtain ⟨F, run, -, -, rowed, -⟩ := P.ok
  obtain ⟨-, k, ek, -⟩ := P.check
  have lines : ∀ i ∈ SeedEngineFirm.under u.g.plan 0, i < u.g.plan.lines.val.length := (F.size.2.2.2.checks 0 (by simp [ek])).2
  have one : ∀ c ∈ some 0, c < (SeedEngineFirm.tallies u.g.plan).length := by simp [ek]
  have same (b) : (bent u.g.plan b).lines = u.g.plan.lines ∧ SeedEngineFirm.tallies (bent u.g.plan b) = SeedEngineFirm.tallies u.g.plan ∧
    Batch.rounds (bent u.g.plan b) = Batch.rounds u.g.plan := by cases b <;> exact ⟨rfl, rfl, rfl⟩
  have last : u.last ≤ Batch.rounds u.g.plan := Nat.min_le_right ..
  have lt : ∀ w ∈ (u.scene aes p u.g.mem (some 0)).wanted (SeedEngineFirm.under u.g.plan 0) u.last, w < u.g.plan.nodes.val.length := fun w hw =>
    (wanted_lt (c := u.scene aes p u.g.mem (some 0)) ⟨_, _, F, rowed, run, rfl⟩ (fun i hi => (lines i hi).trans_eq (congrArg (·.val.length) (same _).1.symm))
      (fun i hi => (one i hi).trans_eq (congrArg List.length (same _).2.1.symm)) (last.trans_eq (same _).2.2.symm) w hw).trans_eq bent_len
  suffices ∃ z, u.rows aes p (SeedEngineFirm.under u.g.plan 0) (some 0) = some z ∧ Later u.g z.2.2 ∧ z.2.1 = { p with book := z.2.1.book } by
    obtain ⟨z, ez, a, b⟩ := this
    exact ⟨z, ez, a, b, (rowsFit_holds W X aes A L M u names p _ _ z hM F rowed serves en lines one ez).2.2.trans
      (Nat.add_le_add_left (room_le P rfl rfl _ last).le _)⟩
  have all := form_all W A L names hM F serves lt
  rw [en] at all
  have fr := form_frame (g := u.g) aes u.keys u.names ((u.scene aes p u.g.mem (some 0)).wanted (SeedEngineFirm.under u.g.plan 0) u.last)
  have la : Later u.g (u.g.form aes u.keys u.names ((u.scene aes p u.g.mem (some 0)).wanted (SeedEngineFirm.under u.g.plan 0) u.last)).2 :=
    ⟨(form_same ..).1, (form_same ..).2, fr.1, fr.2.1, fun w t => (fr.2.2 w t).symm ▸ t⟩
  have tot := rowsTotal_holds C aes u p (SeedEngineFirm.under u.g.plan 0) (some 0)
  unfold Reading.rows at tot ⊢
  dsimp only at tot all fr ⊢
  generalize u.g.form aes u.keys u.names _ = y at *
  split
  swap
  · exact ⟨_, rfl, ⟨rfl, rfl, rfl, rfl, fun _ => id⟩, rfl⟩
  rename_i c
  rw [if_pos c] at tot
  split
  · exact ⟨_, rfl, la, rfl⟩
  rename_i ok
  have rd := ready (c := u.scene aes p y.2.mem (some 0)) P rfl rfl (all (by simpa using ok)) (fr.2.1.trans stars) (by rw [← fr.1] at fill; exact fill c.1)
    fun a ha => ⟨la.2.2.2.2 _ (given a ha).1, la.2.2.2.2 _ (given a ha).2⟩
  replace tot := tot rd
  rw [if_neg ok, if_pos rd] at tot
  rw [if_pos rd]
  obtain ⟨z, ez⟩ := Option.isSome_iff_exists.1 tot
  obtain ⟨z', -, rfl⟩ := Option.map_eq_some_iff.1 ez
  exact ⟨_, ez, la, rfl⟩

end Refine.FrazilRobust.Proof.Sheets

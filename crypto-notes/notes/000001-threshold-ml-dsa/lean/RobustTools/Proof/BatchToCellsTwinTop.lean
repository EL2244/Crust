import RobustTools.Proof.BatchToCellsTwin
/-! The worlds with goals from values are the callers of the box of cells. -/
noncomputable section
namespace RobustTools.Proof.Batch.Boxed
open Finset Function Classical Common
open SeedEngine (Setting)
open SeedEngine.Setting SeedEngine.Proof.Game Extra
open scoped ENNReal
variable {G : Setting} [G.Chosen] {E : Extra G} {X : G.Profile} {M : G.Program → G.Matching} {α : Type} {b : Bool}

variable (X M b) in
/-- The core with no pads. -/
def padless : E.Core (Ask₁ E) (Ans₁ E) (Hy E) := { coreOf X M b with pads := fun _ _ _ _ _ => 0 }

theorem same_up (c : Plus G) (hc : Still c) {y s y' t} (r : Rel (E := E) b y s y' t) :
    Tw X M b (fun a s a' t => a = a' ∧ Rel b y s y' t) (up₁ c) (upM c) s t :=
  let ⟨w, cur, h, fl, e⟩ := r
  (tw_up' c hc h).mono fun _ _ _ _ k => ⟨k.1, w, cur, k.2, fl, e⟩
theorem same_hash (z : E.Hash) {y s y' t} (r : Rel (E := E) b y s y' t) :
    Tw X M b (fun a s a' t => a = a' ∧ Rel b y s y' t) (hash₁ z) (hashM z) s t :=
  let ⟨w, cur, h, fl, e⟩ := r
  (tw_hash' z h).mono fun _ _ _ _ k => ⟨k.1, w, cur, k.2, fl, e⟩

section Follows
variable {A : Type} {p : Prog (Ask₁ E) (Ans₁ E) (A × Hy E)} {p' : Prog (AskM E) (AnsM E) (A × Hy E)} {s t} (c : Tw X M b (Out b) p p' s t)
include c
theorem Tw.there (x) : Engine.Act (below X M) (belowB X M b) (Rel b) (fun _ => False) (fun (_ : Course G) _ => True) x p p' s t :=
  c.1.mono (fun _ _ e => .inr ⟨e.1, e.2, fun _ => id⟩) le_rfl le_rfl
theorem Tw.back (x) : Engine.Act (belowB X M b) (below X M) (fun y t y' s => Rel b y' s y t) (fun _ => False)
    (fun (_ : Course G) _ => True) x p' p t s :=
  c.2.mono (fun _ _ e => .inr ⟨e.1.symm, e.2, fun _ => id⟩) le_rfl le_rfl
end Follows

theorem there : Engine.Follows (below X M) (belowB X M b) (Rel b) (fun _ => False) (fun _ _ => True) (fun z => up₁ (.hash z)) hash₁ (padless X M b)
    (fun z => upM (.hash z)) (hashM (E := E)) ((coreB X M).core X) where
  hash z _ _ _ _ r := (same_up (.hash z) ⟨fun _ => rfl, nofun⟩ r).1
  hash' z _ _ _ _ r := (same_hash z r).1
  result i n _ _ _ _ r := (same_up (.result i n) ⟨fun _ => rfl, nofun⟩ r).1
  fix a a' _ _ _ _ r := (tw_fix a a' r).there _
  draw i _ _ _ _ r := (tw_plain (.draw i) ⟨fun _ => rfl, nofun⟩ r).there _
  start i a a' _ _ _ _ r := (tw_plain (.start i a a') ⟨fun _ => rfl, nofun⟩ r).there _
  go i n _ _ _ _ r := (tw_go i n r).there _
  reply i n e _ _ _ _ r := (tw_reply i n e r).there _
  entry m i n c u _ _ _ _ r := (tw_entry m i n c u r).there _
  finish i n _ _ _ _ r := (tw_finish i n r).there _
  shows m i n u _ _ _ _ r := (tw_shows m i n u r).1.mono (fun _ _ e => .inr ⟨e.1, e.2, fun _ => id, trivial⟩) le_rfl le_rfl
  pads _ _ _ _ _ _ _ _ _ _ := rfl
theorem back : Engine.Follows (belowB X M b) (below X M) (fun y t y' s => Rel b y' s y t) (fun _ => False) (fun _ _ => True)
    (fun z => upM (.hash z)) (hashM (E := E)) ((coreB X M).core X) (fun z => up₁ (.hash z)) hash₁ (padless X M b) where
  hash z _ _ _ _ r := (same_up (.hash z) ⟨fun _ => rfl, nofun⟩ r).2.mono (fun _ _ e => ⟨e.1.symm, e.2⟩) le_rfl le_rfl
  hash' z _ _ _ _ r := (same_hash z r).2.mono (fun _ _ e => ⟨e.1.symm, e.2⟩) le_rfl le_rfl
  result i n _ _ _ _ r := (same_up (.result i n) ⟨fun _ => rfl, nofun⟩ r).2.mono (fun _ _ e => ⟨e.1.symm, e.2⟩) le_rfl le_rfl
  fix a a' _ _ _ _ r := (tw_fix a a' r).back _
  draw i _ _ _ _ r := (tw_plain (.draw i) ⟨fun _ => rfl, nofun⟩ r).back _
  start i a a' _ _ _ _ r := (tw_plain (.start i a a') ⟨fun _ => rfl, nofun⟩ r).back _
  go i n _ _ _ _ r := (tw_go i n r).back _
  reply i n e _ _ _ _ r := (tw_reply i n e r).back _
  entry m i n c u _ _ _ _ r := (tw_entry m i n c u r).back _
  finish i n _ _ _ _ r := (tw_finish i n r).back _
  shows m i n u _ _ _ _ r := (tw_shows m i n u r).2.mono (fun _ _ e => .inr ⟨e.1.symm, e.2, fun _ => id, trivial⟩) le_rfl le_rfl
  pads _ _ _ _ _ _ _ _ _ _ := rfl
theorem keeps {Q τ : Type} {R : Q → Type} (k : E.Core Q R τ) : Engine.Keeps (fun _ => False) k :=
  ⟨fun _ _ _ => nofun, fun _ _ => nofun, fun _ _ _ _ => nofun, fun _ _ _ => nofun, fun _ _ _ _ => nofun, fun _ _ _ _ _ _ => nofun,
    fun _ _ _ => nofun, fun _ _ _ _ _ => nofun⟩

theorem tw_front (c : E.Call) (m : E.Mem) {y s y' t} (r : Rel b y s y' t) :
    Tw X M b (fun a s a' t => a.1 = a'.1 ∧ a.2.1 = a'.2.1 ∧ Rel b a.2.2 s a'.2.2 t)
      (Extra.front X (fun z => up₁ (.hash z)) hash₁ (coreOf X M b) True c (m, y)) (frontB X M c (m, y')) s t := by
  have plain : Tw X M b (fun a s a' t => a.1 = a'.1 ∧ a.2.1 = a'.2.1 ∧ Rel b a.2.2 s a'.2.2 t)
      (Extra.front X (fun z => up₁ (.hash z)) hash₁ (padless X M b) True c (m, y))
      (Extra.front X (fun z => upM (.hash z)) hashM ((coreB X M).core X) True c (m, y')) s t :=
    ⟨Coupled.mono (Engine.call_front there (keeps _) True c r fun _ _ _ _ _ => trivial)
      (fun _ _ e => let e := e.resolve_left id; ⟨e.1, e.2.1, e.2.2.1⟩) le_rfl le_rfl,
    Coupled.mono (Engine.call_front back (keeps _) True c r fun _ _ _ _ _ => trivial)
      (fun _ _ e => let e := e.resolve_left id; ⟨e.1.symm, e.2.1.symm, e.2.2.1⟩) le_rfl le_rfl⟩
  rcases c with (z | z) | c
  · exact plain
  · exact plain
  cases c with
  | pads i n q =>
    simp only [Extra.front, frontB]
    cases m.runs i n with
    | none => exact .pure ⟨rfl, rfl, r⟩
    | some u =>
      refine .ite .rfl (fun _ => ?_) fun _ => .pure ⟨rfl, rfl, r⟩
      obtain ⟨w, cur, h, fl, rfl⟩ := r
      simp only [GoalCore.core, hyb, table_plug]
      exact Tw.map (f := fun a => (Answer.pads a, m, (⟨plugS w cur y'.sim, y'.flag, y'.odd⟩ : Hy E)))
        (tw_read u.view.rid {(u.view.upto (q - 1)).now} .pads (fun t => padsOf (tableB y'.sim u.req.prog u.view.rid t) i q
          (u.view.upto (q - 1)).now) h) fun _ _ _ _ e => ⟨by rw [e.1], rfl, w, cur, e.2, fl, rfl⟩
  | _ => exact plain

theorem twin_run (A : Prog E.Call (Call.Ans E) α) (w : G.Table) : Twin (fun r r' => r.1 = r'.1 ∧ (r.2.1.2.bad ↔ r'.2.1.2.bad))
    (lawWith (hostOf X M (coreOf X M b) True) A ((.start, hyFirst E), ((realFirst w, Tape.first), .start), fun _ => none))
    (lawWith (hostB X M b) A (firstB E w)) := by
  refine (Twin.run (S := fun u v => u.1.1 = v.1.1 ∧ Rel b u.1.2 u.2 v.1.2 v.2) ?_ A ⟨rfl, w, fun _ => none,
    ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, fun _ h => absurd rfl h, .inr ⟨fun _ => rfl, fun _ _ => rfl⟩, rfl⟩, ⟨fun _ _ => rfl, fun _ _ => rfl⟩, rfl⟩).mono ?_
  · rintro c ⟨⟨m, y⟩, s⟩ ⟨⟨_, y'⟩, t⟩ ⟨e, r⟩
    obtain rfl : m = _ := e
    exact Twin.map _ _ (tw_front c m r) fun _ _ e => e
  · rintro r r' ⟨e, -, w, cur, -, -, k⟩
    exact ⟨e, by rw [k]; rfl⟩

theorem intoBox : IntoBox := fun _ _ _ X M _ _ A g hg => mean_mono _ fun w _ => by
  have := (twin_run (X := X) (M := M) (b := false) A w).1 (fun r => if r.2.1.2.bad then 1 else g r.1) (fun r => if r.2.1.2.bad then 1 else g r.1)
    (fun r => by split_ifs; exacts [le_rfl, hg _]) fun r r' e => by rw [e.1, propext e.2]
  rwa [one_mul, add_zero] at this
theorem outOfBox : OutOfBox := fun _ _ _ X M _ _ A g hg => mean_mono _ fun w _ => by
  have := (twin_run (X := X) (M := M) (b := true) A w).2 (fun r => if r.2.1.2.bad then 1 else g r.1) (fun r => if r.2.1.2.bad then 1 else g r.1)
    (fun r => by split_ifs; exacts [le_rfl, hg _]) fun r r' e => by rw [e.1, propext e.2]
  rwa [one_mul, add_zero] at this

end RobustTools.Proof.Batch.Boxed

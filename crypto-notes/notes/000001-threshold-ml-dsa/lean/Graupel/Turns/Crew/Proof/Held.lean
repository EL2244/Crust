import Graupel.Turns.Crew.Statement.OnRequest
import Graupel.Turns.Request.Proof.Transfer
/-! # Graupel by turns: the model and the goals do not read the shares of z in the log -/
noncomputable section
namespace Graupel.Turns.Crew.Held
open Classical Finset Function Common Common.Threshold
open Graupel.OnRequest (mem_cut agree_cut relays_hold)
variable {E : Evaluator} {F : Primitives E} {Z : Sizes} {α : Type} (w : Log (scheme F Z))

/-- A message that is not the last one stands in the cut log as it is. -/
theorem cut_plain {i run x y n} (h : ∀ z, y ≠ Output.other (.responseShares z)) :
    .step i run x y n ∈ ((rule F Z).cut w).events ↔ .step i run x y n ∈ w.events := by
  refine mem_cut.trans ⟨fun ⟨y', e, m⟩ => ?_, fun m => ⟨y, ?_, m⟩⟩
  · rcases y' with _ | _ | y' <;> first | exact e ▸ m | cases y' <;> first | exact (h _ e).elim | exact e ▸ m
  · rcases y with _ | _ | y <;> first | rfl | cases y <;> first | exact (h _ rfl).elim | rfl
theorem cut_last {i run x n} : (∃ z, .step i run x (Output.other (.responseShares z)) n ∈ ((rule F Z).cut w).events) ↔
    ∃ z, .step i run x (Output.other (.responseShares z)) n ∈ w.events := by
  refine ⟨fun ⟨z, m⟩ => ?_, fun ⟨z, m⟩ => ⟨_, mem_cut.2 ⟨_, rfl, m⟩⟩⟩
  obtain ⟨y, e, m⟩ := mem_cut.1 m
  rcases y with _ | _ | y <;> first | cases e | cases y <;> first | exact ⟨_, m⟩ | cases e
theorem cut_blocks : blocks F Z ((rule F Z).cut w) = blocks F Z w := by
  unfold blocks OnRequest.Rule.cut
  rw [List.map_map]
  refine congrArg (fun f => (w.events.map f).sum) (funext fun e => ?_)
  rcases e with ⟨_, _, (_ | _ | _ | _ | (_ | _ | _ | _)) | _, _, _⟩ | _ <;> rfl
theorem cut_allows : (model F Z).allows ((rule F Z).cut w) = (model F Z).allows w := by
  funext i r x
  show (blocks F Z ((rule F Z).cut (w.add (.step i r x (Output.other .refused) []))) ≤ _ ∧
    (attempts F Z ((rule F Z).cut (w.add (.step i r x (Output.other .refused) [])))).ncard ≤ _) = _
  rw [cut_blocks, attempts, (agree_cut (M := model F Z)).started]; rfl
theorem cut_approved : Approved F Z ((rule F Z).cut w) = Approved F Z w := by
  ext rid c r
  refine exists₂_congr fun run aux => ⟨fun ⟨y, no, k, m⟩ => ?_, fun ⟨y, no, k, m⟩ => ⟨_, fun e => no ?_, k, mem_cut.2 ⟨y, rfl, m⟩⟩⟩
  · obtain ⟨y', e, m⟩ := mem_cut.1 m
    exact ⟨y', fun v => no (by rw [e, v]; rfl), k, m⟩
  · rcases y with _ | _ | y <;> first | cases e | cases y <;> first | rfl | cases e
theorem cut_finished : Finished F Z ((rule F Z).cut w) = Finished F Z w := by
  ext rid y S msg c
  refine ⟨fun ⟨run, cmd, I, m, k, x, x', a, p, q, v⟩ => ?_, fun ⟨run, cmd, I, m, k, x, x', a, p, q, v⟩ => ?_⟩
  · obtain ⟨z, v⟩ := (cut_last w).1 ⟨_, v⟩
    exact ⟨run, cmd, I, m, k, x, z, a, (cut_plain w (y := .openers ..) nofun).1 p,
      (cut_plain w (y := .other (.valueShares x)) nofun).1 q, v⟩
  · obtain ⟨z, v⟩ := (cut_last w).2 ⟨_, v⟩
    exact ⟨run, cmd, I, m, k, x, z, a, (cut_plain w (y := .openers ..) nofun).2 p,
      (cut_plain w (y := .other (.valueShares x)) nofun).2 q, v⟩
theorem blind_goal (m) : (rule F Z).Blind (model F Z) (goal F Z m) := ⟨cut_allows, fun _ => rfl, fun f g => by
  have a := agree_cut (M := model F Z) (W := rule F Z) (w := g.log)
  cases m <;> simp only [goal, Model.forged, Model.valid, Unsigned, Answered, a.protects, a.new, a.corrupt, cut_approved,
    cut_finished] <;> rfl⟩
theorem cut_tail {i run x v} (P : Log (scheme F Z) → Prop) (h : ∀ w, P ((rule F Z).cut w) ↔ P w) :
    (∃ l, .step i run x (Output.other (.valueShares v)) [] :: l <:+ ((rule F Z).cut w).events ∧ P ⟨w.pub, l⟩) ↔
      ∃ l, .step i run x (Output.other (.valueShares v)) [] :: l <:+ w.events ∧ P ⟨w.pub, l⟩ := by
  refine ⟨fun ⟨l, s, p⟩ => ?_, fun ⟨l, s, p⟩ => ⟨_, List.suffix_map_iff.2 ⟨_, s, rfl⟩, (h ⟨w.pub, l⟩).2 p⟩⟩
  obtain ⟨_ | ⟨e, l'⟩, s', eq⟩ := List.suffix_map_iff.1 s
  · cases eq
  obtain ⟨e1, rfl⟩ := List.cons.inj eq
  have m := (cut_plain ⟨w.pub, [e]⟩ (y := .other (.valueShares v)) nofun).1 (List.mem_singleton.2 e1)
  exact ⟨l', (List.mem_singleton.1 m).symm ▸ s', (h ⟨w.pub, l'⟩).1 p⟩
theorem blind_barred : (rule F Z).Blind (model F Z) (barred F Z) := ⟨cut_allows, fun _ => rfl, fun f g => by
  have a := agree_cut (M := model F Z) (W := rule F Z) (w := g.log)
  have p {i run x v A m k} := cut_plain g.log (i := i) (run := run) (x := x) (y := .openers v A m k) (n := []) nofun
  refine congrArg₂ (fun l k => List.mapM _ l >>= k) ?_ (funext fun μ => congrArg pure (propext ?_))
  · unfold OnRequest.Rule.cut
    rw [List.filterMap_map]
    refine congrArg (g.log.events.filterMap ·) (funext fun e => ?_)
    rcases e with ⟨_, _, (_ | _ | _ | _ | (_ | _ | _ | _)) | _, _, _⟩ | _ <;> rfl
  iterate 13 refine exists_congr fun _ => ?_
  rename_i c run cmd S msg rid I view A masked gates o x
  simp only [exists_and_left, p, a.corrupt]
  exact and_congr_right fun _ => and_congr_right fun _ => cut_tail g.log (fun w => ∃ j ∈ S \ A, ¬ g.log.Corrupt j ∧ ∀ m d,
    (msg, d) ∈ μ → (m, d) ∈ μ → ¬ Approved F Z w rid j ⟨holding Z g.log.pub.pk, S, m, .opening rid I⟩) fun w => by rw [cut_approved]⟩
theorem chance_relay {win : Goal (scheme F Z) α} (b : (rule F Z).Blind (model F Z) win) (C A) :
    chance F Z win C A = Crew.chance F Z win C (relay F Z A) := (relays_hold _ _ _ _ _ (rule F Z)).1 _ win _ C A b
theorem bounded_relay {A : Player F Z α} {qH M} (h : Bounded F Z A qH M) : Crew.Bounded F Z (relay F Z A) qH M := fun y =>
  have c := (relays_hold _ _ α _ _ (rule F Z)).2
  ⟨(c.1 A qH fun _ => True).1 (fun x => (h x).1) y, c.2.2 A M (fun x => (h x).2) y⟩
theorem transfers_hold : Transfers := fun _ _ _ C =>
  ⟨fun m => chance_relay (blind_goal m) C, chance_relay blind_barred C, fun _ _ _ _ => bounded_relay,
    fun _ => OnRequest.Rule.passes.lifts⟩
theorem unforgeable_of (h : Crew.Unforgeable) : Unforgeable := fun E F Z C m ε A qH M a b c d e f bounded =>
  ((transfers_hold E F Z C).1 m A).trans_le (h E F Z C m ε _ qH M a b c d e f (bounded_relay bounded))
theorem serveAll_right (l : List OnRequest.Ask) (s) : ((rule F Z).serveAll l s).1.filterMap Sum.getRight? =
    ((OnRequest.rule F.toPrimitives 0 0).serveAll l s).1 := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih => exact congrArg (_ :: ·) (ih _)
theorem askAll_whole : (askAll F Z).Whole := by
  intro run x y s
  rcases y with _ | _ | y <;> try rfl
  cases y <;> try rfl
  rename_i z
  have k : keep run x (.other (.responseShares z)) s = OnRequest.keep run (.inr (.values fun _ => none)) (.responseShares z) s := by
    rcases x with _ | _ <;> rfl
  refine congrArg Output.other (Eq.trans ?_ (OnRequest.askAll_whole (F := F.toPrimitives) (T := 0) (N := 0) run
    (.inr (.values fun _ => none)) (.responseShares z) s))
  exact congrArg _ ((serveAll_right ..).trans (congrArg (fun u => ((OnRequest.rule F.toPrimitives 0 0).serveAll
    ((OnRequest.askAll F.toPrimitives 0 0).asks run (OnRequest.sent (.responseShares z)) s) u).1) k))
theorem chance_atOnce {win : Goal (scheme F Z) α} (b : Blind F Z win) (C A) :
    chance F Z win C (atOnce F Z A) = Crew.chance F Z win C A :=
  (OnRequest.recalls_hold _ _ _ _ _ _ (askAll F Z)).1 _ win _ C A ⟨cut_allows, fun _ => rfl, b⟩ askAll_whole
theorem converse_holds : Converse := fun _ F Z C => by
  refine ⟨fun _ _ A b => chance_atOnce b C A, ⟨fun m => (blind_goal m).goal, blind_barred.goal⟩, fun α A qH M h y => ?_,
    fun α => (OnRequest.recalls_hold _ _ α _ _ _ (askAll F Z)).2.2⟩
  have c := (OnRequest.recalls_hold _ _ α _ _ _ (askAll F Z)).2.1 56 fun _ y _ => by
    rcases y with _ | _ | _ | _ <;> simp [askAll, OnRequest.askAll]
  exact ⟨(c A qH fun _ => True).1 (fun x => (h x).1) y, (c A M fun _ => True).2.1 (fun x => (h x).2) y⟩
end Graupel.Turns.Crew.Held

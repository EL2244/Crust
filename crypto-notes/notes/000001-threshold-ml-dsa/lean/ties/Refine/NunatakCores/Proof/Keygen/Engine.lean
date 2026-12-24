import Refine.NunatakCores.Statement.Keygen
import Refine.NunatakCores.Proof.Keygen.Host
/-! # What the steps of the engine keep -/
noncomputable section
namespace Refine.NunatakCores.Keygen
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Classical
open Refine.NunatakCores.Proof Refine.SeedEngine.Batch.Proof
open seed_engine (Abort)
open seed_engine.program (Plan Wire Public Form Family)
open seed_engine.keys (Terms Keys)
open nunatak_cores.profile (Profile)
open Common (Bytes)
open Fips204 (Rq ml65 real expandA matrixVectorNTT ntt intt)
open Refine.Mldsa (vq rq AllRed IsMatrix used matrixOf)
open Build (word set vec)

/-- Each value that m gives meets p. -/
def Always {α : Type} (m : Halts α) (p : α → Prop) : Prop := ∀ a, m = .ok a → p a
section
variable {α β : Type} {p : β → Prop}
theorem Always.pure {a : β} (h : p a) : Always (pure a) p := fun _ e => by cases e; exact h
theorem Always.error {e : Halt} : Always (.error e) p := fun _ e => nomatch e
theorem Always.bind {m : Halts α} {f : α → Halts β} (q : α → Prop) (h : Always m q) (hf : ∀ a, q a → Always (f a) p) : Always (m >>= f) p := by
  intro b e
  cases m with
  | error _ => exact nomatch e
  | ok a => exact hf a (h a rfl) b e
theorem Always.any {m : Halts α} {f : α → Halts β} (hf : ∀ a, Always (f a) p) : Always (m >>= f) p :=
  .bind (fun _ => True) (fun _ _ => trivial) fun a _ => hf a
theorem Always.map {m : Halts α} {f : α → β} (h : Always m fun a => p (f a)) : Always (f <$> m) p := by
  intro b e
  cases m with
  | error _ => exact nomatch e
  | ok a => cases e; exact h a rfl
theorem Always.ite {c : Prop} [Decidable c] {a b : Halts β} (ha : Always a p) (hb : Always b p) : Always (if c then a else b) p := by
  split_ifs; exacts [ha, hb]
theorem Always.mono {m : Halts β} {q : β → Prop} (h : Always m q) (hq : ∀ a, q a → p a) : Always m p := fun a e => hq a (h a e)
end
theorem bind_ok {α β : Type} {m : Halts α} {f : α → Halts β} {b : β} (e : m >>= f = .ok b) : ∃ a, m = .ok a ∧ f a = .ok b := by
  cases m with
  | error _ => exact nomatch e
  | ok a => exact ⟨a, rfl, e⟩
theorem map_ok {α β : Type} {m : Halts α} {f : α → β} {b : β} (e : f <$> m = .ok b) : ∃ a, m = .ok a ∧ f a = b := by
  cases m with
  | error _ => exact nomatch e
  | ok a => cases e; exact ⟨a, rfl, rfl⟩
theorem need_ok {p : Prop} {u : Unit} (e : need p = .ok u) : p := by
  unfold need at e; split_ifs at e with h; exact h

/-- The plan and the number of the target stay. -/
def Stays (x y : Party) : Prop := y.plan = x.plan ∧ y.me = x.me
variable (aes : Cipher) (k : Keys) (x : Party)
theorem ends_stays {α : Type} {a : Move α} (h : Stays x a.2) : Stays x (Party.ends a).2 := by
  unfold Party.ends; split <;> exact h
theorem ends_fst {α : Type} (a : Move α) : (Party.ends a).1 = a.1 := by unfold Party.ends; split <;> rfl
theorem ends_ok {α : Type} {a : Move α} {v : α} (h : a.1 = .ok v) : Party.ends a = a := by unfold Party.ends; rw [h]
theorem take_stays (b : Bytes) : Always (x.take aes k b) fun a => Stays x a.2 ∧ (a.1 = .ok () → a.2.stage = .Ready) := by
  have fin {m : Halts (Move Unit)} (h : Always m fun a => Stays x a.2) : Always ((fun a => Party.ends (a.1, { a.2 with stage := .Ready })) <$> m)
      fun a => Stays x a.2 ∧ (a.1 = .ok () → a.2.stage = .Ready) :=
    .map (h.mono fun a h => ⟨ends_stays x h, fun e => by rw [ends_fst] at e; rw [ends_ok e]⟩)
  refine fin ?_
  split_ifs
  · unfold Party.joined
    dsimp only
    split_ifs
    all_goals first | exact .pure ⟨rfl, rfl⟩ | exact .any fun _ => .pure ⟨rfl, rfl⟩
  · unfold Party.takenTagged
    split
    · exact .pure ⟨rfl, rfl⟩
    unfold Party.taken
    dsimp only
    split_ifs
    all_goals first | exact .pure ⟨rfl, rfl⟩ | exact .any fun _ => .any fun _ => .pure ⟨rfl, rfl⟩
  · exact .pure ⟨rfl, rfl⟩
/-- The last round that was read stays too. -/
def Rests (x y : Party) : Prop := Stays x y ∧ y.done = x.done
theorem Rests.trans {x y z : Party} (h : Rests x y) (h' : Rests y z) : Rests x z :=
  ⟨⟨h'.1.1.trans h.1.1, h'.1.2.trans h.1.2⟩, h'.2.trans h.2⟩
theorem linkStep_stays : Always x.linkStep fun a => Rests x a.2 := by
  unfold Party.linkStep
  split
  · exact .pure ⟨⟨rfl, rfl⟩, rfl⟩
  split_ifs
  · exact .any fun _ => .pure (by split <;> exact ⟨⟨rfl, rfl⟩, rfl⟩)
  · exact .any fun _ => .any fun _ => .pure ⟨⟨rfl, rfl⟩, rfl⟩
  · exact .any fun _ => .pure ⟨⟨rfl, rfl⟩, rfl⟩
  · exact .pure ⟨⟨rfl, rfl⟩, rfl⟩
theorem weighRows_stays : Always x.weighRows (Rests x) := by
  unfold Party.weighRows
  split
  · exact .pure ⟨⟨rfl, rfl⟩, rfl⟩
  · exact .any fun _ => .any fun _ => .pure ⟨⟨rfl, rfl⟩, rfl⟩
theorem prepare_stays : Always x.prepare fun a => Rests x a.2 := by
  unfold Party.prepare
  dsimp only
  have last (a : Move Unit) (h : Rests x a.2) : Always (if a.1 ≠ .ok () then pure a else if ¬ a.2.Complete then pure (.error .Order, a.2) else do
      let y ← if x.form.Prepares ∧ x.form.done = x.form.plan.weighed.val then a.2.weighRows else pure a.2
      need (y.claims ≠ [] → y.plan.weighed.val ≤ y.done ∧
        ∀ f ∈ y.plan.folds.val, Check.GroupsThere y.plan f y.mem (y.done - y.plan.weighed.val))
      pure (.ok (), { y with stage := .Prepared, mem.handed := (y.plan.folds.val.zip y.claims).foldl y.handIn y.mem.handed }))
      fun a : Move Unit => Rests x a.2 := by
    dsimp only
    split_ifs
    · exact .pure h
    · exact .bind _ (weighRows_stays a.2) fun y hy => .any fun _ => .pure (h.trans hy)
    · exact .bind (· = a.2) (.pure rfl) fun y hy => .any fun _ => .pure (hy ▸ h)
    · exact .pure h
  exact .ite (.pure ⟨⟨rfl, rfl⟩, rfl⟩) (.ite (.pure ⟨⟨rfl, rfl⟩, rfl⟩) (.ite (.bind _ (linkStep_stays x.form) fun a h => last a h)
    (.bind (fun a : Move Unit => Rests x a.2) (.pure ⟨⟨rfl, rfl⟩, rfl⟩) fun a h => last a h)))
theorem round_stays : Always (x.round k) fun a => Rests x a.2 := by
  unfold Party.round
  exact .any fun _ => .ite (.pure ⟨⟨rfl, rfl⟩, rfl⟩) (.any fun _ => .ite (.pure ⟨⟨rfl, rfl⟩, rfl⟩) .error)
theorem sealed_stays : Always (x.sealedRound k) fun a => Rests x a.2 := .map ((round_stays k x).mono fun a h => by
  split
  · unfold Party.seal; dsimp only; split <;> exact h
  · exact h)
theorem verdict_stays : Always (x.verdict aes k) fun a => Rests x a.2 := by
  unfold Party.verdict
  dsimp only
  split_ifs <;> exact .any fun _ => .any fun _ => .any fun _ => .pure ⟨⟨rfl, rfl⟩, rfl⟩
theorem send_rests : Always (x.send aes k) fun a => Rests x a.2 ∧
    ∀ v, a.1 = .ok v → a.2.stage = if x.done = rounds x.plan then .Verdict else .Sent := by
  refine .map (Always.mono (q := fun a => Rests x a.2 ∧ ∀ v, a.1 = .ok v → a.2.stage = if x.done = rounds x.plan then .Verdict else .Sent) ?_
    fun a h => ⟨by unfold Party.ends; split <;> exact h.1, fun v e => by rw [ends_fst] at e; rw [ends_ok e]; exact h.2 v e⟩)
  unfold Party.message
  have last (a : Move Unit) (h : Rests x a.2) : Always (match a.1 with
      | .error e => pure (.error e, a.2)
      | .ok _ => do
        let b ← if x.done = rounds x.plan then a.2.verdict aes k else a.2.sealedRound k
        pure (b.1, { b.2 with stage := if x.done = rounds x.plan then .Verdict else .Sent
                              mem.points := fun w => if w ∈ dropsAt x.plan x.done then .none else b.2.mem.points w }))
      fun a : Move Bytes => Rests x a.2 ∧ ∀ v, a.1 = .ok v → a.2.stage = if x.done = rounds x.plan then .Verdict else .Sent := by
    split
    · exact .pure ⟨h, fun _ e => nomatch e⟩
    exact .ite (.bind _ (verdict_stays aes k a.2) fun b hb => .pure ⟨h.trans hb, fun _ _ => rfl⟩)
      (.bind _ (sealed_stays k a.2) fun b hb => .pure ⟨h.trans hb, fun _ _ => rfl⟩)
  exact .ite (.pure ⟨⟨⟨rfl, rfl⟩, rfl⟩, fun _ e => nomatch e⟩) (.ite (.bind (fun a : Move Unit => Rests x a.2) (.pure ⟨⟨rfl, rfl⟩, rfl⟩) fun a h => last a h)
    (.bind _ (prepare_stays x) fun a h => last a h))
theorem send_stays : Always (x.send aes k) fun a => Stays x a.2 := (send_rests aes k x).mono fun _ h => h.1.1
theorem finish_stays (b : Bytes) : Stays x (x.finish b).2 := ends_stays x ⟨rfl, rfl⟩
theorem start_plan {s q held P y out} (e : Batch.start k s q held P = .ok (y, out)) : y.plan = P ∧ y.me = k.me.val := by
  unfold Batch.start at e
  split_ifs at e
  cases e; exact ⟨rfl, rfl⟩

end Refine.NunatakCores.Keygen

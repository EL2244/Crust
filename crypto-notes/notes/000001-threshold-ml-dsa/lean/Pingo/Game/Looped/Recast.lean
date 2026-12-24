import Pingo.Statement.Looped
import Common.Tools.Calls
/-! The game on attempts does not see the forms of the test and of the tilted draw. -/
noncomputable section
namespace Pingo.Game.Looped
open Classical Function Common Common.KeyOnly JointTest JointTest.Test Pingo.Looped
variable {T : Test} {α : Type} (F : Forms T)

def seenOf (z : T.Seen) : F.test.Seen := ⟨z.team, z.tossed, z.images, z.closed, z.scored, z.shown, z.released⟩
def slotOf (z : T.Slot) : F.test.Slot := ⟨seenOf F z.toSeen, z.drawn, z.scores, z.plain⟩
def recastAll (s : (ℕ → Option T.Slot) × ℕ) : (ℕ → Option F.test.Slot) × ℕ := (fun a => (s.1 a).map (slotOf F), s.2)

theorem act_recast (κ : T.Known) (k : Key) (x : T.Act) (z : T.Slot) :
    (fun r => (F.reply x r.1, r.2)) <$> F.test.act κ k (F.act x) (slotOf F z) =
      (fun r => (r.1, slotOf F r.2)) <$> T.act κ k x z := by
  cases x with
  | start | toss | draw | release => rfl
  | last i tw msg shift =>
    simp only [Test.act, Forms.act, map_bind]
    refine bind_congr fun o => ?_
    rcases o with _ | ⟨o, d⟩
    · rfl
    · simp only [map_bind]; rfl
  | score i c =>
    simp only [Test.act, Forms.act]
    rw [show (slotOf F z).drawn i = z.drawn i from rfl]
    cases z.drawn i with
    | none => rfl
    | some d =>
      simp only [map_bind]
      refine bind_congr fun n => ?_
      by_cases h : z.Others i (z.scored · ≠ none)
      · rw [if_pos h, if_pos (by exact h)]; rfl
      · rw [if_neg h, if_neg (by exact h)]; rfl

theorem allows_recast (h : F.passes = T.passes) (z : T.Seen) (x : T.Act) : (seenOf F z).Allows (F.act x) ↔ z.Allows x := by
  obtain ⟨p, t, s⟩ := F
  obtain rfl : p = T.passes := h
  cases x <;> rfl

theorem update_recast (s : ℕ → Option T.Slot) (a : ℕ) (z : T.Slot) :
    update (fun b => (s b).map (slotOf F)) a (some (slotOf F z)) = fun b => (update s a (some z) b).map (slotOf F) :=
  funext fun b => by by_cases e : b = a <;> simp [e]

theorem route_recast (h : F.passes = T.passes) (κ : T.Known) (k : Key) (N : Counts) (a : ℕ) (x : T.Act)
    (s : (ℕ → Option T.Slot) × ℕ) : (fun r => (F.reply x r.1, r.2)) <$> F.test.route (F := id) N (·.toSeen)
        (fun A => { team := A }) Act.refuse (F.test.act κ k) a (F.act x) (recastAll F s) =
      (fun r => (r.1, recastAll F r.2)) <$> T.route (F := id) N (·.toSeen) (fun A => { team := A }) Act.refuse (T.act κ k) a x s := by
  unfold route
  rw [show (recastAll F s).1 a = (s.1 a).map (slotOf F) from rfl]
  cases s.1 a with
  | none =>
    cases x with
    | start A =>
      refine congrArg (fun y => Prog.ret ((), y, s.2)) ?_
      split_ifs
      exacts [update_recast F s.1 a { team := A }, rfl]
    | _ => rfl
  | some z =>
    have e : (F.act x).isRelease = x.isRelease := by cases x <;> rfl
    simp only [Option.map_some]
    by_cases c : z.toSeen.Allows x ∧ (x.isRelease → s.2 < N.s)
    · rw [if_pos c, if_pos ⟨(allows_recast F h _ x).2 c.1, e ▸ c.2⟩, Functor.map_map, Functor.map_map]
      have := congrArg ((fun r : x.Reply × F.test.Slot =>
        (r.1, update (recastAll F s).1 a (some r.2), s.2 + x.isRelease.toNat)) <$> ·) (act_recast F κ k x z)
      simp only [Functor.map_map] at this
      rw [e]
      refine this.trans ?_
      simp only [recastAll, update_recast]
      rfl
    · rw [if_neg c, if_neg fun d => c ⟨(allows_recast F h _ x).1 d.1, e ▸ d.2⟩]
      cases x <;> rfl

theorem forgery_recast (h : F.passes = T.passes) (N : Counts) (deal : PMF (T.Known × Pair)) (A : T.Player (Bytes × Sig)) :
    F.test.forgery N deal (F.player A) = T.forgery N deal A := by
  unfold Test.forgery play
  refine congrArg Pr ?_
  simp only [bind_assoc, pure_bind]
  refine bind_congr fun a => bind_congr fun d => ?_
  rw [Forms.player, serve_via]
  refine Eq.trans (congrArg (· >>= _) (serve_abs (Prod.map (recastAll F) id)
    (h := hostAll (T.signer d.1 (T.seen d.1) N (pure (a, d.2))) ⟨N.a, 64, 0⟩ (a, d.2)) (fun x s => ?_) (A (T.seen d.1))
    ((fun _ => none, 0), [])).symm) (by simp only [bind_map_left]; rfl)
  rcases x with y | u | ⟨n, x⟩
  · rfl
  · rfl
  · simp only [serve_map, serve_call, hostAll, Functor.map_map]
    have := congrArg (fun p => (fun r => (r.1.1, r.1.2, r.2)) <$> Prog.serve (answerAll ⟨N.a, 64, 0⟩ (Key.pub (a, d.2)).pk) p s.2)
      (route_recast F h d.1 (a, d.2) N n x s.1)
    simp only [serve_map, Functor.map_map] at this
    exact this.symm

theorem calls_recast {o : Bytes ⊕ T.Call → Bool} {o' : Bytes ⊕ F.test.Call → Bool} (h1 : ∀ y, o' (.inl y) = o (.inl y))
    (h2 : ∀ x x', o' (.inr x') = o (.inr x)) (A : T.Player α) (κ : T.Open) {m : ℕ} (h : Law.Calls o (A κ) m) :
    Law.Calls o' (F.player A κ) m := by
  unfold Forms.player
  generalize A κ = p at h
  induction p generalizing m with
  | ret => trivial
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih =>
    rcases x with y | u | ⟨n, x⟩
    · exact ⟨h1 y ▸ h.1, fun r => h1 y ▸ ih r (h.2 r)⟩
    · exact ⟨h2 (.inl u) _ ▸ h.1, fun r => h2 (.inl u) _ ▸ ih r (h.2 r)⟩
    · exact ⟨h2 (.inr (n, x)) _ ▸ h.1, fun r => h2 (.inr (n, x)) _ ▸ ih _ (h.2 _)⟩

theorem recast : Recast := fun _ F A => ⟨fun _ _ h κ => ⟨calls_recast F (fun _ => rfl) (fun _ _ => rfl) A κ (h κ).1,
  calls_recast F (fun _ => rfl) (fun _ _ => rfl) A κ (h κ).2⟩, fun h N deal => forgery_recast F h N deal A⟩
end Pingo.Game.Looped

import Refine.Yedoma.Proof.Code.MoistRun
import Refine.SeedEngine.Proof.Run.SafeReach
import Refine.SeedEngine.Proof.After.SafeGrow
/-! # What holds in the states that a party reaches on dense streams -/
noncomputable section
namespace Refine.Yedoma.Joined.Dry
open Aeneas Aeneas.Std Rust Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Classical
open seed_engine (keys.Keys)
open Common (Bytes)
variable {aes : Cipher} {k : keys.Keys}

theorem halts {α : Type} {a : Halts α} (h : a ≠ .error .dry) (h' : a ≠ .error .missing) : ∃ r, a = .ok r := by
  rcases a with (_ | _) | r
  exacts [absurd rfl h, absurd rfl h', ⟨r, rfl⟩]
theorem Moist.any {α : Type} (a : Halts α) : Moist False a fun _ => True := ⟨False.elim, fun _ _ => trivial⟩

section Batch
variable {x : Party}
theorem start_ok {s q held P out} (e : start k s q held P = .ok (x, out)) : P.parties.preparers = q.preparers ∧ P.parties.outsiders = q.outsiders ∧
    x.plan = P ∧ x.me = k.me.val ∧ x.stage = .Joined ∧ x.done = 0 ∧ x.coins = none := by
  unfold start at e
  split at e <;> cases e
  rename_i c
  exact ⟨c.2.2.1, c.2.2.2.1, rfl, rfl, rfl, rfl, rfl⟩
theorem ends_coins {α : Type} {a : Move α} (h : Coins a.2) : Coins (Party.ends a).2 := by
  unfold Party.ends; split <;> exact h
theorem finish_ok (b : Bytes) : (x.finish b).2.stage = .Stopped ∧ (∀ u, (x.finish b).1 ≠ .ok u) ∨ x.stage = .Verdict ∧ (x.finish b).2 =
    { x with stage := .Passed, kept := [], mem.points := fun w => if x.plan.own_wires.val ≤ w then .none else x.mem.points w
             mem.values := fun w => if x.plan.own_wires.val ≤ w then .none else x.mem.values w } := by
  unfold Party.finish
  dsimp only
  generalize hy : (if x.stage ≠ .Verdict then _ else _ : Except seed_engine.Abort Bytes) = o
  cases o with
  | error e => exact .inl ⟨rfl, nofun⟩
  | ok u => exact .inr ⟨by_contra fun c => (by rw [if_pos c] at hy; cases hy), rfl⟩

/-- All rounds are past, and the points of all wires of the caller that are not dropped are there. -/
def Whole (x : Party) : Prop := x.done = rounds x.plan ∧ (x.Prepares → ∀ w < x.plan.own_wires.val, StandsBy x.plan w x.done →
  (node x.plan w).ring ≠ .Bit ∨ (node x.plan w).output = true → (x.mem.points w).There)
theorem verdict_more : Moist False (x.verdict aes k) fun b =>
    Safe.Along x b.2 ∧ ∀ w, (x.mem.points w).There → (b.2.mem.points w).There := by
  unfold Party.verdict
  refine .need ((Moist.any _).bind fun _ _ => (Moist.any _).bind fun _ _ => .pure ?_)
  dsimp only
  split
  exacts [⟨⟨rfl, rfl, rfl⟩, (Safe.drawn_more ..).points⟩, ⟨⟨rfl, rfl, rfl⟩, fun _ h => h⟩]
theorem send_whole (W : Words64) (G : Safe.Good x) : Moist False (x.send aes k) fun a => a.2.stage = .Verdict → Whole a.2 := by
  have big := Safe.rounds_lt W G.1.1.plain
  unfold Party.send
  refine .map (R := fun a : Move Bytes => (∃ u, a.1 = .ok u) → a.2.stage = .Verdict → Whole a.2) ?_ fun a h => ?_
  swap
  · rcases ends_cases a with ⟨u, e, e'⟩ | ⟨u, -, e'⟩ <;> rw [e']
    exacts [h ⟨u, e⟩, nofun]
  unfold Party.message
  refine .ite (fun _ => .pure nofun) fun _ => ?_
  rw [if_neg fun s : x.stage = .Prepared => by have := G.2; rw [s] at this; exact this]
  refine Moist.bind ⟨False.elim, (Safe.prepare_fine W G).2⟩ ?_
  rintro ⟨e | u, y⟩ ⟨⟨e1, e2, e3⟩, S⟩
  · exact .pure nofun
  dsimp only at e1 e2 e3 S ⊢
  rw [← e1] at big
  rw [← e1, ← e3]
  refine .ite (fun d => verdict_more.bind fun b ⟨⟨f1, f2, f3⟩, more⟩ => .pure fun _ _ => ?_)
    fun d => (Moist.any _).bind fun b _ => .pure fun _ s => absurd s (by simp [d])
  refine ⟨f3.trans (f1 ▸ d), ?_⟩
  simp only [Party.Prepares, f1, f2, f3]
  intro t w _ sb r
  have := Safe.read_own sb.1
  rw [if_neg (by rintro ⟨a, b⟩; rcases r with r | r <;> simp_all)] at this
  show ((Safe.dropped y.plan y.done b.2.mem).points w).There
  rw [Safe.dropped_at (by omega)]
  exact more w ((S rfl).1.points t w (Safe.free_of sb) (Safe.due_of sb (by omega)) (by omega))
theorem reached_wet (W : Words64) (D : Dense) (h : Reached aes x) : Coins x ∧ (x.stage = .Verdict ∨ x.stage = .Passed → Whole x) := by
  induction h with
  | start k s q held P x out _ _ _ _ e =>
    obtain ⟨-, -, -, -, s, -, c⟩ := start_ok e
    exact ⟨by simp [Coins, c], by simp [s]⟩
  | take x k b a _ _ e ih =>
    obtain ⟨-, c, s⟩ := (take_moist (p := False) D ih.1 False.elim _).2 a e
    exact ⟨c, by rcases s with s | s <;> simp [s]⟩
  | send x k a h _ e ih =>
    have G := Safe.reached_good W h
    obtain ⟨c, s⟩ := (send_moist (p := False) D ih.1 G.1.1.plain G.1.2.2.2).2 a e
    refine ⟨c.2.2.2, fun t => (send_whole W G).2 a e (t.resolve_right fun t => ?_)⟩
    rcases s with s | ⟨-, s⟩
    · simp [s.1] at t
    · rw [t] at s; split at s <;> cases s
  | settle x _ ih =>
    unfold Party.settle
    split
    · exact ⟨ih.1, by simp [Party.ends, Party.form, *]⟩
    · exact ⟨ih.1, by simp [Party.ends, Party.stop]⟩
  | finish x b _ ih =>
    refine ⟨?_, fun t => ?_⟩
    · exact ends_coins ih.1
    rcases finish_ok (x := x) (bytes b.val) with s | ⟨s, e⟩
    · simp [s.1] at t
    rw [e]
    exact ⟨(ih.2 (.inl s)).1, fun p w hw sb r => by simpa only [if_neg (Nat.not_le.2 hw)] using (ih.2 (.inl s)).2 p w hw sb r⟩
  | stop x _ ih => exact ⟨ih.1, by simp [Party.stop]⟩
  | gift x y _ g ih =>
    have no {r} (u : x.Until r) {q : Prop} (t : x.stage = .Verdict ∨ x.stage = .Passed) : q := by
      rcases u.1 with s | s <;> simp [s] at t
    cases g with
    | give _ _ _ _ _ m => exact ⟨ih.1, no m.2.2⟩
    | «show» _ _ _ _ m => exact ⟨ih.1, no m.2.2⟩
    | picks _ _ m => exact ⟨ih.1, no m.2.2.2⟩
    | enter _ _ _ _ _ m =>
      have := m.2.2
      split at this
      exacts [⟨ih.1, no this⟩, ⟨ih.1, no this⟩, ⟨ih.1, no this.2⟩, this.elim]
    | hand _ _ _ _ _ m => exact ⟨ih.1, no m.2.2.2.1⟩
    | factors _ _ m => exact ⟨ih.1, no m.1⟩
variable (W : Words64) (D : Dense) (h : Reached aes x)
include W D h
/-- take and send do not halt. -/
theorem takes (l : Light x.plan) (k b) : ∃ a, x.take aes k b = .ok a ∧ Took x a :=
  let M := take_moist (p := True) (aes := aes) (k := k) D (reached_wet W D h).1 (fun _ => l) b
  let ⟨a, e⟩ := halts (M.1 trivial) (Safe.take_fine W (Safe.reached_good W h) b).1; ⟨a, e, M.2 a e⟩
theorem sends (k) : ∃ a, x.send aes k = .ok a ∧ Gave x a :=
  let G := Safe.reached_good W h
  let M := send_moist (p := True) (aes := aes) (k := k) D (reached_wet W D h).1 G.1.1.plain G.1.2.2.2
  let ⟨a, e⟩ := halts (M.1 trivial) (Safe.send_fine W G).1; ⟨a, e, M.2 a e⟩
end Batch

namespace InRun
variable {x : Online} (D : Dense) (h : Online.Reached aes x)
include D h
theorem reached_coins : Coins x.toParty := by
  induction h with
  | start k id names P x _ _ _ e => simp [Coins, (started e).2.2.2.2]
  | grow x k P _ _ _ _ ih => exact fun c hc => ih c ((grown P).1 ▸ hc)
  | take x k b a _ _ e ih => exact ((take_moist (p := False) D ih _).2 a e).2.1
  | send x k a h _ e ih =>
    have G := SafeRun.reached_good h
    exact ((send_moist (p := False) D ih G.1.1.plain.1 G.1.2.2.2).2 a e).1.2.2.2
  | settle x _ ih => unfold Online.settle; split <;> exact ih
  | stop x _ ih => exact ih
  | gift x y _ g ih => cases g <;> exact ih
theorem takes (k b) : ∃ a, x.take k b = .ok a ∧ Took x a :=
  let M := take_moist (p := True) (k := k) D (reached_coins D h) b
  let ⟨a, e⟩ := halts (M.1 trivial) (SafeRun.take_fine (SafeRun.reached_good h) b).1; ⟨a, e, M.2 a e⟩
theorem sends (k) : ∃ a, x.send aes k = .ok a ∧ Gave x a :=
  let G := SafeRun.reached_good h
  let M := send_moist (p := True) (aes := aes) (k := k) D (reached_coins D h) G.1.1.plain.1 G.1.2.2.2
  let ⟨a, e⟩ := halts (M.1 trivial) (SafeRun.send_fine G).1; ⟨a, e, M.2 a e⟩
end InRun

end Refine.Yedoma.Joined.Dry

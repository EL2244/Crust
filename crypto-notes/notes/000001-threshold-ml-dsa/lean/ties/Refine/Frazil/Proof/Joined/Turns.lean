import Refine.Frazil.Proof.Joined.Engine
import Refine.SeedEngine.Proof.Keys.Store.Form
/-! # What take, send, finish and gifts keep -/
noncomputable section
namespace Refine.Frazil.Joined
open Aeneas Aeneas.Std Aeneas.Std.WP Rust Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine (Abort keys.Keys)
open seed_engine.run (Run)
open seed_engine.store (Data)
variable {x x' : Party} {aes : Cipher} {k : keys.Keys}

/-- Each result of a meets Q. -/
def Sat {α : Type} (a : Halts α) (Q : α → Prop) : Prop := ∀ r, a = .ok r → Q r
section
variable {α β : Type} {Q : α → Prop}
theorem Sat.pure {a : α} (h : Q a) : Sat (pure a) Q := fun _ e => by cases e; exact h
theorem Sat.bind {a : Halts β} {f : β → Halts α} (h : ∀ r, a = .ok r → Sat (f r) Q) : Sat (a >>= f) Q := by
  intro b e
  cases a with
  | error c => cases e
  | ok r => exact h r rfl b e
theorem Sat.ite {c : Prop} {_ : Decidable c} {a b : Halts α} (h : c → Sat a Q) (h' : ¬ c → Sat b Q) : Sat (if c then a else b) Q := by
  split
  · exact h ‹_›
  · exact h' ‹_›
theorem Sat.dry : Sat (.error .dry) Q := fun _ e => nomatch e
theorem ends_ok {a : Halts (Move α)} {f : Move α → Move α} {u : α} {y : Party} (e : (fun b => Party.ends (f b)) <$> a = .ok (.ok u, y)) :
    ∃ b, a = .ok b ∧ f b = (.ok u, y) := by
  cases a with
  | error c => cases e
  | ok b =>
    have e2 : Party.ends (f b) = (.ok u, y) := Except.ok.inj e
    refine ⟨b, rfl, ?_⟩
    unfold Party.ends at e2
    split at e2
    · exact e2
    · rename_i c h; rw [h] at e2; cases e2
end
/-- The plan, the holder and the round stay. -/
def Same (x y : Party) : Prop := y.plan = x.plan ∧ y.me = x.me ∧ y.done = x.done
theorem Same.refl (x : Party) : Same x x := ⟨rfl, rfl, rfl⟩
theorem Same.trans {x y z : Party} (a : Same x y) (b : Same y z) : Same x z := ⟨b.1.trans a.1, b.2.1.trans a.2.1, b.2.2.trans a.2.2⟩

theorem start_ok {s q held P out} (e : Batch.start k s q held P = .ok (x, out)) :
    x.plan = P ∧ x.me = k.me.val ∧ x.stage = .Joined ∧ x.done = 0 := by
  unfold Batch.start at e
  split at e
  · cases e; exact ⟨rfl, rfl, rfl, rfl⟩
  · cases e
theorem take_ok {reply} (e : x.take aes k reply = .ok (.ok (), x')) : x'.plan = x.plan ∧ x'.me = x.me ∧ x'.stage = .Ready ∧
    (x.stage = .Joined ∧ x'.done = x.done ∨ x.stage = .Sent ∧ x'.done = x.done + 1) := by
  obtain ⟨⟨a, y⟩, e1, e2⟩ := ends_ok (f := fun a => (a.1, { a.2 with stage := .Ready })) e
  cases e2
  split at e1
  · rename_i c
    have : Sat (x.joined aes k reply) fun b => Same x b.2 := by
      unfold Party.joined
      exact .ite (fun _ => .pure (.refl x)) fun _ => .ite (fun _ => .pure (.refl x)) fun _ =>
        .ite (fun _ => .bind fun _ _ => .pure (.refl x)) fun _ => .pure (.refl x)
    obtain ⟨a, b, d⟩ := this _ e1
    exact ⟨a, b, rfl, .inl ⟨c.2, d⟩⟩
  split at e1
  swap
  · cases e1
  rename_i c
  have : Sat (x.takenTagged reply) fun b => b.1 = .ok () → b.2.plan = x.plan ∧ b.2.me = x.me ∧ b.2.done = x.done + 1 := by
    unfold Party.takenTagged
    split
    · exact .pure (by simp)
    unfold Party.taken
    exact .ite (fun _ => .pure (by simp)) fun _ => .ite (fun _ => .pure (by simp)) fun n => .bind fun _ _ => .bind fun _ _ => .pure fun _ =>
      ⟨rfl, rfl, rfl⟩
  obtain ⟨a, b, d⟩ := this _ e1 rfl
  exact ⟨a, b, rfl, .inr ⟨c.2, d⟩⟩
theorem linkStep_same : Sat x.linkStep fun a => Same x a.2 := by
  unfold Party.linkStep
  split
  · exact .pure (.refl x)
  refine .ite (fun _ => .bind fun _ _ => .pure ?_) fun _ => .ite (fun _ => .bind fun _ _ => .bind fun a e => .pure (.refl x)) fun _ =>
    .ite (fun _ => .bind fun _ _ => .pure (.refl x)) fun _ => .pure (.refl x)
  split <;> exact .refl x
theorem weighRows_same : Sat x.weighRows (Same x) := by
  unfold Party.weighRows
  split
  · exact .pure (.refl x)
  · exact .bind fun _ _ => .bind fun _ _ => .pure (.refl x)
theorem prepare_same : Sat x.prepare fun a => Same x a.2 := by
  unfold Party.prepare
  refine .ite (fun _ => .pure (.refl x)) fun _ => .ite (fun _ => .pure (.refl x)) fun _ => ?_
  have rest (a : Move Unit) (h : Same x a.2) {c d e : Prop} [Decidable c] [Decidable d] [Decidable e]
      {g : Party → Halts (Move Unit)} (hg : ∀ y, Sat (g y) fun b => Same y b.2) : Sat
        (if c then pure a else if d then pure (.error .Order, a.2) else if e then a.2.weighRows >>= g else pure a.2 >>= g) fun b => Same x b.2 :=
    .ite (fun _ => .pure h) fun _ => .ite (fun _ => .pure h) fun _ => .ite
      (fun _ => .bind fun y e b e' => (h.trans (weighRows_same y e)).trans (hg y b e'))
      fun _ => .bind fun y e b e' => by cases e; exact h.trans (hg _ b e')
  exact .ite (fun _ => .bind fun a e => rest a (linkStep_same (x := x.form) a e) fun y => .bind fun _ _ => .pure (.refl y))
    fun _ => .bind fun a e => rest a (by cases e; exact .refl x) fun y => .bind fun _ _ => .pure (.refl y)
theorem round_same : Sat (x.round k) fun a => Same x a.2 := by
  unfold Party.round
  exact .bind fun _ _ => .ite (fun _ => .pure (.refl x)) fun _ => .bind fun _ _ => .ite (fun _ => .pure (.refl x)) fun _ => .dry
theorem Sat.map {α β : Type} {a : Halts β} {f : β → α} {Q : α → Prop} (h : Sat a fun r => Q (f r)) : Sat (f <$> a) Q := by
  cases a with
  | ok r => exact .pure (h r rfl)
  | error e => nofun
theorem seal_shape (out) : ∃ s, (x.seal k out).2 = { x with sum := s } := by
  unfold Party.seal; dsimp only; split
  exacts [⟨_, rfl⟩, ⟨x.sum, rfl⟩]
theorem sealedRound_same : Sat (x.sealedRound k) fun a => Same x a.2 := .map fun b e => by
  have := round_same b e
  beta_reduce
  split
  · obtain ⟨_, q⟩ := seal_shape (x := b.2) (k := k) ‹_›
    dsimp only; rw [q]; exact this
  · exact this
theorem verdict_same : Sat (x.verdict aes k) fun a => Same x a.2 := by
  unfold Party.verdict
  refine .bind fun _ _ => .bind fun _ _ => .bind fun _ _ => .pure ?_
  dsimp only
  split <;> exact .refl x
theorem send_ok {out} (e : x.send aes k = .ok (.ok out, x')) :
    Same x x' ∧ (x'.stage = .Sent ∨ x'.stage = .Verdict ∧ x.done = rounds x.plan) := by
  obtain ⟨b, e1, rfl⟩ := ends_ok (f := id) e
  have : Sat (x.message aes k) fun b => (∃ o, b.1 = .ok o) → Same x b.2 ∧ (b.2.stage = .Sent ∨ b.2.stage = .Verdict ∧ x.done = rounds x.plan) := by
    unfold Party.message
    have rest (a : Move Unit) (h : Same x a.2) : Sat (match a.1 with
        | .error e => pure (.error e, a.2)
        | .ok _ => do
          let b ← if x.done = rounds x.plan then a.2.verdict aes k else a.2.sealedRound k
          pure (b.1, { b.2 with stage := if x.done = rounds x.plan then .Verdict else .Sent
                                mem.points := fun w => if w ∈ dropsAt x.plan x.done then .none else b.2.mem.points w }))
        fun b => (∃ o, b.1 = .ok o) → Same x b.2 ∧ (b.2.stage = .Sent ∨ b.2.stage = .Verdict ∧ x.done = rounds x.plan) := by
      split
      · exact .pure (by simp)
      · exact .ite (fun d => .bind fun b e => .pure fun _ => ⟨h.trans (verdict_same b e), .inr ⟨if_pos d, d⟩⟩)
          fun d => .bind fun b e => .pure fun _ => ⟨h.trans (sealedRound_same b e), .inl (if_neg d)⟩
    exact .ite (fun _ => .pure (by simp)) fun _ => .ite (fun _ => .bind fun a e => rest a (by cases e; exact .refl x))
      fun _ => .bind fun a e => rest a (prepare_same a e)
  exact this _ e1 ⟨_, rfl⟩
theorem finish_ok {reply d} (e : x.finish reply = (.ok d, x')) : x.stage = .Verdict ∧ x'.stage = .Passed ∧ Same x x' := by
  unfold Party.finish Party.ends at e
  dsimp only at e
  split at e
  swap
  · rename_i c h; rw [h] at e; cases e
  rename_i u h
  have s : x.stage = .Verdict := by
    by_contra c; rw [if_pos c] at h; cases h
  obtain ⟨-, rfl⟩ := Prod.mk.inj e
  exact ⟨s, rfl, .refl x⟩

/-! ## The code -/
theorem halts {α : Type} {a : Halts α} (h : a ≠ .error .dry) (h' : a ≠ .error .missing) : ∃ r, a = .ok r := by
  rcases a with (_ | _) | r
  exacts [absurd rfl h, absurd rfl h', ⟨r, rfl⟩]
section
variable (E : Engine) (W : Words64) {X : seed_engine.Ext} (A : Aes X aes) (L : Aligns X) {r : Run} (h : Reached aes x) (R : Runs r x) (hk : Either k)
include E W h R
theorem run_finish (b : Slice U8) : ∃ a r', Run.finish r b = .ok (a, r') ∧ Reached aes (x.finish (bytes b.val)).2 ∧
    Runs r' (x.finish (bytes b.val)).2 ∧ Matches (fun a b => bytes a.val = b) a (x.finish (bytes b.val)).1 := by
  obtain ⟨⟨a, r'⟩, e, m, t⟩ := spec_imp_exists ((E.finishes W r x (E.rules W aes x h).1 R).2.2 b)
  exact ⟨a, r', e, .finish x b h, t, m⟩
include A L hk
theorem run_take (b : Slice U8) (wet : x.take aes k (bytes b.val) ≠ .error .dry) : ∃ a r' e x', Run.take r k b = .ok (a, r') ∧
    x.take aes k (bytes b.val) = .ok (e, x') ∧ Reached aes x' ∧ Runs r' x' ∧ Matches (fun _ _ => True) a e := by
  obtain ⟨ok, -, s⟩ := E.safe W X aes A L x h
  obtain ⟨⟨e, x'⟩, t⟩ := halts wet ((s k hk).2 b)
  obtain ⟨⟨a, r'⟩, c, m, u⟩ := spec_imp_exists (E.takes W X aes A L r x k b e x' ok R hk t)
  exact ⟨a, r', e, x', c, t, .take x k b _ h hk t, u, m⟩
theorem run_send (wet : x.send aes k ≠ .error .dry) : ∃ a r' e x', Run.send r k = .ok (a, r') ∧
    x.send aes k = .ok (e, x') ∧ Reached aes x' ∧ Runs r' x' ∧ Matches Batch.Same a e := by
  obtain ⟨ok, -, s⟩ := E.safe W X aes A L x h
  obtain ⟨⟨e, x'⟩, t⟩ := halts wet (s k hk).1
  obtain ⟨⟨a, r'⟩, c, m, u⟩ := spec_imp_exists (E.sends W X aes A L r x k e x' ok R hk t)
  exact ⟨a, r', e, x', c, t, .send x k _ h hk t, u, m⟩
end
theorem svec_val {α : Type} {l : List α} (h : l.length ≤ Usize.max) : (Script.vec l).val = l := by simp [Script.vec, h]
/-- A gift of points, in the code and in the machine. -/
theorem give_runs {r : Run} (h : Reached aes x) (R : Runs r x) {w c : ℕ} {ring d v} (m : x.MayGive w ring c)
    (i : IsVec (Batch.deg x.plan) (Batch.deg x.plan) ring c d v) (t : v.There) (held : ∀ h l, v = .two h l → h = Batch.heldBits x.plan w) :
    Reached aes (x.give w v) ∧ Runs { r with store.points := Script.vec (r.store.points.val.set w d) } (x.give w v) := by
  refine ⟨.gift x _ h (.give w ring c d v m i t held), R.fixed, R.view, ⟨?_, R.store.values, R.store.publics, R.store.handed, R.store.stars, ?_⟩,
    R.link, R.claims, R.coins, R.waiting, R.tables, R.panels, R.bounds, R.unused, R.seals⟩
  · have e : (Script.vec (r.store.points.val.set w d)).val = r.store.points.val.set w d := svec_val (by simp)
    refine ⟨by simpa [e, Party.give] using R.store.points.1, fun u hu => ?_⟩
    simp only [e, List.length_set] at hu
    simp only [e, Party.give]
    by_cases c : u = w
    · subst c; simpa [m.1.2.1, m.1.2.2] using i
    · rw [List.getElem_set_ne (Ne.symm c), Function.update_of_ne c]; exact R.store.points.2 u hu
  · intro u hu h l e
    by_cases c : u = w
    · subst c; exact held h l (by simpa [Party.give] using e)
    · exact R.store.held u hu h l (by simpa [Party.give, Function.update_of_ne c] using e)

end Refine.Frazil.Joined

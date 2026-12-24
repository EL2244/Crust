import Gyre.Async.Quantum.Proof.Attackers.Tools
import Gyre.Async.Quantum.Statement.BuiltTwo
import Quantum.Proof.BaseLive
noncomputable section
namespace Quantum
open Classical Common Matrix
variable {Q G I α β : Type} {R : Q → Type} {RG : G → Type} {S : Regs} {K : Keeps R RG} {o : Q → Bool}
theorem Wrap.live_left {a : G → Bool} {w : Wrap K I α β} {j k : ℕ} (hw : w.Ok o a k) {t : Tree S Q R α} {q d h ψ s n}
    (ht : t.Caps o (Law.Plain o · j) q d h) (u : w.Own o (Sum.elim a fun _ => false) (t.shadow ψ) s n) :
    (t.serve w.host w.last s).Live (Sum.elim a fun _ => false) ψ (n + k * h) := by
  induction t generalizing q d h ψ s n with
  | ret b => exact live_after ((Law.calls_iff.1 u.2).imp fun _ _ _ => trivial)
  | draw p f ih => exact fun b hb => ih b (ht b hb) (u b hb)
  | ask x f ih =>
    by_cases hx : o x
    · have h1 : 1 ≤ h := by simpa [hx] using ht.1
      have e : n + k * h = k + (n + k * (h - (o x).toNat)) := by
        obtain ⟨h', rfl⟩ := Nat.exists_eq_add_of_le' h1
        simp [hx, Nat.mul_succ]; omega
      rw [e]
      refine live_after ?_
      rw [(hw s x hx).1]
      refine Law.spends_map.2 ((Law.calls_iff.1 (calls_marks (m := Sum.elim a fun _ => false) (hw s x hx).2.calls fun | .inl _, h => h | .inr _, h => nomatch h)).imp fun r m _ => ?_)
      exact (ih r (ht.2 r) (((if_pos hx).mp u).2 r)).mono (Nat.le_add_left ..)
    · refine live_after (Law.Spends.imp ((if_neg hx).mp u) fun r m v => ?_)
      simpa [hx] using ih r.1 (ht.2 r.1) v
  | act m op f ih => exact fun i hi => ih i (ht.2 i) (u i hi)
  | layer l f t ih =>
    have pw : Law.Pointwise o (Sum.elim a fun _ => true) k w.host := fun x s hx => ⟨_, (hw s x hx).2, (hw s x hx).1⟩
    have v := Live.serve (Live.imp (Wrap.own_leaves (Live.marked_every fun x => Live.of_plain (ht.1 x)) u)
      fun v hv => ih ht.2.2.2 hv) w.host s
    rw [serve_every fun x => stays_plain pw (ht.1 x)] at v
    exact Live.imp (Live.bind_iff.1 v) fun _ y => y
theorem buildsTwo : BuildsTwo := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw hA hp u =>
  live_after (Law.Spends.imp u fun y m v => Wrap.live_left hw (hA.2 y.1) ((Wrap.own_alike (hp y.1) _ m).1 v))
end Quantum

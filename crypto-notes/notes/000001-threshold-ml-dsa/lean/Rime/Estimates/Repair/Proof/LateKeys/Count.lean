import Rime.Estimates.Repair.Proof.Costs.AskDec
import Rime.Estimates.Repair.Statement.LateKeys
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.LateKeys
open Classical Function Shared.Games Shared.GamesRime Common Rime.Tool Rime.Tool.Hyb Rime.Estimates.Repair.Costs
open Rime.Estimates.Repair.Still.Keygen Rime.Estimates.Repair.Still.Keygen.Shape
open Rime.Estimates.Costs (leaves_through leaves_imp leaves_serve spends_and Pays run_pays)
variable {G : Setting} {T : Signer G} {C' : PieceSet G} {ld : Party G} {r : ℕ}
theorem late_still (c : Win) (j) (i₀ : Fin G.W.qRun) (A : (Party G → Option G.W.identity.VK) → Prog (Still.Call T) Still.Call.Reply (Forgery G)) (y) :
    Law.Calls (fun _ => true) ((toPairLate G.W.kem (G.n ^ 2) j i₀).run ((toKem T c C' ld).run ((upper C' ld T r).run A)) y) (2 * (G.n - 1)) := by
  let H (y : Keygen.Op T) (t : Box' T) := right (V₀ := Nothing) ((toKem T c C' ld).host y t)
  have keeps ms y t (h : Fixed ms t) : Leaves (Fixed ms ·.2) (H y t) := Shape.leaves_right (leaves_through (kem_fixed y h) _)
  have star ms t : Leaves (fun r => r.1.isSome → Fixed ms r.2) (H (.star ms) t) := Shape.leaves_right (leaves_through (star_fixed ms t) _)
  have pays run : Pays H (opens i₀ run) (onBelow (isDec i₀)) (Tied run) fun _ => 0 := fun y t m h =>
    Pass.spends_up (spends_of (Shape.calls_right (kem_host i₀ y h)) (tied_keeps keeps run y t h)) (by omega)
      fun _ _ _ u l => ⟨u, by beta_reduce at l ⊢; omega⟩
  have q : Quiet (opens (T := T) i₀ none) := ⟨fun {y} e => by cases y <;> first | exact le_rfl | cases e⟩
  have z : Pays ((toKem T c C' ld).inner Nothing) (onBelow (opens i₀ none)) (onBelow (isDec i₀)) (fun _ => True) fun _ => 0 := fun
    | .inl y, t, m, _ => (pays none y t m fun _ e => nomatch e).imp fun _ _ u => ⟨trivial, u.2⟩
    | .inr e, _, _, _ => e.elim
  have one := fun k => run_pays ((upper C' ld T r).comp (toKem T c C' ld)) (a := fun _ => false) (c := isDec i₀)
    (Inv := fun s : Up T × Box' T => Tied s.1.run s.2) (Φ := fun s : Up T × Box' T => pending i₀ s.1.insts) (n := 0) (n₀ := 2 * (G.n - 1))
    (fun _ _ _ => Law.spends_map.2 ((z.serve (d := 2 * (G.n - 1)) (N := 2 * (G.n - 1)) ((ends_quiet q).1 ()) trivial (by simp)).imp
      fun w _ ⟨_, u, _, l⟩ => ⟨fun _ e => (nomatch u.2 ▸ e), (pending_le ..).trans (by omega)⟩))
    (fun x (s : Up T × Box' T) m h => ?_) (fun b s _ => Law.calls_bind.2 ((z.serve (d := 0) (Law.calls_iff.1 ((ends_quiet q).2 b s.1)) trivial
      (by simp)).imp fun _ _ _ => Law.calls_mono (Shape.calls_right (side_zero _ _)) (Nat.zero_le _))) (fun i => Shape.calls_none (A i)) k
  · rw [composes] at one
    have := run_pays (toPairLate G.W.kem (G.n ^ 2) j i₀) (a := isDec i₀) (c := fun _ => true) (Inv := fun _ => True) (Φ := fun _ => 0) (n₀ := 0)
      (fun _ => ⟨trivial, le_rfl⟩) (fun x ⟨_, _, _, _⟩ m _ => ?_) (fun _ _ _ => trivial) one y
    · simpa using this
    · cases x <;> simp only [toPairLate]
      · split_ifs
        · exact ⟨trivial, by omega⟩
        · exact ⟨Nat.zero_le _, fun _ => ⟨trivial, by simp⟩⟩
      · split_ifs <;> first | exact ⟨trivial, by omega⟩ | exact fun _ _ => ⟨trivial, by omega⟩ |
          exact ⟨Nat.zero_le _, fun _ _ _ => ⟨trivial, by simp⟩⟩
      · split_ifs with a b
        · exact ⟨trivial, by omega⟩
        · exact ⟨by simp [isDec, b], fun _ => ⟨trivial, by simp [isDec, b]⟩⟩
        · exact ⟨Nat.zero_le _, fun _ => ⟨trivial, by simp [isDec, b]⟩⟩
  · refine Law.spends_map.2 ?_
    show Law.Spends _ ((alone (serve C' ld r x s.1)).serve ((toKem T c C' ld).inner Nothing) s.2) _ _
    have e := alone_serve (toKem T c C' ld) (serve C' ld r x s.1) s.2
    have u := spends_and ((pays s.1.run).serve (d := 0) (N := false.toNat + pending i₀ s.1.insts + m) (dec_step (C' := C') (ld := ld) (r := r) i₀ x s.1 m) h
      (by simp)) (serve_tied keeps star x s.1 s.2 h)
    exact (e ▸ u :).imp fun w _ ⟨⟨_, u, _, l⟩, v⟩ => ⟨v, u.trans (by omega)⟩
theorem decaps [Caps] : Decaps := fun G T c C' ld r j i A y => by
  show Law.Calls _ ((toPairLate G.W.kem (G.n ^ 2) j i).run ((toKem T c C' ld).run (((Moves.toStill T).comp (upper C' ld T r)).run A)) y) _
  rw [composes]
  exact late_still c j i _ y
end Rime.Estimates.Repair.LateKeys

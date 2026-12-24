import Rime.BoundSessions.Proof.Agreement.KeyKemFresh
import Rime.BoundSessions.Proof.KeyGeneration.KemTop
open Common.Hop
namespace Rime.BoundSessions.Agreement.Keygen
export Rime.Keygen (Box')
end Rime.BoundSessions.Agreement.Keygen
namespace Rime.BoundSessions.Agreement.Keygen
export Rime.BoundSessions.Keygen (Below Caller Low W serve start step)
end Rime.BoundSessions.Agreement.Keygen
namespace Rime.BoundSessions.Agreement.Keygen.Kem
export Rime.Keygen.Kem (Cpl Cpl.joint Cpl.same Ring beneath comp_closed fixed_via lifted on_mix pairHost pairing_eq serve_side table)
end Rime.BoundSessions.Agreement.Keygen.Kem
namespace Rime.BoundSessions.Agreement.Keygen.Kem
export Rime.BoundSessions.Keygen.Kem (Agree Tracks Whole agree_step byTable count_below encDraw fixed_table kemMix kem_mix swap_ideal swap_real withKem)
end Rime.BoundSessions.Agreement.Keygen.Kem
noncomputable section
namespace Rime.BoundSessions.Agreement.Keygen.Kem
open Classical Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} (C' : PieceSet G) (ld : Party G)
theorem mid_pairing (n : ∀ x, Countable (T.A x)) (real : Bool) (c : Event) (B : Caller T) : (mid C' ld (encDraw real) c).chance B =
    (pairing (Fin G.W.qRun) G.W.kem (G.n ^ 2) fun _ => real).chance ((toKem T c C' ld).run B) := by
  have := count_below n
  have : ∀ z : (toKem T c C' ld).Z, Countable ((toKem T c C' ld).V z) := this
  rw [pairing_eq, comp_closed, mid, on_mix (table _ Dig) (fun x z => kemMix x z <$> call z) kem_mix]
  let Rel (s : Box' T × (Fin G.W.qRun → Dig)) (t : Box' T × Ring G) := s = (t.1, t.2.1) ∧ (t.1.lost ∨ Tracks t.1 t.2)
  have pin {α : Type} (g : Whole T) (x) (p : Low T α) : fixed g (p.via fun z => kemMix x z <$> call z) = fixed (withKem g x) p :=
    fixed_via g _ (fun _ => rfl) p
  have start (x : Fin G.W.qRun → Dig) (y : Key × Dig × Mat) : Tracks (T := T) ⟨y.1, y.2.1, y.2.2, none, [], fun _ => none, [], none, [], none,
      fun _ => none, none, none, fun _ _ => none, [], [], [], none, none, none, none, none, fun _ => none, [], [], [], none,
      fun _ => T.empty, [], false, false⟩ (x, [], []) := ⟨nofun, nofun, nofun, Nat.zero_le _, nofun⟩
  have step (g : Whole T) (x) (s : Box' T) (t : Ring G) (i : s.lost ∨ Tracks s t) :=
    Cpl.joint (agree_step C' ld (real := real) (g := g) s x t i).1 (fun r => (r.1, r.2, t.1)) (agree_step C' ld s x t i).2
  have last (g : Whole T) (o) (s : Box' T) (t : Ring G) : fixed g ((boxLast c o s).via fun z => kemMix t.1 z <$> call z) =
      fixed g (((toKem T c C' ld).last o s).serve (beneath (Below T) (pairHost G.W.kem (G.n ^ 2) real)) t >>= fun r => lifted (pure r.1)) := by
    rw [pin, ← fixed_table, last_via (ρ := byTable (withKem g t.1)) (ρ' := byTable g) (fun _ => rfl), fixed_table]
    erw [serve_side]
    rw [bind_map_left]; exact congrArg _ (bind_pure _).symm
  refine le_antisymm (on_le _ (fun _ => Rel) (fun g F F' u => ?_) (fun g x s t F F' r u => ?_) (fun g a s t r => ?_) B)
    (on_le _ (fun _ t s => Rel s t) (fun g F F' u => ?_) (fun g x t s F F' r u => ?_) (fun g a t s r => ?_) B)
  · exact Cpl.same (Rel := fun a b => Rel a.2 b.2) _ (fun x => .same _ fun y => .pure ⟨rfl, .inr (start x y)⟩) _ _ fun a b e => u () _ _ e
  · obtain ⟨rfl, i⟩ := r
    erw [fixed_map, fixed_map, pin, avg_map _ _ F']
    exact (step g x t.1 t.2 i).1 _ _ fun a b e => e.1 ▸ u _ _ _ ⟨by rw [e.2.1], e.2.2⟩
  · obtain ⟨rfl, -⟩ := r; exact (congrArg (· true) (last g a t.1 t.2)).le
  · exact Cpl.same (Rel := fun b a => Rel a.2 b.2) _ (fun x => .same _ fun y => .pure ⟨rfl, .inr (start x y)⟩) _ _ fun a b e => u () _ _ e
  · obtain ⟨rfl, i⟩ := r
    erw [fixed_map, fixed_map, pin, avg_map _ _ F]
    exact (step g x t.1 t.2 i).2 _ _ fun b a e => e.1 ▸ u _ _ _ ⟨by rw [e.2.1], e.2.2⟩
  · obtain ⟨rfl, -⟩ := r; exact (congrArg (· true) (last g a t.1 t.2)).ge
end Rime.BoundSessions.Agreement.Keygen.Kem
namespace Rime.BoundSessions.Agreement.Keygen
open Rime.BoundSessions.Agreement.Keygen.Kem
theorem kems (tl : Tools) : Kems @toKem := fun G T c C' ld _ B _ _ fit _ _ => by
  have real := (boxed_mid C' ld (.inl rfl) fit.count c B).le.trans ((mid_le C' ld swap_real c B).trans (mid_pairing C' ld fit.count true c B).le)
  have ideal := (mid_pairing C' ld fit.count false c B).ge.trans ((mid_le C' ld swap_ideal c B).trans (boxed_mid C' ld (.inr rfl) fit.count c B).ge)
  have := tl.pairs G.W.kem (Fin G.W.qRun) (G.n ^ 2) ((toKem T c C' ld).run B)
  exact real.trans (this.trans (add_le_add ideal le_rfl))
end Rime.BoundSessions.Agreement.Keygen

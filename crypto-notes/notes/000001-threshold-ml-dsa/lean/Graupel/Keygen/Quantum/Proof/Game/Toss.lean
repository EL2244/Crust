import Graupel.Keygen.Quantum.Proof.Game.Tables
/-! # The real tosses over the tables -/
set_option maxRecDepth 8000
set_option exponentiation.threshold 600
noncomputable section
namespace Graupel.Keygen.Quantum.Game
open Classical Function Common MoulinUnaided MoulinUnaided.EngineWire
open Moulin.Engine (Setup)
open MoulinUnaided.EngineWire.Tosses
variable {G : Setup} {Γ : Suite G} {Q β : Type} {R : Q → Type}

/-- The state of the tosses with the table c, where each commitment has an opening and no toss is settled. -/
def fitted {P : Plan} (z : Tosses.State P) (c : P.S × P.Id × P.Rnd → Option (P.Fp × P.W)) : Tosses.State P :=
  ⟨c, z.toss, z.crs, fun p => (z.vowed p).map fun y => (y.1, some (y.2.getD default)), z.opened, fun _ => none⟩
abbrev fromTables (h : Tosses.Hash Γ.plan) (t : Com Γ × Parts.Known Γ.tables) :
    Prog Q R (Tosses.Hash.Ans Γ.plan h × Com Γ × Parts.Known Γ.tables) := tabled (.inr (.inl h)) t
abbrev fromParts (c : Parts.Call Γ.tables) (t : Parts.Known Γ.tables) : Prog Q R (c.Ans × Parts.Known Γ.tables) := sample (Parts.byParts c t)
section
variable {γ δ : Type}
theorem draw_pure (a : γ) (k : γ → Prog Q R β) : (k a).Same (.draw (.pure a) k) := .of_alike (Alike.sure a k).symm
theorem draw_map (μ : PMF γ) (g : γ → δ) (k : δ → Prog Q R β) : (Prog.draw μ fun a => k (g a)).Same (.draw (μ.map g) k) :=
  .of_alike (.map μ g fun _ _ => .refl _)
theorem draw_bind (μ : PMF γ) (g : γ → PMF δ) (k : δ → Prog Q R β) : (Prog.draw μ fun a => .draw (g a) k).Same (.draw (μ.bind g) k) :=
  .of_alike (Alike.split μ g k).symm
theorem draw_right (μ : PMF γ) {k k' : γ → Prog Q R β} (e : ∀ a, (k a).Same (k' a)) : (Prog.draw μ k).Same (.draw μ k') :=
  Prog.Same.sample_right μ fun a _ => e a
end
theorem map_update {A B B' : Type} {i : DecidableEq A} (g : B → B') (v : A → B) (a : A) (b : B) :
    (fun p => g (update v a b p)) = update (fun p => g (v p)) a (g b) := funext fun p => apply_update (fun _ => g) v a b p
theorem total_same (s k r) (l : List Γ.plan.Id) (m) (z : Tosses.State Γ.plan) (c t) {γ : Type}
    (f : Option Γ.plan.M → Com Γ → Parts.Known Γ.tables → Prog Q R γ) :
    ((Lifted.total call s k r l m).serve fromTables (c, t) >>= fun y => f y.1 y.2.1 y.2.2).Same
      (sample (Tosses.total s k r l m (fitted z c)) >>= fun y => f y.1 y.2.com t) ∧
    ∀ y ∈ (Tosses.total s k r l m (fitted z c)).support, y.2 = fitted z y.2.com := by
  induction l generalizing m c with
  | nil => exact ⟨draw_pure (some m, fitted z c) fun y => f y.1 y.2.com t, fun y hy => by rw [(PMF.mem_support_pure_iff ..).1 hy]; rfl⟩
  | cons j l ih =>
    rw [Tosses.total, Tosses.hash, PMF.bind_map]
    refine ⟨.trans ?_ (draw_bind _ _ _), fun y hy => ?_⟩
    · rw [Lifted.total, serve_seq, LawfulMonad.bind_assoc]
      refine draw_right (value (unif _) c (s, j, r j)) fun y => ?_
      by_cases e : y.1.1 = (Γ.plan.list s k j).1
      · refine .trans (.of_eq ?_) (.trans (ih (m + Γ.plan.enc.symm ((Γ.plan.list s k j).2 - y.1.2)) y.2).1 (.of_eq ?_))
        · exact congrArg (fun p => Prog.serve fromTables p (y.2, t) >>= fun y => f y.1 y.2.1 y.2.2) (if_pos e)
        · exact congrArg (fun p => sample p >>= fun y : _ × Tosses.State Γ.plan => f y.1 y.2.com t) (if_pos e).symm
      · refine .trans (.of_eq ?_) (.trans (draw_pure (none, fitted z y.2) fun y => f y.1 y.2.com t) (.of_eq ?_))
        · refine Eq.trans (congrArg (fun p => Prog.serve fromTables p (y.2, t) >>= fun y => f y.1 y.2.1 y.2.2) (if_neg e)) ?_; rfl
        · exact congrArg (fun p => sample p >>= fun y : _ × Tosses.State Γ.plan => f y.1 y.2.com t) (if_neg e).symm
    · obtain ⟨x, -, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
      dsimp only [comp] at hy
      split at hy
      exacts [(ih _ x.2).2 y hy, by rw [(PMF.mem_support_pure_iff ..).1 hy]; rfl]
theorem expand_eq (s m) (c : Com Γ) (t) : (Lifted.expand call s m).serve (fromTables (R := R)) (c, t) =
    (fun y => (y.1, c, y.2)) <$> (Tosses.reading (P := Γ.plan) _ _ s m).serve fromParts t := by
  unfold Lifted.expand Tosses.reading
  split <;> rfl
theorem toss_same (x : Tosses.Call Γ.plan) (z c t) :
    ((fun r => (r.1.1, fitted r.1.2 r.2.1, r.2.2)) <$> (Lifted.real x z).serve (fromTables (R := R)) (c, t)).Same
      ((fun r => (r.1.1, r.1.2, r.2)) <$> (Tosses.steps _ _ true x (fitted z c)).serve fromParts t) := by
  rcases x with (⟨s, j, r⟩ | _ | _) | ⟨s, j⟩ | ⟨s, j, k⟩ | ⟨s, k, r⟩
  · refine .trans ?_ (draw_map (value (unif _) c (s, j, r)) _ _); exact .refl _
  · exact .refl _
  · exact .refl _
  · rw [Lifted.real, Tosses.steps, Tosses.host, show (fitted z c).vowed (s, j) = (z.vowed (s, j)).map _ from rfl]
    rcases z.vowed (s, j) with _ | y
    swap; · refine .trans ?_ (draw_pure (y.1, fitted z c) _); exact .refl _
    dsimp only [Option.map]
    rw [if_pos (.inl rfl), Tosses.vow]
    refine .trans ?_ (draw_bind _ _ _)
    refine draw_right _ fun x => .trans ?_ (draw_bind _ _ _)
    refine draw_right _ fun r => .trans ?_ (draw_map _ _ _)
    refine .trans (.of_eq ?_) (draw_map (value (unif _) c (s, j, r)) _ _)
    refine congrArg (Prog.draw _) (funext fun y => congrArg (fun u => Prog.ret ((y.1.1, y.1.2 + Γ.plan.enc x), u, t)) ?_)
    exact congrArg (fun v => Tosses.State.mk y.2 z.toss z.crs v z.opened fun _ => none) (map_update _ _ _ _)
  · rw [Lifted.real, Tosses.steps, show (fitted z c).vowed (s, j) = (z.vowed (s, j)).map _ from rfl]
    rcases z.vowed (s, j) with _ | ⟨y, _ | r⟩ <;> exact .refl _
  · rw [Lifted.real, Tosses.steps, serve_seq, serve_seq, _root_.map_bind, _root_.map_bind, serve_sample, bind_map_left]
    obtain ⟨a, b⟩ := total_same (R := R) s k r ((Γ.plan.who s).sort (· ≤ ·)) 0 z c t fun m c t =>
      (fun r => (r.1.1, fitted r.1.2 r.2.1, r.2.2)) <$> ((·, z) <$> m.elim (pure none) (Lifted.expand call s)).serve (fromTables (R := R)) (c, t)
    refine a.trans (Prog.Same.sample_right _ fun y hy => .of_eq ?_)
    obtain ⟨m, w⟩ := y
    obtain ⟨c', rfl⟩ : ∃ c', w = fitted z c' := ⟨_, b _ hy⟩
    rcases m with _ | m
    · rfl
    · show _ <$> Prog.serve _ (_ <$> Lifted.expand call s m) (c', t) = _ <$> Prog.serve _ (_ <$> Tosses.reading _ _ s m) t
      rw [serve_map, serve_map, expand_eq]
      simp only [Functor.map_map]
end Graupel.Keygen.Quantum.Game

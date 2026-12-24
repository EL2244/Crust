import Refine.Nunatak.Proof.JoinedPublic.Count
import Refine.Nunatak.Proof.Keygen.Linked.Defs
/-! # On one table, the game on the public calls is the game on advance -/
noncomputable section
namespace Refine.Nunatak.Joined.Public
open Aeneas Aeneas.Std Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function
open _root_.Nunatak.Whole (corrupt)
open Refine.Nunatak.Keygen.Game (Twin)
open Refine.Nunatak.Keygen.Linked (Identity Memo Inv Matched twin_refl twin_map twin_nest)
open Refine.Nunatak.Wire (world)
open Refine.Nunatak.Code (Output)

variable {B : Keygen.Hashes} {C : Keygen.Linked.Outside B} {D : Whole.Outside} {T : Keygen.Game.Tables B × Whole.Tables} {c : Party}
  {keys : Identity}
theorem kept_eq {w N v} (I : Inv C T.1 c w N v) (k i) : kept w.plain k i = kept v k i := by
  have e (u : Keygen.Game.World B) : kept u k i = ((u.runs[k]?).map (·.phase)).bind fun ph =>
      match ph i with | .kept y => some y | _ => none := by
    unfold kept
    cases u.runs[k]? <;> rfl
  rw [e, e, I.phase k]
/-- A host that passes the calls on runs to runs, and keeps more state that deliveries and starts do not change. -/
theorem strip_beside {τ : Type} (shut) (φ : Run B → τ → τ) (same : ∀ k i a b t, φ (.deliver k i a b) t = t) (m : Run B) (N v) (t : τ) :
    (strip c keys m N).serve (fun m (s : Keygen.Game.World B × τ) => (fun r => (r.1, r.2, φ m s.2)) <$>
      Joined.runs C.toOutside T c shut m s.1) (v, t) =
    (fun r => (r.1, r.2, φ m t)) <$> (strip c keys m N).serve (Joined.runs C.toOutside T c shut) v := by
  cases m with
  | start ρ => simp only [strip, serve_seq, serve_call, serve_pure, map_bind, bind_map_left, map_pure]
  | deliver k i bad honest =>
    simp only [strip]
    split
    · rw [same k i bad honest]; rfl
    split
    · rw [same k i bad honest]; rfl
    · simp only [serve_map, serve_call, Functor.map_map, same]
  | oracle z => simp only [strip, serve_map, serve_call, Functor.map_map]
  | opens k => simp only [strip, serve_map, serve_call, Functor.map_map]
variable (S : ∀ m, Matched C T.1 (Classical.arbitrary (Prf B)) c keys m)
include S
theorem step_runs (shut) (m : Run B) (w N v) (I : Inv C T.1 c w N v) :
    Twin (fun a b => a.1 = b.1.1 ∧ Inv C T.1 c a.2 b.1.2 b.2) (runs C T c keys shut m w)
      ((strip c keys m N).serve (Joined.runs C.toOutside T c shut) v) := by
  cases m with
  | start ρ => exact S (.start ρ) w N v I
  | deliver k i bad honest =>
    have := S (.deliver k i bad honest) w N v I
    simp only [strip, Keygen.Linked.strip] at this ⊢
    split
    · rename_i e; simp only [e] at this; exact this
    rename_i n e
    simp only [e] at this
    split
    · rename_i l; rw [if_pos l] at this; exact this
    · rename_i l; rw [if_neg l] at this; exact this
  | oracle z => exact .ret ⟨rfl, I⟩
  | opens k =>
    refine .ret ⟨?_, I⟩
    funext i
    dsimp only
    rw [kept_eq I]
/-- **On one table the two games end alike.** -/
theorem twin_game (strong : Bool) (A : Adversary B) :
    Twin (· = ·) (game C D T c keys strong A) (Joined.game C.toOutside D T c strong (stripped c keys A)) := by
  unfold game Joined.game
  have first := twin_nest (I := fun (w : _ × List ℕ) N (v : _ × List ℕ) => Inv C T.1 c w.1 N v.1 ∧ w.2 = v.2)
    (g := fun m s => (fun r => (r.1, r.2, m.opened ++ s.2)) <$> runs C T c keys (fun _ => False) m s.1) (s := strip c keys)
    (h := fun m s => (fun r => (r.1, r.2, m.opened ++ s.2)) <$> Joined.runs C.toOutside T c (fun _ => False) m s.1)
    (fun m w N v i => by
      obtain ⟨v, t⟩ := v
      rw [strip_beside (fun _ => False) (fun m t => m.opened ++ t) (fun _ _ _ _ _ => rfl)]
      exact twin_map (step_runs S _ m w.1 N v i.1) fun a b r => ⟨r.1, r.2, congrArg _ i.2⟩)
    A.first (w := (⟨[], false⟩, [])) (N := []) (v := (⟨[], false⟩, [])) ⟨Inv.start, rfl⟩
  erw [serve_map, bind_map_left]
  refine first.bind ?_
  rintro ⟨⟨k, x⟩, w, op⟩ ⟨⟨⟨k', x'⟩, N⟩, v, op'⟩ ⟨e, I, e'⟩
  cases e
  dsimp only at I e' ⊢
  subst e'
  have broke {w N v} (I : Inv C T.1 c w N v) : (w.broke = true) = (v.broke = true) := by rw [I.1, I.2.1]
  split
  · exact .ret (broke I)
  rw [kept_eq I, kept_eq I]
  have alone (y : nunatak.keygen.Share) (key) : Twin (· = ·) (do
      let (o, w) ← (A.rest x key false).serve (fun | .inl m, w => runs C T c keys (· = k) m w | .inr m, w => pure (lonely T m, w)) w
      pure (w.broke = true ∨ mldsa.verify.verify_internal .MlDsa65 y.pk.deref o.msg o.sig ≠ .ok false) : world.Prog Prop) (do
      let (o, w) ← ((stripped c keys A).rest (x, N) key false).serve
        (fun | .inl m, w => Joined.runs C.toOutside T c (· = k) m w | .inr m, w => pure (lonely T m, w)) v
      pure (w.broke = true ∨ mldsa.verify.verify_internal .MlDsa65 y.pk.deref o.msg o.sig ≠ .ok false)) := by
    erw [rest_eq, serve_map, bind_map_left]
    refine (twin_nest (I := Inv C T.1 c) (fun m w N v i => ?_) _ I).bind fun a b r => .ret (by rw [r.1, broke r.2])
    rcases m with m | m
    · rw [wrap, serve_via]
      simp only [serve_call]
      exact step_runs S _ m w N v i
    · exact .ret ⟨rfl, i⟩
  rcases kept v k (c + 1) with _ | y <;> rcases kept v k (c + 2) with _ | y' <;> dsimp only
  · exact .ret (broke I)
  · rcases Batch.the (Names y') with _ | key
    exacts [.ret rfl, alone y' key]
  · rcases Batch.the (Names y) with _ | key
    exacts [.ret rfl, alone y key]
  rcases Batch.the (OneKey c y y') with _ | K
  · exact .ret rfl
  dsimp only
  erw [rest_eq, serve_map, bind_map_left]
  refine (twin_nest (I := fun (w : _ × Code.State) N (v : _ × Code.State) => Inv C T.1 c w.1 N v.1 ∧ w.2 = v.2)
    (fun m w N v i => ?_) _ ⟨I, rfl⟩).bind fun a b r => .ret (by rw [r.1, broke r.2.1, r.2.2])
  obtain ⟨v, t⟩ := v
  rcases m with m | m
  · rw [wrap, serve_via]
    simp only [serve_call]
    rw [strip_beside (· = k) (fun _ t => t) (fun _ _ _ _ _ => rfl)]
    exact twin_map (step_runs S _ m w.1 N v i.1) fun a b r => ⟨r.1, r.2, i.2⟩
  · rw [wrap, serve_map, serve_call]
    dsimp only
    rw [Functor.map_map, show w.2 = t from i.2]
    exact twin_map (twin_refl _) fun a b r => r ▸ ⟨rfl, i.1, rfl⟩

end Refine.Nunatak.Joined.Public

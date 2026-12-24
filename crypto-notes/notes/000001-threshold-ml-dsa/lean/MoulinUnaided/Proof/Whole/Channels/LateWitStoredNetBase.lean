import MoulinUnaided.Proof.Whole.Channels.LateFullLaw
import MoulinUnaided.Proof.Whole.Channels.LateWitDig
open Moulin.Engine MoulinUnaided.Whole.BaseView
noncomputable section
namespace MoulinUnaided.Engine.Witness.Walk
open Classical Finset MoulinUnaided.Whole.LatticeCommit MoulinUnaided.Whole.DigestLayer
open _root_.Common (ofCoins Two)
variable {G : Setup} {F : Face G} {α It Pad Share Long : Type} [Fintype Pad] [Nonempty Pad] [Fintype Share] [Nonempty Share]
  [Fintype Long] [Nonempty Long] {W : Keyed F α} {ρ : Rules G} {OK : (z : W.K.Z) → W.K.V z} {OG : Point G → Val G}
  {A : Codes G It Pad Share Long} {S : Side F It Pad Share Long W.K.σ} {nb : ℕ} {view : W.K.σ → Sighted G It}
  {s : Crs G} {K : ComKeys G} {u u' : Notes G} {w w' : World G} {z z' : W.K.σ} {b b' : Whole.DigestLayer.Book G It}

theorem moves_base {y : F.Q} {r} (hy : F.outer y) (h : Walk OK (W.K.answer y z) (r, z')) :
    Moves (W.on (pure 0)) OK ρ s (.base y) w z (some r) w z' := by
  unfold Moves
  rw [answer, if_pos hy]
  exact Under.cmap _ (Under.call h)
variable (S view) in
def Views : Prop := F.outer S.look ∧ ∀ z, ∃ r, W.K.answer S.look z = pure (r, z) ∧ S.seen r = view z
theorem does_sees (hl : Views S view) :
    Does ρ OK OG (stack W S).look (st s K u w z) (sees W view (st s K u w z)) (st s K u w z) := by
  obtain ⟨r, hr, e⟩ := hl.2 z
  have a : Does ρ OK OG (stack W S).look (st s K u w z) ⟨seenOf w, (S.seen r).1, (S.seen r).2⟩ (st s K u w z) :=
    (does (x := .look) (y := (seenOf w, [])) (acts_move nofun nofun nofun (Under.pure _))).cbind
      ((does (x := .base S.look) (y := (some r, [])) (acts_move nofun nofun nofun (moves_base hl.1 (hr ▸ Walk.pure _)))).cbind (.pure _))
  rw [e] at a
  exact a
theorem below_at (hl : Views S view) (N : Piece) {x a y o done}
    (ha : b.aim A (stack W S) (sees W view (st s K u w z)) x = some a)
    (hd : b.deed A (stack W S) nb (sees W view (st s K u w z)) 0 x = some y)
    (h : Does ρ OK OG ((stack W S).act y) (st s K u w z) o (st s K u' w' z'))
    (hn : b.note A (stack W S) (sees W view (st s K u w z)) (sees W view (st s K u' w' z')) o N x = (done, b')) :
    Whole.Pairwise.Path.Below (Λ := game A nb (W.whole sidOf ρ) (stack W S)) (mid OK OG) (net A (stack W S)) x a ()
      (b, st s K u w z) (o, b') done () (b', st s K u' w' z') := by
  have l := does_sees (ρ := ρ) (OK := OK) (OG := OG) (s := s) (K := K) (u := u) (w := w) (z := z) hl
  have l' := does_sees (ρ := ρ) (OK := OK) (OG := OG) (s := s) (K := K) (u := u') (w := w') (z := z') hl
  generalize sees W view (st s K u w z) = v at ha hd hn l
  generalize sees W view (st s K u' w' z') = v' at hn l'
  refine ⟨ha ▸ Under.cmap (a := (b, v)) _ (Under.call (Walk.map (fun r : (_ × Whole.DigestLayer.Book G It) × St W => (r.1.1, r.1.2, r.2))
    (Under.cmap (fun v => ((b, v), b)) l))), Under.cmap (a := ((o, b'), done)) _ (Under.call
      (Walk.map (fun r : (_ × Whole.DigestLayer.Book G It) × St W => (r.1.1, r.1.2, r.2)) (a := ((((o, b'), done), b'), _)) (l.cbind ?_)))⟩
  erw [hd]
  refine h.cbind ?_
  refine l'.cbind ?_
  refine (Under.unif N).cbind ?_
  show Under _ _ (ofCoins (pure (((o, (b.note A (stack W S) v v' o N x).2), (b.note A (stack W S) v v' o N x).1),
    (b.note A (stack W S) v v' o N x).2))) _ _ _
  rw [hn]
  exact .pure _
theorem does_later {y : Later G It} {r} (hy : F.outer (S.step y)) (h : Walk OK (W.K.answer (S.step y) z) (r, z')) :
    Does ρ OK OG (Whole.BaseView.later W S y) (st s K u w z) ((S.shown y r).map (.inr ∘ .inr)) (st s K u w z') :=
  (does (x := .base (S.step y)) (y := (some r, [])) (acts_move nofun nofun nofun (moves_base hy h))).cmap _
end MoulinUnaided.Engine.Witness.Walk

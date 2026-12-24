import MoulinUnaided.Proof.Whole.Channels.LateWitCom
import MoulinUnaided.Proof.Whole.Channels.LateWitKeyed
import MoulinUnaided.Whole.ProtocolBaseView
open Moulin.Engine MoulinUnaided.Whole.BaseView
noncomputable section
namespace MoulinUnaided.Engine.Witness.Walk
open Classical Finset MoulinUnaided.Whole.LatticeCommit MoulinUnaided.Whole.DigestLayer
open _root_.Common (ofCoins Two)
variable {G : Setup} {F : Face G} {α It Pad Share Long : Type} [Fintype Pad] [Nonempty Pad] [Fintype Share] [Nonempty Share]
  [Fintype Long] [Nonempty Long] {W : Keyed F α} {ρ : Rules G} {OK : (z : W.K.Z) → W.K.V z} {OG : Point G → Val G}
  {A : Codes G It Pad Share Long} {S : Side F It Pad Share Long W.K.σ} {nb : ℕ}
  {s : Crs G} {K : ComKeys G} {u u' : Notes G} {w w' : World G} {z z' : W.K.σ} {b b' : Whole.DigestLayer.Book G It}

abbrev st (s : Crs G) (K : ComKeys G) (u : Notes G) (w : World G) (z : W.K.σ) : St W := (((s, K), u, w, z), ())
variable (S OK) in
def Looks : Prop := F.outer S.look ∧ ∀ z, ∃ v, Walk OK (W.K.answer S.look z) (v, z)
abbrev Does (ρ : Rules G) (OK OG) {β : Type} (p : Below F β) := Under (mid (W := W) OK OG) (W.whole sidOf ρ).host (ofCoins p)
theorem does {x y} (h : Acts sidOf W ρ OK OG s K (.move x) u w z y u' w' z') :
    Does ρ OK OG (Whole.BaseView.move x) (st s K u w z) y (st s K u' w' z') := Under.call h
theorem does_look (hl : Looks OK S) : ∃ v : View G It, v.runs = seenOf w ∧
    Does ρ OK OG (stack W S).look (st s K u w z) v (st s K u w z) := by
  obtain ⟨v, hv⟩ := hl.2 z
  have a : Moves (W.on (pure 0)) OK ρ s (.base S.look) w z (some v) w z := by
    unfold Moves
    rw [answer, if_pos hl.1]
    exact Under.cmap _ (Under.call hv)
  exact ⟨_, rfl, (does (x := .look) (y := (seenOf w, [])) (acts_move nofun nofun nofun (Under.pure _))).cbind ((does (x := .base S.look) (y := (some v, [])) (acts_move nofun nofun nofun a)).cbind (.pure _))⟩
theorem below (hl : Looks OK S) {x a y o done} (ha : ∀ v : View G It, v.runs = seenOf w → b.aim A (stack W S) v x = some a)
    (hd : ∀ v : View G It, v.runs = seenOf w → b.deed A (stack W S) nb v 0 x = some y)
    (h : Does ρ OK OG ((stack W S).act y) (st s K u w z) o (st s K u' w' z'))
    (hn : ∀ v v' : View G It, v.runs = seenOf w → v'.runs = seenOf w' → b.note A (stack W S) v v' o 0 x = (done, b')) :
    Whole.Pairwise.Path.Below (Λ := game A nb (W.whole sidOf ρ) (stack W S)) (mid OK OG) (net A (stack W S)) x a ()
      (b, st s K u w z) (o, b') done () (b', st s K u' w' z') := by
  obtain ⟨v, e, l⟩ := does_look (ρ := ρ) (OG := OG) (s := s) (K := K) (u := u) (w := w) (z := z) hl
  obtain ⟨v', e', l'⟩ := does_look (ρ := ρ) (OG := OG) (s := s) (K := K) (u := u') (w := w') (z := z') hl
  refine ⟨ha v e ▸ Under.cmap (a := (b, v)) _ (Under.call (Walk.map (fun r : (_ × Whole.DigestLayer.Book G It) × St W => (r.1.1, r.1.2, r.2))
    (Under.cmap (fun v => ((b, v), b)) l))), Under.cmap (a := ((o, b'), done)) _ (Under.call
      (Walk.map (fun r : (_ × Whole.DigestLayer.Book G It) × St W => (r.1.1, r.1.2, r.2)) (a := ((((o, b'), done), b'), _)) (l.cbind ?_)))⟩
  erw [hd v e]
  refine h.cbind ?_
  refine l'.cbind ?_
  refine (Under.unif (0 : Piece)).cbind ?_
  have := hn v v' e e'
  show Under _ _ (ofCoins (pure (((o, (b.note A (stack W S) v v' o 0 x).2), (b.note A (stack W S) v v' o 0 x).1),
    (b.note A (stack W S) v v' o 0 x).2))) _ _ _
  rw [this]
  exact .pure _
end MoulinUnaided.Engine.Witness.Walk

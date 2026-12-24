import MoulinUnaided.Proof.Whole.Committees.PathGateCom
import MoulinUnaided.Proof.Whole.Committees.PathGateKey
import MoulinUnaided.Proof.Whole.Committees.Stay
import MoulinUnaided.Proof.Whole.Flat.FullHost
open Common MoulinUnaided.Engine.Shared MoulinUnaided.Engine.Witness MoulinUnaided.Whole.CrsLayer MoulinUnaided.Whole.CrsLayer.Any MoulinUnaided.Whole.LatticeCommit MoulinUnaided.Whole.Pairwise.OnHosts
noncomputable section
namespace MoulinUnaided.Whole.ProtocolView.Path.Flat
open Classical Finset MoulinUnaided.Engine.Witness.Walk MoulinUnaided.Whole.DigestLayer
open MoulinUnaided.Whole.LatticeCommit (ComKeys Bits Reply)
open MoulinUnaided.Whole.BaseView (Side)
open Common (ofCoins Two)
open Common (Nothing)
open MoulinUnaided.Whole.SeedLayer (Taking)
open MoulinUnaided.Whole.CrsLayer (upper Block Cell2 Tell)
variable {G : Moulin.Engine.Setup} {F : Moulin.Engine.Face G} {α β : Type} {τ : Unplaced.Tests} {V : Taking F α} {name : Moulin.Engine.Digest G → Moulin.Engine.Piece} {gate : ℕ → ℕ}
  {ρ : Moulin.Engine.Rules G} (OK : (z : V.Z) → V.V z) (OG : Moulin.Engine.Point G → Moulin.Engine.Val G) (c₀ : Block) {u u' : CrsLayer.Book G (ComKeys G)} {w w' : Moulin.Engine.World G}
  {z z' : V.σ}

variable (τ name gate ρ) in
def Acts (x : Moulin.Engine.Act (upper F)) (u : CrsLayer.Book G (ComKeys G)) (w : Moulin.Engine.World G) (z : V.σ) (y : Reply x) (u' : CrsLayer.Book G (ComKeys G))
    (w' : Moulin.Engine.World G) (z' : V.σ) : Prop := Walk (mid OK OG c₀) ((Any.entire τ.1 name gate τ.2.1 τ.2.2 V ρ).host x (st ∅ u w z)) (y, st ∅ u' w' z')
variable {OK OG c₀}
theorem acts {x y} (h : Tells ∅ ρ OK OG c₀ (Any.layer τ.1 name gate τ.2.1 τ.2.2 ρ.nb CrsLayer.pledges x u) (ground ∅ w z) (y, u') (ground ∅ w' z')) :
    Acts τ name gate ρ OK OG c₀ x u w z y u' w' z' := of_raise ((Unplaced.host_eq τ V name gate ρ x _).symm ▸ Walk.map _ h)
theorem acts_start {j r y} (o : Fin 4 → Moulin.Engine.Piece × Bits) (hj : j ∈ G.on r \ G.C) (hn : u.notes.made.length < ρ.nb)
    (hl : (Moulin.Engine.honest (G.on r)).head? = some j → u.leads < G.R) (ha : τ.1 → τ.2.2 r)
    (h : Walk.Moves V OK ρ (c₀.str c₀) (.start j ⟨.make r⟩) w z (some y) w' z) : let l := listing (c₀.keys false j) o
    ∃ u', Acts τ name gate ρ OK OG c₀ (.move (.start j ⟨.make r⟩)) u w z (some y, l) u' w' z ∧ u'.notes = { u.notes with
      made := (w.runs.length, l) :: u.notes.made, kept := .ofFn (fun e => ((w.runs.length, e), o e)) ++ u.notes.kept } ∧
      u'.rings = (w.runs.length, ring c₀) :: u.rings := by
  obtain ⟨h1, h2⟩ := mem_sdiff.1 hj
  refine ⟨?_, acts ?_, ?_⟩
  swap
  · simp only [Any.layer, source, if_pos ha]
    erw [if_neg (not_or.2 ⟨h2, not_or.2 ⟨hn.not_ge, fun q => (hl q.1.1).not_ge q.2⟩⟩)]
    refine tell_look.bind (Under.bind (a := some y) (s' := ground ∅ w' z) (Under.call
      ((Walk.call (O := low OK OG c₀) (.inr (.inr none))).bind (stepped trivial h))) (tell_ring.bind (tell_ring.bind ((Under.sample
        (b := fun e => ((o e).1, com (c₀.keys false j) (LatticeCommit.digits (o e).1.val) (o e).2, (o e).2))
        ((PMF.mem_support_map_iff _ _ _).2 ⟨o, PMF.mem_support_uniformOfFintype o, by simp only [ite_self]⟩)).bind ?_))))
    have e : (List.ofFn fun e => ((o e).1, com (c₀.keys false j) (LatticeCommit.digits (o e).1.val) (o e).2, (o e).2)).flatMap (·.2.1.list) =
        listing (c₀.keys false j) o := by
      simp only [listing, List.ofFn_succ, List.ofFn_zero, List.flatMap_cons, List.flatMap_nil]
    simp only [e, looks, List.length_map, own_both (t := ⟨.make r⟩) h1 h1]
    exact .pure _
  · exact ⟨rfl, rfl⟩
theorem acts_reply {c j d e r held off y d' e' l n'} (hs : (looks w)[c]? = some (j, d, e)) (hk : u.rings.lookup c = some (ring c₀))
    (h2 : d.2 = [] → u.notes.made.lookup c = some (r.aux j)) (h5 : ∀ n ∈ e, u.notes.Passes (c₀.keys false) j n d r) (ho : j ∈ d.1.old)
    (h : Walk.Moves V OK ρ noStr (.reply c r held off)
      (e.elim w fun n => w.fix n d (OG (name d.near, n, ∑ i ∈ n.pieces d.1, piece (r.aux i)))) z y w' z)
    (hs' : (looks w')[c]? = some (j, d', e')) (hu : Shows u.notes c j d' e' l n') :
    ∃ u', Acts τ name gate ρ OK OG c₀ (.move (.reply c r held off)) u w z (y, l) u' w' z ∧ u'.notes = n' ∧ u'.rings = u.rings := by
  rcases e with _ | n
  · obtain ⟨u', p, q⟩ := tell_opens (D := ∅) (ρ := ρ) (OK := OK) (OG := OG) (c₀ := c₀) (z := z) hs' hu
    refine ⟨u', acts (tell_look.bind ?_), q⟩
    simp only [hs]
    rw [if_neg fun h => h.2 (h2 h.1)]
    exact (tell (by trivial) h).bind (p.map _)
  obtain ⟨u', p, q⟩ := tell_opens (D := ∅) (ρ := ρ) (OK := OK) (OG := OG) (c₀ := c₀) (z := z) (u := if n = .two then
    { u with totals := (c, ∑ i ∈ n.pieces d.1, piece (r.aux i)) :: u.totals } else u) hs' (by split <;> exact hu)
  refine ⟨u', acts (tell_look.bind ?_), q.1, q.2.trans (by split <;> rfl)⟩
  simp only [hs, hk]
  rw [if_neg fun h => h.2 (h2 h.1), if_pos (by simpa only [ring, ite_self] using h5 n rfl), if_pos (.inr ho)]
  exact (Under.call ((Walk.call (O := low OK OG c₀) (.inr (.inl _))).map _)).bind ((Under.call (.pure _)).bind
    ((tell (by trivial) h).bind (p.map _)))
theorem acts_gate {c j d e v y} (hs : (looks w)[c]? = some (j, d, e)) (hk : u.rings.lookup c = some (ring c₀))
    (h : Walk.Moves V OK ρ noStr (.pass c (v, c₀.keys false)) w z (some y) w' z') :
    ∃ u', Acts τ name gate ρ OK OG c₀ (.move (.pass c v)) u w z (some y, []) u' w' z' := by
  refine ⟨{ u with gates := u.gates ++ [d.1.to.bind fun ρ => (u.totals.lookup c).map fun s => (ρ, s, u.moments.idxOf c)] },
    acts (tell_look.bind ?_)⟩
  simp only [hs, hk]
  exact (tell (by trivial) h).bind (.pure _)

variable {It Pad Share Long : Type} {S : BaseView.Side F It Pad Share Long V.σ}
variable (τ gate ρ OK OG c₀) in
abbrev Does (p : Below F β) := Under (mid OK OG c₀) (Any.entire τ.1 sidOf gate τ.2.1 τ.2.2 V ρ).host (ofCoins p)
theorem does {x y} (h : Acts τ sidOf gate ρ OK OG c₀ (.move x) u w z y u' w' z') :
    Does τ gate ρ OK OG c₀ (move x) (st ∅ u w z) y (st ∅ u' w' z') := Under.call h
theorem does_look (hl : Looks OK S) : ∃ v : View G It, v.runs = shown w ∧
    Does τ gate ρ OK OG c₀ (stack ∅ V S).look (st ∅ u w z) v (st ∅ u w z) := by
  obtain ⟨v, hv⟩ := hl.2 z
  have a : Walk.Moves V OK ρ noStr (.base (S.look, none)) w z (some v) w z := by
    unfold Walk.Moves
    rw [Moulin.Engine.answer, if_pos (show (Low F).outer (S.look, none) from hl.1)]
    exact Under.cmap _ (Under.call hv)
  exact ⟨_, rfl, (does (x := .look) (y := (shown w, [])) (acts (tell_look.map _))).cbind
    ((does (x := .base (.inl S.look)) (y := (some v, [])) (acts ((tell (by trivial) a).map _))).cbind (.pure _))⟩
end MoulinUnaided.Whole.ProtocolView.Path.Flat

namespace MoulinUnaided.Whole.DigestLayer.Lines.Stay
open Classical MoulinUnaided.Engine.Witness.Walk
open Common (ofCoins Two)
variable {G : Moulin.Engine.Setup} {It Pad Share Long σ₀ Q α : Type} {R : Q → Type} {n : ℕ} [Fintype Pad] [Nonempty Pad] [Fintype Share]
  [Nonempty Share] [Fintype Long] [Nonempty Long] {N : Hosts G} {B : Stack G It Pad Share Long σ₀ R}
  {A : Public N → Codes G It Pad Share Long} {nb : ℕ} {route : ℕ → ℕ → Option (Fin (n + 1))} {Λ : Many n R α}
  {O : (y : Empty ⊕ Λ.Z) → Two Nothing Λ.V y} {x : Fin (n + 1)} {p : Public N} {L : St G It Λ} {b b' : Book G It}
  {z z' : Λ.σ x} {born : List ℕ}
theorem beneath {y a d o done off} {P P' : View G It → Prop} (look : ∃ v, P v ∧ Under O (Λ.host x) (ofCoins B.look) z v z)
    (look' : ∃ v, P' v ∧ Under O (Λ.host x) (ofCoins B.look) z' v z') (ha : ∀ v, P v → b.aim (A p) B v y = some a)
    (hd : ∀ v, P v → b.deed (A p) B nb v off y = some d) (h : Under O (Λ.host x) (ofCoins (B.act d)) z o z')
    (hn : ∀ v v', P v → P' v' → b.note (A p) B v v' o 0 y = (done, b'))
    (ad : Admits B A route Λ p ⟨born, Function.update L x (b, z)⟩ x y) :
    Path.Beneath (Λ := game B A nb route Λ) O (net (n := n) B A) (x, y) ⟨wide x a.run, a.seat, apart x a.task, a.step⟩
      off p (p, ⟨born, Function.update L x (b, z)⟩) (o, b') (widen x done) p
      (p, ⟨births B born y done, Function.update L x (b', z')⟩) := by
  obtain ⟨v, e, l⟩ := look
  obtain ⟨v', e', l'⟩ := look'
  refine ⟨?_, Under.cmap (a := ((o, b'), widen x done)) _ (Under.call (Walk.map (a := (((o, b'), widen x done),
    ⟨births B born y done, Function.update L x (b', z')⟩)) (fun r : _ × All G It Λ => (r.1, p, r.2)) ?_))⟩
  · rw [show some (Pairwise.Aim.mk (wide x a.run) a.seat (apart x a.task) a.step) = (b.aim (A p) B v y).map
      fun a => ⟨wide x a.run, a.seat, apart x a.task, a.step⟩ by rw [ha v e]; rfl]
    refine Under.cmap (a := (b, v)) _ (Under.call (Walk.map (a := ((b, v),
      ⟨born, Function.update L x (b, z)⟩)) (fun r : _ × All G It Λ => (r.1, p, r.2)) ?_))
    simp only [host, Function.update_self]
    have := Walk.map (fun r : ((Book G It × View G It) × Book G It) × Λ.σ x => (r.1.1,
      (⟨born, Function.update (Function.update L x (b, z)) x (r.1.2, r.2)⟩ : All G It Λ))) (Under.cmap (fun v => ((b, v), b)) l)
    rwa [Function.update_idem] at this
  simp only [host, if_pos ad, Function.update_self]
  have : Under O (Λ.host x) (ofCoins (layer (A p) B nb (.pass y off) b)) z (((o, b'), done), b') z' := by
    refine l.cbind ?_
    erw [hd v e]
    refine h.cbind (l'.cbind ((Under.unif (0 : Moulin.Engine.Piece)).cbind ?_))
    show Under _ _ (ofCoins (pure (((o, (b.note (A p) B v v' o 0 y).2), (b.note (A p) B v v' o 0 y).1), (b.note (A p) B v v' o 0 y).2))) _ _ _
    rw [hn v v' e e']
    exact .pure _
  have := (Walk.map (fun r : (DigestLayer.Call.Reply B (.pass y off) × Book G It) × Λ.σ x => (r.1.1,
    (⟨born, Function.update (Function.update L x (b, z)) x (r.1.2, r.2)⟩ : All G It Λ))) this).map
      fun r => ((r.1.1, widen x r.1.2), ({ r.2 with born := births B born y r.1.2 } : All G It Λ))
  simp only [Function.update_idem] at this ⊢
  exact this
end MoulinUnaided.Whole.DigestLayer.Lines.Stay

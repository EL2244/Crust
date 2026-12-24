import Graupel.Resets.Proof.MirrorInv
/-! # Graupel under copies: the invariants stay true as the left side and the memory grow -/
noncomputable section
namespace Graupel.Resets.Mirror.Scene
open Classical Finset Function Common Common.Hop Graupel.Proof Graupel.Falls
open Graupel.Resets.Wide (Memory Grows)
variable {E : Evaluator} {G : Scene E} {s s' : Real E} {m m' : Memory E} {p p' : Process E}

theorem Took.widen {r W z} (t : G.Took s p r W z) (ms : s.msgs ⊆ s'.msgs) (u : p.past ⊆ p'.past) : G.Took s' p' r W z :=
  let ⟨a, b, e, c, d⟩ := t; ⟨a, ms b, e, u c, d⟩
theorem Told.widen {r o} (t : Told p r o) (u : p.past ⊆ p'.past) : Told p' r o := let ⟨e, c, d⟩ := t; ⟨e, u c, d⟩
theorem Shut.widen {r y v} (t : G.Shut p r y v) (u : p.past ⊆ p'.past) : G.Shut p' r y v := let ⟨e, c, d⟩ := t; ⟨e, u c, d⟩
theorem Of.widen {j B} (o : Of s m p j B) (x : Extends s.world s'.world) : ∃ p', Of s' m p' j B ∧ p.past ⊆ p'.past :=
  let ⟨a, b, c, d⟩ := o; let ⟨p', e, f, g⟩ := x p a; ⟨p', ⟨e, b, c, f.trans d⟩, g.subset⟩
theorem Low.widen (h : G.Low s m) (x : Extends s.world s'.world) (hs : s.notes.hashed ⊆ s'.notes.hashed)
    (sl : s.notes.sealed ⊆ s'.notes.sealed) (ms : s.msgs ⊆ s'.msgs) : G.Low s' m :=
  { h with
    tasks := fun t u => hs (h.tasks t u)
    slot := fun z y u => let ⟨a, ⟨p, b, c⟩, d⟩ := h.slot z y u; let ⟨p', e, f, _⟩ := x p b; ⟨a, ⟨p', e, f.trans c⟩, d⟩
    kept := fun z L k u => let ⟨⟨p, a, b, e, c, d⟩, f⟩ := h.kept z L k u; let ⟨p', a', b', c'⟩ := x p a
      ⟨⟨p', a', b'.trans b, e, c'.subset c, d⟩, fun B v => let ⟨⟨o, g, t⟩, w⟩ := f B v; ⟨⟨o, g, fun k q => sl (t k q)⟩, w⟩⟩
    bound := fun j B u => (h.bound j B u).mono hs
    asked := fun j W z u => let ⟨a, _, r, o, t⟩ := h.asked j W z u; let ⟨p', o', w⟩ := o.widen x
      ⟨a.mono hs, p', r, o', t.widen ms w⟩
    told := fun z v u => let ⟨a, _, r, y, o, t, d⟩ := h.told z v u; let ⟨p', o', w⟩ := o.widen x
      ⟨a, p', r, y, o', t.widen ms w, d.widen w⟩
    closed := fun z v' v u y q => let ⟨a, _, r, y, o, t, d, c⟩ := h.closed z v' v u y q; let ⟨p', o', w⟩ := o.widen x
      ⟨a, p', r, y, o', t.widen ms w, d.widen w, c.widen w⟩
    seen := fun y u => (h.seen y u).mono hs }
theorem Bound.widen {q B} (b : Bound m q B) (g : Grows m m') : Bound m' q B := let ⟨a, n, e⟩ := b; ⟨a, n, g.bound _ _ e⟩
theorem Link.widen {q} (h : G.Link s m p q) (g : Grows m m') (hs : s.notes.hashed ⊆ s'.notes.hashed) (ms : s.msgs ⊆ s'.msgs) :
    G.Link s' m' p q :=
  { h with
    coin := fun r t z tid o c e => let ⟨a, b, d, n, u⟩ := h.coin r t z tid o c e; ⟨a, b, d, n, g.slot _ _ u⟩
    listed := fun r t z tid o L e => let ⟨a, b, d, u⟩ := h.listed r t z tid o L e; ⟨a, b, d, g.keeps u⟩
    committed := fun rid t kept e => let ⟨B, a, b, c, d, u⟩ := h.committed rid t kept e
      ⟨B, a, b.widen g, c, d, fun i k v => let ⟨w, f, x, y⟩ := u i k v; ⟨w, f, g.fixed _ _ x, y⟩⟩
    ready := fun rid t view x kept e => let ⟨B, a, b, c, d, v, w, u⟩ := h.ready rid t view x kept e
      ⟨B, a, b.widen g, c, d, v, hs w, fun i k v => let ⟨f, x, y⟩ := u i k v; ⟨f, g.fixed _ _ x, y⟩⟩
    opened := fun r t rid view μ x kept e => let ⟨w, a, z, b, c1, c2, c3, c4, c5, d, n, u⟩ := h.opened r t rid view μ x kept e
      ⟨w, a, z, b.widen g, c1, c2, c3, c4, c5, d.widen ms (List.Subset.refl _), g.sent.isSome n,
        fun i k v => let ⟨o, f, x, y⟩ := u i k v; ⟨o, f, g.fixed _ _ x, y⟩⟩
    told := fun r t rid view live e => let ⟨w, a, z, b, c1, c2, c3, c4, d, n, u⟩ := h.told r t rid view live e
      ⟨w, a, z, b.widen g, c1, c2, c3, hs c4, d.widen ms (List.Subset.refl _), n,
        fun i k v => let ⟨y, o, f, x⟩ := u i k v; ⟨y, g.live o, f, g.told.isSome x⟩⟩ }
end Graupel.Resets.Mirror.Scene

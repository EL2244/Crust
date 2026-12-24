import KeyMoves.Bytes.Proof.Joint
import KeyMoves.Bytes.Proof.RelUp

/-! # The relation holds at the start, and it stays when the logs grow -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
variable {T : Sorts} {F : Frame T} {X : Case F} {e e' : Desk F} {b : Book F} {α β : Type} {p j n : ℕ} {C : Picks (On T)} {i : Bool}
namespace Case
section
variable (m : (X.noting e').Notes e)
include m
theorem Maps.more {R R' : ℕ → α → β → Prop} {g g'} (h : (X.noting e).Maps b R g g') (f : (X.noting e').Fine b) (i : ∀ n x y, R n x y → R' n x y) :
    (X.noting e').Maps b R' g g' := by
  refine ⟨fun d n a => ?_, fun d s => (h.left d s).imp fun _ a => a.more m, fun n s => (h.right n s).imp fun _ a => a.more m⟩
  by_cases s : (g d).isSome
  · obtain ⟨c, a'⟩ := h.left d s
    cases (a'.more m).unique a f
    exact rel_mono (h.rel d _ a') (i _)
  by_cases s' : (g' n).isSome
  · obtain ⟨c, a'⟩ := h.right n s'
    have c' : (X.noting e').Name b c n := a'.more m
    cases (Name.iff c' a f).2 rfl
    exact rel_mono (h.rel _ n a') (i _)
  rw [Option.not_isSome_iff_eq_none.1 s, Option.not_isSome_iff_eq_none.1 s']; exact .none
theorem Nodes.more {y g g'} (h : (X.noting e).Nodes b y j g g') : (X.noting e').Nodes b y j g g' := fun W a c => (h W a c).more m
theorem Run.more {r r'} (h : (X.noting e).Run b p r r') : (X.noting e').Run b p r r' :=
  ⟨h.all.more m, fun K kind I a c => (h.node K kind I a c).more m, h.out⟩
theorem Setup.more {s s'} (h : (X.noting e).Setup b j s s') : (X.noting e').Setup b j s s' :=
  ⟨h.K, h.kind, h.L, h.admitted, h.rid.more m, fun l a => (h.pair l a).more m, h.node.more m⟩
theorem Local.more {s s'} (h : (X.noting e).Local b p s s') (f : (X.noting e').Fine b) : (X.noting e').Local b p s s' where
  seat := h.seat
  gen := rel_mono h.gen fun _ _ a => a.more m
  gone := h.gone
  count := h.count
  view := h.view
  kept := h.kept
  runs n := rel_mono (h.runs n) fun _ _ a => a.more m
  firsts := h.firsts.more m f fun _ _ _ => id
  rows := h.rows.imp fun _ _ a => ⟨a.1.more m, a.2.1, rel_mono a.2.2 fun _ _ a => ⟨a.1, a.2.more m⟩⟩
  setups := h.setups.more m f fun _ _ _ a => a.more m
  works := h.works.more m f fun _ _ _ a => ⟨a.1.more m, a.2.1.more m, a.2.2⟩
  salt := rel_mono h.salt fun _ _ a => ⟨a.1.more m, a.2.1.more m, a.2.2.more m⟩
  loads := h.loads.more m f fun _ _ _ a => ⟨a.1.more m, a.2.1, rel_mono a.2.2 fun _ _ a => ⟨a.1.more m, a.2⟩⟩
  asked n := rel_mono (h.asked n) fun _ _ a => ⟨a.1, a.2.1.more m, a.2.2⟩
  claims := h.claims.imp fun _ _ a => ⟨a.1, a.2.1, a.2.2.1.more m, a.2.2.2⟩
  cells j := (h.cells j).more m f fun _ _ _ a => ⟨a.1, rel_mono a.2 fun _ _ c => c.more m⟩
  caps := h.caps
theorem Rel.more {s s'} (h : (X.noting e).Rel b s s') (f : (X.noting e').Fine b) : (X.noting e').Rel b s s' where
  place p := (h.place p).more m f
  bound := h.bound.imp fun _ _ a => ⟨a.1.more m, a.2⟩
  births g := rel_mono (h.births g) fun _ _ a => a.more m
  gens σ := rel_mono (h.gens σ) fun _ _ a => a.more m
  chain := h.chain
  accepted j := (h.accepted j).more m f fun _ _ _ a => a.more m
  lost := h.lost
  triggers := h.triggers
theorem Named.more {s s'} (h : (X.noting e).Named b s s') (f : (X.noting e').Fine b) : (X.noting e').Named b s s' :=
  ⟨h.points.more m f fun _ _ _ => id, h.seeds.more m f fun _ _ _ a K kind L c list q W w => (a K kind L c list q W w).more m, h.pieces.more m f fun _ _ _ => id⟩
theorem Wf.more {u} (h : (X.noting e).Wf u) : (X.noting e').Wf u where
  fit := Fit.noting.2 (Fit.noting.1 h.fit)
  named := h.named
  strs o a c := let ⟨σ, x, y, z⟩ := h.strs o a c; ⟨σ, x.more m, y, by cases σ <;> exact z⟩
  terms σ c := by
    have := h.terms σ c
    cases σ <;> first | exact this | exact this.imp fun _ a => ⟨a.1, a.2.more m⟩
  vals z a c := let ⟨y, x, w⟩ := h.vals z a c; ⟨y, x.more m, by cases y <;> exact w.1, w.2⟩
  seen y c := (h.seen y c).imp fun _ a => ⟨a.1, a.2.more m⟩
  coins := h.coins
  links := h.links
theorem Base.more {k u s s' tr} (h : (X.noting e).Base C k u s s' tr) (g : (X.noting e').Good u.book) : (X.noting e').Base C k u s s' tr where
  wf := h.wf.more m
  good := g
  zero := ⟨m.1 h.zero.1, m.2.1 h.zero.2⟩
  rel := h.rel.more m ⟨g, (h.wf.more m).fit⟩
  sealed := h.sealed
  sigs y a := (h.sigs y a).imp fun _ c => ⟨c.1, c.2.more m⟩
  sound := h.sound
  linked := ⟨h.linked.early, h.linked.slot⟩
  trace := h.trace
theorem Inv.more {z y} (h : (X.noting e).Inv C i z y) (g : (X.noting e').Good z.2.book) : (X.noting e').Inv C i z y where
  base := h.base.imp fun _ a k c => (a k c).more m g
  mode := h.mode
  named := let ⟨_, a⟩ := h.base; h.named.more m ⟨g, ((a _ fun _ _ => rfl).wf.more m).fit⟩
  keys := h.keys
  pub := ⟨h.pub.le, h.pub.bare, h.pub.open, h.pub.sec⟩
  prompt := h.prompt
  notes := ⟨List.Subset.trans h.notes.1 m.1, List.Subset.trans h.notes.2.1 m.2.1, List.Subset.trans h.notes.2.2 m.2.2⟩
  view := h.view
  signed := h.signed
end
theorem Local.start : X.Local b p {} {} :=
  ⟨rfl, .none, rfl, rfl, rfl, fun _ _ => rfl, fun _ => .none, .none, .nil, .none, .none, .none, .none, fun _ => .none, .nil, fun _ => .none, nofun⟩
theorem Rel.start : X.Rel b {} {} := ⟨fun _ => .start, .nil, fun _ => .none, fun _ => .none, fun _ => rfl, fun _ => .none, rfl, rfl⟩
theorem Wf.start : X.Wf {} := ⟨⟨nofun, nofun, nofun⟩, fun _ => ⟨nofun, nofun⟩, nofun, nofun, nofun, nofun, nofun, nofun⟩
end Case

theorem inv_start (G : Scene F) (ω) : (G.case ω {}).Inv C i ((({}, {}), 0), {}) ({}, {}, (({}, {}), 0)) where
  base := ⟨[], fun _ _ => ⟨.start, ⟨fun _ _ _ => nofun, fun _ _ _ => nofun, fun _ _ _ _ _ ⟨_, _, _, a, _⟩ => (nomatch a),
    fun _ _ _ _ ⟨_, _, _, a, _⟩ => (nomatch a), nofun⟩,
    ⟨List.mem_cons_self, List.mem_cons_self⟩, .start, fun _ => Iff.rfl, nofun, nofun, ⟨nofun, fun _ _ _ _ _ _ _ => nofun⟩, .start⟩⟩
  mode := rfl
  named := ⟨.none, .none, .none⟩
  keys := rfl
  pub := ⟨nofun, rfl, nofun, fun _ => nofun⟩
  prompt := nofun
  notes := ⟨List.Subset.refl _, List.Subset.refl _, List.Subset.refl _⟩
  view := rfl
  signed := rfl
/-- The relation stays when the logs grow. -/
theorem inv_more {G : Scene F} {ω} {e e' : Desk F} {z y} (h : (G.case ω e).Inv C i z y) (n : (G.case ω e').Notes e) (g : (G.case ω e').Good z.2.book) :
    (G.case ω e').Inv C i z y := Case.Inv.more (X := G.case ω e) n h g

end KeyMoves.Bytes

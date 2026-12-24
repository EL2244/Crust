import Graupel.Adaptive.Whole.Proof.JoinInv
/-! # The join: steps that leave the game on sums alone -/
noncomputable section
namespace Graupel.Falls
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof
theorem Runs.via {Z Z' α : Type} {R : Z → Type} {V : Z' → Type} (r : Runs R) {k : (z : Z') → Prog Z R (V z)} {e : (z : Z') → V z}
    (h : ∀ z, r.run (k z) (e z)) {p : Prog Z' V α} (n : NoDraw p) : r.run (p.via k) (eval e p) := by
  induction p with
  | ret a => exact r.ret a
  | draw d f ih => exact n.elim
  | ask z f ih => exact r.seq (h z) (ih _ (n _))
namespace Gate
variable {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} (s : State) (cell : Cell → Prog Z V Opener) (r : (z : Z) → Prog Z' V' (V z))
theorem ask_route (d i κ a) : (s.ask cell d i κ a).via r = s.ask (fun z => (cell z).via r) d i κ a := by
  unfold State.ask; split_ifs; exacts [by cases (s.star d i).bind (·.2 a) <;> rfl, rfl]
theorem send_route (d i P I) : (s.send cell d i P I).via r = s.send (fun z => (cell z).via r) d i P I := by
  simp only [State.send, Common.via_bind, Common.via_ite, Common.via_map, Common.via_sample, Common.via_each, Common.via_pure, ask_route]
end Gate
namespace Wide.Scene
variable {E : Evaluator} {G : Scene E} {m m' : Memory E} {w w' : Left E} {s s' : Store E} {t : Low} {l : List Bytes} {α : Type}

@[simp] theorem freed_at' (j B a) : Memory.at' { m with freed := l } j B a = m.at' j B a := rfl
@[simp] theorem freed_free (j) : Memory.Free { m with freed := l } j = m.Free j := rfl
@[simp] theorem freed_bare (j) : Memory.Bare { m with freed := l } j = m.Bare j := rfl
@[simp] theorem freed_owner (P z) : Memory.owner P { m with freed := l } z = m.owner P z := rfl
theorem J.sample (d : PMF α) : G.J t (sample d) (sample d) fun a b t' => a = b ∧ t' = t := Sim.draw d fun _ _ => Sim.pure ⟨rfl, rfl⟩
theorem J.ite {β : Type} {c c' : Prop} {_ : Decidable c} {_ : Decidable c'} {p q} {p' q' : Below β} {post : α → β → Low → Prop} (e : c' ↔ c)
    (h : c → G.J t p p' post) (h' : ¬ c → G.J t q q' post) : G.J t (if c then p else q) (if c' then p' else q') post := by
  by_cases d : c
  · rw [if_pos d, if_pos (e.2 d)]; exact h d
  · rw [if_neg d, if_neg (mt e.1 d)]; exact h' d
theorem Same.refl (b : Book (Input E)) : Same b b := ⟨rfl, rfl, rfl, rfl⟩
/-- Both codes change their commitments, bodies and gate alike, and nothing that the sums read. -/
structure Frame (m' : Memory E) (w w' : Left E) (s s' : Store E) : Prop where
  (seals : s'.seals = w'.seals) (body : s'.body = w'.body) (gate : s'.gate = w'.gate) (stream : w'.stream = w.stream)
  (stream' : s'.stream = s.stream) (kept : w'.kept = w.kept) (tossed : s'.tossed = s.tossed) (made : s'.made = s.made)
  (edge : s'.edge = s.edge) (pads : w'.pads.2 = w.pads.2) (book : w'.pads.1 = m'.book) (share : s'.share = s.share) (inner : s'.inner = s.inner)
/-- A step of the memory that fixes no w, sends nothing, picks nothing and tosses no coin. -/
structure Quiet (G : Scene E) (m m' : Memory E) : Prop where
  (same : Same m.book m'.book) (settled : m'.settled = m.settled) (count : m'.count = m.count)
  (steered : ∀ j B a, (m'.tries j B a).steered = (m.tries j B a).steered)
  (asked : ∀ {j B a v}, (m'.tries j B a).asked = some v → (m.tries j B a).asked = some v ∨ v.1.μ = digestV G.top G.P.T.pk v.2)
  (slot : ∀ {j s y B}, m'.slot j s = some y → y.B = some B → ∃ z, m.slot j s = some z ∧ z.B = some B)
theorem Quiet.of (same : Same m.book m'.book) (settled : m'.settled = m.settled) (count : m'.count = m.count) (tries : m'.tries = m.tries)
    (slot : m'.slot = m.slot) : G.Quiet m m' :=
  ⟨same, settled, count, fun _ _ _ => by rw [tries], fun h => .inl (tries ▸ h), fun h q => ⟨_, slot ▸ h, q⟩⟩
theorem Inv.frame (z : G.Inv m w s t) (st : Step G.P m m') (q : G.Quiet m m') (f : Frame m' w w' s s')
    (k : Sealing G.P G.gs m' w'.seals w.stream w.kept)
    (hs : ∀ rid a, ∀ j ∈ m.book.marked, ∀ c v, Stays G.gs w.seals (.w rid a j) c v → Stays G.gs w'.seals (.w rid a j) c v) :
    G.Inv m' w' s' t := by
  have r := z.good.grows st
  have d := z.tied
  refine ⟨z.good.step st, f.stream ▸ f.kept ▸ k, ⟨f.seals, f.body, by rw [f.stream', f.stream, d.stream], f.gate,
    by rw [f.kept, f.tossed, d.kept], by rw [f.edge, f.pads, d.edge], f.book, by rw [f.share, q.same.marked]; exact d.share,
    by rw [f.inner, f.pads]; exact d.inner_of z.good r q.same⟩, ?_, ?_, ?_⟩
  · rw [f.tossed, f.made]; exact z.blocks.grows r fun a b => .inl (q.slot a b)
  · rw [f.stream]; exact z.picks.grows z.good r q.settled hs q.steered q.asked
  · rw [f.tossed]; exact z.flags.grows r (fun _ _ => id) q.count q.same.marked fun _ _ => q.same.closed
/-- The same when no commitment is made, opened or tested. -/
theorem Inv.calm (z : G.Inv m w s t) (st : Step G.P m m') (q : G.Quiet m m') (f : Frame m' w w' s s') (e : w'.seals = w.seals)
    (e0 : m'.slot = m.slot) (at' : ∀ j B a u, m'.at' j B a = some u → m.at' j B a = some u)
    (e1 : m'.opened = m.opened) (e2 : m'.opener = m.opener) (e4 : m'.listed = m.listed) : G.Inv m' w' s' t :=
  z.frame st q f (e ▸ z.sealed.calm (z.good.grows st) (fun _ _ _ h => ⟨_, e0 ▸ h⟩) at' e1 e2 q.settled e4) fun _ _ _ _ _ _ h => e ▸ h
theorem Inv.still (z : G.Inv m w s t) {ρ : Type} (r : ρ) : G.Post (r, m, w) (r, { m with freed := l }, s) t := .inr ⟨rfl, ⟨l, rfl⟩, z⟩
theorem Inv.no (z : G.Inv m w s t) {ρ : Type} (r : ρ) : G.J t (pure (r, m, w)) (pure (r, { m with freed := l }, s)) G.Post := .ret (z.still r)
theorem Inv.keeps (z : G.Inv m w s t) (h : w.pads.1 = m'.book) : Frame m' w w s s :=
  ⟨z.tied.seals, z.tied.body, z.tied.gate, rfl, rfl, rfl, rfl, rfl, rfl, rfl, h, rfl, rfl⟩

/-! ## Tests -/
theorem left_own (z) : G.L.run (table (.own z)) (G.seals z) := rfl
theorem right_own (z) : (G.R t).run (cell (.seal z)) (G.seals z) := G.right_cell ..
theorem plain_testsL (stem L o) : ∀ (l : List Party) (w : Left E), G.L.run (G.codeL.tests stem L o l w)
    ((testedAll G.seals stem L o l w.seals).1, { w with seals := (testedAll G.seals stem L o l w.seals).2 })
  | [], _ => G.L.ret _
  | k :: l, w => G.L.seq (G.L.map _ (Commit.test_via _ w.seals (Commit.factored _) true .. ▸ G.L.via left_own (noDraw_test ..)))
      (G.L.map _ (plain_testsL stem L o l _))
theorem plain_testsR (stem L o) : ∀ (l : List Party) (s : Store E), (G.R t).run (G.codeR.tests stem L o l s)
    ((testedAll G.seals stem L o l s.seals).1, { s with seals := (testedAll G.seals stem L o l s.seals).2 })
  | [], _ => (G.R t).ret _
  | k :: l, s => (G.R t).seq ((G.R t).map _ (Commit.test_via _ s.seals (Commit.factored _) true .. ▸ (G.R t).via right_own (noDraw_test ..)))
      ((G.R t).map _ (plain_testsR stem L o l _))

/-! ## Pads -/
/-- The pad of a pair, as both codes read it. -/
def padV (G : Scene E) (e : Edge → Option Pads) (z : Edge) : Pads := (e z).getD (G.g (.pad z))
theorem right_pad (z) : (G.R t).run (s.pad z) (G.padV s.edge z) := by
  unfold Store.pad padV; cases s.edge z; exacts [G.right_cell .., (G.R t).ret _]
theorem left_edge (p : Ideal E) (n i k) : G.L.run (padding G.P (.edge n i k) p)
    (G.padV p.2.1 (n, i, k), p.1.edge (Input.name G.P) Input.set n i k, p.2) := by
  refine G.L.map _ (G.L.map (a := G.padV p.2.1 (n, i, k)) _ ?_)
  unfold Pad.State.read padV; dsimp only; cases p.2.1 (n, i, k); exacts [rfl, G.L.ret _]
theorem left_edges (n j) : ∀ (l : List Party) (p : Ideal E), G.L.run (edges G.P (padding G.P) n j l p)
    ((l.map fun k => Up.signed j k (G.padV p.2.1 (n, min j k, max j k))).sum,
      l.foldl (fun b k => b.edge (Input.name G.P) Input.set n (min j k) (max j k)) p.1, p.2)
  | [], _ => G.L.ret _
  | _ :: l, p => G.L.seq (left_edge p ..) (G.L.map _ (left_edges n j l _))
end Wide.Scene
end Graupel.Falls

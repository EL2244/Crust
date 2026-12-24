import Graupel.Moves.Proof.JoinInv
/-! # Across resharing, the join: steps that leave the game on sums alone, tests and pads -/
noncomputable section
namespace Graupel.Reshare.Moves.Wide.Scene
export Graupel.Falls.Wide.Scene (lead_mem lead_least raised_add raised_sum pads_sum opened_at sum_value sum_lock sum_response
  lockValues_congr rounded sum_sorted noDraw_ask gate_route solve wrote)
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Falls Graupel.Proof
variable {E : Evaluator} {L : Line} {G : Scene E L} {m m' : Memory E L} {w w' : Left E L} {s s' : Store E L} {t : Low L} {l : List Bytes}
  {α : Type}

@[simp] theorem freed_at' (j B a) : Memory.at' { m with freed := l } j B a = m.at' j B a := rfl
@[simp] theorem freed_free (c j) : Memory.Free { m with freed := l } c j = m.Free c j := rfl
@[simp] theorem freed_bare (j) : Memory.Bare { m with freed := l } j = m.Bare j := rfl
@[simp] theorem freed_owner (P z) : Memory.owner P { m with freed := l } z = m.owner P z := rfl
/-- Both codes change their commitments, bodies, gate and single pads alike, and nothing that the sums read. -/
structure Frame (m' : Memory E L) (w w' : Left E L) (s s' : Store E L) : Prop where
  (seals : s'.seals = w'.seals) (body : s'.body = w'.body) (gate : s'.gate = w'.gate) (stream : w'.stream = w.stream)
  (stream' : s'.stream = s.stream) (kept : w'.kept = w.kept) (tossed : s'.tossed = s.tossed) (made : s'.made = s.made)
  (edge : s'.edge = w'.pads.2.1) (pads : w'.pads.2.2 = w.pads.2.2) (book : w'.pads.1 = m'.book) (share : s'.share = s.share)
  (inner : s'.inner = s.inner)
/-- A step of the memory that fixes no w, sends nothing, picks nothing, tosses no coin and stores no share. -/
structure Quiet (G : Scene E L) (m m' : Memory E L) : Prop where
  (same : Same m.book m'.book) (settled : m'.settled = m.settled) (count : m'.count = m.count) (held : m'.held = m.held)
  (steered : ∀ j B a, (m'.tries j B a).steered = (m.tries j B a).steered)
  (asked : ∀ {j B a v}, (m'.tries j B a).asked = some v → (m.tries j B a).asked = some v ∨ v.1.μ = digestV G.top G.P.T.pk v.2)
  (slot : ∀ {j s y B}, m'.slot j s = some y → y.B = some B → ∃ z, m.slot j s = some z ∧ z.B = some B)
theorem Quiet.of (same : Same m.book m'.book) (settled : m'.settled = m.settled) (count : m'.count = m.count) (held : m'.held = m.held)
    (tries : m'.tries = m.tries) (slot : m'.slot = m.slot) : G.Quiet m m' :=
  ⟨same, settled, count, held, fun _ _ _ => by rw [tries], fun h => .inl (tries ▸ h), fun h q => ⟨_, slot ▸ h, q⟩⟩
theorem Inv.frame (z : G.Inv m w s t) (st : Step G.P m m') (q : G.Quiet m m') (f : Frame m' w w' s s')
    (k : Sealing G.P G.gs m' w'.seals w.stream w.kept)
    (hs : ∀ B a, (m.settled B a).isSome → ∀ j ∈ (m.book B.t.c).marked, ∀ c v,
      Stays G.gs w.seals (.w (B.rid G.P) a j) c v → Stays G.gs w'.seals (.w (B.rid G.P) a j) c v) : G.Inv m' w' s' t := by
  have r := z.good.grows st
  have d := z.tied
  refine ⟨z.good.step st, f.stream ▸ f.kept ▸ k, ⟨f.seals, f.body, by rw [f.stream', f.stream, d.stream], f.gate,
    by rw [f.kept, f.tossed, d.kept], f.edge, f.book, by rw [f.share]; exact d.share.step st q.same.marked,
    by rw [f.inner, f.pads]; exact d.inner_of z.good r q.same⟩, ?_, ?_, ?_⟩
  · rw [f.tossed, f.made]; exact z.blocks.grows r fun a b => .inl (q.slot a b)
  · rw [f.stream]; exact z.picks.grows z.good r q.settled hs q.steered q.asked
  · rw [f.tossed]; exact z.flags.grows r (fun _ _ => id) q.count q.same.marked q.held fun _ _ _ => q.same.closed
/-- The same when no commitment is made, opened or tested. -/
theorem Inv.calm (z : G.Inv m w s t) (st : Step G.P m m') (q : G.Quiet m m') (f : Frame m' w w' s s') (e : w'.seals = w.seals)
    (e0 : m'.slot = m.slot) (at' : ∀ j B a u, m'.at' j B a = some u → m.at' j B a = some u)
    (e1 : m'.opened = m.opened) (e2 : m'.opener = m.opener) (e4 : m'.listed = m.listed) : G.Inv m' w' s' t :=
  z.frame st q f (e ▸ z.sealed.calm (z.good.grows st) (fun _ _ _ h => ⟨_, e0 ▸ h⟩) at' e1 e2 q.settled e4) fun _ _ _ _ _ _ _ h => e ▸ h
theorem Inv.still (z : G.Inv m w s t) {ρ : Type} (r : ρ) : G.Post (r, m, w) (r, { m with freed := l }, s) t := .inr ⟨rfl, ⟨l, rfl⟩, z⟩
theorem Inv.no (z : G.Inv m w s t) {ρ : Type} (r : ρ) : G.J t (pure (r, m, w)) (pure (r, { m with freed := l }, s)) G.Post := .ret (z.still r)
theorem Inv.keeps (z : G.Inv m w s t) (h : w.pads.1 = m'.book) : Frame m' w w s s :=
  ⟨z.tied.seals, z.tied.body, z.tied.gate, rfl, rfl, rfl, rfl, rfl, z.tied.edge, rfl, h, rfl, rfl⟩
/-- The coins of a corrupted party are read below. -/
theorem Flags.look {c} (f : G.Flags m c t) {z : Place L} (h : z.j ∈ (m.book z.c).marked) : (G.R t).run (looked z) (G.coins z) :=
  G.right_look (f.fallen _ ▸ h)
theorem Flags.looks {c} (f : G.Flags m c t) {r j} (h : j ∈ (m.book r).marked) (z : Place L) (e : (z.c, z.j) = (r, j)) :
    (G.R t).run (looked z) (G.coins z) := f.look (by cases e; exact h)

/-! ## Tests -/
theorem left_seal (z) : G.U.run (table (.own z)) (G.seals z) := rfl
theorem right_seal (t z) : (G.R t).run (cell (.seal z)) (G.seals z) := G.right_cell t (.seal z)
theorem left_tests (stem v o) : ∀ (l : List Party) (w : Left E L), G.U.run (G.codeL.tests stem v o l w)
    ((testedAll G.seals stem v o l w.seals).1, { w with seals := (testedAll G.seals stem v o l w.seals).2 })
  | [], _ => G.U.ret _
  | _ :: l, _ => G.U.seq (G.U.map _ (run_test left_seal ..)) (G.U.map _ (left_tests stem v o l _))
theorem right_tests (stem v o) : ∀ (l : List Party) (s : Store E L), (G.R t).run (G.codeR.tests stem v o l s)
    ((testedAll G.seals stem v o l s.seals).1, { s with seals := (testedAll G.seals stem v o l s.seals).2 })
  | [], _ => (G.R t).ret _
  | _ :: l, _ => (G.R t).seq ((G.R t).map _ (run_test (right_seal t) ..)) ((G.R t).map _ (right_tests stem v o l _))
/-- Tests keep the invariant. -/
theorem Inv.tested (z : G.Inv m w s t) {v} (a : More w.seals v) : G.Inv m { w with seals := v } { s with seals := v } t :=
  ⟨z.good, z.sealed.more a, { z.tied with seals := rfl }, z.blocks,
    z.picks.grows z.good (.refl m) rfl (fun _ _ _ _ _ _ _ => a.stays.2) (fun _ _ _ => rfl) .inl, z.flags⟩

/-! ## Pads -/
/-- The pad of a pair in committee c, as both codes read it. -/
def padV (G : Scene E L) (e : Wide.Given L) (c : L.Place) (z : Edge) : Pads := (e (c, z)).getD (G.g (.pad c z))
theorem right_pad (c z) : (G.R t).run (s.pad c z) (G.padV s.edge c z) := by
  unfold Store.pad padV; cases s.edge (c, z); exacts [G.right_cell .., (G.R t).ret _]
/-- The state of the routines on the pads of committee c. -/
abbrev part' (G : Scene E L) (π : Ideal E L) (c : L.Place) : Pad.State (pads L G.P) := ⟨π.1 c, fun z => π.2.1 (c, z), π.2.2 c⟩
theorem left_pad (π : Ideal E L) (c z) : G.U.run ((G.part' π c).read (fun z => table (.pad c z)) z) (G.padV π.2.1 c z) := by
  unfold Pad.State.read padV; dsimp only; cases π.2.1 (c, z); exacts [rfl, G.U.ret _]
theorem merge_self (e : Wide.Given L) (c) : (fun z => if z.1 = c then e (c, z.2) else e z) = e :=
  funext fun z => by split_ifs with h; exacts [by rw [← h], rfl]
theorem padding_run (π : Ideal E L) (c x) : padding G.P (.run c x) π = (fun r => (r.1, update π.1 c r.2.book,
    (fun z => if z.1 = c then r.2.edge z.2 else π.2.1 z), update π.2.2 c r.2.inner)) <$>
      Pad.idealHost (pads L G.P) (fun z => table (.pad c z)) x (G.part' π c) := by
  unfold padding Pads.idealHost; congr!
theorem padding_give (π : Ideal E L) (c z v) : padding G.P (.give c z v) π =
    pure ((), update π.1 c ((π.1 c).edge (Input.name G.P) Input.set z.1 z.2.1 z.2.2), update π.2.1 (c, z) (some v), π.2.2) := by
  unfold padding Pads.idealHost; congr!
theorem left_edge (π : Ideal E L) (c n i k) : G.U.run (padding G.P (.run c (.edge n i k)) π)
    (G.padV π.2.1 c (n, i, k), update π.1 c ((π.1 c).edge (Input.name G.P) Input.set n i k), π.2) :=
  padding_run π c _ ▸ G.U.same (G.U.map _ (G.U.map _ (left_pad π c _))) (by simp only [merge_self, update_eq_self]; rfl)
theorem left_edges (c n j) : ∀ (l : List Party) (π : Ideal E L), G.U.run (edges G.P (padding G.P) c n j l π)
    ((l.map fun k => Up.signed j k (G.padV π.2.1 c (n, min j k, max j k))).sum,
      update π.1 c (l.foldl (fun b k => b.edge (Input.name G.P) Input.set n (min j k) (max j k)) (π.1 c)), π.2)
  | [], _ => G.U.same (G.U.ret _) (by simp only [List.foldl_nil, update_eq_self]; rfl)
  | _ :: l, π => G.U.seq (left_edge π ..) (G.U.same (G.U.map _ (left_edges c n j l _)) (by simp only [update_self, update_idem]; rfl))
/-- The signed pads of j with the signers D, where e holds the pads that were solved or given. -/
def toward (G : Scene E L) (e : Wide.Given L) (x : Input E L) (D : Finset Party) (j : Party) : Pads :=
  ∑ k ∈ D.erase j, Up.signed j k (G.padV e x.batch.t.c (x.name G.P, min j k, max j k))
theorem left_toward (π : Ideal E L) (x : Input E L) (D j) : G.U.run (Up.among ((G.part' π x.batch.t.c).read fun z => table (.pad x.batch.t.c z))
    (x.name G.P) (insert j D) j) (G.toward π.2.1 x D j) := G.U.among (left_pad π _) ..
theorem right_toward (s : Store E L) (x D j) : (G.R t).run (s.toward G.P x D j) (G.toward s.edge x D j) := (G.R t).among (right_pad _) ..
abbrev touched (G : Scene E L) (b : Book (Input E L)) (x : Input E L) := b.touch (Input.name G.P) Input.set x

/-! ## Coins that went into a sum -/
/-- Coins of a sum that was not given are not taken. -/
theorem unused {c} (g : Good G.P m) (f : G.Flags m c t) {B a r k str u} {y : Context} (e : m.bound k B = some str) (e' : y.attempt = a)
    (n : ¬ Given t.1 (G.name B a) u) : (⟨r, k, str, u, y⟩ : Place L) ∉ t.1.taken := fun l => by
  obtain ⟨B', d, q⟩ := f.taken _ l
  obtain ⟨⟨z, z1, z2⟩, -⟩ := g.slots.bound e; obtain ⟨⟨z', z1', z2'⟩, -⟩ := g.slots.bound d
  cases z1.symm.trans z1'; cases z2.symm.trans z2'
  exact n (e' ▸ q)
theorem listed {H : Finset Party} {f : List (Party → Place L)} {p : Place L → Prop} (h : ∀ g ∈ f, ∀ k ∈ H, p (g k)) :
    ∀ z ∈ f.flatMap fun g => H.toList.map g, p z := fun z u => by
  obtain ⟨g, a, u⟩ := List.mem_flatMap.1 u; obtain ⟨j, b, rfl⟩ := List.mem_map.1 u; exact h g a j (mem_toList.1 b)
theorem given_mono {t t' : Sums.Tries L (Vec 5 Fq)} (a : ∀ τ, t.opened τ → t'.opened τ) (b : ∀ τ, t.told τ → t'.told τ)
    (c : ∀ τ, (t.sealed τ).isSome → (t'.sealed τ).isSome) (d : ∀ τ, t.locked τ → t'.locked τ) {τ u} : Given t τ u → Given t' τ u := by
  cases u <;> first | exact id | apply_assumption
end Graupel.Reshare.Moves.Wide.Scene

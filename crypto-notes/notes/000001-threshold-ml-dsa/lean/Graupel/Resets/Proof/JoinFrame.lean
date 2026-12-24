import Graupel.Resets.Proof.JoinInv
/-! # The join under copies: steps that leave the game on sums alone -/
noncomputable section
namespace Graupel.Resets.Wide.Scene
open Graupel.Falls.Wide (Table' Table'.Ans Table'.law digestV run_tests run_test testedAll_some)
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof Graupel.Falls
open Graupel.Falls.Wide.Scene (Low Tossed left_seal)
variable {E : Evaluator} {G : Scene E} {m m' : Memory E} {w w' : Left E} {s s' : Store E} {t : Low} {l : List Bytes} {α : Type}

@[simp] theorem freed_at' (j B a) : Memory.at' { m with freed := l } j B a = m.at' j B a := rfl
@[simp] theorem freed_live (z) : Memory.live { m with freed := l } z = m.live z := rfl
/-- Both codes change their commitments, bodies and gate alike, and nothing that the sums read. -/
structure Frame (w w' : Left E) (s s' : Store E) : Prop where
  (seals : s'.seals = w'.seals) (body : s'.body = w'.body) (gate : s'.gate = w'.gate) (stream : w'.stream = w.stream)
  (stream' : s'.stream = s.stream) (kept : w'.kept = w.kept) (tossed : s'.tossed = s.tossed) (made : s'.made = s.made)
  (pads : w'.pads = w.pads) (inner : s'.inner = s.inner)
/-- A step of the memory that fixes no w, sends nothing and picks nothing. -/
structure Quiet (G : Scene E) (c : Tossed) (m m' : Memory E) : Prop where
  (book : m'.book = m.book) (settled : m'.settled = m.settled) (count : m'.count = m.count) (steered : m'.steered = m.steered)
  (asked : ∀ {j W v}, m'.asked (j, W) = some v → m.asked (j, W) = some v ∨ W.μ = digestV G.top G.P.T.pk v)
  (born : ∀ B ∈ m'.born, B ∈ m.born ∨ G.Valid c B)
theorem Quiet.of {c} (book : m'.book = m.book) (settled : m'.settled = m.settled) (count : m'.count = m.count)
    (steered : m'.steered = m.steered) (asked : m'.asked = m.asked) (born : m'.born = m.born) : G.Quiet c m m' :=
  ⟨book, settled, count, steered, fun h => .inl (asked ▸ h), fun _ h => .inl (born ▸ h)⟩
theorem closed_same (e : m'.book = m.book) {x} (c : m'.Closed G.P x) : m.Closed G.P x := by simpa only [Memory.Closed, e] using c
theorem Inv.frame (z : G.Inv m w s t) (st : Step G.P m m') (q : G.Quiet s.tossed m m') (f : Frame w w' s s')
    (k : Sealing G.P G.gs m' w'.seals w.stream w.kept)
    (hs : ∀ rid a, ∀ j ∈ G.C, ∀ c v, Stays G.gs w.seals (.w rid a j) c v → Stays G.gs w'.seals (.w rid a j) c v) :
    G.Inv m' w' s' t := by
  have r := z.good.grows st
  have d := z.tied
  refine ⟨z.good.step st, z.shows.step z.good st, f.stream ▸ f.kept ▸ k, ⟨f.seals, f.body, by rw [f.stream', f.stream, d.stream], f.gate,
    by rw [f.kept, f.tossed, d.kept], by rw [f.pads, q.book, d.book], by rw [f.inner, f.pads, q.book]; exact d.worth z.good r⟩, ?_, ?_, ?_⟩
  · rw [f.tossed, f.made]; exact z.blocks.grows r q.born
  · rw [f.stream]; exact z.picks.grows z.good r q.settled hs q.steered q.asked
  · rw [f.tossed]; exact z.flags.grows r (fun _ _ => id) q.count fun _ _ => closed_same q.book
/-- The same when no commitment is made, opened or tested. -/
theorem Inv.calm (z : G.Inv m w s t) (st : Step G.P m m') (q : G.Quiet s.tossed m m') (f : Frame w w' s s') (e : w'.seals = w.seals)
    (e0 : m'.slot = m.slot) (at' : ∀ j B a u, m'.at' j B a = some u → m.at' j B a = some u)
    (e1 : m'.opened = m.opened) (e2 : m'.opener = m.opener) (e4 : m'.listed = m.listed) : G.Inv m' w' s' t :=
  z.frame st q f (e ▸ z.sealed.calm (z.good.grows st) e0 at' e1 e2 q.settled e4) fun _ _ _ _ _ _ h => e ▸ h
theorem Inv.keeps (z : G.Inv m w s t) : Frame w w s s := ⟨z.tied.seals, z.tied.body, z.tied.gate, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem Inv.still (z : G.Inv m w s t) {ρ : Type} (r : ρ) : G.Post (r, m, w) (r, { m with freed := l }, s) t := .inr ⟨rfl, ⟨l, rfl⟩, z⟩
theorem Inv.no (z : G.Inv m w s t) {ρ : Type} (r : ρ) : G.J t (pure (r, m, w)) (pure (r, { m with freed := l }, s)) G.Post :=
  .ret (z.still r)
theorem Inv.spoil (z : G.Inv m w s t) : G.Inv m.spoil w s t :=
  z.calm .spoil (.of rfl rfl rfl rfl rfl rfl) z.keeps rfl rfl (fun _ _ _ _ => id) rfl rfl rfl
theorem Inv.spoiled (z : G.Inv m w s t) {ρ : Type} (r : ρ) :
    G.J t (pure (r, m.spoil, w)) (pure (r, Memory.spoil { m with freed := l }, s)) G.Post := z.spoil.no r

/-! ## Tests -/
theorem right_seal (t z) : (G.R t).run (cell (.seal z)) (G.seals z) := G.right_cell t (.seal z)
theorem run_tests' {Z σ : Type} {R : Z → Type} {r : Runs R} (c : Code R E σ) (set : σ → Seals' → σ) (get : σ → Seals')
    (e1 : ∀ s v, get (set s v) = v) (e2 : ∀ s v v', set (set s v) v' = set s v') (e3 : ∀ s, set s (get s) = s)
    (t : ∀ st d o s, r.run (c.test st d o s) ((tested G.seals (get s) st d o).1, set s (tested G.seals (get s) st d o).2)) (stem L o) :
    ∀ l s, r.run (c.tests stem L o l s) ((testedAll G.seals stem L o l (get s)).1, set s (testedAll G.seals stem L o l (get s)).2)
  | [], s => r.same (r.ret _) (congrArg _ (e3 s).symm)
  | k :: l, s => r.seq (t ..) (r.same (r.map _ (run_tests' c set get e1 e2 e3 t stem L o l _))
      (by simp only [e1, e2, Falls.Wide.testedAll]))
theorem left_tests (w : Left E) (stem L o l) : G.L.run (G.codeL.tests stem L o l w)
    ((testedAll G.seals stem L o l w.seals).1, { w with seals := (testedAll G.seals stem L o l w.seals).2 }) :=
  run_tests' G.codeL (fun w v => { w with seals := v }) (·.seals) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    (fun _ _ _ _ => G.L.map _ (run_test left_seal ..)) ..
theorem right_tests (t) (s : Store E) (stem L o l) : (G.R t).run (G.codeR.tests stem L o l s)
    ((testedAll G.seals stem L o l s.seals).1, { s with seals := (testedAll G.seals stem L o l s.seals).2 }) :=
  run_tests' G.codeR (fun s v => { s with seals := v }) (·.seals) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    (fun _ _ _ _ => (G.R t).map _ (run_test (right_seal t) ..)) ..
/-- Tests keep the invariant. -/
theorem Inv.tested (z : G.Inv m w s t) {v} (a : More w.seals v) : G.Inv m { w with seals := v } { s with seals := v } t :=
  z.frame .same (.of rfl rfl rfl rfl rfl rfl) ⟨rfl, z.tied.body, z.tied.gate, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (z.sealed.more a)
    fun _ _ _ _ _ _ => a.stays.2
end Graupel.Resets.Wide.Scene

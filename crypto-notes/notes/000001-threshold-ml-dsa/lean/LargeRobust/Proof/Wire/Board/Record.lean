import LargeRobust.Proof.Wire.Board.Algebra

/-! # What the record keeps along the rules -/
noncomputable section
namespace LargeRobust.Wire.Board
open Common Common.KeyOnly SeedEngine Finset Function Classical
open LargeTables (Profile Listing)
variable {p : Profile} {W : Wires p} [Fintype W.E] {R : Rings W} {C C' : Finset p.Party} {B : Rec W} {v : View W} {N N' : Names W} {x x' : Values W}

def Fits : Use → View W → Prop
  | .list, v => v.toss = none | .number, v => v.toss ≠ none ∧ v.chal ≠ none ∧ v.poly = none | _, v => v.toss ≠ none ∧ v.chal ≠ none ∧ v.poly ≠ none
def Pair (y y' : View W × Names W × Values W) : Prop := y.1.list = y'.1.list →
  (∀ z ∈ [.coin y'.1.list.coin, .attempt y'.1.attempt, .kit y'.1.kit], y.2.1.of z = y'.2.1.of z) ∧ y.2.2.coin = y'.2.2.coin ∧
  (y.1.toss ≠ none → y'.1.toss ≠ none → y.1.chal = y'.1.chal → y.2.1.at y'.1 = y'.2.1.at y'.1 ∧ y.2.2.number = y'.2.2.number ∧ y.2.2.response = y'.2.2.response) ∧
  (y.1 = y'.1 → (y.2.2.bit ↔ y'.2.2.bit))
theorem Pair.symm {y y' : View W × Names W × Values W} (h : Pair y y') : Pair y' y := fun e => by
  obtain ⟨a, b, c, d⟩ := h e.symm
  have e₁ : y.1.attempt = y'.1.attempt := by rw [View.attempt, View.attempt, e]
  have e₂ : y.1.kit = y'.1.kit := by rw [View.kit, View.kit, e]
  refine ⟨fun z hz => (a z (by rwa [← e₁, ← e₂, e])).symm, b.symm, fun s t z => ?_, fun z => (d z.symm).symm⟩
  obtain ⟨m, n, o⟩ := c t s z.symm
  exact ⟨by simpa only [Names.at, e₁, e₂, z] using m.symm, n.symm, o.symm⟩
variable (C B) in
structure Good : Prop where
  pair : ∀ y ∈ B.read, ∀ y' ∈ B.read, Pair y y'
  who : ∀ v, ∀ j ∈ B.who v, j ∈ hon C v ∧ ∃ N x, (v, N, x) ∈ B.read
theorem Good.first : Good C ({} : Rec W) := ⟨nofun, by simp⟩
theorem pair_insert (h : Good C B) (a : B.Agrees v N x) : ∀ y ∈ insert (v, N, x) B.read, ∀ y' ∈ insert (v, N, x) B.read, Pair y y' := by
  rintro y (rfl | hy) y' (rfl | hy')
  exacts [fun _ => by simp, Pair.symm (a y' hy'), a y hy, h.pair y hy y' hy']
theorem Good.after (h : Good C B) {y : Post W} (a : B.Allows R C y) (r) : Good C (B.after y r) := by
  cases y with
  | send N v x j last =>
    refine ⟨pair_insert h a.2.2.2.2.1, fun u i hi => ?_⟩
    simp only [Rec.after, update_apply] at hi ⊢
    split_ifs at hi with c
    · subst c
      exact ⟨(mem_insert.1 hi).elim (· ▸ a.1) fun z => (h.who _ i z).1, N, x, .inl rfl⟩
    · exact ⟨(h.who u i hi).1, let ⟨N, x, z⟩ := (h.who u i hi).2; ⟨N, x, .inr z⟩⟩
  | bare o N v x j s => exact ⟨pair_insert h a.2.2.2.1, fun u i hi => ⟨(h.who u i hi).1, let ⟨N, x, z⟩ := (h.who u i hi).2; ⟨N, x, .inr z⟩⟩⟩
  | _ => exact ⟨h.pair, h.who⟩
theorem pts_same (h : Pair (v, N, x) (v, N', x')) (t : v.toss ≠ none) (b) : pts R C' b N v x = pts R C' b N' v x' := by
  obtain ⟨a, c, d, e⟩ := h rfl
  obtain ⟨d₁, d₂, d₃⟩ := d t t rfl
  dsimp only at a c d₁ d₂ d₃ e
  funext j
  simp only [pts, points, a (.coin v.list.coin) (by simp), a (.attempt v.attempt) (by simp), a (.kit v.kit) (by simp), c, d₁, d₂, d₃, e rfl]
theorem tm_list {w w' : View W} (h : Pair (w, N, x) (w', N', x')) (e : w.list = v.list) (e' : w'.list = v.list) (b b' k k') :
    tm R C C' b k N v x .list = tm R C C' b' k' N' v x' .list := by
  obtain ⟨a, c, -⟩ := h (e.trans e'.symm)
  dsimp only at a c
  funext j l
  simp only [tm, term, pts, points, ← e', a (.coin w'.list.coin) (by simp), c, reduceCtorEq, or_self, and_false, if_false]
theorem tm_same {u} (h : Pair (v, N, x) (v, N', x')) (f : Fits u v) (b k) : tm R C C' b k N v x u = tm R C C' b k N' v x' u := by
  by_cases c : u = .list
  · subst c; exact tm_list h rfl rfl ..
  · funext j; rw [tm, tm, pts_same h (by cases u <;> first | exact (c rfl).elim | exact f.1)]

end LargeRobust.Wire.Board

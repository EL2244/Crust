import Refine.Yedoma.Proof.Layout.Loose
import Refine.Yedoma.Proof.Lines.Hold
import Refine.Yedoma.Proof.Sorting.Holds
import Refine.Yedoma.Proof.Deal.Lasts
import Refine.Yedoma.Proof.Builder.Clear
/-! # The words of lines, and the lines that they hold -/
set_option linter.unusedSectionVars false
namespace Refine.Yedoma
open Aeneas Aeneas.Std Rust yedoma Builder Program Deal
open _root_.seed_engine.program (Wire Public Picks Ring Family)
open _root_.ExactSeeds.Lines (Bit bit num)

theorem Code.row_congr {R : Type} [CommRing R] {k : Code} {n l : ℕ} {x y : ℕ → ℕ → R} (hl : l < n)
    (h : ∀ w < k.words, ∀ i < n, x w i = y w i) : k.row n x l = k.row n y l := by
  cases k with
  | leaders f =>
    simp only [Code.row, Finset.sum_apply]
    exact Finset.sum_congr rfl fun w m => h w (Finset.mem_range.1 m) l hl
  | circulant c =>
    have turn : ∀ e (a b : ℕ → R), (∀ i < n, a i = b i) → ∀ i < n, Code.turn c.size n e a i = Code.turn c.size n e b i :=
      fun e a b h i _ => h _ (Nat.mod_lt _ (by omega))
    have fold : ∀ (l : List (ℕ × Bool)) (a b : ℕ → R), (∀ i < n, a i = b i) → ∀ i < n,
        l.foldl (fun u e => if e.2 then u - Code.turn c.size n e.1 u else u + Code.turn c.size n e.1 u) a i =
        l.foldl (fun u e => if e.2 then u - Code.turn c.size n e.1 u else u + Code.turn c.size n e.1 u) b i := by
      intro l
      induction l with
      | nil => exact fun _ _ h => h
      | cons e l ih =>
        refine fun a b h => ih _ _ fun i hi => ?_
        dsimp only
        split <;> simp [h i hi, turn e.1 a b h i hi]
    simp only [Code.row, Pi.add_apply]
    rw [h 0 (by simp [Code.words]) l hl, turn _ _ _ (fold _ _ _ fun i hi => ?_) l hl]
    simp only [Pi.add_apply]
    rw [h 1 (by simp [Code.words]; omega) i hi]
    cases e : c.third with
    | none => rfl
    | some r => simp only [Option.elim]; rw [turn r _ _ (h 2 (by simp [Code.words, e])) i hi]

/-- D' gives the early digits of D. -/
def Deal.Same (D D' : Dealing) : Prop := D'.code = D.code ∧ ∀ d x, x.1 < D.entries.length → D.entries[x.1]!.late = false → D'.part d x = D.part d x
theorem Values.line_same (V : Values) {D D' L} (h : Same D D') (c : Covers D L) (e : Early D L) : V.line D' L = V.line D L := by
  funext k
  have : ∀ (w d : ℕ), L.words[w]!.filterMap (D'.part d) = L.words[w]!.filterMap (D.part d) := fun w d => List.filterMap_congr fun x m => by
    by_cases hw : w < L.words.length
    · have m' : L.words[w]! ∈ L.words := by simp [hw]
      exact h.2 d x ((c.2.2.2 _ m').2.2 x m).1 (e _ m' x m)
    · simp [hw, default] at m
  simp only [Values.line, this, h.1]
theorem mapM_at {σ α β : Type} [Inhabited α] [Inhabited β] {g : α → Does σ β} {P : α → β → Prop} (h : ∀ a s b t, g a s = some (b, t) → P a b)
    {l : List α} {m s t} (e : l.mapM g s = some (m, t)) : List.Forall₂ P l m := by
  induction l generalizing m s with
  | nil => cases e; exact .nil
  | cons a l ih =>
    obtain ⟨b, s', m', e1, e2, rfl⟩ : ∃ b s' m', g a s = some (b, s') ∧ l.mapM g s' = some (m', t) ∧ m = b :: m' := by
      simp only [List.mapM_cons, run_bind, run_pure] at e
      obtain ⟨b, s', e1, m', s'', e2, e3⟩ := e
      cases e3; exact ⟨b, s', m', e1, e2, rfl⟩
    exact .cons (h _ _ _ _ e1) (ih e2)

variable [X : Engine] {E : Sight} {V : Values} {u : Built}
theorem open_same {D D' : Dealing} {n r s s'} (h : Dealt D n) (e : D.open true r s = some (D', s')) : Same D D' := by
  simp only [Dealing.open, run_bind, run_need, run_pure] at e
  obtain ⟨_, _, -, es, s₁, e1, bs, s₂, e2, e3⟩ := e
  cases e3
  have h1 := mapM_at (P := fun a b : Entry => a.late = false → b = a) (fun a s b t e hl => by simp [hl] at e; exact e.1.symm) e1
  have h2 := mapM_at (P := fun a b : Bin => a.late = false → b = a) (fun a s b t e hl => by simp [hl] at e; exact e.1.symm) e2
  refine ⟨rfl, fun d x hx hl => ?_⟩
  have e1 : es[x.1]? = D.entries[x.1]? := by
    have := h1.length_eq
    rw [List.getElem?_eq_getElem hx, List.getElem?_eq_getElem (by omega)]
    exact congrArg some ((List.forall₂_iff_get.1 h1).2 x.1 hx (by omega) (by simpa [hx] using hl))
  simp only [Dealing.part, e1, List.getElem?_eq_getElem hx, Option.bind_eq_bind, Option.bind_some]
  split
  · rename_i j b first eo
    obtain ⟨hb, k, hk, -⟩ := (h.entries x.1 hx).2.2.2.2.2 j b first (by simpa [hx] using eo)
    have hl' := ((h.bins b hb).2.2.2.2 x.1 (List.mem_of_getElem? hk)).2.2.1
    have := h2.length_eq
    rw [List.getElem?_eq_getElem hb, List.getElem?_eq_getElem (show b < bs.length by omega),
      show bs[b]'(by omega) = D.bins[b] from (List.forall₂_iff_get.1 h2).2 b hb (by omega) (by rw [hl] at hl'; simpa [hb] using hl'.symm)]
  · rfl

theorem shows_replied {p c} (h : (loose E V).Shows u p c) : u.net.Replied c u.net.last p ∧ ∀ x ∈ u.net.shown p, 0 < x.ready :=
  ⟨let ⟨x, h1, h2, h3, h4, h5, h6, _⟩ := h.1; ⟨x, h1, h2, h3, h4, h5, h6⟩, h.2⟩
/-- What the steps of a layout take from the parts below. -/
structure Below (E : Sight) : Prop where (B : Builds E) (serves : Serves E) (deal : DealBuilt) (pieces : Pieces.PiecesReturn)
theorem Below.C (H : Below E) : Clear Builder.gates (loose E V) := clear_loose H.B (Proof.builderClear E V H.B)
/-- The words of lines whose entries are open hold these lines. -/
theorem Below.words (H : Below E) {D : Dealing} {L : Lines} (hD : Dealt D u.net) (c : Covers D L)
    (o : ∀ w ∈ L.words, ∀ x ∈ w, ∃ r, Opened D u.net D.entries[x.1]!.late r) :
    (loose E V).Gives (2 ^ 13) u (D.words L) fun words u' => (loose E V).Words u' D.code L.count (width L.long) words ∧
      (V.Agree u'.net → ∀ l < L.count, (loose E V).line D.code L.count (width L.long) words l = V.line D L l) := by
  refine (loosen (((H.deal E V H.B u).2 D hD).2.2 L c o)).imp fun words u' _ h => ⟨h.1, fun g l hl => ?_⟩
  simp only [Reading.line, Values.line]
  rw [Code.row_congr hl fun w hw i hi => ?_]
  have hw' : w < words.length := by rw [h.1.2.2.1]; exact hw
  congr 1
  refine Finset.sum_congr rfl fun d hd => ?_
  dsimp only
  rw [← h.2 w hw' d (Finset.mem_range.1 hd) g i hi]
  simp [hw', loose, Reading.row]
theorem Below.latest (H : Below E) {l : List Public} {k} (h : ∀ p ∈ l, ∃ c, u.net.Replied c u.net.last p) :
    (loose E V).Gives k u (Pieces.latest l) fun r u' => u' = u ∧ r ≤ u.net.last ∧ (∀ p ∈ l, ∀ c r', u.net.Replied c r' p → u.net.Replied c r p) ∧
      (l ≠ [] → ∃ p ∈ l, ∃ x ∈ u.net.shown p, x.ready = r) :=
  ((loosen ((H.pieces E V H.B H.serves).1 u l fun p m => by obtain ⟨c, x, h1, -, -, -, -, h2⟩ := h p m; exact ⟨x, h1, h2⟩)).more (by omega)).imp
    fun r u' _ g => ⟨g.1, g.2.1, fun p m c r' ⟨x, h1, h2, h3, h4, h5, _⟩ => ⟨x, h1, h2, h3, h4, h5, g.2.2.1 p m x h1⟩, g.2.2.2⟩
theorem Below.latest_bind (H : Below E) {l : List Public} {k} {β : Type} {f : ℕ → Makes β} {q : β → Built → Prop}
    (h : ∀ p ∈ l, ∃ c, u.net.Replied c u.net.last p) (hf : ∀ r, r ≤ u.net.last → (∀ p ∈ l, ∀ c r', u.net.Replied c r' p → u.net.Replied c r p) →
      (l ≠ [] → ∃ p ∈ l, ∃ x ∈ u.net.shown p, x.ready = r) → (loose E V).Gives k u (f r) q) : (loose E V).Gives k u (Pieces.latest l >>= f) q :=
  H.C.bind (H.latest (k := 0) h) (by omega) fun r _ _ g => g.1 ▸ hf r g.2.1 g.2.2.1 g.2.2.2

end Refine.Yedoma

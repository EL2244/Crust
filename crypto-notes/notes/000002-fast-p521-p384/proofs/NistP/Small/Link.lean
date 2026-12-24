import NistP.Small.Check.Link
import NistP.Word.Embed
import Isa.Sym.OpLemmas
namespace NistP.Small
open Isa
variable {F : Calls}

theorem width_move (t) (s : Stmt) : (moveStmt t s).width = s.width := by cases s <;> rfl

theorem catNat_move (σ : Nat → W) (t : Atom → Atom) (ht : ∀ v, t (.c v) = .c v) : ∀ l : List Slice,
    catNat σ (l.map fun s => { s with src := t s.src }) = catNat (fun j => (t (.n j)).eval σ) l
  | [] => rfl
  | s :: l => by
    simp only [List.map_cons, catNat, catNat_move σ t ht l]
    cases s.src <;> simp [ht, Atom.eval]

theorem sat_move {σ : Nat → W} {t : Atom → Atom} (ht : ∀ v, t (.c v) = .c v) {k off : Nat} (hn : ∀ j, k ≤ j → t (.n j) = .n (j - k + off)) :
    ∀ (l : List Stmt) (i : Nat), k ≤ i → Sat F σ (i - k + off) (l.map (moveStmt t)) → Sat F (fun j => (t (.n j)).eval σ) i l
  | [], _, _, _ => trivial
  | s :: l, i, hi, h => by
    have ev (a : Atom) : (t a).eval σ = a.eval fun j => (t (.n j)).eval σ := by cases a <;> simp [ht, Atom.eval]
    refine ⟨?_, sat_move ht hn l _ (by omega) (by have := h.2; rwa [width_move, show i - k + off + s.width = i + s.width - k + off by omega] at this)⟩
    have := h.1
    cases s with
    | op o a b c => simp only [Stmt.Sat, moveStmt, ← ev, hn i hi] at this ⊢; exact this
    | cat c => simpa only [Stmt.Sat, moveStmt, catEval, catNat_move σ t ht, hn i hi, Atom.eval] using this
    | sel x alts =>
      simp only [Stmt.Sat, moveStmt, ← ev, hn i hi] at this ⊢
      refine this.trans ?_
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
      cases alts[((t x).eval σ).toNat]? <;> simp [ht]
    | app f args n =>
      intro j hj
      have := this j hj
      rw [List.map_map, show ((·.eval σ) ∘ t) = _ from funext ev] at this
      rw [← this]; dsimp only; rw [hn _ (by omega), show i + j - k + off = i - k + off + j by omega]; rfl
    | assert a => trivial

theorem widths_eq : ∀ l : List Stmt, Sym.widths l = (l.map (·.width)).sum ∧ bodyWidth l = (l.map (·.width)).sum
  | [] => ⟨rfl, rfl⟩
  | s :: l => by simp [Sym.widths, bodyWidth, widths_eq l]

theorem fine_eval {f : Fn} (h : fine f) {σ : Nat → W} {x} (hin : ∀ i, i < f.nIn → σ i = x.getD i 0) (S : Sat F σ f.nIn f.body) :
    f.outs.map (·.eval σ) = f.eval F x := by
  simp only [fine, Bool.and_eq_true, List.all_eq_true] at h
  have := Sat.unique f.body f.nIn h.1 (fun i hi => (hin i hi).trans (f.nodes_in F x i hi).symm) S (f.nodes_sat F x h.1)
  rw [(widths_eq _).2] at this
  exact List.map_congr_left fun a ha => Atom.eval_congr this (h.2 a ha)

/-- STATUS: `link f g` computes g after f. -/
theorem link_eval {f g : Fn} (hf : fine f) (hg : fine g) (h : wfBody f.nIn (link f g).body) (x : List W) :
    (link f g).eval F x = g.eval F (f.eval F x) := by
  have S := (link f g).nodes_sat F x h
  have I := (link f g).nodes_in F x
  rw [Fn.eval]
  generalize (link f g).nodes F.fn x = σ at S I
  simp only [link, Sym.sat_append] at S I ⊢
  rw [(widths_eq _).1] at S
  have e := fine_eval hf I S.1
  generalize ht : moveAtom _ _ = t at S
  have hc : ∀ v, t (.c v) = .c v := fun v => ht ▸ rfl
  have hn : ∀ j, g.nIn ≤ j → t (.n j) = .n (j - g.nIn + size f) := fun j hj => by simp [← ht, moveAtom, Nat.not_lt.2 hj]
  rw [← fine_eval hg (σ := fun j => (t (.n j)).eval σ) (fun i hi => ?_) (sat_move hc hn _ _ (Nat.le_refl _) (by simpa [size] using S.2)), List.map_map]
  · exact List.map_congr_left fun a _ => by cases a <;> simp [hc, Atom.eval]
  · simp only [← ht, moveAtom, ← e, Array.size_map, Array.size_range, hi, if_true]
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_range, hi, if_true, List.getD_eq_getElem?_getD, List.getElem?_map,
      Option.map_some, Option.getD_some, List.getElem?_toArray]
    cases f.outs[i]? <;> rfl

end NistP.Small

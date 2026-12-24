import KeyMoves.Witness.EchoRounds
import KeyMoves.Proof.ShiftValues

/-! # Disclosure after the echo of round 6: the runs, the deal and the reply on it -/
namespace KeyMoves.Witness.Echo
open Finset Function Common

/-- What the play fixes before it reads the table: leaves, names and the points of the old lines. -/
structure Cast where (leaf : Role → Role → Leaf T₀) (rid src : ℕ) (point : Role → F × F)
def peers (j : Role) : List Role := [old 1, old 2, old 4, new 1, new 2, new 4].filter fun l => l ≠ j ∧ ¬ (l.new ∧ j.new)
def others (j : Role) : List Role := [old 1, old 2, old 4].filter (· ≠ j)
variable (y : Cast) (t : Pos T₀ → Val T₀)
/-- The parts of a run that stay. -/
def Cast.Fresh (j : Role) (r : Run T₀) : Prop := r.invite = plan y.src ∧ r.me = j ∧ r.task = some task ∧ r.rid = y.rid ∧ r.point = y.point j ∧
  ∀ l ∈ peers j, r.out l = some (y.leaf j l) ∧ r.got l = some (y.leaf l j)
def Cast.tags (s : ℕ) (j : Role) (th : ℕ) (xs : List (Role × Entry T₀)) : List (Key T₀ × Word T₀) :=
  xs.map fun x => ((y.leaf x.1 j).tagKey, .tag s j x.1 th (y.leaf j x.1).ct x.2)
def size (j : Role) : ℕ := if j.new then 2 else 1
def clear (i : ℕ) (j : Role) : List (Cell T₀) × F := dealtV D₂ t rings (.seed i 0) 1 1 j
def Cast.pad (i : ℕ) (j : Role) : List (Cell T₀) × F := let k := runKey y.leaf y.rid j (old i)
  ((List.range (size j)).map fun h => (t (some k, D₂.H (.deal y.rid (old i) j h))).1, (t (some k, D₂.H (.coinPad y.rid (old i) j))).1.2)
def Cast.dealt (i : Role) : List (Val T₀) := ((peers i).map fun l =>
  (List.zipWith (· + ·) (clear t i.index l).1 (y.pad t i.index l).1).map ofCell ++ if l.new then [] else [ofCheck ((clear t i.index l).2 + (y.pad t i.index l).2)]).flatten

variable {y t} {j l : Role} {r : Run T₀} {st : State T₀}
theorem f₀ : K₀.f = 1 := by decide
theorem f₁ : K₁.f = 1 := by decide
theorem rising₃ : rising S₃ = [1, 2, 4] := by decide
theorem ring_at (p : Place) : D₂.at p = rings := rfl
theorem runKey_symm (hl : l ∈ peers j) (hj : j ∈ four) : runKey y.leaf y.rid j l = runKey y.leaf y.rid l j := by
  have : ∀ j ∈ four, ∀ l ∈ peers j, ((j.new = false ∧ l.new = true) ∨ (j.new = l.new ∧ j.index < l.index)) ↔
    ¬ ((l.new = false ∧ j.new = true) ∨ (l.new = j.new ∧ l.index < j.index)) := by decide
  simp only [runKey, this j hj l hl, ite_not]
namespace Cast.Fresh
variable (f : y.Fresh j r)
include f
theorem sets : r.sets = (S₃, S₃) := by rw [Run.sets, f.2.2.1]; rfl
theorem others_eq : r.others = others j := by rw [Run.others, f.sets, f.2.1]; rfl
theorem key (hl : l ∈ peers j) : r.key D₂ l = runKey y.leaf y.rid j l := by
  simp only [Run.key, f.2.2.2.2.2 l hl, f.2.1, f.2.2.2.1, runKey]
theorem rows {p} (live : st.Live D₂ p 0 r) (s : ℕ) : val t (st.rowsRun D₂ p 0 s) = if r.step = s then some (r, K₀, K₁) else none := by
  obtain ⟨⟨K, u, a⟩, b⟩ := live
  by_cases e : r.step = s <;> simp [State.rowsRun, State.run, State.seat, a.named, a.gone, a.seat, b, e, f.1, plan]
theorem tags_eq (s : ℕ) {xs : List (Role × Entry T₀)} (h : ∀ x ∈ xs, x.1 ∈ peers j) : r.tags s xs = y.tags s j r.th xs := by
  rw [Run.tags, Cast.tags, ← List.filterMap_eq_map]
  exact List.filterMap_congr fun x hx => by simp [f.2.2.2.2.2 _ (h x hx), f.2.1]
theorem tags_others (hj : j ∈ four) (s : ℕ) (x : Entry T₀) : r.tags s (r.others.map (·, x)) = y.tags s j r.th ((others j).map (·, x)) := by
  rw [f.others_eq, f.tags_eq]; simpa using (by decide : ∀ j ∈ four, ∀ l ∈ others j, l ∈ peers j) j hj
theorem hears {s x} (hl : l ∈ peers j) (h : st.Tagged D₂ (y.leaf j l).tagKey (.tag s l j r.th (y.leaf l j).ct x)) : r.Hears D₂ st s l x :=
  ⟨_, (f.2.2.2.2.2 l hl).1, _, (f.2.2.2.2.2 l hl).2, f.2.1 ▸ h⟩
end Cast.Fresh

theorem dealt_val (R seed f f' l) : val t (dealt D₂ R seed f f' l) = some (dealtV D₂ t R seed f f' l) := val_dealt ..
theorem pads_val (l i j : Role) (c : ℕ) : val t (r.pads D₂ l i j c) = some (r.padsV D₂ t l i j c) := val_pads ..
theorem length_dealt (R seed l) : (dealtV D₂ t R seed 1 1 l).1.length = size l := length_dealtV ..
theorem go_deal (hj : j ∈ [old 1, old 2]) (live : st.Live D₂ (pl j) 0 r) (f : y.Fresh j r) (step : r.step = 2) :
    val t (deal D₂ st (pl j) 0) = some (y.dealt t j, st.putRun (pl j) 0 (some { r with step := 3 })) := by
  obtain ⟨e₁, e₂, e₃, e₄⟩ : j.new = false ∧ others j ++ roles ∅ S₃ = peers j ∧ old j.index = j ∧ j ∈ four :=
    (by decide : ∀ j ∈ [old 1, old 2], j.new = false ∧ others j ++ roles ∅ S₃ = peers j ∧ old j.index = j ∧ j ∈ four) j hj
  simp only [deal, val_bind, f.rows live, step, if_true, Option.bind_some, val_guard, f.2.1, e₁, f.others_eq, f.sets, e₂, f₀, f₁]
  rw [val_mapM t _ _ _ fun l _ => by rw [val_bind, dealt_val, Option.bind_some, val_bind, pads_val]; rfl]
  refine congrArg (fun x => some (List.flatten x, _)) (List.map_congr_left fun l hl => ?_)
  simp only [Run.padsV, f.key hl, runKey_symm hl e₄, f.2.2.2.1, length_dealt, Cast.pad, e₃, clear, pl, e₁, ring_at]
  rfl

/-- The two outputs of a dealing by lines 1 and 2, laid into one cell. -/
def join₂ (a b : Cell T₀) : Cell T₀ := ((a.1.1 + b.1.1, a.1.1 + 2 * b.1.1), a.2 + b.2)
variable (y t) in
/-- The values that a role holds after the deal. -/
def Cast.Vals (j : Role) (r : Run T₀) : Prop := let cell (h : ℕ) := join₂ ((clear t 1 j).1.getD h 0) ((clear t 2 j).1.getD h 0)
  if j.new then r.row = [cell 0, cell 1] else r.mask = cell 0 ∧ r.share = (clear t 1 j).2 + (clear t 2 j).2
def Cast.mine (y : Cast) (j : ℕ) : List (ℕ × Seal T₀) := listed (K₁.all.erase j) (hashes y.rid j)
def Cast.th₂ (y : Cast) : ℕ := D₂.H (.seeds y.rid (listed S₃ seeds))
def Cast.tags₃ (y : Cast) (j : Role) := y.tags 3 j y.th₂ (if j.new then (others j).map (·, .seals (y.mine j.index)) else (others j).map (·, .empty))
def Cast.salts (y : Cast) (j : Role) : List (Key T₀) := if j.new then (rising (K₁.all.erase j.index)).map (saltOf D₂ (pl j) y.rid K₁) else []
theorem sub_pads {a p : List (Cell T₀)} (h : a.length = p.length) : List.zipWith (· - ·) (List.zipWith (· + ·) a p) p = a := by
  induction a generalizing p with
  | nil => simp
  | cons x a ih => cases p <;> simp_all
theorem outputs₃ {M : Type} [AddCommGroup M] [Module F M] (w : ℕ) (x : ℕ → M) (h : Fin w) :
    rings.outputs S₃ w x h = x 1 + (2 : F) ^ h.val • x 2 + (4 : F) ^ h.val • x 4 := by simp [Rings.outputs, rings, add_assoc]
theorem join_cell {w : ℕ} (hw : w = 2) (x : ℕ → Cell T₀) (h : x 4 = 0) : rings.joinCell w (rings.outputs S₃ w x) = join₂ (x 1) (x 2) := by
  subst hw
  show (((rings.outputs S₃ 2 x 0).1.1, (rings.outputs S₃ 2 x 1).1.1), (rings.outputs S₃ 2 x 0).2) = _
  simp [outputs₃, join₂, h]
theorem join_coin {w : ℕ} (hw : w = 2) (x : ℕ → F) (h : x 4 = 0) : rings.joinCoin w (rings.outputs S₃ w x) = x 1 + x 2 := by
  subst hw
  show rings.outputs S₃ 2 x 0 = _
  simp [outputs₃, h]
theorem length_clear (i : ℕ) (j : Role) : (clear t i j).1.length = size j := length_dealtV ..
theorem length_pad (i : ℕ) (j : Role) : (y.pad t i j).1.length = size j := by simp [Cast.pad]

theorem go_bind {g : ℕ → List (Cell T₀) × F} (hj : j ∈ four) (live : st.Live D₂ (pl j) 0 r) (f : y.Fresh j r) (step : r.step = if j.new then 2 else 3)
    (th : r.th = y.rid) (g₄ : g 4 = y.pad t 4 j) (g₁ : ∀ i ∈ [1, 2], old i ≠ j →
      g i = (List.zipWith (· + ·) (clear t i j).1 (y.pad t i j).1, if j.new then 0 else (clear t i j).2 + (y.pad t i j).2)) :
    ∃ st' r', val t (bind D₂ st (pl j) 0 seeds g) = some ([], st') ∧ Moved st j r' (y.tags₃ j) (y.salts j) st' ∧
      y.Fresh j r' ∧ r'.step = 4 ∧ r'.th = y.th₂ ∧ Cast.Vals t j r' ∧ (j.new → r'.seals = [(j.index, y.mine j.index)]) := by
  have rows : val t (st.rowsRun D₂ (pl j) 0 2 <|> st.rowsRun D₂ (pl j) 0 3) = some (r, K₀, K₁) := by
    rw [val_orElse t (plain_rowsRun ..), f.rows live, f.rows live, step]; split <;> rfl
  obtain ⟨e₁, e₂, e₃, e₄⟩ : (∀ i ∈ [1, 2, 4], old i ≠ j → old i ∈ peers j) ∧ old 4 ≠ j ∧ (j.new = false → j.index ≠ 4) ∧ (j.new → roles S₃ ∅ = others j ∧ j.index ≠ 4) :=
    (by decide : ∀ j ∈ four, (∀ i ∈ [1, 2, 4], old i ≠ j → old i ∈ peers j) ∧ old 4 ≠ j ∧ (j.new = false → j.index ≠ 4) ∧
      (j.new → roles S₃ ∅ = others j ∧ j.index ≠ 4)) j hj
  have sub : ∀ l ∈ others j, l ∈ peers j := (by decide : ∀ j ∈ four, ∀ l ∈ others j, l ∈ peers j) j hj
  have pads {i} (hi : i ∈ [1, 2, 4]) (ne : old i ≠ j) : r.padsV D₂ t ⟨false, i⟩ ⟨false, i⟩ j (size j) = y.pad t i j := by
    simp only [Run.padsV, f.key (l := ⟨false, i⟩) (e₁ i hi ne), f.2.2.2.1]; rfl
  have len : ∀ i ∈ S₃, (⟨false, i⟩ : Role) ≠ j → (g i).1.length = size j := fun i hi ne => by
    rcases (by simpa using hi : i = 1 ∨ i = 2 ∨ i = 4) with rfl | rfl | rfl
    iterate 2 rw [g₁ _ (by decide) ne]; simp [length_clear, length_pad]
    rw [g₄, length_pad]
  have test : if j.new then r.step = 2 else r.step = 3 ∧ seeds j.index = .seed (pl j) 0 := by
    cases e : j.new <;> simp [step, e, seeds, pl, e₃]
  let took (i : ℕ) : List (Cell T₀) × F := if i = 4 then (List.replicate (size j) 0, 0) else
    ((clear t i j).1, if j.new then (if old i = j then 0 else - (y.pad t i j).2) else (clear t i j).2)
  have sz : (if j.new then 1 + 1 else 1) = size j := rfl
  simp only [KeyMoves.bind, val_bind, rows, Option.bind_some, val_guard, f.2.1, f.sets, f₀, f₁, sz, if_pos test, if_pos len, rising₃]
  rw [val_mapM t _ _ (fun i => (i, took i)) fun i hi => by
    by_cases ne : old i = j
    · subst ne
      rw [if_pos (show (⟨false, i⟩ : Role) = old i from rfl), val_map, dealt_val]
      simp only [took, show i ≠ 4 from e₃ rfl, if_false]; rfl
    · rw [if_neg (show ¬ (⟨false, i⟩ : Role) = j from ne), val_bind, pads_val, Option.bind_some, pads hi ne, val_pure]
      rcases (by simpa using hi : i = 1 ∨ i = 2 ∨ i = 4) with rfl | rfl | rfl
      iterate 2 rw [g₁ _ (by decide) ne, sub_pads (by rw [length_clear, length_pad])]; cases e : j.new <;> simp [took, e, ne]
      simp [took, g₄, ← length_pad (y := y) (t := t) 4 j]]
  have w : #r.sets.1 - K₀.f = 2 := by rw [f.sets]; decide
  have cell (h : ℕ) (hh : h < size j) := join_cell w (fun i => ((([1, 2, 4].map fun i => (i, took i)).lookup i).getD ([], 0)).1.getD h 0)
    (by simp [took, List.lookup, hh])
  rw [Option.bind_some]
  cases e : j.new
  · rw [if_neg (by simp)]
    refine ⟨_, _, rfl, ⟨rfl, congrArg (st.logs.tags ++ List.map _ ·) ((Cast.Fresh.tags_others (y := y) (by exact ⟨f.1, rfl, f.2.2⟩) hj 3 _).trans ?_), ?_, rfl⟩,
      ⟨f.1, rfl, f.2.2⟩, rfl, by rw [th]; rfl, ?_, by simp⟩
    · rw [Cast.tags₃, e, th]; rfl
    · simp [Cast.salts, e]
    · rw [Cast.Vals, if_neg (by simp [e])]
      refine ⟨?_, (join_coin w _ rfl).trans (by simp [took, List.lookup, e])⟩
      have : size j = 1 := by simp [size, e]
      simp only [this]; exact cell 0 (by omega)
  · rw [if_pos rfl]
    have mine (c : ℕ → Cell T₀) : ((rising (K₁.all.erase j.index)).map fun u => (u, saltOf D₂ (pl j) r.rid K₁ u, c u)).map (fun z => (z.1, Seal.honest z.2.1)) =
        y.mine j.index := by simp [Cast.mine, listed, hashes, (e₄ e).2, pl, e, f.2.2.2.1]
    refine ⟨_, _, rfl, ⟨rfl, congrArg (st.logs.tags ++ List.map _ ·) ((Cast.Fresh.tags_eq (y := y) (j := j) (by exact ⟨f.1, rfl, f.2.2⟩) 3 ?_).trans ?_), ?_, rfl⟩,
      ⟨f.1, rfl, f.2.2⟩, rfl, by rw [th]; rfl, ?_, fun _ => by rw [mine]⟩
    · rw [(e₄ e).1]; simpa using sub
    · rw [mine, (e₄ e).1, Cast.tags₃, e, th]; rfl
    · simp [Cast.salts, e, f.2.2.2.1]
    · rw [Cast.Vals, if_pos e]
      have : size j = 2 := by simp [size, e]
      simp only [this]; exact congrArg₂ (fun a b => [a, b]) (cell 0 (by omega)) (cell 1 (by omega))

end KeyMoves.Witness.Echo

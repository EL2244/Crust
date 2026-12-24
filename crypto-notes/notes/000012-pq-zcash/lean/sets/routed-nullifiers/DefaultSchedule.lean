import ExclusionSafety
import BinomialSchedule
/-! Theorem 1 on the binomial schedule, accepted chains at the default parameters, and double spends when a rule is dropped. -/
namespace ExclusionSafety
open RoutedTileTables

/-- The scheme of section 2 on the schedule B(jQ, w, k), with its unit nodes. An inner node is its interval. -/
def scheduled {Note Id Lab Br Salt Key : Type} (L G w k B : Nat) (f0 : Nat → Nat) (birth : Note → Nat) (p : Note → Nat → Id)
    (r : Note → Nat × Nat → Lab) (tr : Id → Br) (kE : Tile (Nat ⊕ Nat × Nat) Salt → Id → Key)
    (kI : Tile (Nat ⊕ Nat × Nat) Salt → Option Lab → Id → Key) : Era Note (Nat × Nat) Id Lab Br Salt Key :=
  { E := L, G, Q := len w k, B, f0, inner := inner w k, eraOf := fun v => v.1 / len w k, birth, p, r, tr, kE, kI }

/-- No double spend on the schedule, for any identifiers, labels and tile keys and any monotone frontier. -/
theorem scheduled_no_double_spend {Note Id Lab Br Salt Key : Type} [DecidableEq Note] [DecidableEq Id] [DecidableEq Lab]
    [DecidableEq Br] [DecidableEq Salt] [DecidableEq Key] {L G w k B f0 birth p r tr kE kI} (hw : 0 < w)
    (hB : B ≤ (w + k).choose k) (hf : Monotone f0) (evs) {st}
    (h : run (scheduled (Note := Note) (Id := Id) (Lab := Lab) (Br := Br) (Salt := Salt) (Key := Key)
      L G w k B f0 birth p r tr kE kI).params init evs = some st) :
    (st.spent.map Prod.fst).Nodup ∧ (st.spent.map Prod.fst).Subperm (st.outs.map Prod.fst) :=
  era_no_double_spend _ (len_pos w k) hB hf (fun e v hv => ((inner_spec w k e hw).2.2.2 v hv).2.2) evs h

/-! The defaults: L = 4096, G = 512, w = 4, k = 5 (Q = 126), B = 3. A note is (birth, index). Identifiers and labels are
numbers that differ between notes and between nodes, and a tile key is the pair (label, identifier). -/
namespace Default
abbrev N := Nat × Nat
def X (B : Nat) (f0 : Nat → Nat) : Era N (Nat × Nat) Nat Nat Nat Unit (Option Nat × Nat) :=
  scheduled 4096 512 4 5 B f0 (·.1) (fun n j => 1000 * n.2 + j) (fun n v => 1000000 * n.2 + 1000 * v.1 + v.2) id
    (fun _ i => (none, i)) fun _ l i => (l, i)
/-- the frontier when tiles are on time: f0(h) = U(h - Δ), with G + φ + Λ + Δ = 3,584 -/
def prompt (h : Nat) : Nat := (h - 3584) / 4096
theorem prompt_mono : Monotone prompt := fun _ _ h => Nat.div_le_div_right (by omega)
def P := (X 3 prompt).params
theorem good : Good P := Era.good _ (by decide) (by decide) prompt_mono fun e v hv => ((inner_spec 4 5 e (by omega)).2.2.2 v hv).2.2
abbrev T := Tile (Nat ⊕ Nat × Nat) Unit × List (Option Nat × Nat)
def eraT (j : Nat) (ks : List (Option Nat × Nat)) : T := (⟨.inl j, 126 * j, 126 * j + 126, ()⟩, ks)
def inT (lo hi : Nat) (ks : List (Option Nat × Nat)) : T := (⟨.inr (lo, hi), lo, hi, ()⟩, ks)
def a : N := (1, 1)
def b : N := (1, 2)
def c : N := (300, 3)
/-- the main tiling of [0, 377): two eras and five inner tiles. Note b is spent in epoch 1, and note c in epoch 300. -/
def tiling : List T := [eraT 0 [(none, 2000)], eraT 1 [], inT 252 308 [(some 3252308, 3002)], inT 308 343 [], inT 343 363 [],
  inT 363 373 [], inT 373 377 []]
def cover : List (Slot (Nat ⊕ Nat × Nat) Unit (Option Nat × Nat)) := tiling.map (·, false)
open Event in
def history : List (Event N (Nat ⊕ Nat × Nat) (EPay (Nat × Nat) Nat Nat Nat) Unit (Option Nat × Nat)) :=
  [wait 4096, out a, out b, wait 10, spend 4100 1 0 b (.fromLeaf 4096) [], wait (299 * 4096), out c, wait 10,
    spend 1228815 300 299 c (.fromLeaf 1228810) [(eraT 0 [], true)], wait (78 * 4096)] ++ tiling.map fun t => cert t.1 t.2
def spent (P : Params N (Nat ⊕ Nat × Nat) (EPay (Nat × Nat) Nat Nat Nat) Unit (Option Nat × Nat)) (evs) :=
  (run P init evs).map (·.spent)

/-- A note born in epoch 1 is spent in epoch 378 with seven lookups. -/
theorem old_note_spent : spent P (history ++ [.spend 1548300 378 377 a (.fromLeaf 4096) cover]) =
    some [(a, 378), (c, 300), (b, 1)] := by decide +kernel
/-- A spend that carries on from a checkpoint, and then one outside the basic form of C1: its anchor is 4,096 blocks old, it
is filed one epoch after the anchor's, and its target is above f(h). -/
theorem general_form : spent P (history ++ [.ckpt 1548300 a (.fromLeaf 4096) (cover.take 3) 308,
    .spend 1548301 378 377 a (.ck 308 1548300) (cover.drop 3), .out (378, 4), .wait 4096,
    .spend 1548308 379 378 (378, 4) (.fromLeaf 1548308) []]) = some [((378, 4), 379), (a, 378), (c, 300), (b, 1)] := by
  decide +kernel
/-- Second spends over the same tiles are refused: by an era tile, by an inner tile and by the window. A tile that omits a
filed key is not admitted. -/
theorem refused : spent P (history ++ [.spend 1548300 378 377 b (.fromLeaf 4096) cover]) = none ∧
    spent P (history ++ [.spend 1548300 378 377 c (.fromLeaf 1228810) cover]) = none ∧
    spent P (history ++ [.spend 1548300 378 377 a (.fromLeaf 4096) cover, .spend 1548300 378 377 a (.fromLeaf 4096) cover]) = none ∧
    spent P (history ++ [.cert (eraT 0 []).1 []]) = none := by decide +kernel

open Event in
/-- a note born in epoch 125, spent in that epoch and again in epoch 126, the first of the next era -/
def straddle (f : Nat) : List (Event N (Nat ⊕ Nat × Nat) (EPay (Nat × Nat) Nat Nat Nat) Unit (Option Nat × Nat)) :=
  [wait (125 * 4096), out (125, 1), wait 10, spend 512005 125 124 (125, 1) (.fromLeaf 512000) [], wait 4096,
    spend 516100 126 f (125, 1) (.fromLeaf 512000) []]
/-- The bridge refuses the second spend. Without bridges in the entries it passes. -/
theorem bridge_needed : spent P (straddle 125) = none ∧
    spent { (X 0 prompt).params with low := P.low } (straddle 125) = some [((125, 1), 126), ((125, 1), 125)] := by decide +kernel
open Event in
/-- With a frontier that stays at 0, the era term of C1 refuses a second spend one era later. Without the term it passes. -/
theorem era_term_needed : let evs := [out (0, 1), wait 1, spend 0 0 0 (0, 1) (.fromLeaf 0) [], wait (126 * 4096),
      spend 516096 126 0 (0, 1) (.fromLeaf 0) []]
    spent (X 3 fun _ => 0).params evs = none ∧
    spent { (X 3 fun _ => 0).params with low := fun _ => 0 } evs = some [((0, 1), 126), ((0, 1), 0)] := by decide +kernel
open Event in
/-- If the frontier can fall back, an entry is dropped from the window and lies in no tile that must be read. -/
theorem monotone_needed : spent (X 3 fun h => if h = 8192 then 1 else 0).params
    [out (0, 1), wait 1, spend 0 0 0 (0, 1) (.fromLeaf 0) [], wait 8703, wait 1, spend 8700 2 0 (0, 1) (.fromLeaf 0) []] =
    some [((0, 1), 2), ((0, 1), 0)] := by decide +kernel
end Default

#print axioms scheduled_no_double_spend
#print axioms Default.good
#print axioms Default.old_note_spent
#print axioms Default.general_form
#print axioms Default.refused
#print axioms Default.bridge_needed
#print axioms Default.era_term_needed
#print axioms Default.monotone_needed
end ExclusionSafety

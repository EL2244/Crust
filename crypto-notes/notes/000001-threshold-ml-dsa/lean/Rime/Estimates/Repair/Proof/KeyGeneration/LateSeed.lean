import Rime.Estimates.Repair.Proof.KeyGeneration.LateManyHop
import Rime.Estimates.Repair.Proof.KeyGeneration.LateTame
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen.Shown
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} (C' : PieceSet G)
abbrev Hd (C' : PieceSet G) := Fin G.W.qRun × cover C'
def hpos (h : Hd C') : PieceSet G := h.2.1
instance countable_stem (x : Stem G) : Countable x.Ans := by cases x <;> infer_instance
def hAt (st : Stem G) (k m : ℕ) : Option (Hd C') :=
  match st.places[k]? with
  | some C => if h : m < G.W.qRun ∧ C ∈ cover C' then some (⟨m, h.1⟩, ⟨C, h.2⟩) else none
  | none => none
def lift1 (st : Stem G) (k : ℕ) : Key ⊕ ℕ → Option (Key ⊕ Hd C')
  | .inl n => some (.inl n)
  | .inr m => (hAt C' st k m).map .inr
def Valid (st : Stem G) (x : List (Key ⊕ ℕ)) : Prop := ∀ k y, x[k]? = some y → (lift1 C' st k y).isSome
def conv (st : Stem G) (x : List (Key ⊕ ℕ)) : List (Key ⊕ Hd C') := x.mapIdx fun k y => (lift1 C' st k y).getD (.inl 0)
def plainPt : Stem G → List Key → Point G
  | .dealt pid i j, x => .dealDigest pid i j x
  | .piece sid C, x => .pieceKey (x.getD 0 0) sid C
  | .key sid a, x => .partyKey sid a x
def locSeed : (z : Ora T ⊕ Cell G) → M.Spot (Below T) Key (Hd C') (Stem.Ans (G := G)) z
  | .inl (.h (.dealDigest pid i j x)) => ⟨.inr (.point (.dealt pid i j) (x.map .inl)), id⟩
  | .inl (.h (.pieceKey k sid C)) => ⟨.inr (.point (.piece sid C) [.inl k]), id⟩
  | .inl (.h (.partyKey sid a x)) => ⟨.inr (.point (.key sid a) (x.map .inl)), id⟩
  | .inr (.deal m (.seed C)) => if h : m < G.W.qRun ∧ C ∈ cover C' then ⟨.inr (.name (⟨m, h.1⟩, ⟨C, h.2⟩)), id⟩
      else ⟨.inl (.inr (.deal m (.seed C))), id⟩
  | .inr (.hid st x) => if Valid C' st x ∧ x.any Sum.isRight = true then ⟨.inr (.point st (conv C' st x)), id⟩
      else ⟨.inl (.inr (.hid st x)), id⟩
  | z => ⟨.inl z, id⟩
def backSeed : (Ora T ⊕ Cell G) ⊕ Many.Cell Key (Hd C') (Stem G) → Ora T ⊕ Cell G
  | .inl z => z
  | .inr (.point st ns) => if ns.all Sum.isLeft then .inl (.h (plainPt st (ns.filterMap Sum.getLeft?)))
      else .inr (.hid st (ns.map (Sum.map id fun h => h.1.val)))
  | .inr (.name h) => .inr (.deal h.1.val (.seed h.2.1))
theorem lift1_back {st : Stem G} {k : ℕ} {y : Key ⊕ ℕ} {h' : Key ⊕ Hd C'} (e : lift1 C' st k y = some h') :
    Sum.map id (fun h : Hd C' => h.1.val) h' = y := by
  cases y with
  | inl n => cases e; rfl
  | inr m =>
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 e
    unfold hAt at ha; split at ha
    · split at ha
      · cases ha; rfl
      · cases ha
    · cases ha
theorem back_conv {st : Stem G} {x : List (Key ⊕ ℕ)} (h : Valid C' st x) :
    (conv C' st x).map (Sum.map id fun h : Hd C' => h.1.val) = x := by
  refine List.ext_getElem (by simp [conv]) fun k h1 h2 => ?_
  simp only [conv, List.getElem_map, List.getElem_mapIdx]
  obtain ⟨h', e⟩ := Option.isSome_iff_exists.1 (h k x[k] (List.getElem?_eq_getElem h2))
  rw [e, Option.getD_some]; exact lift1_back C' e
theorem all_left_false {x : List (Key ⊕ ℕ)} (h : x.any Sum.isRight = true) : x.all Sum.isLeft = false := by
  obtain ⟨y, hy, hr⟩ := List.any_eq_true.1 h
  exact Bool.eq_false_iff.2 fun e => by have := List.all_eq_true.1 e y hy; cases y <;> simp_all
theorem conv_all {st : Stem G} {x : List (Key ⊕ ℕ)} (h : Valid C' st x) : (conv C' st x).all Sum.isLeft = x.all Sum.isLeft := by
  conv_rhs => rw [← back_conv C' h]
  simp [List.all_map, Function.comp_def]
theorem seed_cases {P : Ora T ⊕ Cell G → Prop} (a : ∀ z, seedy z = false → P z)
    (b : ∀ pid i j x, P (.inl (.h (.dealDigest pid i j x)))) (c : ∀ k sid C, P (.inl (.h (.pieceKey k sid C))))
    (c' : ∀ sid a x, P (.inl (.h (.partyKey sid a x)))) (d : ∀ m x, P (.inr (.deal m x))) (e : ∀ st x, P (.inr (.hid st x)))
    (z) : P z := by
  rcases z with (x | _ | _ | _) | y
  · cases x <;> first | exact b .. | exact c .. | exact c' .. | exact a _ rfl
  · exact a _ rfl
  · exact a _ rfl
  · exact a _ rfl
  · cases y <;> first | exact d .. | exact e .. | exact a _ rfl
theorem loc_calm {z : Ora T ⊕ Cell G} (h : seedy z = false) : locSeed C' z = ⟨.inl z, id⟩ := by
  rcases z with (x | _ | _ | _) | c
  · cases x <;> first | rfl | cases h
  · rfl
  · rfl
  · rfl
  · cases c <;> first | rfl | cases h
theorem side_calm {z : Ora T ⊕ Cell G} (h : seedy z = false) : M.Side (locSeed C') z := by unfold M.Side; rw [loc_calm C' h]
theorem filterMap_inl (x : List Key) : (x.map (Sum.inl : Key → Key ⊕ Hd C')).filterMap Sum.getLeft? = x := by
  induction x with
  | nil => rfl
  | cons a x ih => simp [ih]
theorem fair_seed : M.Fair (locSeed (T := T) C') (laws Ora.law Cell.law) Stem.law where
  inj := LeftInverse.injective (g := backSeed C') fun z => by
    induction z using seed_cases with
    | a z h => simp only [loc_calm C' h]; rfl
    | b pid i j x => simp only [locSeed, backSeed, plainPt, filterMap_inl, List.all_map]; simp
    | c k sid C => simp [locSeed, backSeed, plainPt]
    | c' sid a x => simp only [locSeed, backSeed, plainPt, filterMap_inl, List.all_map]; simp
    | d m x =>
      cases x with
      | seed C =>
        by_cases h : m < G.W.qRun ∧ C ∈ cover C'
        · rw [show locSeed (T := T) C' (.inr (.deal m (.seed C))) = _ from dif_pos h]; rfl
        · rw [show locSeed (T := T) C' (.inr (.deal m (.seed C))) = _ from dif_neg h]; rfl
      | _ => rfl
    | e st x =>
      by_cases h : Valid C' st x ∧ x.any Sum.isRight = true
      · rw [show locSeed (T := T) C' (.inr (.hid st x)) = _ from if_pos h]
        simp only [backSeed, conv_all C' h.1, all_left_false h.2, Bool.false_eq_true, ↓reduceIte, back_conv C' h.1]
      · rw [show locSeed (T := T) C' (.inr (.hid st x)) = _ from if_neg h]; rfl
  law z := by
    induction z using seed_cases with
    | a z h => rw [loc_calm C' h]; exact PMF.map_id _
    | d m x =>
      cases x with
      | seed C =>
        by_cases h : m < G.W.qRun ∧ C ∈ cover C'
        · rw [show locSeed (T := T) C' (.inr (.deal m (.seed C))) = _ from dif_pos h]; exact PMF.map_id _
        · rw [show locSeed (T := T) C' (.inr (.deal m (.seed C))) = _ from dif_neg h]; exact PMF.map_id _
      | _ => exact PMF.map_id _
    | e st x =>
      by_cases h : Valid C' st x ∧ x.any Sum.isRight = true
      · rw [show locSeed (T := T) C' (.inr (.hid st x)) = _ from if_pos h]; exact PMF.map_id _
      · rw [show locSeed (T := T) C' (.inr (.hid st x)) = _ from if_neg h]; exact PMF.map_id _
    | _ => exact PMF.map_id _
end Rime.Estimates.Repair.Still.Keygen.Shown

import MoulinMajority.Adaptive.OnBytes.Witness.Run.Defs
/-! # Fields and parsed replies of a key generation, on both wires -/
noncomputable section
namespace MoulinMajority.Adaptive.OnBytes.Witness.Run
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinMajority.Adaptive.Witness (three)
open MoulinMajority.ByteMove.Run (Tri Sit)

abbrev tS : MoulinMajority.Task Tri := .keygen 0
abbrev tA : Task three := .keygen 0
variable (f : MoulinMajority.Field Tri) (i j : Sit)
theorem up_senders : (upField f).senders tA = f.senders tS := by cases f <;> rfl
theorem up_targets : (upField f).targets tA i = f.targets tS i := by cases f <;> rfl
theorem up_entry' : (upField f).entry tA i = f.entry tS i := by cases f <;> rfl
theorem up_piece : (upField f).piece tA = f.piece tS := by cases f <;> rfl
theorem up_sources : (upField f).sources tA i = f.sources tS i := by cases f <;> rfl
theorem up_common : (upField f).common tA = f.common tS := by cases f <;> rfl
theorem up_pieceAt : (upField f).pieceAt tA i = f.pieceAt tS i := by cases f <;> rfl
theorem up_rounds : tA.rounds = tS.rounds.map (List.map upField) := rfl
theorem up_number : tA.number i = tS.number i := rfl
theorem up_part : tA.part i = tS.part i := rfl
theorem up_partners : tA.partners i = tS.partners i := rfl
theorem up_lists : tA.partyList ++ tA.receiverList = tS.partyList ++ tS.receiverList := rfl
theorem up_dealForm (d) : dealForm tA d = MoulinMajority.dealForm tS d := by cases d <;> rfl
theorem up_inj_deal (d) : upField f = .deal d ↔ f = .deal d := by cases f <;> simp [upField]

/-- A parsed reply of the static wire. -/
def upCut (x : MoulinMajority.Cut Tri) : Cut three := ⟨x.cs.map fun y => ((upField y.1.1, y.1.2), y.2), x.ps.map fun y => ((upField y.1.1, y.1.2), y.2)⟩
/-- The fields of a key generation. -/
def Keyish : MoulinMajority.Field Tri → Prop | .octets _ | .packed _ => False | _ => True
theorem rounds_keyish : ∀ r ∈ tS.rounds, ∀ f ∈ r, Keyish f := by
  simp [MoulinMajority.Task.rounds, MoulinMajority.checkRounds, Keyish]
variable {l : MoulinMajority.Link Tri} {l' : Link three} (x : MoulinMajority.Cut Tri)
theorem LinkRel.fields (e : LinkRel l l') : l'.fields = l.fields.map upField ∧ ∀ f ∈ l.fields, Keyish f := by
  obtain ⟨e, t, a, -⟩ := e
  rw [e]
  simp only [Link.fields, MoulinMajority.Link.fields, upLink, a, if_true, t]
  refine ⟨?_, fun f m => ?_⟩
  · show tA.rounds.getD _ _ = _
    rw [up_rounds]
    exact List.getD_map (l := tS.rounds) (d := []) (List.map upField)
  · rw [List.getD_eq_getElem?_getD] at m
    cases q : tS.rounds[l.n]? with
    | none => rw [q] at m; cases m
    | some r => rw [q] at m; exact rounds_keyish r (List.mem_of_getElem? q) f m
theorem LinkRel.task (e : LinkRel l l') : l.task = tS ∧ l'.task = tA := ⟨e.2.1, by rw [e.1]; simp only [upLink, e.2.1]; rfl⟩
theorem LinkRel.party (e : LinkRel l l') : l'.party = l.party := by rw [e.1]; rfl
def csOf (F : List (MoulinMajority.Field Tri)) : List (MoulinMajority.Field Tri × Option Sit × Form × ℕ) :=
  F.flatMap fun f => ((f.senders tS).map some ++ [none]).zip (f.common tS) |>.map (f, ·)
def psOf (F : List (MoulinMajority.Field Tri)) (i : Sit) : List (MoulinMajority.Field Tri × Sit) := F.flatMap fun f => (f.sources tS i).map (f, ·)
theorem LinkRel.cutS (e : LinkRel l l') (a b : Bytes) : l.cut a b = (cutBy ((csOf l.fields).map (·.2.2)) a).bind fun p =>
    (cutBy ((psOf l.fields l.party).map fun x => x.1.pieceAt tS x.2) b).map fun q =>
      ⟨((csOf l.fields).map fun x => (x.1, x.2.1)).zip p, (psOf l.fields l.party).zip q⟩ := by
  unfold MoulinMajority.Link.cut csOf psOf
  rw [e.task.1]
  dsimp only
  cases cutBy _ a with
  | none => rfl
  | some p => cases cutBy _ b <;> rfl
theorem zip_up {A A' B : Type} (u : A → A') (l : List A) (p : List B) : (l.map u).zip p = (l.zip p).map fun y => (u y.1, y.2) := List.zip_map_left
theorem LinkRel.cut (e : LinkRel l l') (a b : Bytes) : l'.cut a b = (l.cut a b).map upCut := by
  have hcs : (l'.fields.flatMap fun f => ((f.senders tA).map some ++ [none]).zip (f.common tA) |>.map (f, ·)) =
      (csOf l.fields).map fun x => (upField x.1, x.2) := by
    rw [e.fields.1, List.flatMap_map, csOf, List.map_flatMap]
    congr 1; funext f
    rw [List.map_map, up_senders, up_common]; rfl
  have hps : (l'.fields.flatMap fun f => (f.sources tA l.party).map (f, ·)) = (psOf l.fields l.party).map fun x => (upField x.1, x.2) := by
    rw [e.fields.1, List.flatMap_map, psOf, List.map_flatMap]
    congr 1; funext f
    rw [List.map_map, up_sources]; rfl
  rw [e.cutS]
  unfold Link.cut
  rw [e.task.2, e.party]
  dsimp only
  erw [hcs, hps]
  generalize csOf l.fields = cs
  generalize psOf l.fields l.party = ps
  have e1 : (cs.map fun x => (upField x.1, x.2)).map (·.2.2) = cs.map (·.2.2) := List.map_map
  have e2 : (ps.map fun x => (upField x.1, x.2)).map (fun x => x.1.pieceAt tA x.2) = ps.map fun x => x.1.pieceAt tS x.2 :=
    List.map_map.trans (List.map_congr_left fun x _ => up_pieceAt ..)
  erw [e1, e2]
  cases cutBy _ a with
  | none => rfl
  | some p =>
    cases cutBy _ b with
    | none => rfl
    | some q =>
      refine congrArg some (congrArg₂ Cut.mk ?_ ?_)
      · have e3 : (cs.map fun x => (upField x.1, x.2)).map (fun x => (x.1, x.2.1)) =
            (cs.map fun x => (x.1, x.2.1)).map fun y : MoulinMajority.Field Tri × Option Sit => (upField y.1, y.2) := by simp only [List.map_map]; rfl
        exact (congrArg (·.zip p) e3).trans (zip_up ..)
      · exact zip_up ..
theorem LinkRel.cut_keyish (e : LinkRel l l') {a b : Bytes} (c : l.cut a b = some x) : ∀ y ∈ x.cs, Keyish y.1.1 := by
  rw [e.cutS] at c
  obtain ⟨p, -, c⟩ := Option.bind_eq_some_iff.1 c
  obtain ⟨q, -, rfl⟩ := Option.map_eq_some_iff.1 c
  intro y m
  obtain ⟨z, mz, ez⟩ := List.mem_map.1 (List.of_mem_zip m).1
  obtain ⟨f, mf, mz⟩ := List.mem_flatMap.1 mz
  obtain ⟨_, -, rfl⟩ := List.mem_map.1 mz
  exact (congrArg Prod.fst ez : f = _) ▸ e.fields.2 f mf
theorem up_listed : (upCut x).listed j = (x.listed j).map fun y => (upField y.1, y.2) := by
  simp only [Cut.listed, MoulinMajority.Cut.listed, upCut, List.find?_map, Option.map_map, comp_def]
  congr 2
  funext y
  obtain ⟨⟨f, p⟩, z⟩ := y
  cases f <;> rfl
theorem up_bytes : (upCut x).bytes j = x.bytes j := by
  simp only [Cut.bytes, MoulinMajority.Cut.bytes, up_listed]; cases x.listed j <;> rfl
theorem up_find {β : Type} (p : MoulinMajority.Field Tri → Option β) (p' : Field three → Option β) (e : ∀ f, p' (upField f) = p f) : (upCut x).find p' = x.find p := by
  simp only [Cut.find, MoulinMajority.Cut.find, upCut, List.findSome?_map, comp_def, e]
theorem up_word : (upCut x).word = x.word := by
  unfold Cut.word MoulinMajority.Cut.word
  rw [up_find x _ _ fun f => ?_]
  cases f <;> rfl
end MoulinMajority.Adaptive.OnBytes.Witness.Run

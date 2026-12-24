import Refine.MoulinMajorityFull.Proof.LinkPads
import Refine.MoulinMajorityFull.Proof.LinkSend
open Common Moulin MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

def arcOne (H : Here G) (o i j : Party G) (u : Use) (h : Bool) : MoulinMajority.Drawn :=
  if u = .online then drawnOf h (X.prfOf (H.keys o) "pad" ([H.l.sid, H.l.task.part i, H.l.task.part j] ++ [le 8 (modulus h)]))
  else if o ∈ H.l.task.partners H.l.party then match (H.l.streamId i j u h).input with
    | some y => drawnOf h (X.gOf y.1 (H.runs o :: y.2))
    | none => 0
  else 0

theorem Here.arc_gives (H : Here G) (o i j : Party G) :
    Yields X.toTables (H.arc o i j) (fun u n => ((arcOne H o i j u false n : Fp), (arcOne H o i j u true n : Fq))) := by
  intro l
  have one (u : Use) (h : Bool) (l : Line) : EndsP X.toTables
      (if u = .online then drawnOf h <$> prfAt (H.keys o) "pad" ([H.l.sid, H.l.task.part i, H.l.task.part j] ++ [le 8 (modulus h)])
        else if o ∈ H.l.task.partners H.l.party then match (H.l.streamId i j u h).input with
          | some y => drawnOf h <$> gAt y.1 (H.runs o :: y.2)
          | none => pure 0
        else pure 0) l (.ok (arcOne H o i j u h)) l := by
    unfold arcOne
    split_ifs with h1 h2
    · exact endsP_map (endsP_query (ends_fn _ _)) _
    · split
      · exact endsP_map (endsP_query (ends_fn _ _)) _
      · exact endsP_pure _ _
    · exact endsP_pure _ _
  unfold Here.arc
  refine endsP_bind_ok (endsP_mapM_quiet _ (fun u n => ((arcOne H o i j u false n : Fp), (arcOne H o i j u true n : Fq))) _ l
    fun u _ l => endsP_seq (endsP_map (one u false l) _) (one u true l)) ?_
  convert endsP_pure (X := X.toTables) _ l using 2
  funext u
  have hu : u ∈ uses := Finset.mem_toList.2 (Finset.mem_univ u)
  rw [List.getD_eq_getElem _ _ (by simpa using List.idxOf_lt_length_of_mem hu), List.getElem_map, List.getElem_idxOf]

theorem arcOne_run (H : Here G) (o i j : Party G) (u : Use) (h : Bool) (hu : u ≠ .online) (ho : o ∈ H.l.task.partners H.l.party)
    (hi : o = i ∨ o = j) (hne : i ≠ j) (w : String) (more : List Bytes)
    (hy : (H.l.streamId i j u h).input = some (w, [le 2 (H.l.task.number i), le 2 (H.l.task.number j)] ++ more)) :
    arcOne H o i j u h = drawnOf h (runStream H.l.task H.runs (if o = i then j else i) w i j more) := by
  unfold arcOne runStream
  rw [if_neg hu, if_pos ho, hy]
  have e : (if i = (if o = i then j else i) then j else i) = o := by
    rcases hi with rfl | rfl
    · simp [hne]
    · simp [Ne.symm hne]
  simp only [e, List.cons_append, List.nil_append]
end Refine.MoulinMajorityFull

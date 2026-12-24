import MoulinHelped.Proof.CallShutLow
noncomputable section
namespace MoulinHelped.Fast.CallWalk
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.Linking MoulinHelped.Linking.Keep MoulinHelped.Linking.Mch MoulinHelped.ByteBlame MoulinHelped.ByteBlame.Road MoulinHelped.ByteBlame.Road.Cells
variable {G : Setup} {g : Fix'} {s₀ : HiddenStore G} {k : Kit G}

theorem along_pads (L : Lawful g) (l : Link G) (ideal : Bool) : Along g s₀ k (Up g) (l.pads ideal) fun _ _ => True := by
  have one (j : Party G) (h : Bool) : Along g s₀ k (Up g) (safely (.onlinePad (l.keys j)
      (l.digest :: (if l.party < j then [l.party, j] else [j, l.party]).map l.task.part) h) : Low G Drawn) fun _ _ => True :=
    along_any L fun _ _ e => by cases e
  unfold Link.pads
  exact along_map ((along_mapM up_order _ (fun j _ => (along_seq up_order (one j false) (one j true) fun _ _ _ _ _ => trivial).mono
    fun _ _ _ => trivial) fun _ _ _ _ _ _ => trivial).mono fun _ _ _ => trivial)
theorem along_repad (L : Lawful g) (l : Link G) (ideal : Bool) : Along g s₀ k (Up g) (l.repad ideal) fun _ _ => True := by
  have one (y : Bytes) (j : Party G) : Along g s₀ k (Up g) (l.signed y j) fun _ _ => True :=
    (along_seq up_order (along_any L fun _ _ e => by cases e) (along_any L fun _ _ e => by cases e) fun _ _ _ _ _ => trivial).mono
      fun _ _ _ => trivial
  unfold Link.repad
  refine along_map ((along_mapM up_order _ (fun j _ => (along_bind up_order (Q := fun _ _ _ => True) (one _ j) (fun x => along_map ?_)
    fun _ _ _ _ _ => trivial).mono fun _ _ _ => trivial) fun _ _ _ _ _ _ => trivial).mono fun _ _ _ => trivial)
  split_ifs
  exacts [one _ j, along_pure up_order fun _ => trivial]
end MoulinHelped.Fast.CallWalk

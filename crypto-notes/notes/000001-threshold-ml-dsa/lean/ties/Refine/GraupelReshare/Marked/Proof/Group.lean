import Refine.GraupelReshare.Marked.Proof.Field
/-! # A new party's run keeps the group key on which it started -/
noncomputable section
namespace Refine.GraupelReshare.Field
open Aeneas Aeneas.Std Result graupel_reshare
variable [X : graupel_reshare.Ext] {E : Type}
theorem group_start (a b c d k) (tb : graupel.table.Table E) (e f x s) {y} (h : start_new a b c d k tb e f x s = ok (.Ok y)) : y.1.group = k := by
  refine kept (·.1.group) (f := Prod.map (fun z => { z with group := k }) id) (f' := id) (fun _ => rfl) ?_ h
  unfold start_new
  simp only [graupel.key.GroupKey.Insts.CoreCloneClone.clone, Rust.array_clone, bind_tc_ok, lift, core.clone.impls.CloneU8.clone]
  repeat' first | exact done' rfl | exact residual .. | refine both rfl ?_ | split | intro _
theorem group_join (st x) {y} (h : NewGreeted.join st x = ok (.Ok y)) : y.1.group = st.group := by
  refine kept (·.1.group) (f := Prod.map (fun z => { z with group := st.group }) id) (f' := id) (fun _ => rfl) ?_ h
  unfold NewGreeted.join
  repeat' first | exact done' rfl | exact residual .. | refine both rfl ?_ | split | intro _
theorem group_add (st r x) {y} (h : NewJoined.add st r x = ok (.Ok y)) : y.1.group = st.group := by
  refine kept (·.1.group) (f := Prod.map (fun z => { z with group := st.group }) id) (f' := id) (fun _ => rfl) ?_ h
  unfold NewJoined.add
  iterate 4 refine both rfl fun _ => ?_
  refine both rfl ?_
  rintro ⟨_, _⟩
  refine both rfl fun _ => ?_
  split; · exact done' rfl
  refine both rfl fun _ => both rfl ?_
  rintro (_ | _); swap; · exact residual ..
  iterate 6 refine both rfl fun _ => ?_
  refine both rfl ?_
  rintro ⟨_, _ | _⟩; · exact done' rfl
  repeat' first | exact done' rfl | refine both rfl ?_ | intro _
theorem group_weigh (st x) {y} (h : NewAdded.weigh st x = ok (.Ok y)) : y.1.group = st.group := by
  refine kept (·.1.group) (f := Prod.map (fun z => { z with group := st.group }) id) (f' := id) (fun _ => rfl) ?_ h
  unfold NewAdded.weigh
  repeat' first | exact done' rfl | exact residual .. | refine both rfl ?_ | split | intro _
theorem group_list (st) (tb : graupel.table.Table E) (x) {y} (h : NewWeighed.list st tb x = ok (.Ok y)) : y.1.group = st.group := by
  refine kept (·.1.group) (f := Prod.map (fun z => { z with group := st.group }) id) (f' := id) (fun _ => rfl) ?_ h
  unfold NewWeighed.list
  repeat' first | exact done' rfl | exact residual .. | refine both rfl ?_ | split | intro _
theorem start_old_mark (k : graupel.key.KeyShare) (b) : start_old { k with mark := b } = start_old k := rfl
end Refine.GraupelReshare.Field

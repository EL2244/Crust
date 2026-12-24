import LargeTables.Proof.Join.Bad.Forms
import MoulinTables.Proof.Engine.Kernel

/-! # Families of programs on cells that may be drawn again -/
noncomputable section
namespace LargeTables.Run.Over.Bad
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting Frame
variable {p : Profile} {F : Frame p} {C' : Finset p.Party} {A β : Type}

/-- A record with the masks of holders outside C' from the cells. -/
def hide (C' : Finset p.Party) (c : Cells F) (rid : F.Dg) (B : F.setting.Record) : F.setting.Record :=
  if Hides B then { B with priv := fun j => if j ∈ C' then B.priv j else (B.priv j).map fun _ => conv (c (rid, j)) } else B
section Hide
variable (c c' : Cells F) (rid : F.Dg) (B : F.setting.Record)
theorem fillF_records (f : F.setting.Func) : (fillF C' c f).records rid = (f.records rid).map (hide C' c rid) := rfl
@[simp] theorem hide_x : (hide C' c rid B).x = B.x := by unfold hide; split_ifs <;> rfl
@[simp] theorem hide_prog : (hide C' c rid B).prog = B.prog := by unfold hide; split_ifs <;> rfl
@[simp] theorem hide_first : (hide C' c rid B).first = B.first := by unfold hide; split_ifs <;> rfl
@[simp] theorem hide_some (j) : ((hide C' c rid B).priv j).isSome = (B.priv j).isSome := by
  unfold hide; split_ifs
  · simp only; split_ifs <;> simp
  · rfl
theorem hide_none (j) : (hide C' c rid B).priv j = none ↔ B.priv j = none := by
  rw [← Option.not_isSome_iff_eq_none, ← Option.not_isSome_iff_eq_none, hide_some]
theorem hide_mem {j} (h : j ∈ C') : (hide C' c rid B).priv j = B.priv j := by unfold hide; split_ifs <;> simp [h]
theorem hides_hide : Hides (hide C' c rid B) ↔ Hides B := by simp only [Hides, hide_x, hide_first]
theorem hide_of_not (h : ¬ Hides B) : hide C' c rid B = B := if_neg h
theorem hide_hide : hide C' c rid (hide C' c' rid B) = hide C' c rid B := by
  by_cases h : Hides B
  · rw [hide, if_pos ((hides_hide ..).2 h)]
    simp only [hide, if_pos h]
    congr 1; funext j; split_ifs <;> simp [Option.map_map, comp_def]
  · rw [hide_of_not c' _ _ h]
theorem hide_congr (h : ∀ j, (B.priv j).isSome → c (rid, j) = c' (rid, j)) : hide C' c rid B = hide C' c' rid B := by
  unfold hide; split_ifs
  · congr 1; funext j; split_ifs
    · rfl
    · cases e : B.priv j with
      | none => rfl
      | some a => simp only [Option.map_some, h j (by simp [e])]
  · rfl
theorem fillF_fillF (f : F.setting.Func) : fillF C' c (fillF C' c' f) = fillF C' c f := by
  unfold fillF; congr 1; funext rid
  change ((f.records rid).map (hide C' c' rid)).map (hide C' c rid) = (f.records rid).map (hide C' c rid)
  rw [Option.map_map]; congr 1; funext B; exact hide_hide ..
theorem fill_fill (s : Mid F) : fill C' c (fill C' c' s) = fill C' c s := by simp only [fill, fillF_fillF]
theorem orderOf_fillF (f : F.setting.Func) (i n) : orderOf (fillF C' c f) i n = orderOf f i n := by
  unfold orderOf
  change (((f.joined i n).bind fun rid => (f.records rid).map (hide C' c rid)).bind _) = _
  cases f.joined i n with
  | none => rfl
  | some rid => simp only [Option.bind_some]; cases f.records rid <;> simp
end Hide

/-- The cells are drawn again. -/
def again (C' : Finset p.Party) (r : A × Mid F) : O F (A × Mid F) := sample (unif (Cells F)) >>= fun c => pure (r.1, fill C' c r.2)
/-- To draw the cells again after the program changes nothing. -/
def Stable (C' : Finset p.Party) (Φ : Cells F → O F (A × Mid F)) : Prop :=
  (sample (unif (Cells F)) >>= Φ).Same ((sample (unif (Cells F)) >>= Φ) >>= again C')
theorem again_again (r : A × Mid F) : (again C' r >>= again C').Same (again C' r) := by
  simp only [again, bind_assoc, pure_bind, fill_fill]
  exact Prog.Same.sample_const _ _
theorem Stable.of_same {Φ : Cells F → O F (A × Mid F)} {g : O F (A × Mid F)} (h : (sample (unif (Cells F)) >>= Φ).Same (g >>= again C')) : Stable C' Φ := by
  refine h.trans (.trans ?_ (h.left _).symm)
  rw [bind_assoc]; exact Prog.Same.right _ fun r => (again_again r).symm
theorem same_of_map (g : O F (A × Mid F)) : (sample (unif (Cells F)) >>= fun c => (fun r => (r.1, fill C' c r.2)) <$> g).Same (g >>= again C') := by
  simp only [map_eq_pure_bind]
  exact Prog.Same.sample_comm _ g fun c r => pure (r.1, fill C' c r.2)
theorem Stable.of_map {Φ : Cells F → O F (A × Mid F)} (g : O F (A × Mid F)) (h : ∀ c, Φ c = (fun r => (r.1, fill C' c r.2)) <$> g) : Stable C' Φ :=
  .of_same (by rw [funext h]; exact same_of_map g)
theorem Stable.congr {Φ Φ' : Cells F → O F (A × Mid F)} (h : Stable C' Φ') (e : ∀ c, (Φ c).Same (Φ' c)) : Stable C' Φ :=
  have := Prog.Same.right (sample (unif (Cells F))) e
  this.trans (h.trans (this.left _).symm)
theorem Stable.after (g : O F β) {Ψ : β → Cells F → O F (A × Mid F)} (h : ∀ b, Stable C' (Ψ b)) : Stable C' fun c => g >>= fun b => Ψ b c := by
  have e := Prog.Same.sample_comm (unif (Cells F)) g fun c b => Ψ b c
  refine e.trans (.trans ?_ (e.left _).symm)
  rw [bind_assoc]; exact Prog.Same.right _ h
/-- The cells of one name from c, and all others from c'. -/
def mix (rid : F.Dg) (c c' : Cells F) : Cells F := fun k => if k.1 = rid then c k else c' k
theorem same_mix {α : Type} (rid : F.Dg) (Φ : Cells F → O F α) :
    (sample (unif (Cells F)) >>= Φ).Same (sample (unif (Cells F)) >>= fun c => sample (unif (Cells F)) >>= fun c' => Φ (mix rid c c')) := by
  let e : Cells F × Cells F ≃ Cells F × Cells F := ⟨fun x => (mix rid x.1 x.2, mix rid x.2 x.1), fun x => (mix rid x.1 x.2, mix rid x.2 x.1),
    fun x => by ext k <;> simp only [mix] <;> split_ifs <;> rfl, fun x => by ext k <;> simp only [mix] <;> split_ifs <;> rfl⟩
  intro σ h s
  refine ext_mean fun φ => ?_
  have := mean_unif_equiv e fun x => mean (lawWith h (Φ x.1) s) φ
  rw [mean_unif_prod, mean_unif_prod] at this
  simpa only [mean_lawWith_sample_seq, mean_const, e, Equiv.coe_fn_mk] using this.symm
theorem Stable.of_mix (rid : F.Dg) {Φ : Cells F → O F (A × Mid F)} (h : ∀ c c', Φ (mix rid c c') = (fun r => (r.1, fill C' c' r.2)) <$> Φ c) : Stable C' Φ := by
  refine (same_mix rid Φ).trans ?_
  rw [bind_assoc]
  exact Prog.Same.right _ fun c => by simp only [h]; exact same_of_map (Φ c)
theorem same_cell {α : Type} (k : F.Dg × p.Party) (Φ : Cells F → O F α) :
    (sample (unif (Cells F)) >>= fun c => sample (unif (Raw F)) >>= fun y => Φ (update c k y)).Same (sample (unif (Cells F)) >>= Φ) := by
  let e : Cells F × Raw F ≃ Cells F × Raw F := ⟨fun x => (update x.1 k x.2, x.1 k), fun x => (update x.1 k x.2, x.1 k), fun x => by simp, fun x => by simp⟩
  intro σ h s
  refine ext_mean fun φ => ?_
  have := mean_unif_equiv e fun x => mean (lawWith h (Φ x.1) s) φ
  rw [mean_unif_prod, mean_unif_prod] at this
  simpa only [mean_lawWith_sample_seq, mean_const, e, Equiv.coe_fn_mk] using this
theorem Stable.of_update (k : F.Dg × p.Party) (a : A) (s : Mid F) :
    Stable C' fun c => sample (unif (Raw F)) >>= fun y => pure (a, fill C' (update c k y) s) := by
  refine .of_same (g := pure (a, s)) ?_
  rw [pure_bind]
  exact same_cell k fun c => pure (a, fill C' c s)

end LargeTables.Run.Over.Bad

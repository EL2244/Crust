import Small.Num
/-! The kernel evaluates the fields of a decoded operation once. -/
namespace Small
open Threshold Threshold.Processor

def Adr.norm {α : Type} (a : Adr) (k : Adr → α) : α :=
  force a.base fun b => force a.shift fun s => force a.disp fun d => match a.index with
    | none => k ⟨b, none, s, d⟩
    | some i => force i fun i => k ⟨b, some i, s, d⟩
def Src.norm {α : Type} (s : Src) (k : Src → α) : α := match s with
  | .reg r => force r fun r => k (.reg r)
  | .imm r => force r fun r => k (.imm r)
  | .mem a => a.norm fun a => k (.mem a)
def Alu.norm {α : Type} (o : Alu) (k : Alu → α) : α := match o with
  | .add => k .add | .sub => k .sub | .mul => k .mul | .and => k .and | .or => k .or | .xor => k .xor | .shl => k .shl | .shr => k .shr
  | .rol => k .rol | .mulh => k .mulh | .div => k .div
def Mop.norm {α : Type} (m : Mop) (k : Mop → α) : α := match m with
  | .alu o w d a b => o.norm fun o => force w fun w => force d fun d => force a fun a => b.norm fun b => k (.alu o w d a b)
  | .vec o w d a b => o.norm fun o => force w fun w => force d fun d => force a fun a => b.norm fun b => k (.vec o w d a b)
  | .get n d b => force n fun n => force d fun d => b.norm fun b => k (.get n d b)
  | .put n a r => force n fun n => force r fun r => a.norm fun a => k (.put n a r)
  | .lea d a => force d fun d => a.norm fun a => k (.lea d a)
  | .cmp d b => force d fun d => b.norm fun b => k (.cmp d b)
  | m => k m
theorem Adr.norm_eq {α : Type} (a : Adr) (k : Adr → α) : a.norm k = k a := by
  obtain ⟨b, i, s, d⟩ := a
  cases i <;> simp only [Adr.norm, force_eq]
theorem Src.norm_eq {α : Type} (s : Src) (k : Src → α) : s.norm k = k s := by cases s <;> simp only [Src.norm, force_eq, Adr.norm_eq]
theorem Alu.norm_eq {α : Type} (o : Alu) (k : Alu → α) : o.norm k = k o := by cases o <;> rfl
theorem Mop.norm_eq {α : Type} (m : Mop) (k : Mop → α) : m.norm k = k m := by
  cases m <;> simp only [Mop.norm, force_eq, Adr.norm_eq, Src.norm_eq, Alu.norm_eq]

end Small

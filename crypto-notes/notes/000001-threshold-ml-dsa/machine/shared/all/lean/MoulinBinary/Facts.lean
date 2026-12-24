import MoulinBinary.SrcOk
import MoulinBinary.Glue
import MoulinBinary.JoinTidy
import MoulinProg.Static
/-! Static facts on the entries. -/
namespace Threshold.Moulin.On
open Lang Processor
open Small (Data onStore)

theorem entry_mem (e : Entry) : JCode.entry e ∈ Small.srcMoulin.E.map (·.2) :=
  Small.MoulinSrc.entries ▸ List.mem_append_left _ (List.mem_map_of_mem (by cases e <;> decide))
theorem asm_mem : JCode.j_asm ∈ Small.srcMoulin.E.map (·.2) := Small.MoulinSrc.entries ▸ List.mem_append_right _ List.mem_cons_self
theorem top_of {p : Lang.Proc} (h : p ∈ Small.srcMoulin.E.map (·.2)) : p.shape = true ∧ ∃ sc, p.body.wf p.head true [] [] = .ok sc := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
  exact ⟨(Small.MoulinSrc.ok.entry x hx).2.1, (Small.MoulinSrc.ok.entry x hx).2.2.1⟩
theorem store_of_wf (c : Stmt) : ∀ {h : Head} {top : Bool} {ix sc sc' : List Nat}, c.wf h top ix sc = .ok sc' → onStore top c = true := by
  induction c with
  | seq a b iha ihb =>
    intro _ _ _ _ _ hc
    obtain ⟨_, h1, h2⟩ := bind_ok.1 hc
    exact Bool.and_eq_true_iff.2 ⟨iha h1, ihb h2⟩
  | ite c a b iha ihb =>
    intro _ _ _ _ _ hc
    simp only [Stmt.wf, bind_ok, pure_ok, exists_unit] at hc
    obtain ⟨-, _, h2, _, h3, -⟩ := hc
    exact Bool.and_eq_true_iff.2 ⟨iha h2, ihb h3⟩
  | «for» i lo hi b ih =>
    intro _ _ _ _ _ hc
    simp only [Stmt.wf, bind_ok, pure_ok, need_ok, exists_unit] at hc
    obtain ⟨-, -, -, _, h4, -⟩ := hc
    exact ih h4
  | call g body res x args arrs ih =>
    intro _ _ _ _ _ hc
    simp only [Stmt.wf, bind_ok, exists_unit] at hc
    obtain ⟨-, _, h1, -⟩ := hc
    exact ih h1
  | commit y z b =>
    intro _ _ _ _ _ hc
    simp only [Stmt.wf, bind_ok, pure_ok, need_ok, exists_unit] at hc
    exact (Bool.and_eq_true_iff.1 hc.2.2.2.1).1
  | _ => intro _ _ _ _ _ _; rfl
theorem entry_store (e : Entry) : onStore true (JCode.entry e).body = true := (top_of (entry_mem e)).2.elim fun _ => store_of_wf _
theorem asm_store : onStore true JCode.j_asm.body = true := (top_of asm_mem).2.elim fun _ => store_of_wf _
theorem asm_checked : JCode.j_asm.entryChecked = true := by decide +kernel
theorem tidy : Tidy JCode.entry := Tidy.of (fun e => by cases e <;> decide +kernel) fun e => top_of (entry_mem e)
theorem ends_or {ε : Type} {code : ε → Lang.Proc} {bare : ε → Prop} {D : Data} {vec}
    (h : Small.srcMoulin.E.all (fun x => D.endsOk vec x.2 || ["j_makee", "j_asm"].contains x.2.head.name) = true)
    (he : ∀ e, code e ∈ Small.srcMoulin.E.map (·.2)) (hb : ∀ e, (code e).head.name ∈ ["j_makee", "j_asm"] → bare e) (e : ε) :
    D.endsOk vec (code e) = true ∨ bare e := by
  obtain ⟨x, hx, k⟩ := List.mem_map.1 (he e)
  have := List.all_eq_true.1 h x hx
  rw [k, Bool.or_eq_true] at this
  exact this.imp_right fun z => hb e (List.contains_iff_mem.1 z)

end Threshold.Moulin.On

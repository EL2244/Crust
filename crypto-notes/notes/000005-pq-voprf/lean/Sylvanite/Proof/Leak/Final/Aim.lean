import Sylvanite.Spec.Suite
import Sylvanite.Spec.SuiteRust
import Sylvanite.Proof.Leak.Kinds
import Sylvanite.Proof.Leak.Final.Claims
import Sylvanite.Proof.Math.Leak.QAimTold
/-! The programs that complete the traces hash no string of H2 or CHECK. -/
open Aeneas Aeneas.Std sylvanite_core
namespace Sylvanite.Leak
open Cost Final Impl

/-- The kinds KID, TAG_HASH, X_A and those of the proof systems. -/
def Checks (k : ℕ) : Prop := k = 0 ∨ k = 3 ∨ k = 16 ∨ 64 ≤ k

theorem tree_free {α : Type} {f : Code α} {w : Bytes → ℕ} (h : ∀ O, ∀ b ∈ (f O).asked, w b = 0) :
    ∀ n L, (f.tree n L).Cost (Sum.elim (fun _ => 0) w) 0 := by
  intro n
  induction n with
  | zero =>
    intro L; unfold Code.tree; dsimp only; split
    · exact .pure ..
    · split
      · exact Comp.Cost.query' (n := 0) (fun _ => .pure ..) le_rfl
      · omega
      · exact .pure ..
  | succ n ih =>
    intro L; unfold Code.tree; dsimp only; split
    · exact .pure ..
    · split
      · exact Comp.Cost.query' (n := 0) (fun _ => .pure ..) le_rfl
      · rename_i x e; cases e
        exact Comp.Cost.query' (fun _ => ih _) (by simpa using h _ _ (List.mem_of_getElem? x))
      · omega

theorem askShort_free {α : Type} {m : (Bytes → Block) → Result α} {t A} {w : Bytes → ℕ}
    (hw : ∀ b, A (kindOf b) → w b = 0) (h : ∀ O, Only A (t O)) (n) : (askShort (code m t) n).Cost w 0 :=
  Comp.Cost.subst (w := w) (fun b => by split; exacts [Comp.Cost.ask .., .pure ..])
    (Comp.Cost.subst (by rintro (_ | _); exacts [.pure .., Comp.Cost.ask ..])
      (tree_free (fun O b hb => hw b (h O b hb)) n []))

theorem tame_of {s cx} (e : params_ctx.Ctx.new s = .ok cx)
    (h : Mild s := by unfold Mild; decide +kernel) : Tame cx :=
  Gives.params_ctx.Ctx.new s cx e h

protected theorem _root_.Sylvanite.SuiteId.tame (s : SuiteId) {cx} (e : params_ctx.Ctx.new s.rust = .ok cx) : Tame cx :=
  tame_of e (by unfold Mild; cases s <;> decide +kernel)
variable [δ : Dict] {w : Bytes → ℕ} (hw : ∀ b, Checks (kindOf b) → w b = 0)
include hw

theorem see_free (id b r n) : (seeAny id b n).Cost w 0 ∧ (seeFull id b r n).Cost w 0 ∧ (seeShort id b r n).Cost w 0 :=
  have a : High 128 Checks ∧ Checks 134 := by simp [High, Checks]
  ⟨askShort_free hw (fun O => Kinds.api.PublicKey.validate_any O a (.inl rfl) (by simp [Checks]) id b) n,
    askShort_free hw (fun O => Kinds.api.PublicKey.validate O a (.inl rfl) (by simp [Checks]) id b r) n,
    askShort_free hw (fun O => Kinds.api.PublicKey.from_short O (.inl rfl) (by simp [Checks]) id b r) n⟩

theorem seeRequest_free {cx} (hc : Tame cx) (pk info req n) : (seeRequest cx pk info req n).Cost w 0 :=
  askShort_free hw (fun O => Kinds.request O (by simp [High, Checks]) (.inl rfl) (by simp [Checks])
    (by simp [Checks]) hc) n

open Impl.Code

theorem complete_free {cx} (hc : Tame cx) (P lo hi c twice v) : 
    (Impl.Code.complete cx P lo hi c twice v).Cost w 0 := by
  have par : ∀ r (f : Array U8 num(digestBytes + 1)#usize → Asking Trace), (∀ q, (f q).Cost w 0) → (parsed r f).Cost w 0 := by
    intro r f h
    unfold parsed; split
    exacts [(h _).map _, .pure ..]
  have s := see_free hw cx.s.id
  rcases v with (_ | _ | _ | _ | _ | (⟨pk, _ | r⟩ | _) | _ | _) <;> simp only [Impl.Code.complete]
  any_goals exact .pure ..
  · split
    exacts [(s ..).2.1.map _, .pure ..]
  · split
    · split
      exacts [(seeRequest_free hw hc ..).map _, .pure ..]
    · exact .pure ..
  · cases slice pk
    exacts [.pure .., ((s _ (.repeat _ 0#u8) _).1.map _).map _]
  · split
    exacts [(par _ _ fun _ => (s ..).2.1.map _).map _, .pure ..]
  · split
    exacts [(par _ _ fun _ => (s ..).2.2.map _).map _, .pure ..]

theorem completeIn_free {cx} (hc : Tame cx) (P lo hi c m v) : (completeIn cx P lo hi c m v).Cost w 0 := by
  have old := complete_free hw hc P lo hi c m.twice
  rcases v with (_ | _ | _ | _ | _ | _ | _ | _) <;> simp only [completeIn]
  · exact .pure ..
  · split
    exacts [(see_free hw ..).2.1.map _, .pure ..]
  · split
    · split
      exacts [(seeRequest_free hw hc ..).map _, .pure ..]
    · exact .pure ..
  · split
    exacts [.pure .., old _]
  · exact old _
  · exact old _
  · split
    exacts [old _, .pure ..]
  · split
    exacts [.pure .., old _]

omit hw in
theorem completeIn_aimless {cx} (hc : Tame cx) (P lo hi c m) : Aimless (completeIn cx P lo hi c m) :=
  completeIn_free (fun b h => if_neg (by unfold Aimed Checks at *; omega)) hc P lo hi c m

end Sylvanite.Leak

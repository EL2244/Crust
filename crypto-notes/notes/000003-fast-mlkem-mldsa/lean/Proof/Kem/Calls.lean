import Proof.Kem.Targets
import Proof.Top.Command
import Proof.Top.Worlds
/-! # The calls that a run may make -/
namespace PQ.Kem
open Top
variable [Perm]

/-- The meanings of the routines. -/
def Build.Routines (B : Build) (f : String) (μ : Meaning) : Prop := ∃ tag, B.named f tag = true ∧ μ = B.meaning tag

def Build.sigOf (B : Build) (tag : List Nat) : Sig := (@Build.meaning Spec.Keccak.onLanes B tag).sig

theorem Build.sig_eq (B : Build) (tag) : (B.meaning tag).sig = B.sigOf tag := by
  unfold sigOf meaning; split <;> first | rfl | exact Call.sig_eq ..

/-- To be decided for the calls that a run has made. -/
def Build.admits (B : Build) (P : NistP.Edge.Program) (used : Used) : Bool :=
  used.all fun e => B.named e.1 e.2.2 && (P.funcs.lookup e.1).isNone && (B.sigOf e.2.2).params.all (!isFree ·)

omit [Perm]

theorem Build.env_ok {B : Build} {P globs g used hints} (hg : globsOf P.data 0 = globs) (h : B.admits P used = true) :
    (envOf globs g used B.sigOf (fun _ => false) hints).All P (World.X (R := (@Routines · B))) World.Λ (fun w => @meaning w.π B) True where
  globs _ _ e := hg ▸ e
  sig w _ _ t _ := @sig_eq w.π B t ▸ ⟨rfl, rfl⟩
  called f l tag e := by
    have := List.all_eq_true.1 h _ (pickIn_mem e)
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at this
    exact ⟨this.1.2, fun w => have o := w.ok f _ ⟨tag, this.1.1, rfl⟩; ⟨o.1, @sig_eq w.π B tag ▸ this.2, fun _ => o.2⟩⟩

theorem Build.table_ok (B : Build) : ∀ tag c, (B.table tag).map (·.1) = some c → ∃ s, ∀ _ : Perm, B.meaning tag = c.meaning B.L.T s := fun tag c e => by
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 e
  exact ⟨x.2, fun _ => by simp only [Build.meaning, hx]⟩

end PQ.Kem

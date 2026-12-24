import NistP.GoSmall.Trace.Link.Witness
import NistP.GoSmall.Trace.Link.Tie
/-! # The statements of `Trace/Files`, on words -/
namespace NistP.GoSmall.Trace.Link
variable {F : Forms} {C : Curve} (h : Pair C F) (lanes : Bool)

/-- The call has a plan, a plain meaning or is a call of the standard library; its contract can be met; its relation is proved of a text. -/
def fine (c : Params) (F : Forms) (lanes : Bool) (k : Call) : Bool := (covered c F lanes sizes k && sound c F lanes k) && Tie.tied c F lanes sizes k

/-- As `Reads`, for cells that are words and calls that do what their plans say; there are such calls. -/
def Runs (files : Ssa.Source) (D : Ideal) (main : String) (keep out : List Src) (inputs : List ℕ) (ι : ℕ → List ℕ) (Q : List (List ℕ) → Prop) : Prop :=
  ∃ t, files.Tree F main t ∧ (∃ Φ : Call → St (impl h lanes) → Option (St (impl h lanes)), ∀ c ∈ t.calls, Does D sizes Φ c) ∧
    ∀ Φ, (∀ c ∈ t.calls, Does D sizes Φ c) → ∀ s : St (impl h lanes), s.Kept keep → (∀ k ∈ inputs, is F C.p lanes (s.env k) (ι k)) →
      ∃ vs s' r, eval Φ t s = some (vs, s') ∧ s'.Kept out ∧ List.Forall₂ s'.Has vs r ∧ Q r

/-- What is proved over contracts holds over words. -/
def OnWords (files : Ssa.Source) : Prop :=
  ∀ main keep out inputs ι P (Q : C.Point) sh, Reads C files F (ideal C ((2 ^ (64 * F.words) : ℕ) : C.S) Q sh) main keep out inputs ι P →
    Runs h lanes files (ideal C ((2 ^ (64 * F.words) : ℕ) : C.S) Q sh) main keep out inputs ι P

theorem onWords {files : Ssa.Source} (T : Total F.vec C.p) (c : files.good = fine C.toParams F lanes) : OnWords h lanes files := by
  rintro main keep out inputs ι P Q sh ⟨t, e, g⟩
  have f (k) (hk : k ∈ t.calls) : covered C.toParams F lanes sizes k ∧ sound C.toParams F lanes k := by
    have := List.all_eq_true.1 e.2 k hk
    simp only [c, fine, Bool.and_eq_true] at this
    exact this.1
  exact ⟨t, e, (met T _ Q sh).imp fun _ H k hk => H k (f k hk).2,
    fun Φ d => g (impl h lanes) rfl Φ fun k hk => meets (by push_cast; rfl) (f k hk).1 (d k hk)⟩

end NistP.GoSmall.Trace.Link

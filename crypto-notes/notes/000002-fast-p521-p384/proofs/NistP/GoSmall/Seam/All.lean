import NistP.GoSmall.Seam.Words
import NistP.GoSmall.Seam.Inversion
import NistP.GoSmall.Seam.Units.Main
import NistP.GoSmall.Seam.VecPlanes384
import NistP.GoSmall.Seam.VecPlanes521
import NistP.GoSmall.Seam.VecPairs384
import NistP.GoSmall.Seam.VecPairs521
import NistP.GoSmall.Seam.VecTrios384
import NistP.GoSmall.Seam.VecTrios521
import NistP.GoSmall.Trace.Forms.P384Words
import NistP.GoSmall.Trace.Forms.P521Words
import NistP.GoSmall.Trace.Forms.P384Six
import NistP.GoSmall.Trace.Forms.P384Narrow
import NistP.GoSmall.Trace.Forms.P384Wide
import NistP.GoSmall.Trace.Forms.P521Narrow
import NistP.GoSmall.Trace.Forms.P521Wide
import NistP.GoSmall.Trace.Forms.P384Pairs
import NistP.GoSmall.Trace.Forms.P521Pairs
import NistP.GoSmall.Trace.Forms.P384Trios
import NistP.GoSmall.Trace.Forms.P521Trios
/-! # The theorems hold of runs on memory -/
namespace NistP.GoSmall.Seam
open Trace Trace.Link
variable {F : Forms} {C : Curve} {h : Pair C F} {lanes arm b : Bool}

theorem rest : Part h lanes (target arm b) fun r => r matches .six .. | .three _ | .inverse _ _ true _ := fun k P e f t r => by
  cases q : P.rel <;> simp only [q, Bool.false_eq_true] at r
  case six => exact part_six h arm b k P e f t (by simp [q])
  case three => exact part_three' h arm b k P e f t ⟨_, q⟩
  case inverse m s u shown => cases u; · cases r
                              exact inversion h arm b k P e f t ⟨_, _, _, q⟩

theorem both {x y : Ssa.Source} {a} (tot : Total F.vec C.p) (c : x.good = tidied a (fine C.toParams F lanes)) (d : y.good = x.good) (le : a → arm)
    (all : Part h lanes (target arm b) fun _ => True) : ∀ s ∈ [x, y], OnMemory h lanes (target arm b) s := by
  have g (k) (e : x.good k) : fine C.toParams F lanes k ∧ tidy (target arm b).arm k := by
    rw [c, tidied, Bool.and_eq_true] at e
    cases arm; · cases a; exacts [e, nomatch le rfl]
    exact ⟨e.1, tidy_arm e.2⟩
  simp only [List.forall_mem_cons]
  exact ⟨onMemory _ _ _ tot g all, onMemory _ _ _ tot (d ▸ g) all, nofun⟩

/-- STATUS: P384Words: what is proved over contracts holds where each call is a run of the function's text or code on memory. -/
theorem P384Words.onMemory (arm b) : ∀ s ∈ [P384Words.files, P384Words.whole], OnMemory P384Words.pair false (target arm b) s :=
  both (arm := arm) (total_none _) rfl rfl nofun (joined _ (vec_none _) rest)

/-- STATUS: P521Words: what is proved over contracts holds where each call is a run of the function's text or code on memory. -/
theorem P521Words.onMemory (arm b) : ∀ s ∈ [P521Words.files, P521Words.whole], OnMemory P521Words.pair false (target arm b) s :=
  both (arm := arm) (total_none _) rfl rfl nofun (joined _ (vec_none _) rest)

/-- STATUS: P384Six: what is proved over contracts holds where each call is a run of the function's text or code on memory. -/
theorem P384Six.onMemory (b) : ∀ s ∈ [P384Six.files, P384Six.whole], OnMemory P384Six.pair false (arm64 b) s :=
  both (arm := true) (total_none _) rfl rfl id (joined _ (vec_none _) rest)

/-- STATUS: P384Narrow: what is proved over contracts holds where each call is a run of the function's text or code on memory. -/
theorem P384Narrow.onMemory (b) : ∀ s ∈ [P384Narrow.files, P384Narrow.whole], OnMemory P384Narrow.pair true (amd64 b) s :=
  both (arm := false) total_planes384 rfl rfl nofun (joined _ (vec_of _ (cross_planes384 _) (part_planes384 _ b)) rest)

/-- STATUS: P384Wide: what is proved over contracts holds where each call is a run of the function's text or code on memory. -/
theorem P384Wide.onMemory (b) : ∀ s ∈ [P384Wide.files, P384Wide.whole], OnMemory P384Wide.pair true (amd64 b) s :=
  both (arm := false) total_planes384 rfl rfl nofun (joined _ (vec_of _ (cross_planes384 _) (part_planes384 _ b)) rest)

/-- STATUS: P521Narrow: what is proved over contracts holds where each call is a run of the function's text or code on memory. -/
theorem P521Narrow.onMemory (b) : ∀ s ∈ [P521Narrow.files, P521Narrow.whole], OnMemory P521Narrow.pair true (amd64 b) s :=
  both (arm := false) total_planes521 rfl rfl nofun (joined _ (vec_of _ (cross_planes521 _) (part_planes521 _ b)) rest)

/-- STATUS: P521Wide: what is proved over contracts holds where each call is a run of the function's text or code on memory. -/
theorem P521Wide.onMemory (b) : ∀ s ∈ [P521Wide.files, P521Wide.whole], OnMemory P521Wide.pair true (amd64 b) s :=
  both (arm := false) total_planes521 rfl rfl nofun (joined _ (vec_of _ (cross_planes521 _) (part_planes521 _ b)) rest)

/-- STATUS: P384Pairs: what is proved over contracts holds where each call is a run of the function's text or code on memory. -/
theorem P384Pairs.onMemory (b) : ∀ s ∈ [P384Pairs.files, P384Pairs.whole], OnMemory P384Pairs.pair true (amd64 b) s :=
  both (arm := false) total_pairs384 rfl rfl nofun (joined _ (vec_of _ (cross_pairs384 _) (part_pairs384 _ b)) rest)

/-- STATUS: P521Pairs: what is proved over contracts holds where each call is a run of the function's text or code on memory. -/
theorem P521Pairs.onMemory (b) : ∀ s ∈ [P521Pairs.files, P521Pairs.whole], OnMemory P521Pairs.pair true (amd64 b) s :=
  both (arm := false) total_pairs521 rfl rfl nofun (joined _ (vec_of _ (cross_pairs521 _) (part_pairs521 _ b)) rest)

/-- STATUS: P384Trios: what is proved over contracts holds where each call is a run of the function's text or code on memory. -/
theorem P384Trios.onMemory (b) : ∀ s ∈ [P384Trios.files, P384Trios.whole], OnMemory P384Trios.pair true (arm64 b) s :=
  both (arm := true) total_trios384 rfl rfl id (joined _ (vec_of _ (cross_trios384 _) (part_trios384 _ b)) rest)

/-- STATUS: P521Trios: what is proved over contracts holds where each call is a run of the function's text or code on memory. -/
theorem P521Trios.onMemory (b) : ∀ s ∈ [P521Trios.files, P521Trios.whole], OnMemory P521Trios.pair true (arm64 b) s :=
  both (arm := true) total_trios521 rfl rfl id (joined _ (vec_of _ (cross_trios521 _) (part_trios521 _ b)) rest)

end NistP.GoSmall.Seam

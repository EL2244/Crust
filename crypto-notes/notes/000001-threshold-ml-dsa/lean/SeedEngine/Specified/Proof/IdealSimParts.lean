import SeedEngine.Keyed.Proof.Base
/-! The values that the simulator computes on a view read only the labels under the name and the digests of this view. -/
noncomputable section
namespace SeedEngine.Specified.Proof
open Common Finset Function Classical Setting
open SeedEngine.Keyed.Proof (entries)
variable {G : Setting} [G.Chosen]

/-- The labels under the name and the digests of a view. -/
def Near (v : G.View) : G.Use → Prop
  | .seed n _ => n = v.rid
  | .join n .. => n = v.rid
  | .verdict g .. => g = v.now
  | .pad r g _ => ∃ m, r = ((v.upto m).len + 1 : ℕ) ∧ g = (v.upto m).now
  | .cover r g B => B ∈ G.family ∧ ∃ m, r = ((v.upto m).len + 1 : ℕ) ∧ g = (v.upto m).now

/-- Two tables agree at these labels. -/
def Alike (v : G.View) (t t' : G.Table) : Prop := ∀ u, Near v u → entries t u = entries t' u

omit [G.Chosen] in
theorem upto_self (v : G.View) : v.upto v.len = v := by simp [View.upto, View.len]

namespace Alike
variable {v : G.View} {t t' : G.Table} (h : Alike v t t')
include h

omit [G.Chosen] in
theorem src : t.src v.rid = t'.src v.rid := funext fun U => congrArg (·.1) (h (.seed v.rid U) rfl)
omit [G.Chosen] in
theorem side : t.side v.rid = t'.side v.rid := funext fun U => congrArg (·.2.1) (h (.seed v.rid U) rfl)
omit [G.Chosen] in
theorem blind : t.blind v.rid = t'.blind v.rid := funext fun U => congrArg (·.2.2) (h (.seed v.rid U) rfl)
omit [G.Chosen] in
theorem join : t.join v.rid = t'.join v.rid := funext₂ fun j l => h (.join v.rid j l) rfl
omit [G.Chosen] in
theorem verdict : t.verdict v.now = t'.verdict v.now := funext₂ fun w a => h (.verdict v.now w a) rfl

omit [G.Chosen] in
theorem world (T : G.Track) : T.world t v.rid = T.world t' v.rid := by
  funext las l
  simp only [Track.world, h.src, h.side]

variable (P : G.Program) (T : G.Track)

omit [G.Chosen] in
theorem covering (m : ℕ) (j : G.H) : covering P t (v.upto m) j = Setting.covering P t' (v.upto m) j := by
  funext x
  cases x with
  | bundle b =>
    refine sum_congr rfl fun B hB => congrArg (· * _) ?_
    simp only [mem_filter] at hB
    exact congrFun (h (.cover _ _ B) ⟨hB.1.1, m, rfl, rfl⟩) b
  | _ => rfl

omit [G.Chosen] in
theorem padding (m : ℕ) (j : G.H) (w : G.H → Prop) : padding P t (v.upto m) j w = Setting.padding P t' (v.upto m) j w := by
  funext x
  have e : t.pad ((v.upto m).len + 1 : ℕ) (v.upto m).now = t'.pad ((v.upto m).len + 1 : ℕ) (v.upto m).now :=
    funext fun a => h (.pad _ _ a) ⟨m, rfl, rfl⟩
  simp only [Setting.padding, h.covering P m j, e]

omit [G.Chosen] in
theorem offset (las : G.H → G.Lass) (m : ℕ) : P.offset T t las (v.upto m) = P.offset T t' las (v.upto m) := by
  funext y
  have e : T.world t (v.upto m).rid = T.world t' (v.upto m).rid := h.world T
  simp only [Program.offset, h.padding P m, e]

omit [G.Chosen] in
theorem offset' (las : G.H → G.Lass) : P.offset T t las v = P.offset T t' las v := by
  simpa only [upto_self] using h.offset P T las v.len

omit [G.Chosen] in
theorem packed (las : G.H → G.Lass) : P.packed T t las v = P.packed T t' las v := by
  funext s τ j u y
  have e : ∀ l, Setting.covering P t v l = Setting.covering P t' v l := fun l => by
    simpa only [upto_self] using h.covering P v.len l
  cases y <;> simp only [Program.packed, e, h.world T]

omit [G.Chosen] in
theorem offsetTo (las : G.H → G.Lass) : P.offsetTo T t las v = P.offsetTo T t' las v := by
  funext w c
  simp only [Program.offsetTo, h.verdict, h.world T, h.blind]

theorem rowValue : T.rowValue P t v = T.rowValue P t' v := by
  funext c l
  cases l <;> simp only [Track.rowValue, h.world T]

theorem error (c : G.Rg) : ∀ i, T.error P t v c i = T.error P t' v c i
  | 0 => by simp only [Track.error, h.rowValue P T]
  | i + 1 => by simp only [Track.error, error c i]

variable (M : G.Matching)

theorem gaps : T.gaps M P t v = T.gaps M P t' v := by
  funext sums
  simp only [Track.gaps, h.src]

theorem delta : T.delta M P t v = T.delta M P t' v := by
  funext sums k
  simp only [Track.delta, h.gaps P T M, h.world T]

theorem generators : T.generators M P t v = T.generators M P t' v := by
  funext sums c i
  rcases i with _ | _ | s
  · cases c <;> simp only [Track.generators, h.delta P T M]
  · exact h.error P T c _
  · rfl

theorem sound : T.Sound M P t v = T.Sound M P t' v := by
  funext sums
  simp only [Track.Sound, h.rowValue P T, h.gaps P T M, h.delta P T M]

theorem spoils : spoils M P t v.rid = Setting.spoils M P t' v.rid := by
  funext T
  simp only [Setting.spoils, h.src]
end Alike

end SeedEngine.Specified.Proof

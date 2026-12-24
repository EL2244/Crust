import MoulinMajority.Adaptive.Proof.MoreRedo
import MoulinMajority.Adaptive.Proof.MoreSigner
import MoulinMajority.Adaptive.Proof.PatchSource
/-! # The sessions that the fall of j patches -/
open Common Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
namespace MoulinMajority.Adaptive.More
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {P D F : Finset (Party G)} {j : Party G} {ω ω' : ℕ → Coins G} {tot : ℕ → OutputShares}
  {z z' z₁ z₁' zf : Stand G} {n n' n₁ n₁' nf : Notes G} {l l₁ lf : List KeyState} {τ : Calls} {w : World G} {s s' s₁ : State G}
variable {S S' : SessionView G} {d : Transcript G} {κ : PrepResult G} {y : Moved G} {no no' k : ℕ} {f f' : Coins G → Coins G}

/-- The totals of the records. -/
def totals (n : Notes G) (no : ℕ) : OutputShares := (n.moved[no]?.map (·.total)).getD 0
theorem holds_congr (e : ∀ i, (S'.own i).1 = (S.own i).1) : Patch.holds D S' d = Patch.holds D S d := by
  funext T u i; simp only [Patch.holds, SessionView.holds, e]
theorem speech_congr (e : ∀ i, (S'.own i).1 = (S.own i).1) : Patch.speech D S' d = Patch.speech D S d := by
  funext T u i n; simp only [Patch.speech, holds_congr e]
theorem coins_congr (e : ∀ i, (S'.own i).1 = (S.own i).1) : Patch.coins D j S' d κ y = Patch.coins D j S d κ y := by
  funext c
  let _ := Bad.of D
  have one (h : Party G) : Scene.on (⟨d, d.task.plan, S'.own, h, κ⟩ : Scene G) = Scene.on ⟨d, d.task.plan, S.own, h, κ⟩ := by
    funext T b i
    simp only [Scene.on, Scene.crew, SessionView.holds, e]
    rfl
  have veil (h : Party G) : Scene.veilMove (⟨d, d.task.plan, S'.own, h, κ⟩ : Scene G) = Scene.veilMove ⟨d, d.task.plan, S.own, h, κ⟩ := by
    funext T T' x; simp only [Scene.veilMove, one]
  simp only [Patch.coins, holds_congr e, speech_congr e, veil]

variable (P j) in
/-- Session number no, in the order of commits, has the draws number k and is patched by f. -/
def Case (z : Stand G) (n : Notes G) (no k : ℕ) (f : Coins G → Coins G) : Prop :=
  ∃ I ∈ z.w.committed[no]?, ∃ y ∈ n.moved[no]?, ∃ a ∈ z.w.runs.find? (fun a : PrepRun G => a.transcript.sid = some I.1 ∧ a.result.isSome),
    ∃ κ ∈ a.result, Patched j a.transcript.task ∧ k = y.k ∧ f = Patch.coins P j ((cold P z).sessionView Task.plan a.transcript) a.transcript κ y
theorem same_no (h : z.Tidy) (fed : Fed ω z.w n) {I I' y y'} (hI : z.w.committed[no]? = some I) (hI' : z.w.committed[no']? = some I')
    (hy : n.moved[no]? = some y) (hy' : n.moved[no']? = some y') (e : y'.k = y.k) : no' = no := by
  have a := (fed.moved no I hI y hy).1
  have b := (fed.moved no' I' hI' y' hy').1
  rw [e] at b
  obtain ⟨lt, a, -⟩ := List.idxOf?_eq_some_iff.1 a
  obtain ⟨lt', b, -⟩ := List.idxOf?_eq_some_iff.1 b
  have nd := (@World.TidyF.passed G (Bad.of z.fallen) _ _ h.tidy).1
  obtain ⟨l1, rfl⟩ := List.getElem?_eq_some_iff.1 hI
  obtain ⟨l2, rfl⟩ := List.getElem?_eq_some_iff.1 hI'
  exact (nd.getElem_inj_iff (i := no') (j := no) (hi := by simpa using l2) (hj := by simpa using l1)).1 (by simpa using b.symm.trans a)
theorem Case.unique (h : z.Tidy) (fed : Fed ω z.w n) (c : Case P j z n no k f) (c' : Case P j z n no' k f') : no' = no ∧ f' = f := by
  obtain ⟨I, hI, y, hy, a, ha, κ, hκ, -, rfl, rfl⟩ := c
  obtain ⟨I', hI', y', hy', a', ha', κ', hκ', -, e, rfl⟩ := c'
  obtain rfl := same_no h fed hI hI' hy hy' e.symm
  cases hI.symm.trans hI'; cases hy.symm.trans hy'; cases ha.symm.trans ha'; cases hκ.symm.trans hκ'
  exact ⟨rfl, rfl⟩
end MoulinMajority.Adaptive.More

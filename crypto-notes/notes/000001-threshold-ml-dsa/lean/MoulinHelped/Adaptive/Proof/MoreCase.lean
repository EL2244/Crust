import MoulinHelped.Adaptive.Proof.MoreRedo
import MoulinHelped.Adaptive.Proof.MoreSigner
import MoulinHelped.Adaptive.Proof.PatchSource
import MoulinHelped.Adaptive.Proof.MoreDeposit
/-! # The sessions that the fall of j patches -/
open Common Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.More
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {P D F : Finset (Party G)} {j : Party G} {Sx : ℕ → ℕ → Prop} {ω ω' : ℕ → Coins G} {tot : Tot G}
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

variable (P j tot) in
/-- Session number no, in the order of commits, has the draws number k and is patched by f. -/
def Case (z : Stand G) (n : Notes G) (no k : ℕ) (f : Coins G → Coins G) : Prop :=
  ∃ I ∈ z.w.committed[no]?, ∃ y ∈ n.moved[no]?, ∃ a ∈ z.w.runs.find? (fun a : PrepRun G => a.transcript.sid = some I.1 ∧ a.result.isSome),
    ∃ κ ∈ a.result, Patched j a.transcript.task ∧ k = y.k ∧ f = fun c =>
      padded (Patch.coins P j ((cold P z).sessionView Task.plan a.transcript) a.transcript κ { y with total := tot no } c) (pads P j a.transcript.task (tot.dep no))
/-- The first batch that is ready in session number no. -/
def found (s : State G) (no : ℕ) : Option ReadyBatch := s.runs.findSome? fun b : OnlineRun G => if b.own.1 = no then b.result.join else none
variable (P j ω tot) in
/-- The MAC keys and the change of pads are read from the state z. -/
structure Made (z : Stand G) (n : Notes G) : Prop where
  mac : ∀ no : ℕ, ∀ I ∈ z.w.committed[no]?, ∀ y ∈ n.moved[no]?,
    ∀ a ∈ z.w.runs.find? (fun a : PrepRun G => a.transcript.sid = some I.1 ∧ a.result.isSome), ∀ κ ∈ a.result, ∀ i, tot.mac no i =
      (κ.out i (Patch.holds P ((cold P z).sessionView Task.plan a.transcript) a.transcript (ω y.k).T (ω y.k).dith i) +
        zeroOn (insert j P) I.1.1.committee i • y.first) .macKeys
  dep : ∀ no : ℕ, ∀ I ∈ z.w.committed[no]?, ∀ y ∈ n.moved[no]?, ∀ i, tot.dep no i = if Patched j I.1.1 ∧ i ∈ I.1.1.holders \ P then
    (found z.s no).elim 0 fun p => Patch.deposit P j I.1.1.afterCommit p (fun i => Pi.single .macKeys (tot.mac no i)) (tot no - y.first) i else 0
theorem exists_made (val : ℕ → OutputShares) : ∃ tot : Tot G, tot.val = val ∧ Made P j ω tot z n := by
  let mac (no : ℕ) (i : Party G) : Vals := (z.w.committed[no]?.bind fun I => n.moved[no]?.bind fun y =>
    (z.w.runs.find? fun a : PrepRun G => a.transcript.sid = some I.1 ∧ a.result.isSome).bind fun a => a.result.map fun κ =>
      (κ.out i (Patch.holds P ((cold P z).sessionView Task.plan a.transcript) a.transcript (ω y.k).T (ω y.k).dith i) +
        zeroOn (insert j P) I.1.1.committee i • y.first) .macKeys).getD 0
  let dep (no : ℕ) (i : Party G) : Vals := (z.w.committed[no]?.bind fun I => n.moved[no]?.map fun y =>
    if Patched j I.1.1 ∧ i ∈ I.1.1.holders \ P then (found z.s no).elim 0 fun p =>
      Patch.deposit P j I.1.1.afterCommit p (fun i => Pi.single .macKeys (mac no i)) (val no - y.first) i else 0).getD 0
  refine ⟨⟨val, mac, dep⟩, rfl, fun no I hI y hy a ha κ hκ i => ?_, fun no I hI y hy i => ?_⟩
  · simp only [mac, Option.mem_def.1 hI, Option.mem_def.1 hy, Option.mem_def.1 ha, Option.mem_def.1 hκ, Option.bind_some, Option.map_some, Option.getD_some]
  · simp only [dep, Option.mem_def.1 hI, Option.mem_def.1 hy, Option.bind_some, Option.map_some, Option.getD_some]
theorem found_lifted (e : ℕ → Party G → OutputShares) (no : ℕ) : found (lifted e s) no = found s no := by
  simp only [found, lifted, List.findSome?_map]; rfl
theorem found_some {p : ReadyBatch} (h : found s no = some p) : ∃ b ∈ s.runs, b.own.1 = no ∧ b.result = some (some p) := by
  obtain ⟨b, hb, e⟩ := List.exists_of_findSome?_eq_some h
  split_ifs at e with q
  exact ⟨b, hb, q, Option.join_eq_some_iff.1 e⟩
theorem found_of (h : ∃ b ∈ s.runs, b.own.1 = no ∧ Loaded b) : ∃ p, found s no = some p := by
  obtain ⟨b, hb, q, p, e⟩ := h
  refine Option.ne_none_iff_exists'.1 fun none => ?_
  have := List.findSome?_eq_none_iff.1 none b hb
  simp [q, e] at this
theorem same_no (h : z.Tidy) (fed : Fed g Sx ω z.w n) {I I' y y'} (hI : z.w.committed[no]? = some I) (hI' : z.w.committed[no']? = some I')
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
theorem Case.unique (h : z.Tidy) (fed : Fed g Sx ω z.w n) (c : Case P j tot z n no k f) (c' : Case P j tot z n no' k f') : no' = no ∧ f' = f := by
  obtain ⟨I, hI, y, hy, a, ha, κ, hκ, -, rfl, rfl⟩ := c
  obtain ⟨I', hI', y', hy', a', ha', κ', hκ', -, e, rfl⟩ := c'
  obtain rfl := same_no h fed hI hI' hy hy' e.symm
  cases hI.symm.trans hI'; cases hy.symm.trans hy'; cases ha.symm.trans ha'; cases hκ.symm.trans hκ'
  exact ⟨rfl, rfl⟩
end MoulinHelped.Adaptive.More

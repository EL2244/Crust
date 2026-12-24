import NistP.Small.Extra.Every
import NistP.Small.Text.Survey
/-! # The turns of fastp_decompress over the assembly, case by case -/
namespace NistP.Small.Extra
open Isa (W Fn Calls)
open Isa.Sym (Trie)
open NistP.Word Isa.Word NistP.Edge NistP.Edge.Sym Text
open NistP.SmallBase NistP.SmallBase.Trace Expect
open NistP.SmallBase.Words.Modulus (Gives)
variable [rt : Routines] {C : Curve} {D : Dump} {X : Format C.p}

def liftRuns : List ℕ := [38, 39, 44, 45]
def liftStand [Across.Paces] (D : Dump) (free : List ℕ) (rest : Option ℕ) : Func := Across.stand (liftRuns.map fun i => (i, D.runOf i)) free rest
/-- As `known'`, for another cpu: the words CPU, PACE and MODE as fastp_init sets them, and any word CHOICE -/
def loosely (D : Dump) (head : List ℕ) (cpu : ℕ) : List Lay :=
  let h := ((head.set 109 cpu).set 119 (cpu >>> 6 &&& 3 ||| (cpu >>> 9 &&& 1) <<< 3 ||| 4)).set 129 (cpu &&& 280)
  ⟨1, 0, h.take 169⟩ :: ⟨1, 170, (h.take (Text.known D h)).drop 170⟩ :: (known' D h).tail
def turnTrees (D : Dump) (K : Consts) (n : ℕ) : Trees := if n = 0 then sized K else lifting' K (lotsOf D n)
def turnEntry (D : Dump) (n : ℕ) : Sum := turnSum s!"turn{n}" (2 * D.form.size * n) extraWords ((D.form.size + 1) * n)
def turnGiven (D : Dump) (n : ℕ) : List Given := byteGiven (2 * D.form.size * n + curveWords + extraWords + workWords) (D.form.size + 1) n

/-- Turn n does its part, if the functions outside the text do what the assembly does. -/
def TurnOk (C : Curve) (D : Dump) (R : C.S) (X : Format C.p) (P : Program) (lays : List Lay) (n : ℕ) : Prop := ∀ Y f J control, Obeying liftRuns Y C D R X f J control →
  ∀ (cs : List Bytes) ι, cs.length = n → Packed C ι 200 cs → Turned X D.form.limbs P Y extraWords lays C.bytes n ι (if n = 0 then (· = [[C.bytes]]) else Expanded C cs [])

theorem turn_ok {R : ℕ} (ok : D.Ok C R) (root : Rooted C) {P T aids jobs lanes le r A} {K : Key} {means inl laws known late n lays} (hl : le = X.le)
    (hb : ∀ F, Gives F T → Text.Part F T.length aids → ∀ e ∈ lanes, Small.Means (Seam.flat X D.form.limbs) (ideal C R) (F.fn e.1) e.2.1 e.2.2)
    (U : Units P T jobs) (hr : T.length + aids.length = r) (wf : wfTable 0 (T ++ aids.map some) = true) (L : Lawful (T ++ aids.map some) lanes means inl laws)
    (S : Stocked (K.consts false) A known) (e : (turnTrees D (K.consts false) n).bt A false = late) (h : (ready D P K liftRuns r && dealt n (lotsOf D n)) = true)
    (c : Covered inl P rules (taken true (jobs.map (·.sum) ++ outsides D liftRuns r)) (turnEntry D n) late.paths (context A le means laws (keyed (infos D liftRuns r)) known) (turnGiven D n)
      (turnAims (2 * D.form.size * n) extraWords lays late)) : TurnOk C D R X P lays n := by
  rintro Y f J control O cs ι rfl p m args v ld I pw giv
  rw [Bool.and_eq_true] at h
  have k : K.consts false = D.consts := by
    have := h.1; simp only [ready, Bool.and_eq_true, decide_eq_true_eq] at this; rw [← this.1.2, D.consts_key]
  have o := ok.of false
  have sz : D.form.size = C.bytes := o.size
  rw [← sz] at I pw giv ⊢
  refine turn_covered hl hb U hr wf L S e h.1 c (fun ι' a => ?_) O ld I pw giv
  have d := h.2
  simp only [dealt, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at d
  rw [k, turnTrees]
  split
  · exact ⟨_, status_holds _, rfl⟩
  · exact lifting_real (ι := ι') (z := []) o (fun j l => by rw [a _ (by unfold rawBase; omega)]; exact p j l) _ 0 d.1.2 (fun c hc => lifts o root (d.2 c hc)) (by simp)

/-- STATUS: if all turns pass, fastp_decompress holds for every count. -/
theorem all_counts {R P lays} (ok : shapely P extraWords lays = true) (small : 0 < C.bytes ∧ C.bytes < 100) (t : ∀ n ∈ List.range 17, TurnOk C D R X (turning P lays) lays n)
    {Y f J control} (O : Obeying liftRuns Y C D R X f J control) : DecompressesAll C (turning P lays) Y extraWords lays :=
  let ⟨a, b⟩ := turns_of ok (fun ι => t 0 (by decide) Y f J control O [] ι rfl nofun) fun cs ι h0 h1 p => by
    simpa only [if_neg h0.ne'] using t cs.length (List.mem_range.2 (by omega)) Y f J control O cs ι rfl p
  every a small b

omit rt in
def turnSurvey (hunt : Plot.Hunt) (le : ℕ → ℕ → Bool) (means : Trie (ℕ × List Lane)) (inl : Trie Fn) (jobs : List Job) (r : ℕ) (D : Dump) (P : Program) (lays : List Lay) (l : List ℕ) : Stocks :=
  Text.survey <| l.map fun n =>
    let tree (look) (S : Sig (Option Poly) (Option DT)) := BT.of look ((turnTrees D D.consts n).tree false (lift (cap S)))
    .mk hunt (context {} le means .nil (keyed (infos D liftRuns r)) .nil) (·.ok inl 4 means) (turnGiven D n) (pathEnv P rules (taken true (jobs.map (·.sum) ++ outsides D liftRuns r)) (turnEntry D n)) (turnEntry D n)
      fun look S => ((tree look S).paths, turnAims (2 * D.form.size * n) extraWords lays (tree look S))

end NistP.Small.Extra

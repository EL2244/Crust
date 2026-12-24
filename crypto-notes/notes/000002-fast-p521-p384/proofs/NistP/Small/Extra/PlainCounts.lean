import NistP.Small.Extra.Counts
import NistP.Small.Extra.Portable
/-! # fastp_decompress over the portable machine, for every count -/
namespace NistP.Small.Extra
open Isa NistP.Word Isa.Word NistP.Edge NistP.Edge.Sym Text Expect
open Isa.Sym (Trie)
open NistP.SmallBase.Trace (Atoms Sig Poly DT)
variable [rt : Routines] {C : Curve} {D : Dump} {X : Format C.p}

def TurnPlain (C : Curve) (D : Dump) (X : Format C.p) (P : Program) (lays : List Lay) (n : ℕ) : Prop :=
  ∀ Y (cs : List Bytes) ι, cs.length = n → Packed C ι 200 cs → Turned X D.form.limbs P Y extraWords lays C.bytes n ι (if n = 0 then (· = [[C.bytes]]) else Expanded C cs [])

theorem turn_plain {R : ℕ} (ok : D.Ok C R) (root : Rooted C) {P T jobs lanes le} {A : Atoms} {K : Key} {means inl laws late n lays} (hl : le = X.le)
    (hb : ∀ F, SmallBase.Words.Modulus.Gives F T → ∀ e ∈ lanes, Small.Means X (ideal C R) (F.fn e.1) e.2.1 e.2.2) (U : Units P T jobs) (L : Lawful T lanes means inl laws) (S : A.ordered = true)
    (e : (turnTrees D (K.consts true) n).bt A false = late) (h : (decide (D.key = K) && dealt n (lotsOf D n)) = true)
    (c : Covered inl P rules (taken true (jobs.map (·.sum))) (turnEntry D n) late.paths (context A le means laws .nil (numbered [])) (turnGiven D n)
      (turnAims (2 * D.form.size * n) extraWords lays late)) : TurnPlain C D X P lays n := by
  rintro Y cs ι rfl p m args v ld I pw giv
  simp only [Bool.and_eq_true, decide_eq_true_eq, dealt, List.all_eq_true] at h
  obtain ⟨rfl, d⟩ := h
  rw [← D.consts_key] at e
  subst e
  have o := ok.of true
  have sz : D.form.size = C.bytes := o.size
  rw [← sz] at I pw giv ⊢
  obtain ⟨more, mo, c⟩ := c
  obtain ⟨F, t, G, hs⟩ := U.world
  have V := (L.valid (D := D) (R := (R : C.S)) (runs := .nil) (⟨S, [], rfl, nofun⟩ : Stocked D.consts A _) rfl hl G (hb F G) (by simp)).also (L.inlines G) mo
  refine turn_paths t (fun u hu => hs Y u (List.mem_filter.1 hu).1) V c (ι := ι) (fun ι' a => ?_) ld I pw fun g hg => ?_
  · rw [turnTrees]
    split
    · exact ⟨_, status_holds _, rfl⟩
    · exact lifting_real (ι := ι') (z := []) o (fun j l => by rw [a _ (by unfold rawBase; omega)]; exact p j l) _ 0 d.1.2 (fun c hc => lifts o root (d.2 c hc)) (by simp)
  · have := giv g hg
    simp only [turnGiven, byteGiven, List.mem_flatMap, List.mem_map] at hg
    obtain ⟨_, -, _, -, rfl⟩ := hg
    exact this

/-- STATUS: if all turns pass, fastp_decompress holds for every count. -/
theorem all_plain {P lays} (ok : shapely P extraWords lays = true) (small : 0 < C.bytes ∧ C.bytes < 100) (t : ∀ n ∈ List.range 17, TurnPlain C D X (turning P lays) lays n) (Y) :
    DecompressesAll C (turning P lays) Y extraWords lays :=
  let ⟨a, b⟩ := turns_of ok (fun ι => t 0 (by decide) Y [] ι rfl nofun) fun cs ι h0 h1 p => by
    simpa only [if_neg h0.ne'] using t cs.length (List.mem_range.2 (by omega)) Y cs ι rfl p
  every a small b

omit rt in
def turnPlainSurvey (hunt : Plot.Hunt) (le : ℕ → ℕ → Bool) (means : Trie (ℕ × List Lane)) (inl : Trie Fn) (jobs : List Job) (D : Dump) (P : Program) (lays : List Lay) (n : ℕ) : Stocks :=
  let tree (look) (S : Sig (Option Poly) (Option DT)) := BT.of look ((turnTrees D (D.consts true) n).tree false (lift (cap S)))
  Text.survey [.mk hunt (context {} le means .nil .nil .nil) (·.ok inl 4 means) (turnGiven D n) (pathEnv P rules (taken true (jobs.map (·.sum))) (turnEntry D n)) (turnEntry D n)
    fun look S => ((tree look S).paths, turnAims (2 * D.form.size * n) extraWords lays (tree look S))]

end NistP.Small.Extra
